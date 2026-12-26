"""Run independent Lean checks and fail closed on missing or unexpected axiom reports.

The project intentionally checks each module separately, because later stages
embed declarations from earlier stages under the same namespace.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = json.loads((ROOT / "audit/expected.json").read_text(encoding="utf-8"))
MANIFEST = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
ALLOWED = set(EXPECTED["allowed_axioms"])
AXIOMS = re.compile(r"^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]\s*$", re.M)
NO_AXIOMS = re.compile(r"^'([^'\n]+)' does not depend on any axioms\s*$", re.M)
TARGET = re.compile(r"^#print axioms (\S+)", re.M)


def static_checks() -> None:
    targets = EXPECTED["audit_targets"]
    paths = {str(p.relative_to(ROOT)).replace("\\", "/") for p in ROOT.glob("Cyclic*.lean")}
    if paths != set(targets):
        raise RuntimeError("Standalone Lean source list differs from expected audit plan.")
    for name, digest in EXPECTED["sources_sha256"].items():
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        if actual != digest:
            raise RuntimeError(f"Source hash mismatch: {name}")
    for name, expected in targets.items():
        actual = TARGET.findall((ROOT / name).read_text(encoding="utf-8"))
        if actual != expected:
            raise RuntimeError(f"Audit declarations mismatch: {name}")
    entries = sum(map(len, targets.values()))
    distinct = len({name for names in targets.values() for name in names})
    if (entries, distinct) != (EXPECTED["expected_audit_entries"], EXPECTED["expected_unique_theorem_names"]):
        raise RuntimeError("Audit counts differ from the expected plan.")
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    if toolchain != f'leanprover/lean4:v{EXPECTED["expected_lean_version"]}':
        raise RuntimeError("Toolchain pin mismatch.")
    mathlib = next(p for p in MANIFEST["packages"] if p["name"] == "mathlib")
    if mathlib["rev"] != EXPECTED["mathlib_revision"]:
        raise RuntimeError("Mathlib revision mismatch.")
    print(f"STATIC_CHECK_PASSED: {len(targets)} standalone files; {entries} audit entries; {distinct} unique theorem names.")
    print("Static checks alone are not Lean kernel verification.")


def parse_audits(text: str, expected: list[str]) -> list[dict]:
    results = []
    for match in AXIOMS.finditer(text):
        name, raw = match.groups()
        axioms = [item.strip() for item in raw.split(",") if item.strip()]
        results.append({"theorem": name, "axioms": axioms})
    for match in NO_AXIOMS.finditer(text):
        results.append({"theorem": match.group(1), "axioms": []})
    if Counter(x["theorem"] for x in results) != Counter(expected):
        raise RuntimeError("Missing, duplicate, or unexpected #print axioms result.")
    for result in results:
        unexpected = set(result["axioms"]) - ALLOWED
        if unexpected:
            raise RuntimeError(f'{result["theorem"]}: unexpected axioms {sorted(unexpected)}')
    if re.search(r"\bsorryAx\b|declaration uses ['\x22]sorry['\x22]", text, flags=re.I):
        raise RuntimeError("Lean reported a sorry dependency or warning.")
    return results


def run(args: list[str], timeout: int = 900) -> subprocess.CompletedProcess:
    return subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding="utf-8", errors="replace", timeout=timeout, check=False)


def verify_dependency_revisions() -> dict:
    revisions = {}
    packages_dir = ROOT / MANIFEST["packagesDir"]
    for package in MANIFEST["packages"]:
        name = package["name"]
        result = run(["git", "-C", str(packages_dir / name), "rev-parse", "HEAD"])
        actual = result.stdout.strip()
        if result.returncode or actual != package["rev"]:
            raise RuntimeError(f"Checked-out dependency revision mismatch for {name}: {actual}")
        revisions[name] = actual
    return revisions


def verify(output_dir: Path) -> None:
    output_dir.mkdir(parents=True, exist_ok=True)
    versions = run(["lake", "env", "lean", "--version"])
    (output_dir / "lean-version.txt").write_text(versions.stdout, encoding="utf-8")
    if versions.returncode or not re.search(r"Lean \(version "+re.escape(EXPECTED["expected_lean_version"])+r"(?:,|\s|\))", versions.stdout):
        raise RuntimeError("Lean did not report the pinned version; see lean-version.txt.")
    revisions = verify_dependency_revisions()
    report = {"status": "running", "toolchain": versions.stdout.strip(), "dependency_revisions": revisions,
              "expected_audit_entries": EXPECTED["expected_audit_entries"], "files": []}
    try:
        for name, expected in EXPECTED["audit_targets"].items():
            print(f"Checking {name}...", flush=True)
            log = output_dir / (Path(name).stem + ".log")
            result = run(["lake", "env", "lean", "-j", "1", name], timeout=1800)
            log.write_text(result.stdout, encoding="utf-8")
            record = {"file": name, "exit_code": result.returncode, "status": "failed", "log": log.name}
            report["files"].append(record)
            if result.returncode != 0:
                raise RuntimeError(f"{name} failed with exit code {result.returncode}; see {log}")
            if re.search(r"(^|\n)[^\n]*:\d+:\d+: error:", result.stdout):
                raise RuntimeError(f"{name} emitted an error diagnostic; see {log}")
            record["audits"] = parse_audits(result.stdout, expected)
            record["status"] = "passed"
            print(f"PASS {name}: {len(record['audits'])} axiom reports.", flush=True)
        found = [a for f in report["files"] for a in f["audits"]]
        count = len(found)
        distinct = len({a["theorem"] for a in found})
        if (count, distinct) != (EXPECTED["expected_audit_entries"], EXPECTED["expected_unique_theorem_names"]):
            raise RuntimeError("Final audit totals do not match the plan.")
        report.update(status="passed", actual_audit_entries=count, actual_unique_theorem_names=distinct)
        print(f"ALL_LEAN_CHECKS_PASSED: {count} audit entries, {distinct} unique theorem names.")
    except Exception as exc:
        report.update(status="failed", error=str(exc))
        raise
    finally:
        (output_dir / "audit-report.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--static-only", action="store_true", help="Check source integrity and audit plan without running Lean.")
    parser.add_argument("--output", type=Path, default=ROOT / "verification-output")
    args = parser.parse_args()
    try:
        static_checks()
        if not args.static_only:
            verify(args.output.resolve())
    except (OSError, RuntimeError, subprocess.SubprocessError, ValueError) as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
