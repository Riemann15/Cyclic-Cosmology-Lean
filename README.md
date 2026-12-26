# Cyclic Cosmology — Lean 4 verification

**Rafik Zeraoulia**  
Department of Mathematics, Faculty of Matter Sciences and Computer Science, University of Djilali Bounaama, Khemis Miliana 44225, Algeria  
Laboratory of Pure and Applied Mathematics, Amar Teledji University, Laghouat 03000, Algeria

Companion formal-verification project for the working manuscript
*Sharp Period Bounds, Causal Completeness and Homogeneous Instability in Closed Cyclic Cosmologies*.
The research is inspired by the Holy Qur'an's invitation to reflect on creation and is developed with AI assistance. The mathematical statements are evaluated independently of that religious inspiration.

## Status and scope

- The author reported successful Windows Lean checks of all twelve main source files. The supplied corrected source files have been preserved byte for byte (see `audit/expected.json`).
- The audit plan has **138 printed axiom reports covering 89 distinct theorem names**: some later modules repeat earlier declarations. These are audited declarations, not 89 independent mathematical discoveries.
- The reported dependencies are the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The verification runner rejects any other reported axiom, including `sorryAx`, missing reports, source hash mismatches, and nonzero Lean exit codes.
- The standalone dependency configuration and verification workflow have been prepared from the author's pinned project, removing its unrelated GRH and TauCeti configuration. The new standalone project has not yet been independently compiled here. The first GitHub Actions result is the clean-build verification; do not treat this README or the static checks as that result.
- These sources formalize algebraic reductions, ODE and Floquet results, period necessity under NEC, clocks, harmonic energy identities, curvature bounds, sphere compactness, and global real solutions of reduced causal geodesic equations. They do **not** formalize all four-dimensional Lorentzian geometry, all sharpness constructions, or an empirical model of the actual universe.
- A closed FLRW model with compact Cauchy hypersurfaces lies outside the noncompact-Cauchy-surface hypothesis of the Penrose singularity theorem. This is an illustration of its scope, not a refutation of the theorem.

## Environment

| Dependency | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Transitive dependencies | Exact Git revisions in `lake-manifest.json` |

Install Git, Python 3 (3.10 or later), and [Elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
lake exe cache get
python scripts/verify.py
```

The same commands work from Windows Command Prompt once Elan, Git and Python are available. On Linux, use `python3` if needed. The Mathlib cache is substantial; allow sufficient disk space and memory. The runner executes each file independently using `lake env lean -j 1 FILE.lean` and writes the theorem audit, exit codes, exact dependency revisions, and individual Lean logs to `verification-output/`. Do not run `lake update` for the pinned verification.

For the one-command source-integrity check **without Lean**:

```sh
python scripts/verify.py --static-only
python scripts/test_verify.py
```

A successful full verification prints `ALL_LEAN_CHECKS_PASSED`. A successful static check alone does not establish a kernel-checked proof. Repeated tactic linter warnings are permitted; unapproved axioms, missing audit results, and errors are not.

## Source map

| Stage | File | New audited names |
| --- | --- | ---: |
| 1 | `CyclicNormalForm.lean` | 4 |
| 2 | `CyclicFloquetBounds.lean` | 7 |
| 3 | `CyclicFloquetReturn.lean` | 7 |
| 4 | `CyclicMonodromy.lean` | 8 |
| 5A | `CyclicFloquetAssembly.lean` | 3 |
| 5B | `CyclicDamping.lean` | 10 |
| 5C | `CyclicFloquetFinal.lean` | 1 |
| 6A | `CyclicNECPeriod.lean` | 5 |
| 6B | `CyclicGeodesicClock.lean` | 7 |
| 6C | `CyclicHarmonicEnergy.lean` | 15 |
| 6D | `CyclicPenroseScope.lean` | 13 |
| 6E | `CyclicReducedGeodesics.lean` | 9 |
| | Distinct names | **89** |

The original assembly fragment `archive/CyclicFloquetFinalPart.lean` is retained for provenance. It is embedded in `CyclicFloquetFinal.lean` and is **not** a standalone module. Later self-contained files intentionally reproduce some earlier namespace declarations; the audit runner verifies them separately rather than importing all modules together. Candidate-source comments in these preserved files predate the author's reported Windows runs.

## Reproducibility and citation

The workflow in `.github/workflows/lean-verification.yml` runs source-integrity and parser tests, downloads Mathlib's cache, checks the twelve separate source files, audits the allowed axioms, checks that the dependency pins were not changed, and saves logs as a GitHub Actions artifact. For a citation, use the immutable commit identifier corresponding to a green verification run rather than an unpinned branch.

The source and manuscript were prepared with the assistance of ChatGPT. The author is responsible for checking that the formal statements accurately reflect the intended mathematics, independently reviewing the classical arguments, and disclosing AI assistance under the applicable publication rules. No explicit source distribution license has been selected here; the author should choose one before broader reuse.
