# Verification record

On December 13, 2026 the 75 modules of `ACS4` were built from scratch in a fresh copy with no build artifacts, against Lean `v4.37.0-rc1` and the Mathlib commit pinned in `lakefile.toml`. All 77 compiled files (the modules, the umbrella `ACS4.lean` and `Audit.lean`) succeeded in 11.6 minutes. This build invoked `lean` directly on each module in dependency order, using a local copy of the pinned Mathlib; it did not run `lake`.

`Audit.lean` prints the axioms of 416 named results, including `universal_two`, `dominantMiddleExclusion`, `not_universal_three`, `universal_two_and_not_three` and `acs4_negative_answer`. Every entry reports exactly `[propext, Classical.choice, Quot.sound]`. The sources contain no `sorry`, `admit`, user axiom, `native_decide`, `implemented_by`, `extern` or metaprogramming; the only option set is `maxHeartbeats`.

`Paper.lean` checks, with `#check`, 651 declarations grouped under the 113 labelled statements of the paper they correspond to. It elaborates against the verified build.

The definitions a reader must check against the mathematics are those of `ACS4/Model.lean` and the ACS Problem 4 notions in `ACS4/ACSProblem4.lean` (`NegOrbit`, `RealizesBiInfinite`, `RealizesPeriodic`, `RealizesFiniteOn`, `EquilateralTotalCollisionAt`, `EquilateralTotalCollisionAtLeft`, `RealizesFiniteACS`). Section 11 of the paper describes them.

`MANIFEST.sha256` identifies the published source and paper files. The build commands in `README.md` allow an independent rebuild with `lake`.
