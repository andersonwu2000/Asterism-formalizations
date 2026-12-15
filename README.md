# Asterism formalizations

Lean developments accompanying mathematical papers by Chih-Yao Wu. Each project is an independent, version-pinned Lean package with its own paper, build instructions, and verification scope.

| Project | Formalized result | Start here |
| --- | --- | --- |
| ACS12 | Equal-mass regular-polygon classification for centered cocircular configurations, all `α ≥ 0` and `n ≥ 2` | [Project and paper](projects/acs12) |
| Five-body finiteness | Finiteness of planar Newtonian central configurations for each fixed set of five positive masses | [Project and paper](projects/five-body) |
| ACS4 | For a heavy middle body the syzygy word BBB is not realized, so ACS Problem 4 has a negative answer; every raw word of length two is realized at every positive mass triple | [Project and paper](projects/acs4) |

Build from the individual project directory, not the repository root. The projects need not use the same Lean or Mathlib version. Each published version of a project is a tag; cite the tag rather than the moving `main` branch. The layout of a project and the release procedure are described in [PUBLISHING.md](PUBLISHING.md).

AI agents produced these developments under the author's coordination. The documentation of each project states how its formal theorems relate to the paper. A successful Lean check establishes the formal statement relative to its definitions and axioms.

The existing [five-body repository](https://github.com/andersonwu2000/five-body-finiteness) remains available. This repository contains publication material, not the private research workspace.

## Versions and licensing

Initial collection: November 20, 2026 (tags `acs12-2026-11-20` and `five-body-2026-11-20`). ACS4: tag `acs4-v1`. ACS12: tag `acs12-v2`. Five-body: tag `five-body-v2`. Licenses are project-specific: the five-body software retains Apache-2.0; the papers are CC BY 4.0. There is no blanket software license for the whole collection.

Contact: Chih-Yao Wu — andersonwu2000@gmail.com.
