# A three-letter obstruction to syzygy realization

Companion to *A three-letter obstruction to syzygy realization in the three-body problem*, Chih-Yao Wu. [Paper](paper/paper.pdf) · [TeX sources](paper/source.zip) · [Verification](VERIFICATION.md).

The formal theorems concern the planar Newtonian three-body problem with centre of mass and momentum zero, zero angular momentum and negative energy. A raw word is realized on a compact collision-free time interval when the collinear instants in the interval are exactly the listed transverse syzygies, with the listed middle bodies, and the endpoints are not collinear.

- For all `a, c > 0` there is `ε₀ > 0` such that for `0 < ε < ε₀`, at the masses `(εa, 1, εc)`, the word `BBB` is not realized.
- Consequently the three questions of ACS Problem 4 (bi-infinite, periodic, and finite sequences between equilateral triple collisions), read for arbitrary positive masses and raw sequences, have negative answers.
- Every raw word of length two is realized at every positive mass triple, so three letters is the shortest obstruction.

```lean
import ACS4

example : ACS4.UniversalWords 2 ∧ ¬ ACS4.UniversalWords 3 :=
  ACS4.universal_two_and_not_three
```

## Build and review

Install elan and Git, then run in this directory:

```sh
lake exe cache get
lake build ACS4
lake env lean Audit.lean
lake env lean Paper.lean
```

Lean and Mathlib are pinned in `lean-toolchain` and `lakefile.toml`. The first build needs network access.

Start with `ACS4/Model.lean`, which defines orbits, realized words, `UniversalWords` and the heavy-middle statement, and with the definitions at the top of the ACS Problem 4 part of `ACS4/ACSProblem4.lean`. These definitions are the part a reader must check against the mathematics; everything else is checked by the Lean kernel. `Paper.lean` indexes the numbered statements of the paper. `Audit.lean` prints the axiom dependencies of the main and intermediate results.

The paper sources in `paper/source.zip` compile with LuaLaTeX (three passes) when unpacked into `paper/`; the code font is Consolas with a Cambria Math fallback.

AI agents developed the argument, exposition and formalization under Chih-Yao Wu's coordination.

The paper is distributed under CC BY 4.0. No additional software license is granted here for the ACS4 source; dependencies retain their own licenses.
