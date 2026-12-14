# A three-letter obstruction to syzygy realization in the three-body problem

Chih-Yao Wu — andersonwu2000@gmail.com

The syzygy sequence of a solution of the planar three-body problem records which body lies between the other two at each collinear instant. Problem 4 in the list of Albouy, Cabral and Santos asks whether, at zero angular momentum and negative energy, every bi-infinite, periodic or finite sequence is realized. For the masses (εa, 1, εc) with a, c > 0 and 0 < ε ≤ 1/(100(a+c)), no solution with zero angular momentum and nonpositive energy has three consecutive syzygies with the heavy body B in the middle; consequently, for sequences with repeated letters kept, each of the three statements "every sequence is realized at every positive mass triple" is false. In contrast, every word of length two is realized on a compact interval at every positive mass triple. The exclusion at negative energy, its consequences for Problem 4, and the realization of words of length two are formalized in Lean 4 with Mathlib.

| File | Contents |
| --- | --- |
| [main.pdf](main.pdf) | The paper |
| [main.tex](main.tex) | Its source (LuaLaTeX) |
| [REVIEW.md](REVIEW.md) | The formal main theorems and the definitions they use |
| [Paper.lean](Paper.lean) | Numbered results of the paper and their Lean declarations |
| [lean/](lean) | The Lean development |

## Building

```sh
cd lean
lake exe cache get
lake build
lake env lean ../Paper.lean
```

## Versions

- `acs4-v1` (2026-12-15): first public version.

## License

The paper is distributed under CC BY 4.0.
