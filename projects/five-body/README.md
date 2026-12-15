# Finiteness of Planar Central Configurations for Five Positive Masses

Chih-Yao Wu — andersonwu2000@gmail.com

For any five positive masses, there are finitely many planar Newtonian central configurations up to translations, rotations, and positive scaling; repeated masses and collinear configurations are included. Building on the singular-diagram framework of Albouy and Kaloshin, the proof treats the exceptional masses left open by their finiteness theorem. It carries a lower bound for the physical potential over to the complex algebraic equations. On each fixed potential level, energy estimates, torque identities, and local response calculations control the possible degenerations, and a polynomial selection argument yields finiteness. The finiteness theorem is formalized in Lean 4 with Mathlib.

| File | Contents |
| --- | --- |
| [main.pdf](main.pdf) | The paper |
| [main.tex](main.tex) | Its source (pdfLaTeX) |
| [REVIEW.md](REVIEW.md) | The formal main theorem and the definitions it uses |
| [Paper.lean](Paper.lean) | Numbered results of the paper and their Lean declarations |
| [lean/](lean) | The Lean development |

## Building

```sh
cd lean
lake exe cache get
lake build
lake env lean ../Paper.lean
```

The development uses Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Versions

- `five-body-v2` (2026-12-15): revised paper, project layout, Lean v4.37.0-rc1 and Mathlib 31ce06ea.
- `five-body-2026-11-20` (2026-11-20): first public version.

## License

The Lean source is distributed under the Apache License, Version 2.0 ([LICENSE](LICENSE)); dependencies retain their own licenses. The paper is distributed under CC BY 4.0.
