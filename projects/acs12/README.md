# Centered Cocircular Central Configurations for Homogeneous and Logarithmic Potentials

Chih-Yao Wu — andersonwu2000@gmail.com

Albouy, Cabral and Santos asked whether a central configuration whose positive masses lie on a circle centered at their center of mass must be an equal-mass regular polygon (Problem 12 of their list). For every n ≥ 2 and every potential r^(−α) with α > 0, and for the logarithmic potential at α = 0, such a configuration is an equal-mass regular polygon; conversely, every equal-mass regular polygon centered at the origin is a central configuration with a positive multiplier. Once the masses are equal, angular convexity determines the polygon. Mass equality follows from the radial and tangential force equations: for small exponents by a comparison at two or three consecutive bodies, and for larger exponents by bounding the mass ratios through the total force across a cut and comparing with a trial arrangement whose cells have widths proportional to the masses. The classification and its converse are formalized in Lean 4 with Mathlib.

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

- `acs12-v2` (2026-12-15): revised paper and proof.
- `acs12-2026-11-20` (2026-11-20): first public version.

## License

The paper is distributed under CC BY 4.0. No additional software license is granted for the Lean source; dependencies retain their own licenses.
