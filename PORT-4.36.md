# This library on Lean 4.36.0

Branch `port/v4.36.0`, from `main` at `581afc0`. Pins: Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`). These are the pins of noether's working
branches, of Physlib `v4.36.0`, and of the branches `port/v4.36.0` of kalman, CReals, QuantumlibCore and the photonics library, so all of
them can be used in one Lake project.

State on 2026-12-25: `lake build` passes (8186 jobs). No statement was changed, and no `sorry`, no axiom and no option was added. The open
theorems of `main` (`MCMC/Countable`) are still open.

## What had to change

- **Copies of Mathlib that Mathlib has now** are gone, as their headers asked: `ToMathlib/Analysis/Subadditive.lean` and
  `ToMathlib/Analysis/Normed/Algebra/{GelfandRadius,GelfandFormula}.lean`. Mathlib also has `fourierCoeff_tsum_fourier_smul` and
  `gelfandRadius_le_of_norm_pow_le` now, so they left `AbsolutelySummable.lean` and `PositiveLinearMap.lean`.
- **New names**: `mul_apply` for composition is `mul_apply_eq_comp`, for matrices `Matrix.mul_apply`; `CStarRing.mul_star_self_ne_zero_iff` has
  an implicit argument.
- Five steps of proofs, in `Harris`, `GelfandRadius` (operators), `Compact` (Krein–Rutman), `Auxiliary` and `KerRangePow`.

Mathlib 4.36 marks some names as deprecated that the library still uses, above all `stdSimplex` (now `Convexity.StdSimplex`, another type).
