/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The weak `L¹` bound for the conditional expectation

Staged for `Mathlib/MeasureTheory/Function/ConditionalExpectation/Real.lean`:
`c * μ {x | c ≤ ‖μ[g | m] x‖} ≤ ∫⁻ x, ‖g x‖ₑ ∂μ`
(`MeasureTheory.ofReal_mul_measure_le_norm_condExp_le`), from the contraction
`MeasureTheory.eLpNorm_condExp_le_eLpNorm` and Markov's inequality.

Searched on 2026-11-28 (Mathlib `v4.34.1`): `grep -rn "meas_ge_le\|measure_le.*condExp" Mathlib`
finds Markov's and Chebyshev's inequalities (`MeasureTheory.mul_meas_ge_le_lintegral₀`,
`MeasureTheory.mul_meas_ge_le_pow_eLpNorm`, the bounds by the variance), none stated for a
conditional expectation.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

/-- The weak `L¹` bound for the conditional expectation. -/
theorem MeasureTheory.ofReal_mul_measure_le_norm_condExp_le {α E : Type*} {m m0 : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : α → E}
    (hg : Integrable g μ) (c : ℝ) :
    ENNReal.ofReal c * μ {x | c ≤ ‖μ[g | m] x‖} ≤ ∫⁻ x, ‖g x‖ₑ ∂μ :=
  calc ENNReal.ofReal c * μ {x | c ≤ ‖μ[g | m] x‖}
      ≤ ENNReal.ofReal c * μ {x | ENNReal.ofReal c ≤ ‖μ[g | m] x‖ₑ} :=
        mul_le_mul' le_rfl (measure_mono fun x (hx : c ≤ ‖μ[g | m] x‖) ↦
          (ENNReal.ofReal_le_ofReal hx).trans_eq (ofReal_norm _))
    _ ≤ ∫⁻ x, ‖μ[g | m] x‖ₑ ∂μ := mul_meas_ge_le_lintegral₀ integrable_condExp.1.enorm _
    _ = eLpNorm (μ[g | m]) 1 μ := (eLpNorm_one_eq_lintegral_enorm integrable_condExp.1).symm
    _ ≤ eLpNorm g 1 μ := eLpNorm_condExp_le_eLpNorm _ le_rfl
    _ = ∫⁻ x, ‖g x‖ₑ ∂μ := eLpNorm_one_eq_lintegral_enorm hg.1
