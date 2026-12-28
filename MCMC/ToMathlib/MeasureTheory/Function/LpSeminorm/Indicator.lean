/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The `Lᵖ` seminorm off an increasing sequence of sets

Staged for `Mathlib/MeasureTheory/Function/LpSeminorm/Indicator.lean`: for `φ ∈ Lᵖ`, `p ≠ ∞`, and
an increasing sequence of measurable sets `s i` covering the space, the `Lᵖ` seminorm of
`(s i)ᶜ.indicator φ` tends to `0` (`MeasureTheory.MemLp.tendsto_eLpNorm_indicator_compl`).

Searched on 2026-12-26 (Mathlib `v4.34.1`): `rg exists_eLpNorm_indicator_compl` finds
`MeasureTheory.MemLp.exists_eLpNorm_indicator_compl_lt` (some set of finite measure, not a
given sequence). Control: that name is in `MeasureTheory/Function/LpSeminorm/Indicator.lean`.
`MeasureTheory.tendsto_setLIntegral_zero` asks that the measures of the sets tend to `0`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {φ : α → E}
  {p : ℝ≥0∞}

/-- For `φ ∈ Lᵖ`, `p ≠ ∞`, and an increasing sequence of measurable sets covering the space, the
`Lᵖ` seminorm of `φ` off the `i`-th set tends to `0`. -/
theorem MemLp.tendsto_eLpNorm_indicator_compl {s : ℕ → Set α} (hp : p ≠ ∞) (hφ : MemLp φ p μ)
    (hs : ∀ i, MeasurableSet (s i)) (hmono : Monotone s) (hU : ⋃ i, s i = univ) :
    Tendsto (fun i ↦ eLpNorm ((s i)ᶜ.indicator φ) p μ) atTop (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hsm : ∀ i, AEStronglyMeasurable ((s i)ᶜ.indicator φ) μ := fun i ↦
      hφ.aestronglyMeasurable.indicator (hs i).compl
    simp_rw [eLpNorm_exponent_zero (hsm _)]
    exact tendsto_const_nhds
  have hφm := hφ.aestronglyMeasurable
  have hfin : (μ.withDensity fun x ↦ ‖φ x‖ₑ ^ p.toReal) univ ≠ ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp hφm).1 hφ.eLpNorm_lt_top).ne
  have h0 := tendsto_measure_iInter_atTop (μ := μ.withDensity fun x ↦ ‖φ x‖ₑ ^ p.toReal)
    (fun i ↦ (hs i).compl.nullMeasurableSet) (fun i j hij ↦ compl_subset_compl.2 (hmono hij))
    ⟨0, ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))⟩
  rw [← compl_iUnion, hU, compl_univ, measure_empty] at h0
  have h1 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp h0
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 (ENNReal.toReal_pos hp0 hp))] at h1
  refine h1.congr fun i ↦ ?_
  simp only [Function.comp_apply]
  rw [withDensity_apply _ (hs i).compl,
    eLpNorm_indicator_eq_eLpNorm_restrict (hs i).compl.nullMeasurableSet,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hφm.restrict]

end MeasureTheory
