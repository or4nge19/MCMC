/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# The Lebesgue integral along a measure-preserving map, for an a.e. measurable integrand

Staged for `Mathlib/MeasureTheory/Integral/Lebesgue/Map.lean`:
`MeasureTheory.MeasurePreserving.lintegral_comp'`.

Searched on 2026-11-28 (Mathlib `v4.34.1`): in that file
`MeasureTheory.MeasurePreserving.lintegral_comp` asks for a measurable integrand,
`MeasureTheory.lintegral_comp'` is stated for `μ.map g`, and
`MeasureTheory.MeasurePreserving.lintegral_comp_emb` for a measurable embedding.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

/-- `MeasureTheory.MeasurePreserving.lintegral_comp` for an a.e. measurable integrand. -/
theorem lintegral_comp' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν) {h : β → ℝ≥0∞}
    (hh : AEMeasurable h ν) : ∫⁻ a, h (T a) ∂μ = ∫⁻ b, h b ∂ν := by
  rw [← hT.map_eq] at hh ⊢
  exact (lintegral_map' hh hT.aemeasurable).symm

end MeasureTheory.MeasurePreserving
