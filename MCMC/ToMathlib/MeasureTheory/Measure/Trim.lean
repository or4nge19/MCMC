/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Trim

/-!
# σ-finiteness on a pulled back σ-algebra

Staged for `Mathlib/MeasureTheory/Measure/Trim.lean`: if the law `P.map ξ` of a measurable map
`ξ` is σ-finite on a σ-algebra `m`, then `P` is σ-finite on `m.comap ξ`
(`MeasureTheory.sigmaFinite_trim_comap_of_map`).

Searched on 2026-11-28 (Mathlib `v4.34.1`): `grep -rn "SigmaFinite.*comap" Mathlib/MeasureTheory`
finds the σ-finiteness of `ν.trim hg.comap_le` for the whole σ-algebra of the target, inside a
proof in `ConditionalExpectation/RadonNikodym.lean` (from `MeasureTheory.map_trim_comap`), and
nothing for the pullback of a sub-σ-algebra.
-/

@[expose] public section

open MeasurableSpace

namespace MeasureTheory

/-- If the law of `ξ` is σ-finite on a σ-algebra `m`, the measure is σ-finite on the pullback of
`m` by `ξ`. -/
theorem sigmaFinite_trim_comap_of_map {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    {m mS : MeasurableSpace S} {P : Measure Ω} {ξ : Ω → S} (hm : m ≤ mS) (hξ : Measurable ξ)
    [SigmaFinite ((P.map ξ).trim hm)] :
    SigmaFinite (P.trim ((comap_mono hm).trans hξ.comap_le)) := by
  refine ⟨⟨⟨fun i ↦ ξ ⁻¹' spanningSets ((P.map ξ).trim hm) i, fun _ ↦ trivial, fun i ↦ ?_, ?_⟩⟩⟩
  · rw [trim_measurableSet_eq _
        (MeasurableSpace.measurableSet_comap.2 ⟨_, measurableSet_spanningSets _ i, rfl⟩),
      ← Measure.map_apply hξ (hm _ (measurableSet_spanningSets _ i)),
      ← trim_measurableSet_eq (μ := P.map ξ) hm (measurableSet_spanningSets _ i)]
    exact measure_spanningSets_lt_top _ i
  · rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]

end MeasureTheory
