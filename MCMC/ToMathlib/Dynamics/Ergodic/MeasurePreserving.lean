/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# A map preserves the law of a random element iff it does not change the law

Staged for `Mathlib/Dynamics/Ergodic/MeasurePreserving.lean`: for a measurable `T` and an a.e.
measurable `ξ`, `T` preserves `P.map ξ` iff `P.map (T ∘ ξ) = P.map ξ`
(`MeasureTheory.measurePreserving_map_iff`).

Searched on 2026-11-28 (Mathlib `v4.34.1`):
`grep -rn "MeasurePreserving.*map_map\|map_map.*MeasurePreserving" Mathlib` finds nothing;
`ProbabilityTheory.IdentDistrib` states the equality in law of two random elements, not the
preservation of a law by a map.
-/

@[expose] public section

namespace MeasureTheory

/-- `T ∘ ξ` has the law of `ξ` iff `T` preserves the law of `ξ`. -/
theorem measurePreserving_map_iff {Ω S : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S}
    {P : Measure Ω} {ξ : Ω → S} {T : S → S} (hT : Measurable T) (hξ : AEMeasurable ξ P) :
    MeasurePreserving T (P.map ξ) (P.map ξ) ↔ P.map (T ∘ ξ) = P.map ξ := by
  rw [← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hξ]
  exact ⟨fun h ↦ h.map_eq, fun h ↦ ⟨hT, h⟩⟩

end MeasureTheory
