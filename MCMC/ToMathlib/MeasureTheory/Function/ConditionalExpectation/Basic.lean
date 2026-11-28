/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Change of variables for the conditional expectation along a map

Staged for `Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean`: for a measurable
`ξ : Ω → S`, a σ-algebra `m` on `S` on which the law `P.map ξ` is σ-finite and `φ` integrable for
the law, `(P.map ξ)[φ | m] ∘ ξ =ᵐ[P] P[φ ∘ ξ | m.comap ξ]`
(`MeasureTheory.condExp_map_comp_ae_eq`).

Searched on 2026-11-27 (Mathlib `v4.34.1`): `grep -rn "condExp.*map\|condExp.*comap" Mathlib`
finds Jensen's inequality (`ConcaveOn.condExp_map_le`) and kernels
(`ProbabilityTheory.condDistrib_apply_ae_eq_condExpKernel_map`), no change of variables for
`condExp` along a map.
-/

@[expose] public section

open MeasurableSpace

namespace MeasureTheory

/-- Change of variables for the conditional expectation along a measurable map `ξ`: the
conditional expectation of `φ` given `m` for the law of `ξ`, evaluated at `ξ`, is the conditional
expectation of `φ ∘ ξ` given the pullback of `m`. -/
theorem condExp_map_comp_ae_eq {Ω S E : Type*} {mΩ : MeasurableSpace Ω} {m mS : MeasurableSpace S}
    {P : Measure Ω} {ξ : Ω → S} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : S → E} (hm : m ≤ mS) (hξ : Measurable ξ) [SigmaFinite ((P.map ξ).trim hm)]
    (hφ : Integrable φ (P.map ξ)) :
    (P.map ξ)[φ | m] ∘ ξ =ᵐ[P] P[φ ∘ ξ | m.comap ξ] := by
  have := sigmaFinite_trim_comap_of_map (P := P) hm hξ
  refine ae_eq_condExp_of_forall_setIntegral_eq ((comap_mono hm).trans hξ.comap_le)
    ((integrable_map_measure hφ.1 hξ.aemeasurable).1 hφ)
    (fun s _ _ ↦ ((integrable_map_measure integrable_condExp.1 hξ.aemeasurable).1
      integrable_condExp).integrableOn) ?_
    (stronglyMeasurable_condExp.comp_measurable (comap_measurable ξ)).aestronglyMeasurable
  rintro s ⟨t, ht, rfl⟩ -
  have h1 := setIntegral_map (hm t ht) (integrable_condExp (μ := P.map ξ) (m := m) (f := φ)).1
    hξ.aemeasurable
  have h2 := setIntegral_map (hm t ht) hφ.1 hξ.aemeasurable
  exact h1.symm.trans ((setIntegral_condExp hm hφ ht).trans h2)

end MeasureTheory
