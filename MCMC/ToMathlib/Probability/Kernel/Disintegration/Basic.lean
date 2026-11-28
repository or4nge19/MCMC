/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Disintegration.Basic
public import MCMC.ToMathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# A conditional kernel of a σ-finite measure is finite almost everywhere

For a conditional kernel `ρCond` of a measure `ρ` on `α × β` (`ρ.fst ⊗ₘ ρCond = ρ`), the measure
`ρ` with density `p ↦ ρCond p.1 univ` is `ρ` itself. On the set where the density is `∞`, every
set has measure `∞` times its own measure, so for a σ-finite `ρ` that set is null:
`MeasureTheory.Measure.IsCondKernel.ae_apply_univ_ne_top`. With
`MeasureTheory.Measure.IsCondKernel.isSFiniteKernel`, this is what makes the update of the second
coordinate by `ρCond` a kernel with a σ-finite flow, with no hypothesis on `ρCond`.

Staged for `Mathlib/Probability/Kernel/Disintegration/Basic.lean`. Searched on 2026-11-28 in the
pinned Mathlib: `grep -rn "IsCondKernel" Mathlib | grep "theorem\|lemma"` finds, for a measure,
`disintegrate`, `IsCondKernel.isSFiniteKernel` (for `ρ ≠ 0`), and
`IsCondKernel.apply_of_ne_zero`, `IsCondKernel.isProbabilityMeasure`,
`IsCondKernel.isMarkovKernel` (for a finite `ρ` and atoms of `ρ.fst`); for a kernel,
`IsCondKernel.isProbabilityMeasure_ae` (for a finite first marginal); and the lemmas on
`IsCondKernelCDF`. None bounds `ρCond` almost everywhere for a σ-finite `ρ`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {ρ : Measure (α × β)}
  {ρCond : ProbabilityTheory.Kernel α β}

/-- **A conditional kernel of a σ-finite measure is finite almost everywhere.** -/
theorem IsCondKernel.ae_apply_univ_ne_top [SigmaFinite ρ] [ρ.IsCondKernel ρCond] :
    ∀ᵐ p ∂ρ, ρCond p.1 univ ≠ ∞ := by
  by_cases hρ : ρ = 0
  · simp [hρ]
  have := IsCondKernel.isSFiniteKernel ρ ρCond hρ
  have hc : Measurable fun a ↦ ρCond a univ := ρCond.measurable_coe .univ
  have hρc : ρ.withDensity (fun p ↦ ρCond p.1 univ) = ρ := by
    conv_lhs => rw [← ρ.disintegrate ρCond]
    rw [← withDensity_compProd hc, ← fst_compProd_eq_withDensity, ρ.disintegrate ρCond]
    exact ρ.disintegrate ρCond
  have hA : MeasurableSet {p : α × β | ρCond p.1 univ = ∞} :=
    (hc.comp measurable_fst) (measurableSet_singleton ∞)
  have h0 : ∀ n, ρ ({p : α × β | ρCond p.1 univ = ∞} ∩ spanningSets ρ n) =
      ∞ * ρ ({p : α × β | ρCond p.1 univ = ∞} ∩ spanningSets ρ n) := fun n ↦ by
    rw [← MeasureTheory.setLIntegral_const,
      ← setLIntegral_congr_fun (hA.inter (measurableSet_spanningSets ρ n))
        (f := fun p : α × β ↦ ρCond p.1 univ) (g := fun _ ↦ ∞) fun p hp ↦ hp.1,
      ← withDensity_apply _ (hA.inter (measurableSet_spanningSets ρ n)), hρc]
  have hE : ∀ n, ρ ({p : α × β | ρCond p.1 univ = ∞} ∩ spanningSets ρ n) = 0 := fun n ↦ by
    by_contra h
    exact ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ρ n)).ne
      ((h0 n).trans (ENNReal.top_mul h))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [← inter_univ {p : α × β | ρCond p.1 univ = ∞}, ← iUnion_spanningSets ρ, inter_iUnion]
  exact measure_iUnion_null hE

end MeasureTheory.Measure
