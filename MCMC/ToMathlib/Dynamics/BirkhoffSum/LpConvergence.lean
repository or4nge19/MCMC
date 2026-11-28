/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.Dynamics.BirkhoffSum.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.IdentDistrib

/-!
# Convergence in `Lᵖ` of Birkhoff averages

For a map `f` preserving a finite measure `μ` and `φ ∈ Lᵖ(μ)`, `1 ≤ p < ∞`, with values in a real
Banach space, the Birkhoff averages of `φ` tend to `μ[φ | MeasurableSpace.invariants f]` in `Lᵖ`
(`MeasureTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp`); for an ergodic
map of a probability space the limit is the constant `∫ x, φ x ∂μ`
(`Ergodic.tendsto_eLpNorm_birkhoffAverage_sub_integral`). For `p ≤ 1` the averages of an
integrable function converge in `Lᵖ`
(`MeasureTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp_of_le_one`).

The proof is Kallenberg's: the functions `φ ∘ f^[k]` have the law of `φ`, so they are uniformly
integrable in `Lᵖ` (`ProbabilityTheory.MemLp.uniformIntegrable_of_identDistrib`), hence so are their
averages (`MeasureTheory.uniformIntegrable_average`), and almost everywhere convergence
(`MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp`) gives convergence in `Lᵖ`
(`MeasureTheory.tendsto_Lp_finite_of_tendsto_ae`).

For `p = 2` this is the statement of von Neumann's mean ergodic theorem
`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection` for the isometry
`g ↦ g ∘ f` of `L²(μ)`, with the orthogonal projection on its fixed vectors written as a
conditional expectation; that theorem is not used here.

Source: O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Theorem 25.6 (the `Lᵖ` part
of the statement and of the proof), read from an extracted text of the 3rd edition; there `φ` is
real.

Searched on 2026-11-27 (Mathlib `v4.34.1`): `grep -rn "birkhoffAverage" Mathlib` finds no
statement with `eLpNorm` or `Lp` other than the Hilbert space theorem above; the same route is
Mathlib's `ProbabilityTheory.strong_law_Lp`.
-/

@[expose] public section

open Filter MeasureTheory MeasurableSpace Set
open scoped ENNReal Topology

/-- The Birkhoff averages of an a.e. strongly measurable function along a quasi measure preserving
map are a.e. strongly measurable. -/
theorem MeasureTheory.Measure.QuasiMeasurePreserving.aestronglyMeasurable_birkhoffAverage
    {α R M : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} [DivisionSemiring R]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] [Module R M]
    [ContinuousConstSMul R M] {φ : α → M} (hf : Measure.QuasiMeasurePreserving f μ μ)
    (hφ : AEStronglyMeasurable φ μ) (n : ℕ) :
    AEStronglyMeasurable (birkhoffAverage R f φ n) μ :=
  (Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
    hφ.comp_quasiMeasurePreserving (hf.iterate k)).const_smul ((n : R)⁻¹)

namespace MeasureTheory.MeasurePreserving

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {φ : α → E} {p : ℝ≥0∞}

omit [CompleteSpace E] in
/-- The Birkhoff averages of a function in `Lᵖ` of a finite measure are uniformly integrable in
`Lᵖ`. -/
theorem uniformIntegrable_birkhoffAverage [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hφ : MemLp φ p μ) :
    UniformIntegrable (fun n ↦ birkhoffAverage ℝ f φ n) p μ := by
  borelize E
  have hm : ∀ k, AEMeasurable (φ ∘ f^[k]) μ := fun k ↦
    hφ.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      (hf.iterate k).quasiMeasurePreserving
  have hUI : UniformIntegrable (fun k ↦ φ ∘ f^[k]) p μ :=
    ProbabilityTheory.MemLp.uniformIntegrable_of_identDistrib (j := 0) hp hp' hφ fun k ↦
      ⟨hm k, hm 0, by
        rw [← AEMeasurable.map_map_of_aemeasurable (by rw [(hf.iterate k).map_eq]; exact hm 0)
          (hf.iterate k).aemeasurable, (hf.iterate k).map_eq]; rfl⟩
  have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, φ ∘ f^[i]) =
      fun n ↦ birkhoffAverage ℝ f φ n := by
    ext n x
    simp [birkhoffAverage, birkhoffSum]
  exact heq ▸ uniformIntegrable_average hp hUI

/-- **The mean ergodic theorem in `Lᵖ`**, `1 ≤ p < ∞`: for a map `f` preserving a finite measure
and `φ ∈ Lᵖ` with values in a Banach space, the Birkhoff averages of `φ` tend in `Lᵖ` to the
conditional expectation of `φ` given the invariant σ-algebra. -/
theorem tendsto_eLpNorm_birkhoffAverage_sub_condExp [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hφ : MemLp φ p μ) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ f φ n - μ[φ | invariants f]) p μ) atTop
      (𝓝 0) :=
  tendsto_Lp_finite_of_tendsto_ae hp hp'
    (fun n ↦ hf.quasiMeasurePreserving.aestronglyMeasurable_birkhoffAverage
      hφ.aestronglyMeasurable n)
    (hφ.condExp hp) (hf.uniformIntegrable_birkhoffAverage hp hp' hφ).unifIntegrable
    (hf.ae_tendsto_birkhoffAverage_condExp (hφ.integrable hp))

/-- Below `1`: for an integrable function on a finite measure space the averages converge in
`Lᵖ` for every `p ≤ 1`. In
`MeasureTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp` the hypothesis
`1 ≤ p` serves only to make `φ` integrable. -/
theorem tendsto_eLpNorm_birkhoffAverage_sub_condExp_of_le_one [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hp : p ≤ 1) (hφ : Integrable φ μ) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ f φ n - μ[φ | invariants f]) p μ) atTop
      (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have h0 : ∀ n, eLpNorm (birkhoffAverage ℝ f φ n - μ[φ | invariants f]) 0 μ = 0 := fun n ↦
      eLpNorm_exponent_zero ((hf.quasiMeasurePreserving.aestronglyMeasurable_birkhoffAverage
        hφ.1 n).sub integrable_condExp.1)
    simp only [h0]
    exact tendsto_const_nhds
  have h1 := hf.tendsto_eLpNorm_birkhoffAverage_sub_condExp le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hφ)
  have hC : μ univ ^ (1 / p.toReal - 1 / (1 : ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      rw [ENNReal.toReal_one, div_one, sub_nonneg]
      exact (one_le_div (ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top ENNReal.one_ne_top hp))).2
        (ENNReal.toReal_mono ENNReal.one_ne_top hp)) (measure_ne_top μ univ)
  have h2 := ENNReal.Tendsto.mul_const h1 (.inr hC)
  rw [zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      ((hf.quasiMeasurePreserving.aestronglyMeasurable_birkhoffAverage hφ.1 n).sub
        integrable_condExp.1)

end MeasureTheory.MeasurePreserving

/-- **The mean ergodic theorem in `Lᵖ` for an ergodic map** of a probability space: the Birkhoff
averages of `φ ∈ Lᵖ`, `1 ≤ p < ∞`, with values in a Banach space, tend in `Lᵖ` to the integral of
`φ`. -/
theorem Ergodic.tendsto_eLpNorm_birkhoffAverage_sub_integral {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : α → E} {p : ℝ≥0∞} (hf : Ergodic f μ) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hφ : MemLp φ p μ) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ f φ n - fun _ ↦ ∫ x, φ x ∂μ) p μ) atTop
      (𝓝 0) :=
  tendsto_Lp_finite_of_tendsto_ae hp hp'
    (fun n ↦ hf.toMeasurePreserving.quasiMeasurePreserving.aestronglyMeasurable_birkhoffAverage
      hφ.aestronglyMeasurable n)
    (memLp_const _)
    (hf.toMeasurePreserving.uniformIntegrable_birkhoffAverage hp hp' hφ).unifIntegrable
    (hf.ae_tendsto_birkhoffAverage_integral (hφ.integrable hp))
