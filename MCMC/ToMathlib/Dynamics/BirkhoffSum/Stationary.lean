/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.Dynamics.BirkhoffSum.LpConvergence

/-!
# The ergodic theorem for a random element with a stationary orbit

Let `ξ : Ω → S` be a random element on `(Ω, P)` and `T : S → S` a measurable map with `T ∘ ξ`
equal in law to `ξ`, that is, `T` preserves the law `P.map ξ`
(`MeasureTheory.measurePreserving_map_iff`). For `φ` integrable for the law of `ξ`, with values in
a Banach space, and the law of `ξ` σ-finite on the invariant sets, almost surely

`n⁻¹ ∑ k < n, φ (T^[k] (ξ ω)) → P[φ ∘ ξ | (MeasurableSpace.invariants T).comap ξ] ω`

(`MeasureTheory.ae_tendsto_birkhoffAverage_comp_condExp_comap`); the limit is the value at `ξ ω` of
the conditional expectation of `φ` given the invariant σ-algebra for the law of `ξ`
(`MeasureTheory.ae_tendsto_birkhoffAverage_comp_condExp`,
`MeasureTheory.condExp_map_comp_ae_eq`). With `S` a space of paths, `T` the shift and `ξ` the
identity this is the law of large numbers for a functional of a stationary process.

On a finite measure space the convergence holds in `Lᵖ`, `1 ≤ p < ∞`, for `φ` in `Lᵖ` of the law
of `ξ` (`MeasureTheory.tendsto_eLpNorm_birkhoffAverage_comp_sub_condExp_comap`), and Hopf's
maximal ergodic lemma holds along the orbit of `ξ`
(`MeasureTheory.setIntegral_exists_birkhoffSum_comp_pos_nonneg`).

Source: O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Theorem 25.6 (formula (1) and
its `Lᵖ` statement) and Lemma 25.7, read on the page (p. 561); there `P` is a probability measure,
and Lemma 25.7 is the case of the shift of a space of sequences and `φ` the first coordinate. The
use for Markov chains is S. Meyn and R. Tweedie, *Markov Chains and Stochastic Stability*,
Theorem 17.1.2 (a function of the whole path, integrable for the law of the stationary chain; the
shift of the path space), read on the page (p. 418) of the authors' version of 2005; no statement
about Markov chains is proved here.

Searched on 2026-11-27 (Mathlib `v4.34.1`): `grep -rn "condExp.*map\|condExp.*comap" Mathlib`
finds Jensen's inequality (`ConcaveOn.condExp_map_le`) and kernels
(`ProbabilityTheory.condDistrib_apply_ae_eq_condExpKernel_map`), no change of variables for
`condExp` along a map; `grep -rn "SigmaFinite.*comap" Mathlib/MeasureTheory` finds the
σ-finiteness of `ν.trim hg.comap_le` for the whole σ-algebra of the target, inside a proof in
`ConditionalExpectation/RadonNikodym.lean` (from `MeasureTheory.map_trim_comap`), and nothing for
the pullback of a sub-σ-algebra.
-/

@[expose] public section

open Filter MeasureTheory MeasurableSpace
open scoped ENNReal Topology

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

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S} {P : Measure Ω}
  {ξ : Ω → S} {T : S → S} {φ : S → ℝ} {p : ℝ≥0∞}

/-- `T ∘ ξ` has the law of `ξ` iff `T` preserves the law of `ξ`. -/
theorem measurePreserving_map_iff (hT : Measurable T) (hξ : AEMeasurable ξ P) :
    MeasurePreserving T (P.map ξ) (P.map ξ) ↔ P.map (T ∘ ξ) = P.map ξ := by
  rw [← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hξ]
  exact ⟨fun h ↦ h.map_eq, fun h ↦ ⟨hT, h⟩⟩

/-- **Hopf's maximal ergodic lemma for a random element with a stationary orbit**: if `T ∘ ξ` has
the law of `ξ` and `φ` is integrable for that law, the integral of `φ ∘ ξ` over the event that
some sum of `φ` along the orbit of `ξ` is positive is nonnegative. -/
theorem setIntegral_exists_birkhoffSum_comp_pos_nonneg (hT : Measurable T) (hξ : AEMeasurable ξ P)
    (h : P.map (T ∘ ξ) = P.map ξ) (hφm : Measurable φ) (hφ : Integrable φ (P.map ξ)) :
    0 ≤ ∫ ω in {ω | ∃ n, 0 < birkhoffSum T φ (n + 1) (ξ ω)}, φ (ξ ω) ∂P := by
  have hs : MeasurableSet {y | ∃ n, 0 < birkhoffSum T φ (n + 1) y} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun n ↦ measurableSet_lt measurable_const (measurable_birkhoffSum hT hφm (n + 1))
  have h0 := ((measurePreserving_map_iff hT hξ).2 h).setIntegral_exists_birkhoffSum_pos_nonneg hφ
  rw [setIntegral_map hs hφ.1 hξ] at h0
  exact h0

/-- **The ergodic theorem for a random element with a stationary orbit**: if `T ∘ ξ` has the law
of `ξ` and `φ` is integrable for that law, then almost surely the averages of `φ` along the orbit
of `ξ` under `T` tend to the conditional expectation of `φ` given the invariant σ-algebra,
evaluated at `ξ`. -/
theorem ae_tendsto_birkhoffAverage_comp_condExp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : S → E} (hT : Measurable T) (hξ : AEMeasurable ξ P)
    (h : P.map (T ∘ ξ) = P.map ξ) [SigmaFinite ((P.map ξ).trim (invariants_le T))]
    (hφ : Integrable φ (P.map ξ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffAverage ℝ T φ n (ξ ω)) atTop
      (𝓝 ((P.map ξ)[φ | invariants T] (ξ ω))) :=
  ae_of_ae_map hξ
    (((measurePreserving_map_iff hT hξ).2 h).ae_tendsto_birkhoffAverage_condExp hφ)

/-- **The ergodic theorem for a random element with a stationary orbit**, with the limit as a
conditional expectation on the underlying space, given the pullback by `ξ` of the invariant
σ-algebra. -/
theorem ae_tendsto_birkhoffAverage_comp_condExp_comap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : S → E} (hT : Measurable T) (hξ : Measurable ξ)
    (h : P.map (T ∘ ξ) = P.map ξ) [SigmaFinite ((P.map ξ).trim (invariants_le T))]
    (hφ : Integrable φ (P.map ξ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffAverage ℝ T φ n (ξ ω)) atTop
      (𝓝 (P[φ ∘ ξ | (invariants T).comap ξ] ω)) := by
  filter_upwards [ae_tendsto_birkhoffAverage_comp_condExp hT hξ.aemeasurable h hφ,
    condExp_map_comp_ae_eq (invariants_le T) hξ hφ] with ω hω hc
  rw [← hc]
  exact hω

/-- **The ergodic theorem in `Lᵖ` for a random element with a stationary orbit** (the `Lᵖ` part
of Kallenberg's Theorem 25.6, on the underlying space), `1 ≤ p < ∞`, for functions with values in
a Banach space. -/
theorem tendsto_eLpNorm_birkhoffAverage_comp_sub_condExp_comap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : S → E} [IsFiniteMeasure P] (hT : Measurable T)
    (hξ : Measurable ξ) (h : P.map (T ∘ ξ) = P.map ξ) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hφ : MemLp φ p (P.map ξ)) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T φ n ∘ ξ -
      P[φ ∘ ξ | (invariants T).comap ξ]) p P) atTop (𝓝 0) := by
  have : IsFiniteMeasure (P.map ξ) := Measure.isFiniteMeasure_map P ξ
  have hmp := (measurePreserving_map_iff hT hξ.aemeasurable).2 h
  refine (hmp.tendsto_eLpNorm_birkhoffAverage_sub_condExp hp hp' hφ).congr fun n ↦ ?_
  rw [eLpNorm_map_measure ((hmp.quasiMeasurePreserving.aestronglyMeasurable_birkhoffAverage
    hφ.aestronglyMeasurable n).sub integrable_condExp.1) hξ.aemeasurable]
  refine eLpNorm_congr_ae ((condExp_map_comp_ae_eq (invariants_le T) hξ
    (hφ.integrable hp)).mono fun ω hω ↦ ?_)
  simp only [Function.comp_apply, Pi.sub_apply] at hω ⊢
  rw [hω]

/-- **The ergodic theorem for a random element with a stationary ergodic orbit**: if `T` is
ergodic for the law of `ξ`, the averages of `φ` along the orbit of `ξ` tend almost surely to the
mean of `φ ∘ ξ`. -/
theorem ae_tendsto_birkhoffAverage_comp_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : S → E} [IsProbabilityMeasure P]
    (hξ : AEMeasurable ξ P) (hT : Ergodic T (P.map ξ)) (hφ : Integrable φ (P.map ξ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffAverage ℝ T φ n (ξ ω)) atTop (𝓝 (∫ ω, φ (ξ ω) ∂P)) := by
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ).2 inferInstance
  rw [← integral_map hξ hφ.1]
  exact ae_of_ae_map hξ (hT.ae_tendsto_birkhoffAverage_integral hφ)

end MeasureTheory
