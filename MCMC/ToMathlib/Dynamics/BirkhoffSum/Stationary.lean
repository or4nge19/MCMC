/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.Dynamics.BirkhoffSum.LpConvergence
public import MCMC.ToMathlib.Dynamics.Ergodic.MeasurePreserving
public import MCMC.ToMathlib.MeasureTheory.Function.ConditionalExpectation.Basic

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

The change of variables `MeasureTheory.condExp_map_comp_ae_eq`, the σ-finiteness on the pullback
`MeasureTheory.sigmaFinite_trim_comap_of_map` and `MeasureTheory.measurePreserving_map_iff` are
staged under `MCMC/ToMathlib/` (`MeasureTheory/Function/ConditionalExpectation/Basic.lean`,
`MeasureTheory/Measure/Trim.lean`, `Dynamics/Ergodic/MeasurePreserving.lean`), with the searches
that found no copy in Mathlib.
-/

@[expose] public section

open Filter MeasureTheory MeasurableSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S} {P : Measure Ω}
  {ξ : Ω → S} {T : S → S} {φ : S → ℝ} {p : ℝ≥0∞}

/-- **Hopf's maximal ergodic lemma for a random element with a stationary orbit**: if `T ∘ ξ` has
the law of `ξ` and `φ` is integrable for that law, the integral of `φ ∘ ξ` over the event that
some sum of `φ` along the orbit of `ξ` is positive is nonnegative. -/
theorem setIntegral_exists_birkhoffSum_comp_pos_nonneg (hT : Measurable T) (hξ : AEMeasurable ξ P)
    (h : P.map (T ∘ ξ) = P.map ξ) (hφm : Measurable φ) (hφ : Integrable φ (P.map ξ)) :
    0 ≤ ∫ ω in {ω | ∃ n, 0 < birkhoffSum T φ (n + 1) (ξ ω)}, φ (ξ ω) ∂P := by
  have hs : MeasurableSet {y | ∃ n, 0 < birkhoffSum T φ (n + 1) y} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun n ↦
      measurableSet_lt measurable_const (measurable_birkhoffSum hT hφm (n := n + 1))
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
  rw [eLpNorm_map_measure ((aestronglyMeasurable_birkhoffAverage (n := n)
    hmp.quasiMeasurePreserving hφ.aestronglyMeasurable).sub
    integrable_condExp.1) hξ.aemeasurable]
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
