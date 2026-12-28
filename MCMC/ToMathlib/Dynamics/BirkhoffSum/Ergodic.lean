/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.Dynamics.BirkhoffSum.Pointwise
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Birkhoff's theorem for an ergodic map

Let `f` be ergodic for `μ` and `φ` integrable, with values in a real Banach space. Almost
everywhere the Birkhoff averages of `φ` tend to

* the mean `⨍ x, φ x ∂μ` if `μ` is finite (`Ergodic.ae_tendsto_birkhoffAverage_average`), which is
  `∫ x, φ x ∂μ` on a probability space (`Ergodic.ae_tendsto_birkhoffAverage_integral`);
* `0` if `μ univ = ∞` (`Ergodic.ae_tendsto_birkhoffAverage_zero_of_measure_univ_eq_top`).

On a finite measure space the conditional expectation given the invariant σ-algebra is the mean
(`Ergodic.condExp_invariants_ae_eq_average`).

Conversely, a measure-preserving map of a probability space is ergodic iff the frequencies of the
visits to every measurable set `s` tend almost everywhere to `μ.real s`
(`MeasureTheory.MeasurePreserving.ergodic_iff_ae_tendsto_birkhoffAverage_indicator`).

The limits come from `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_of_setIntegral_eq`
and `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_zero`, which hold for every
measure: an invariant set is null or conull, so `φ` and the constant `⨍ x, φ x ∂μ` have the same
integral on every invariant set of finite measure, and when `μ univ = ∞` the integral of `φ`
vanishes on every such set.

Source: O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Theorem 25.6 and the
definition of ergodicity before Lemma 25.5, read from the PDF of the 3rd edition, pp. 560–561.

Searched on 2026-12-26 (Mathlib `v4.34.1`): `rg birkhoffAverage Mathlib/Dynamics/Ergodic`
finds nothing. Control: `structure Ergodic` is in `Dynamics/Ergodic/Ergodic.lean`.
`Mathlib/Dynamics/Ergodic/Function.lean` has the almost everywhere constancy of invariant
functions (`Ergodic.ae_eq_const_of_ae_eq_comp_ae`), used for the conditional expectation.
-/

@[expose] public section

open Filter MeasureTheory Set MeasurableSpace
open scoped ENNReal Topology

namespace Ergodic

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {φ : α → E}

/-- **Birkhoff's ergodic theorem for an ergodic map** of a finite measure space: the Birkhoff
averages of an integrable function tend almost everywhere to its mean. -/
theorem ae_tendsto_birkhoffAverage_average [IsFiniteMeasure μ] (hf : Ergodic f μ)
    (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 (⨍ x, φ x ∂μ)) := by
  refine hf.toMeasurePreserving.ae_tendsto_birkhoffAverage_of_setIntegral_eq hφ
    (integrable_const _) rfl fun s hs _ ↦ ?_
  rcases hf.toPreErgodic.measure_self_or_compl_eq_zero hs.1.nullMeasurableSet (.of_eq hs.2)
    with h | h
  · rw [setIntegral_measure_zero _ h, setIntegral_measure_zero _ h]
  · rw [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h |>.mono
      fun x hx ↦ not_not.1 hx), integral_average]

/-- **Birkhoff's ergodic theorem for an ergodic map** of a probability space: the Birkhoff
averages of an integrable function tend almost everywhere to its integral. -/
theorem ae_tendsto_birkhoffAverage_integral [IsProbabilityMeasure μ] (hf : Ergodic f μ)
    (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 (∫ x, φ x ∂μ)) :=
  average_eq_integral (μ := μ) (f := φ) ▸ hf.ae_tendsto_birkhoffAverage_average hφ

/-- For an ergodic map of a space of infinite measure, the Birkhoff averages of an integrable
function tend to `0` almost everywhere. -/
theorem ae_tendsto_birkhoffAverage_zero_of_measure_univ_eq_top (hf : Ergodic f μ)
    (hμ : μ univ = ∞) (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 0) := by
  refine hf.toMeasurePreserving.ae_tendsto_birkhoffAverage_zero hφ fun s hs hμs ↦ ?_
  rcases hf.toPreErgodic.measure_self_or_compl_eq_zero hs.1.nullMeasurableSet (.of_eq hs.2)
    with h | h
  · exact setIntegral_measure_zero _ h
  · have hle : μ univ ≤ μ s + μ sᶜ := union_compl_self s ▸ measure_union_le s sᶜ
    exact absurd hμ (hle.trans_lt (ENNReal.add_lt_top.2 ⟨hμs, h ▸ ENNReal.zero_lt_top⟩)).ne

/-- For an ergodic map of a finite measure space, the conditional expectation given the invariant
σ-algebra is the mean. -/
theorem condExp_invariants_ae_eq_average [IsFiniteMeasure μ] (hf : Ergodic f μ)
    (φ : α → E) : μ[φ | invariants f] =ᵐ[μ] fun _ ↦ ⨍ x, φ x ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [Filter.EventuallyEq, ae_zero]
    exact eventually_bot
  have : NeZero μ := ⟨hμ⟩
  borelize E
  obtain ⟨c, hc⟩ := hf.ae_eq_const_of_ae_eq_comp_ae
    ((stronglyMeasurable_condExp (μ := μ) (m := invariants f) (f := φ)).mono
      (invariants_le f)).aestronglyMeasurable
    (comp_eq_of_measurable_invariants (f := f)
      (stronglyMeasurable_condExp (μ := μ) (m := invariants f) (f := φ)).measurable).eventuallyEq
  have hint : ∫ x, φ x ∂μ = μ.real univ • c := by
    rw [← integral_condExp (μ := μ) (f := φ) (invariants_le f), integral_congr_ae hc]
    simp [integral_const]
  refine hc.trans (.of_forall fun _ ↦ ?_)
  simp only [Function.const_apply, average_eq, hint, smul_smul,
    inv_mul_cancel₀ (measureReal_univ_pos (μ := μ)).ne', one_smul]

end Ergodic

namespace MeasureTheory.MeasurePreserving

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}

/-- A measure-preserving map of a probability space is ergodic iff, for every measurable set `s`,
the frequency of the visits of almost every orbit to `s` tends to the measure of `s`. -/
theorem ergodic_iff_ae_tendsto_birkhoffAverage_indicator [IsProbabilityMeasure μ]
    (hf : MeasurePreserving f μ μ) :
    Ergodic f μ ↔ ∀ s, MeasurableSet s → ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ birkhoffAverage ℝ f (s.indicator 1) n x) atTop (𝓝 (μ.real s)) := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ .of_preimage_eq hf fun s hs hfs ↦ ?_⟩
  · have h1 := h.ae_tendsto_birkhoffAverage_integral
      ((integrable_const (1 : ℝ)).indicator hs)
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_one] at h1
    exact h1
  have hc : (s.indicator (1 : α → ℝ)) ∘ f = s.indicator 1 :=
    funext fun x ↦ (indicator_comp_right f (s := s) (g := (1 : α → ℝ)) (x := x)).symm.trans
      (congrFun (congrArg (fun t ↦ indicator t (1 : α → ℝ)) hfs) x)
  have hae : ∀ᵐ x ∂μ, s.indicator (1 : α → ℝ) x = μ.real s := by
    filter_upwards [h s hs] with x hx
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono
      fun n hn ↦ (birkhoffAverage_apply_of_comp_eq ℝ hc (Nat.cast_ne_zero.2 hn) x).symm)) hx
  by_cases hr : μ.real s = 1
  · exact eventuallyEmptyOrUniv_iff'.2 (.inr (eventuallyEqSet_univ.2 (hae.mono fun x hx ↦
      by_contra fun hxs ↦ by
        rw [indicator_of_notMem hxs] at hx
        exact zero_ne_one (hx.trans hr))))
  · exact eventuallyEmptyOrUniv_iff'.2 (.inl (eventuallyEqSet_empty.2 (hae.mono fun x hx hxs ↦
      hr (hx.symm.trans (indicator_of_mem hxs _)))))

end MeasureTheory.MeasurePreserving
