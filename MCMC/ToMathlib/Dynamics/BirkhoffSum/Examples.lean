/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.Dynamics.BirkhoffSum.LpConvergence
public import MCMC.ToMathlib.Dynamics.BirkhoffSum.PointwiseENNReal
public import MCMC.ToMathlib.Dynamics.BirkhoffSum.Stationary
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Count

/-!
# The ergodic theorems: instances and the hypotheses that cannot be dropped

Instances in which every hypothesis holds: rotations of a circle (any rotation for the maximal
lemma and for the limit as a conditional expectation; a rotation of infinite order for the limit
as a mean), the doubling map of a circle, the shift of a space of sequences with a stationary law,
and the translation of `ℤ` with the counting measure, an ergodic map of a space of infinite
measure (`ergodic_add_one_count`).

Hypotheses that cannot be dropped:

* measure preservation, in the maximal ergodic lemma and in
  `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_zero`: on two points with the
  counting measure, the map sending both points to one of them;
* integrability, in `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp`: the
  identity map of `(0, 1]` and `x ↦ x⁻¹` (Mathlib's conditional expectation of a function that is
  not integrable is `0`);
* σ-finiteness on the invariant sets, in the same theorem: the identity map of two points, one of
  mass `1` and one of mass `∞` (Mathlib's conditional expectation is then `0`). In the last two
  cases the averages converge; what fails is the identification of the limit with `condExp`;
* `p ≠ ∞` in `Ergodic.tendsto_eLpNorm_birkhoffAverage_sub_integral`: the map `y ↦ 3 • y` of the
  circle and the indicator of an open set around its fixed point `0` that misses an open set
  around its fixed point `1 / 2`;
* `1 ≤ p` in `MeasureTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp`: the
  identity map of `(0, 1]` and `x ↦ x⁻¹`, which is in `L^{1/2}` and not integrable; this works
  only through Mathlib's conditional expectation of a function that is not integrable being `0`,
  and for an integrable function the averages converge in `Lᵖ` for every `p ≤ 1`
  (`MeasureTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp_of_le_one`);
* integrability in
  `MeasureTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp_of_integrable`
  (a measure σ-finite on the invariant sets, `φ ∈ Lᵖ`): the identity map of `ℕ` with the counting
  measure and `k ↦ 1 / (k + 1)`, which is in `L²` and not integrable; Mathlib's conditional
  expectation of it is `0`, and the averages, equal to the function, do not tend to it;
* `0 ≤ c` in
  `MeasurePreserving.ofReal_mul_measure_exists_lt_birkhoffAverage_add_setLIntegral_le`: for the
  identity map of a point of mass `1`, `g = -1` and `c = -2` the left side is `1` and the right
  side is `0`.

Searched on 2026-12-26 (Mathlib `v4.34.1`): `rg Measure.count Mathlib/Dynamics/Ergodic`
finds nothing. Control: `structure Ergodic` is in `Dynamics/Ergodic/Ergodic.lean`. The
ergodicity of the translation of `ℤ` is not in Mathlib.
-/

@[expose] public section

open Filter MeasureTheory Set MeasurableSpace
open scoped NNReal ENNReal Topology

section Instances

variable {p : ℝ} [Fact (0 < p)] {φ : AddCircle p → ℝ}

/-- Hopf's maximal ergodic lemma for a rotation of a circle. -/
example (a : AddCircle p) (hφ : Integrable φ) :
    0 ≤ ∫ x in {x | ∃ n, 0 < birkhoffSum (a + ·) φ (n + 1) x}, φ x :=
  (measurePreserving_add_left volume a).setIntegral_exists_birkhoffSum_pos_nonneg hφ

/-- Birkhoff's theorem for a rotation of a circle. -/
example (a : AddCircle p) (hφ : Integrable φ) :
    ∀ᵐ x, Tendsto (fun n ↦ birkhoffAverage ℝ (a + ·) φ n x) atTop
      (𝓝 ((volume : Measure (AddCircle p))[φ | invariants (a + ·)] x)) :=
  (measurePreserving_add_left volume a).ae_tendsto_birkhoffAverage_condExp hφ

/-- Birkhoff's theorem for a rotation of a circle, with values in `ℝ≥0∞` and no integrability. -/
example (a : AddCircle p) {ψ : AddCircle p → ℝ≥0∞} (hψ : Measurable ψ) :
    ∀ᵐ x, Tendsto (fun n ↦ birkhoffAverage ℝ≥0 (a + ·) ψ n x) atTop
      (𝓝 ((volume : Measure (AddCircle p))⁻[ψ | invariants (a + ·)] x)) :=
  (measurePreserving_add_left volume a).ae_tendsto_birkhoffAverage_condLExp hψ.aemeasurable

/-- Birkhoff's theorem for a rotation of infinite order: the limit is the mean. -/
example {a : AddCircle p} (ha : addOrderOf a = 0) (hφ : Integrable φ) :
    ∀ᵐ x, Tendsto (fun n ↦ birkhoffAverage ℝ (a + ·) φ n x) atTop (𝓝 (⨍ x, φ x)) :=
  (AddCircle.ergodic_add_left.2 ha).ae_tendsto_birkhoffAverage_average hφ

/-- Birkhoff's theorem for the doubling map of a circle. -/
example (hφ : Integrable φ) :
    ∀ᵐ x, Tendsto (fun n ↦ birkhoffAverage ℝ (fun y : AddCircle p ↦ 2 • y) φ n x) atTop
      (𝓝 (⨍ x, φ x)) :=
  (AddCircle.ergodic_nsmul one_lt_two).ae_tendsto_birkhoffAverage_average hφ

/-- Convergence in `Lᵖ` for the doubling map of a circle. -/
example {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ∞) (hφ : MemLp φ q) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ (fun y : AddCircle p ↦ 2 • y) φ n -
      (volume : Measure (AddCircle p))[φ | invariants fun y : AddCircle p ↦ 2 • y]) q) atTop
      (𝓝 0) :=
  (AddCircle.ergodic_nsmul
    one_lt_two).toMeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp hq hq' hφ

/-- The law of large numbers for a functional of a stationary sequence: if the shift of the space
of sequences preserves a finite measure `P`, the averages of an integrable `Φ` along the shifted
paths converge `P`-almost everywhere. -/
example {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure (ℕ → X)} [IsFiniteMeasure P] {Φ : (ℕ → X) → E}
    (hP : MeasurePreserving (fun ω : ℕ → X ↦ fun n ↦ ω (n + 1)) P P) (hΦ : Integrable Φ P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffAverage ℝ (fun ω : ℕ → X ↦ fun n ↦ ω (n + 1)) Φ n ω) atTop
      (𝓝 (P[Φ | invariants fun ω : ℕ → X ↦ fun n ↦ ω (n + 1)] ω)) :=
  hP.ae_tendsto_birkhoffAverage_condExp hΦ

end Instances

section Translation

/-- The translation of `ℤ` is ergodic for the counting measure. -/
theorem ergodic_add_one_count : Ergodic (fun x : ℤ ↦ x + 1) Measure.count := by
  refine ⟨measurePreserving_add_right Measure.count 1, ⟨fun s _ hs ↦ ?_⟩⟩
  have h1 : ∀ x, x + 1 ∈ s ↔ x ∈ s := fun x ↦ Set.ext_iff.1 hs x
  have h2 : ∀ x : ℤ, x ∈ s ↔ (0 : ℤ) ∈ s := fun x ↦ by
    induction x using Int.induction_on with
    | zero => exact Iff.rfl
    | succ n ih => exact (h1 _).trans ih
    | pred n ih => exact (h1 _).symm.trans (by rw [sub_add_cancel]; exact ih)
  by_cases h0 : (0 : ℤ) ∈ s
  · exact eventuallyEmptyOrUniv_iff'.2
      (.inr ((eq_univ_of_forall fun x ↦ (h2 x).2 h0) ▸ Filter.EventuallyEq.rfl))
  · exact eventuallyEmptyOrUniv_iff'.2
      (.inl ((eq_empty_of_forall_notMem fun x hx ↦ h0 ((h2 x).1 hx)) ▸ Filter.EventuallyEq.rfl))

/-- Birkhoff's theorem for an ergodic map of a space of infinite measure: for the translation of
`ℤ` and the indicator of a point, the averages tend to `0`. -/
example : ∀ᵐ x ∂(Measure.count : Measure ℤ), Tendsto (fun n ↦ birkhoffAverage ℝ
    (fun x : ℤ ↦ x + 1) (({0} : Set ℤ).indicator (1 : ℤ → ℝ)) n x) atTop (𝓝 0) :=
  ergodic_add_one_count.ae_tendsto_birkhoffAverage_zero_of_measure_univ_eq_top
    (Measure.count_apply_infinite infinite_univ)
    ((integrable_indicator_iff (measurableSet_singleton 0)).2
      (integrableOn_const (hs := by simp) (hC := by simp)))

end Translation

section MeasurePreservation

/-- The map of two points sending both to `false` does not preserve the counting measure, and the
maximal ergodic lemma fails for it. -/
example : ∃ (f : Bool → Bool) (g : Bool → ℝ), Measurable f ∧ Integrable g Measure.count ∧
    ∫ x in {x | ∃ n, 0 < birkhoffSum f g (n + 1) x}, g x ∂Measure.count < 0 := by
  refine ⟨fun _ ↦ false, fun b ↦ if b then -3 else 1, measurable_const, .of_finite, ?_⟩
  have hk : ∀ k, (fun _ : Bool ↦ false)^[k + 1] true = false := fun k ↦ by
    rw [Function.iterate_succ_apply']
  have hA : {x : Bool | ∃ n, 0 < birkhoffSum (fun _ ↦ false)
      (fun b : Bool ↦ if b then (-3 : ℝ) else 1) (n + 1) x} = univ := by
    ext x
    cases x
    · simpa using ⟨0, by simp⟩
    · simpa using ⟨4, by norm_num [birkhoffSum, Finset.sum_range_succ', hk]⟩
  rw [hA, Measure.restrict_univ, integral_fintype Integrable.of_finite]
  norm_num [Fintype.sum_bool]

/-- For the same map, a function whose integral vanishes on the invariant sets (`∅` and the whole
space) has Birkhoff averages that do not tend to `0`. -/
example : ∃ (f : Bool → Bool) (ψ : Bool → ℝ), Measurable f ∧ Integrable ψ Measure.count ∧
    (∀ s, MeasurableSet[invariants f] s → Measure.count s < ∞ →
      ∫ x in s, ψ x ∂Measure.count = 0) ∧
    ¬ ∀ᵐ x ∂Measure.count, Tendsto (fun n ↦ birkhoffAverage ℝ f ψ n x) atTop (𝓝 0) := by
  refine ⟨fun _ ↦ false, fun b ↦ if b then 1 else -1, measurable_const, .of_finite,
    fun s hs _ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hF : false ∈ s
    · have hs' : s = univ := by rw [← hs.2]; ext x; simp [hF]
      rw [hs', Measure.restrict_univ, integral_fintype Integrable.of_finite]
      norm_num [Fintype.sum_bool]
    · have hs' : s = ∅ := by rw [← hs.2]; ext x; simp [hF]
      rw [hs', Measure.restrict_empty, integral_zero_measure]
  · have h1 := tendsto_nhds_unique (Measure.ae_count_iff.1 h false)
      (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
        ((Function.IsFixedPt.birkhoffAverage_eq ℝ (f := fun _ : Bool ↦ false) (x := false) rfl
          (fun b : Bool ↦ if b then (1 : ℝ) else -1) (Nat.cast_ne_zero.2 hn)).symm)))
    norm_num at h1

end MeasurePreservation

section Integrability

/-- For the identity map of `(0, 1]` and the function `x ↦ x⁻¹`, which is not integrable, the
Birkhoff averages do not tend to the conditional expectation. -/
example : ¬ ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)),
    Tendsto (fun n ↦ birkhoffAverage ℝ id (fun x : ℝ ↦ x⁻¹) n x) atTop
      (𝓝 ((volume.restrict (Ioc (0 : ℝ) 1))[fun x : ℝ ↦ x⁻¹ | invariants id] x)) := by
  have hni : ¬ Integrable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Ioc (0 : ℝ) 1)) := fun h ↦
    (intervalIntegrable_inv_iff.1 ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      h)).elim zero_ne_one fun h0 ↦ h0 left_mem_uIcc
  intro h
  rw [condExp_of_not_integrable hni] at h
  have h2 : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x⁻¹ = 0 := h.mono fun x hx ↦
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
      (birkhoffAverage_apply_of_comp_eq ℝ (f := id) (g := fun x : ℝ ↦ x⁻¹) rfl
        (Nat.cast_ne_zero.2 hn) x).symm)) hx
  have h4 : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), False := by
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with x hx hx'
    exact hx'.1.ne' (inv_eq_zero.1 hx)
  have h5 := Measure.restrict_eq_zero.1 (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h4))
  simp at h5

end Integrability

section SigmaFinite

/-- For the identity map of two points of masses `1` and `∞`, the measure is not σ-finite on the
invariant sets, Mathlib's conditional expectation is `0`, and the Birkhoff averages of the
indicator of the point of mass `1` do not tend to it. -/
example : ∃ (μ : Measure Bool) (φ : Bool → ℝ), MeasurePreserving id μ μ ∧ Integrable φ μ ∧
    ¬ ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ id φ n x) atTop
      (𝓝 (μ[φ | invariants id] x)) := by
  set μ : Measure Bool := Measure.dirac true + (∞ : ℝ≥0∞) • Measure.dirac false with hμ
  have hT : μ {true} = 1 := by simp [hμ]
  have hF : μ {false} = ∞ := by simp [hμ]
  have hns : ¬ SigmaFinite (μ.trim (invariants_le id)) := fun _ ↦
    (mem_iUnion.1 ((iUnion_spanningSets (μ.trim (invariants_le id))).symm ▸
      mem_univ false)).elim fun i hi ↦ absurd hF
        (((measure_mono (singleton_subset_iff.2 hi)).trans (le_trim _)).trans_lt
          (measure_spanningSets_lt_top (μ.trim (invariants_le id)) i)).ne
  refine ⟨μ, ({true} : Set Bool).indicator 1, MeasurePreserving.id μ,
    (integrable_indicator_iff (measurableSet_singleton true)).2
      (integrableOn_const (hs := by simp [hT]) (hC := by simp)), fun h ↦ ?_⟩
  rw [condExp_of_not_sigmaFinite (invariants_le id) hns] at h
  have hlim : Tendsto (fun n ↦ birkhoffAverage ℝ id (({true} : Set Bool).indicator 1) n true)
      atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
      ((birkhoffAverage_apply_of_comp_eq ℝ (f := id)
        (g := ({true} : Set Bool).indicator (1 : Bool → ℝ)) rfl (Nat.cast_ne_zero.2 hn)
        true).trans (by simp)).symm)
  have hsub : ({true} : Set Bool) ⊆ {x | ¬ Tendsto (fun n ↦ birkhoffAverage ℝ id
      (({true} : Set Bool).indicator 1) n x) atTop (𝓝 ((0 : Bool → ℝ) x))} := fun x hx hx' ↦ by
    rw [mem_singleton_iff.1 hx] at hx'
    exact one_ne_zero (tendsto_nhds_unique hlim hx')
  have h1 : μ {true} = 0 := measure_mono_null hsub (ae_iff.1 h)
  simp [hT] at h1

/-- For the same measure the averages converge, by the theorem for any measure: what fails above
is the identification of the limit with `condExp`. -/
example (μ : Measure Bool) (φ : Bool → ℝ) (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n ↦ birkhoffAverage ℝ id φ n x) atTop (𝓝 l) :=
  (MeasurePreserving.id μ).ae_exists_tendsto_birkhoffAverage hφ

end SigmaFinite

section Lp

variable {α : Type*} {T : α → α} {U : Set α} {n : ℕ} {y : α}

/-- If the first `n` points of the orbit of `y` lie in `U`, `n ≠ 0`, the frequency of the visits
to `U` up to time `n` is `1`. -/
theorem birkhoffAverage_indicator_one_of_forall_mem (hn : n ≠ 0) (hy : ∀ k < n, T^[k] y ∈ U) :
    birkhoffAverage ℝ T (U.indicator fun _ ↦ (1 : ℝ)) n y = 1 := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k hk ↦ indicator_of_mem (hy k (Finset.mem_range.1 hk)) _]
  simp [hn]

/-- If none of the first `n` points of the orbit of `y` lies in `U`, the frequency of the visits
to `U` up to time `n` is `0`. -/
theorem birkhoffAverage_indicator_one_of_forall_notMem (hy : ∀ k < n, T^[k] y ∉ U) :
    birkhoffAverage ℝ T (U.indicator fun _ ↦ (1 : ℝ)) n y = 0 := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k hk ↦ indicator_of_notMem (hy k (Finset.mem_range.1 hk)) _]
  simp

/-- `p ≠ ∞` cannot be dropped from `Ergodic.tendsto_eLpNorm_birkhoffAverage_sub_integral`: for the
ergodic map `y ↦ 3 • y` of the circle and the indicator of an open set `U` around its fixed point
`0` that misses an open set `W` around its fixed point `1 / 2`, the averages are `1` near `0` and
`0` near `1 / 2` on sets of positive measure, so they do not converge in `L^∞`. -/
example : ∃ φ : AddCircle (1 : ℝ) → ℝ, Ergodic (fun y : AddCircle (1 : ℝ) ↦ (3 : ℕ) • y) ∧
    MemLp φ ∞ ∧ ¬ Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ
      (fun y : AddCircle (1 : ℝ) ↦ (3 : ℕ) • y) φ n - fun _ ↦ ∫ x, φ x) ∞) atTop (𝓝 0) := by
  have ha : (3 : ℕ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul, (by norm_num : (3 : ℕ) • (1 / 2 : ℝ) = 1 / 2 + 1),
      AddCircle.coe_add_period]
  set T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun y ↦ (3 : ℕ) • y
  have ha0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_of_pos_iff (p := (1 : ℝ)) one_pos (by norm_num)]
    rintro ⟨n, hn⟩
    rw [nsmul_eq_mul, mul_one] at hn
    rcases n with _ | n
    · norm_num at hn
    · push_cast at hn
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  obtain ⟨U, W, hU, hW, h0U, haW, hUW⟩ := t2_separation ha0.symm
  have hpos : ∀ V : Set (AddCircle (1 : ℝ)), ∀ z, IsOpen V → T z = z → z ∈ V → ∀ n : ℕ,
      0 < volume (⋂ k ∈ Finset.range n, T^[k] ⁻¹' V) := fun V z hV hz hzV n ↦
    (isOpen_biInter_finset fun k _ ↦ hV.preimage ((continuous_nsmul 3).iterate k)).measure_pos
      volume ⟨z, mem_iInter₂.2 fun k _ ↦ by
        rw [mem_preimage, Function.iterate_fixed hz k]
        exact hzV⟩
  refine ⟨U.indicator fun _ ↦ (1 : ℝ), AddCircle.ergodic_nsmul (by norm_num),
    memLp_indicator_const ∞ hU.measurableSet 1 (.inr (measure_ne_top _ _)), fun h ↦ ?_⟩
  set c := ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x with hc
  obtain ⟨n, hn, hn0⟩ := (((tendsto_order.1 h).2 (ENNReal.ofReal (1 / 2))
    (ENNReal.ofReal_pos.2 (by norm_num))).and (eventually_ne_atTop 0)).exists
  have hlt : ∀ᵐ y, |birkhoffAverage ℝ T (U.indicator fun _ ↦ (1 : ℝ)) n y - c| < 1 / 2 := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume)
      (f := birkhoffAverage ℝ T (U.indicator fun _ ↦ (1 : ℝ)) n - fun _ ↦ c)] with y hy
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 ?_
    rw [← Real.enorm_eq_ofReal_abs]
    exact (hy.trans eLpNormEssSup_le_eLpNorm_top).trans_lt hn
  obtain ⟨y₁, hy₁, h₁⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpos U 0 hU (nsmul_zero 3) h0U n).ne' (ae_restrict_of_ae hlt)
  obtain ⟨y₂, hy₂, h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpos W _ hW ha haW n).ne' (ae_restrict_of_ae hlt)
  rw [birkhoffAverage_indicator_one_of_forall_mem (U := U) hn0 fun k hk ↦
    mem_iInter₂.1 hy₁ k (Finset.mem_range.2 hk)] at h₁
  rw [birkhoffAverage_indicator_one_of_forall_notMem (U := U) fun k hk hkU ↦
    disjoint_left.1 hUW hkU (mem_iInter₂.1 hy₂ k (Finset.mem_range.2 hk))] at h₂
  rw [abs_lt] at h₁ h₂
  linarith

/-- `1 ≤ p` cannot be dropped from
`MeasureTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp`: at `p = 1/2` the
function `x ↦ x⁻¹` on `(0, 1]` is in `L^{1/2}` and not integrable, and Mathlib's conditional
expectation of it is `0`. -/
example : ∃ (μ : Measure ℝ) (φ : ℝ → ℝ), IsFiniteMeasure μ ∧ MeasurePreserving id μ μ ∧
    MemLp φ (2⁻¹ : ℝ≥0∞) μ ∧
    ¬ Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ id φ n - μ[φ | invariants id]) 2⁻¹ μ) atTop
      (𝓝 0) := by
  have hni : ¬ Integrable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Ioc (0 : ℝ) 1)) := fun h ↦
    (intervalIntegrable_inv_iff.1 ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      h)).elim zero_ne_one fun h0 ↦ h0 left_mem_uIcc
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    measurable_inv.aestronglyMeasurable
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1, ‖x⁻¹‖ₑ ^ (2⁻¹ : ℝ≥0∞).toReal =
      ENNReal.ofReal (x ^ (-(1 / 2) : ℝ)) := fun x hx ↦ by
    rw [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hx.1),
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 hx.1), Real.inv_rpow hx.1.le,
      ← Real.rpow_neg hx.1.le]
    norm_num
  have hLp : MemLp (fun x : ℝ ↦ x⁻¹) (2⁻¹ : ℝ≥0∞) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp) hm).2 ?_
    rw [setLIntegral_congr_fun measurableSet_Ioc hpt]
    exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).1).lintegral_lt_top
  refine ⟨volume.restrict (Ioc (0 : ℝ) 1), fun x ↦ x⁻¹, inferInstance, MeasurePreserving.id _,
    hLp, fun h ↦ ?_⟩
  rw [condExp_of_not_integrable hni] at h
  have hc : eLpNorm (fun x : ℝ ↦ x⁻¹) 2⁻¹ (volume.restrict (Ioc (0 : ℝ) 1)) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ by
      congr 1
      ext x
      simp [birkhoffAverage_apply_of_comp_eq ℝ (f := id) (g := fun x : ℝ ↦ x⁻¹) rfl
        (Nat.cast_ne_zero.2 hn) x])) h
  have h2 := (eLpNorm_eq_zero_iff (by simp)).1 hc
  have h4 : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), False := by
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with x hx hx'
    exact hx'.1.ne' (inv_eq_zero.1 hx)
  have h5 := Measure.restrict_eq_zero.1 (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h4))
  simp at h5

/-- `Integrable φ μ` cannot be dropped from
`MeasureTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp_of_integrable`: the
identity map of `ℕ` with the counting measure, which is σ-finite on the invariant sets, and
`k ↦ 1 / (k + 1)`, which is in `L²` and not integrable. -/
example : ∃ φ : ℕ → ℝ,
    MeasurePreserving (id : ℕ → ℕ) (Measure.count : Measure ℕ) Measure.count ∧
    SigmaFinite ((Measure.count : Measure ℕ).trim (invariants_le (id : ℕ → ℕ))) ∧
    MemLp φ 2 (Measure.count : Measure ℕ) ∧ ¬ Integrable φ (Measure.count : Measure ℕ) ∧
    ¬ Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ (id : ℕ → ℕ) φ n -
      (Measure.count : Measure ℕ)[φ | invariants (id : ℕ → ℕ)]) 2 Measure.count) atTop
        (𝓝 0) := by
  have hni : ¬ Integrable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Measure.count := by
    rw [integrable_count_iff]
    refine fun h ↦ Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (h.congr ?_))
    intro k
    rw [Real.norm_of_nonneg (by positivity), Nat.cast_add_one]
  have hσ : SigmaFinite ((Measure.count : Measure ℕ).trim
      (invariants_le (id : ℕ → ℕ))) :=
    ⟨⟨{ set := fun n ↦ Iic n
        set_mem := fun _ ↦ trivial
        finite := fun n ↦ by
          rw [trim_measurableSet_eq (invariants_le (id : ℕ → ℕ))
            ⟨measurableSet_Iic, rfl⟩]
          exact Measure.count_apply_lt_top.2 (finite_Iic n)
        spanning := iUnion_Iic }⟩⟩
  have hLp : MemLp (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) 2 Measure.count := by
    rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
      integrable_count_iff]
    refine ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).congr ?_
    intro k
    rw [Real.norm_of_nonneg (by positivity), Nat.cast_add_one, div_pow, one_pow]
  refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), .id _, hσ, hLp, hni, fun h ↦ ?_⟩
  rw [condExp_of_not_integrable hni] at h
  have hc : eLpNorm (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) 2 Measure.count = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ by
      congr 1
      ext x
      rw [Pi.sub_apply, Pi.zero_apply, sub_zero,
        birkhoffAverage_apply_of_comp_eq ℝ (f := (id : ℕ → ℕ))
          (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) rfl (Nat.cast_ne_zero.2 hn)])) h
  have h0 := Measure.ae_count_iff.1 ((eLpNorm_eq_zero_iff (by simp)).1 hc) 0
  norm_num at h0

end Lp

section Level

/-- The maximal ergodic lemma at a level `c` fails for `c = -2`: the identity map of a point of
mass `1` and the function `-1`. -/
example : ¬ (ENNReal.ofReal (-2) * Measure.dirac ()
      {x | ∃ n, (-2 : ℝ) < birkhoffAverage ℝ id (fun _ : Unit ↦ (-1 : ℝ)) (n + 1) x} +
      ∫⁻ _ in {x | ∃ n, (-2 : ℝ) < birkhoffAverage ℝ id (fun _ : Unit ↦ (-1 : ℝ)) (n + 1) x},
        ENNReal.ofReal (-(-1 : ℝ)) ∂Measure.dirac () ≤
    ∫⁻ _ in {x | ∃ n, (-2 : ℝ) < birkhoffAverage ℝ id (fun _ : Unit ↦ (-1 : ℝ)) (n + 1) x},
      ENNReal.ofReal (-1 : ℝ) ∂Measure.dirac ()) := by
  have hA : {x : Unit | ∃ n, (-2 : ℝ) <
      birkhoffAverage ℝ id (fun _ : Unit ↦ (-1 : ℝ)) (n + 1) x} = univ :=
    eq_univ_of_forall fun x ↦ ⟨0, by norm_num [birkhoffAverage_one_apply]⟩
  rw [hA]
  simp only [Measure.restrict_univ, lintegral_const, measure_univ, mul_one, neg_neg,
    ENNReal.ofReal_one, ENNReal.ofReal_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
    ENNReal.ofReal_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), zero_add, not_le]
  exact zero_lt_one

end Level
