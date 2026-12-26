/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.Dynamics.BirkhoffSum.MaximalErgodic
public import MCMC.ToMathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving

/-!
# Birkhoff's pointwise ergodic theorem

Let `f` preserve a measure `μ` and let `φ` be integrable, with values in a real Banach space.

* `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp`: if `μ` is σ-finite on the
  σ-algebra `MeasurableSpace.invariants f` of invariant sets (in particular if `μ` is finite), then
  for `μ`-almost every `x` the averages `birkhoffAverage ℝ f φ n x` tend to
  `μ[φ | MeasurableSpace.invariants f] x`.
* `MeasureTheory.MeasurePreserving.ae_exists_tendsto_birkhoffAverage`: for any measure, the
  averages converge almost everywhere; off countably many invariant sets of finite measure they
  tend to `0`
  (`MeasurePreserving.exists_invariants_measure_lt_top_ae_tendsto_birkhoffAverage_zero`).
* `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_of_setIntegral_eq`, for any measure:
  the averages tend almost everywhere to every integrable invariant `g` that has the integrals of
  `φ` on the invariant sets of finite measure; with `g = 0` this is
  `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_zero`. The one-sided form, for a
  real function, is `MeasureTheory.MeasurePreserving.ae_eventually_birkhoffAverage_lt`.

When `μ` is not σ-finite on the invariant sets, `μ[φ | MeasurableSpace.invariants f]` is `0` by
definition and the first statement can fail although the averages converge: see
`MCMC/ToMathlib/Dynamics/BirkhoffSum/Examples.lean`.

The proof is the one of Yosida and Kakutani. The upper limit of the Birkhoff averages, taken in
`EReal`, is invariant under `f` (`limsup_birkhoffAverage_apply`), so the set where it exceeds
`ε > 0` is an invariant set `D` inside the set where some average exceeds `ε`; the maximal ergodic
lemma on `D` gives `ε * μ D ≤ ∫ x in D, φ x ∂μ`, and `D` has finite measure. This gives the real
case, `MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_of_setIntegral_eq_real`.

For values in a Banach space the theorem with `condExp` follows from the real case by density: it
holds for `s.indicator fun _ ↦ e`, and the functions for which it holds are closed in `L¹` by the
maximal ergodic inequality and the weak `L¹` bound for the conditional expectation
(`MeasureTheory.ofReal_mul_measure_le_norm_condExp_le`). For any measure, the sets where the upper
limit of the averages of `‖φ‖` exceeds `1 / (k + 1)` are invariant and of finite measure; on each
of them the theorem with `condExp` holds for the restricted measure, and off their union the
averages tend to `0`.

Source: O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Theorem 25.6 (ergodic
theorem, Birkhoff) and its proof (Yosida and Kakutani), read from the PDF of the 3rd edition,
pp. 561–562; there `μ` is a probability measure and `φ` is real. U. Krengel, *Ergodic
Theorems*, Theorem 2.3 and the remarks after it, read from the publisher preview of the 1985
edition, §1.2: complex values by real and imaginary parts; if `μ` is σ-finite on the invariant
sets the limit is the conditional expectation on a set that contains every invariant set of
finite measure, and the averages vanish off that set. M. Barthmann and S. Farhangi,
arXiv:2404.05877, Theorem 2.1, read from the ar5iv HTML: for a σ-finite measure-preserving
system and a Banach space `E`, the averages of an `L¹(E)` function converge almost everywhere
in the strong topology; they deduce it from the scalar case and cite Krengel, Theorem 4.2.1,
which was not read. The identification of the limit with `condExp` is not in that statement.

Searched on 2026-12-26 (Mathlib `v4.34.1`): `ls Mathlib/Dynamics/BirkhoffSum` finds
`Average.lean`, `Basic.lean`, `NormedSpace.lean`, `QuasiMeasurePreserving.lean`. Control:
`def birkhoffAverage` is in `Average.lean`; `rg birkhoffAverage` on the pin finds 121 lines.
`rg 'ae_tendsto_birkhoffAverage|birkhoffMax'` on `Mathlib` finds nothing. Mathlib's
`tendsto_birkhoffAverage_apply_sub_birkhoffAverage` compares the averages at `x` and `f x`
when `g (f^[n] x) - g x` is bounded. `limsup_birkhoffAverage_apply` is proved in this file;
`rg limsup_birkhoffAverage` on the pin finds nothing (control:
`birkhoffAverage_apply_sub_birkhoffAverage` in `Average.lean`). Mathlib master has
`Integrable.lean` and `Maximal.lean` (#34031). The pointwise theorem is open PR #42078,
named `ae_tendsTo_birkhoffAverage_condExp`, for a probability measure. Mathlib's name for
this limit is `tendsto`; `tendsTo` on the pin is the Euler-product API in
`NumberTheory/ArithmeticFunction/LFunction.lean`. This file keeps `ae_tendsto_...`.
Outside Mathlib, read on 2026-12-26: `or4nge19/GibbsMeasure`
`Mathlib/Dynamics/Ergodic/{MaximalInequality, Pointwise}.lean` (abelian group actions along
regular Følner sequences, finite measure, real values; a group action is invertible);
`lua-vr/pointwise-birkhoff` `BirkhoffErgodicThm.lean` (real values, probability measure);
`mseri/BET` `BET/Birkhoff.lean` (incomplete: `sorry` in `integral_nonneg`); Mathlib PR
#42078 `Pointwise.lean` (probability, Banach values). Nothing is ported from these files.
-/

@[expose] public section

open Filter MeasureTheory Set MeasurableSpace
open scoped ENNReal Topology

section Limsup

variable {α : Type*} {f : α → α} {g : α → ℝ} {x : α} {a b : ℝ}

theorem frequently_lt_birkhoffAverage_of_frequently_lt_apply (hab : b < a)
    (h : ∃ᶠ n in atTop, a < birkhoffAverage ℝ f g n (f x)) :
    ∃ᶠ n in atTop, b < birkhoffAverage ℝ f g n x := by
  have hev : ∀ᶠ n : ℕ in atTop, b - g x ≤ n * (a - b) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)).eventually_ge_atTop _
  refine (tendsto_add_atTop_nat 1).frequently
    ((h.and_eventually (hev.and (eventually_gt_atTop 0))).mono ?_)
  rintro n ⟨han, hn, hn0⟩
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [birkhoffAverage, smul_eq_mul, lt_inv_mul_iff₀ hn0'] at han
  rw [birkhoffAverage, smul_eq_mul, Nat.cast_add_one, lt_inv_mul_iff₀ (by positivity),
    birkhoffSum_succ_apply']
  nlinarith

theorem frequently_lt_birkhoffAverage_apply_of_frequently_lt (hab : b < a)
    (h : ∃ᶠ n in atTop, a < birkhoffAverage ℝ f g n x) :
    ∃ᶠ n in atTop, b < birkhoffAverage ℝ f g n (f x) := by
  have hev : ∀ᶠ n : ℕ in atTop, g x - a ≤ n * (a - b) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)).eventually_ge_atTop _
  have h' : ∃ᶠ n in atTop, a < birkhoffAverage ℝ f g (n + 1) x :=
    (frequently_map (m := fun n : ℕ ↦ n + 1) (P := fun n ↦ a < birkhoffAverage ℝ f g n x)).1
      (by rw [map_add_atTop_eq_nat 1]; exact h)
  refine (h'.and_eventually (hev.and (eventually_gt_atTop 0))).mono ?_
  rintro n ⟨han, hn, hn0⟩
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [birkhoffAverage, smul_eq_mul, Nat.cast_add_one, lt_inv_mul_iff₀ (by positivity),
    birkhoffSum_succ_apply'] at han
  rw [birkhoffAverage, smul_eq_mul, lt_inv_mul_iff₀ hn0']
  nlinarith

/-- The upper limit of the Birkhoff averages, in `EReal`, is the same at `x` and at `f x`. -/
theorem limsup_birkhoffAverage_apply (f : α → α) (g : α → ℝ) (x : α) :
    limsup (fun n ↦ ((birkhoffAverage ℝ f g n (f x) : ℝ) : EReal)) atTop =
      limsup (fun n ↦ ((birkhoffAverage ℝ f g n x : ℝ) : EReal)) atTop := by
  refine le_antisymm (EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_)
    (EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_)
  · obtain ⟨a, hza, ha⟩ := EReal.lt_iff_exists_real_btwn.1 hz
    exact le_limsup_of_frequently_le ((frequently_lt_birkhoffAverage_of_frequently_lt_apply
      (EReal.coe_lt_coe_iff.1 hza) ((frequently_lt_of_lt_limsup (h := ha)).mono
        fun n hn ↦ EReal.coe_lt_coe_iff.1 hn)).mono fun n hn ↦ (EReal.coe_lt_coe_iff.2 hn).le)
  · obtain ⟨a, hza, ha⟩ := EReal.lt_iff_exists_real_btwn.1 hz
    exact le_limsup_of_frequently_le ((frequently_lt_birkhoffAverage_apply_of_frequently_lt
      (EReal.coe_lt_coe_iff.1 hza) ((frequently_lt_of_lt_limsup (h := ha)).mono
        fun n hn ↦ EReal.coe_lt_coe_iff.1 hn)).mono fun n hn ↦ (EReal.coe_lt_coe_iff.2 hn).le)

/-- The set where the upper limit of the Birkhoff averages exceeds `ε` is invariant. -/
theorem measurableSet_invariants_setOf_lt_limsup_birkhoffAverage [MeasurableSpace α]
    (hf : Measurable f) (hg : Measurable g) (ε : ℝ) :
    MeasurableSet[invariants f]
      {x | (ε : EReal) < limsup (fun n ↦ ((birkhoffAverage ℝ f g n x : ℝ) : EReal)) atTop} :=
  ⟨measurableSet_lt measurable_const (.limsup fun n ↦
    (measurable_birkhoffAverage hf hg (n := n)).coe_real_ereal), by
    ext x; simp only [mem_preimage, mem_ofPred_eq, limsup_birkhoffAverage_apply]⟩

/-- Where the upper limit of the Birkhoff averages exceeds `ε`, some average exceeds `ε`. -/
theorem setOf_lt_limsup_birkhoffAverage_subset (f : α → α) (g : α → ℝ) (ε : ℝ) :
    {x | (ε : EReal) < limsup (fun n ↦ ((birkhoffAverage ℝ f g n x : ℝ) : EReal)) atTop} ⊆
      {x | ∃ n, ε < birkhoffAverage ℝ f g (n + 1) x} := fun x
    (hx : (ε : EReal) < limsup (fun n ↦ ((birkhoffAverage ℝ f g n x : ℝ) : EReal)) atTop) ↦
  ((frequently_lt_of_lt_limsup (h := hx)).and_eventually (eventually_gt_atTop 0)).exists.elim
    fun n hn ↦ ⟨n - 1, by rw [Nat.sub_add_cancel hn.2]; exact EReal.coe_lt_coe_iff.1 hn.1⟩

end Limsup

namespace MeasureTheory.MeasurePreserving

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} {ψ : α → ℝ}

/-- If the integral of a measurable integrable `ψ` is nonpositive on every invariant set of finite
measure, the set where the upper limit of its Birkhoff averages exceeds `ε > 0` is null. -/
theorem measure_lt_limsup_birkhoffAverage_eq_zero (hf : MeasurePreserving f μ μ)
    (hψm : Measurable ψ) (hψ : Integrable ψ μ)
    (h0 : ∀ s, MeasurableSet[invariants f] s → μ s < ∞ → ∫ x in s, ψ x ∂μ ≤ 0) {ε : ℝ}
    (hε : 0 < ε) :
    μ {x | (ε : EReal) < limsup (fun n ↦ ((birkhoffAverage ℝ f ψ n x : ℝ) : EReal)) atTop} = 0 := by
  have hD := measurableSet_invariants_setOf_lt_limsup_birkhoffAverage hf.measurable hψm ε
  have hsub := setOf_lt_limsup_birkhoffAverage_subset f ψ ε
  have hfin := (measure_mono hsub).trans_lt (hf.measure_exists_lt_birkhoffAverage_lt_top hψ hε)
  have h := hf.mul_measureReal_inter_exists_lt_birkhoffAverage_le_setIntegral hψ hε.le hD
  rw [inter_eq_left.2 hsub] at h
  have h' := le_of_mul_le_mul_left ((h.trans (h0 _ hD hfin)).trans_eq (mul_zero ε).symm) hε
  exact (measureReal_eq_zero_iff hfin.ne).1 (le_antisymm h' measureReal_nonneg)

/-- For any measure: if the integral of `ψ` is nonpositive on every invariant set of finite
measure, then almost everywhere the Birkhoff averages of `ψ` are eventually below every
`ε > 0`. -/
theorem ae_eventually_birkhoffAverage_lt (hf : MeasurePreserving f μ μ) (hψ : Integrable ψ μ)
    (h0 : ∀ s, MeasurableSet[invariants f] s → μ s < ∞ → ∫ x in s, ψ x ∂μ ≤ 0) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, birkhoffAverage ℝ f ψ n x < ε := by
  have hae : ψ =ᵐ[μ] hψ.1.mk ψ := hψ.1.ae_eq_mk
  have h0' : ∀ s, MeasurableSet[invariants f] s → μ s < ∞ → ∫ x in s, hψ.1.mk ψ x ∂μ ≤ 0 :=
    fun s hs hμs ↦ (integral_congr_ae (ae_restrict_of_ae hae.symm)).trans_le (h0 s hs hμs)
  have hU : ∀ k : ℕ, ∀ᵐ x ∂μ, ¬ ((1 / ((k : ℝ) + 1) : ℝ) : EReal) <
      limsup (fun n ↦ ((birkhoffAverage ℝ f (hψ.1.mk ψ) n x : ℝ) : EReal)) atTop := fun k ↦
    measure_eq_zero_iff_ae_notMem.1 (hf.measure_lt_limsup_birkhoffAverage_eq_zero
      hψ.1.stronglyMeasurable_mk.measurable (hψ.congr hae) h0' (by positivity))
  have hS : ∀ᵐ x ∂μ, ∀ n, birkhoffAverage ℝ f ψ n x = birkhoffAverage ℝ f (hψ.1.mk ψ) n x :=
    ae_all_iff.2 fun n ↦ hf.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hae n
  filter_upwards [ae_all_iff.2 hU, hS] with x hx hSx ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  simp only [hSx]
  exact (eventually_lt_of_limsup_lt ((not_lt.1 (hx k)).trans_lt
    (EReal.coe_lt_coe_iff.2 hk))).mono fun n hn ↦ EReal.coe_lt_coe_iff.1 hn

/-- For any measure, real functions: the Birkhoff averages of an integrable `φ` tend almost
everywhere to every integrable invariant `g` that has the integrals of `φ` on the invariant sets
of finite measure. This is the real case from which
`MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condExp` is proved; the statement for
functions with values in a Banach space is
`MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_of_setIntegral_eq`. -/
theorem ae_tendsto_birkhoffAverage_of_setIntegral_eq_real {φ g : α → ℝ}
    (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) (hg : Integrable g μ) (hgf : g ∘ f = g)
    (h : ∀ s, MeasurableSet[invariants f] s → μ s < ∞ → ∫ x in s, g x ∂μ = ∫ x in s, φ x ∂μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 (g x)) := by
  have h0 : ∀ s, MeasurableSet[invariants f] s → μ s < ∞ → ∫ x in s, (φ - g) x ∂μ = 0 :=
    fun s hs hμs ↦ by
      simp only [Pi.sub_apply]
      rw [integral_sub hφ.integrableOn hg.integrableOn, h s hs hμs, sub_self]
  filter_upwards [hf.ae_eventually_birkhoffAverage_lt (hφ.sub hg) fun s hs hμs ↦ (h0 s hs hμs).le,
    hf.ae_eventually_birkhoffAverage_lt (hφ.sub hg).neg fun s hs hμs ↦ by
      rw [integral_neg', h0 s hs hμs, neg_zero]] with x hx1 hx2
  have hz : Tendsto (fun n ↦ birkhoffAverage ℝ f (φ - g) n x) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ hx1 a ha⟩
    refine (hx2 (-a) (neg_pos.2 ha)).mono fun n hn ↦ ?_
    rw [birkhoffAverage_neg_apply] at hn
    exact neg_lt_neg_iff.1 hn
  have h' := hz.add_const (g x)
  rw [zero_add] at h'
  refine h'.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  rw [birkhoffAverage_sub_apply, birkhoffAverage_apply_of_comp_eq ℝ hgf (Nat.cast_ne_zero.2 hn),
    sub_add_cancel]

end MeasureTheory.MeasurePreserving

theorem eventually_norm_sub_lt_of_tendsto_of_norm_sub_le {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {a b : ι → E} {L L' : E} {c : ℝ} (hb : Tendsto b l (𝓝 L'))
    (hab : ∀ n, ‖a n - b n‖ ≤ c) (hL : ‖L - L'‖ < c) : ∀ᶠ n in l, ‖a n - L‖ < 3 * c := by
  filter_upwards [hb.eventually (Metric.ball_mem_nhds L' ((norm_nonneg _).trans_lt hL))] with n hn
  have h1 : a n - L = a n - b n + (b n - L') - (L - L') := by abel
  have h2 := norm_sub_le (a n - b n + (b n - L')) (L - L')
  have h3 := norm_add_le (a n - b n) (b n - L')
  have h4 : ‖b n - L'‖ < c := mem_ball_iff_norm.1 hn
  rw [h1]
  linarith [hab n]

namespace MeasureTheory.MeasurePreserving

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {φ ψ : α → E}

/-- If the Birkhoff averages of `ψ` tend almost everywhere to its conditional expectation, the set
where those of `φ` are frequently `3 * c` away from the conditional expectation of `φ` has measure
at most `2 * c⁻¹ * ∫⁻ ‖φ - ψ‖ₑ`. -/
theorem ofReal_mul_measure_frequently_lt_norm_birkhoffAverage_sub_condExp_le
    (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f ψ n x) atTop
      (𝓝 (μ[ψ | invariants f] x))) (c : ℝ) :
    ENNReal.ofReal c * μ {x | ∃ᶠ n in atTop,
        3 * c < ‖birkhoffAverage ℝ f φ n x - μ[φ | invariants f] x‖} ≤
      2 * ∫⁻ x, ‖φ x - ψ x‖ₑ ∂μ := by
  have hsub : ∀ᵐ x ∂μ, x ∈ {x | ∃ᶠ n in atTop,
        3 * c < ‖birkhoffAverage ℝ f φ n x - μ[φ | invariants f] x‖} →
      x ∈ {x | ∃ n, c < ‖birkhoffAverage ℝ f (φ - ψ) n x‖} ∪
        {x | c ≤ ‖μ[φ - ψ | invariants f] x‖} := by
    filter_upwards [h, condExp_sub hφ hψ (invariants f)] with x hx hsx hfreq
    by_contra hcon
    rw [mem_union, not_or] at hcon
    refine hfreq ((eventually_norm_sub_lt_of_tendsto_of_norm_sub_le hx (fun n ↦ ?_)
      ((congrArg norm hsx).symm.trans_lt (not_le.1 hcon.2))).mono fun n hn ↦ not_lt.2 hn.le)
    rw [← birkhoffAverage_sub_apply]
    exact not_lt.1 fun hlt ↦ hcon.1 ⟨n, hlt⟩
  calc ENNReal.ofReal c * μ {x | ∃ᶠ n in atTop,
        3 * c < ‖birkhoffAverage ℝ f φ n x - μ[φ | invariants f] x‖}
      ≤ ENNReal.ofReal c * (μ {x | ∃ n, c < ‖birkhoffAverage ℝ f (φ - ψ) n x‖} +
          μ {x | c ≤ ‖μ[φ - ψ | invariants f] x‖}) :=
        mul_le_mul' le_rfl ((measure_mono_ae hsub).trans (measure_union_le _ _))
    _ = ENNReal.ofReal c * μ {x | ∃ n, c < ‖birkhoffAverage ℝ f (φ - ψ) n x‖} +
          ENNReal.ofReal c * μ {x | c ≤ ‖μ[φ - ψ | invariants f] x‖} := mul_add _ _ _
    _ ≤ ∫⁻ x, ‖(φ - ψ) x‖ₑ ∂μ + ∫⁻ x, ‖(φ - ψ) x‖ₑ ∂μ :=
        add_le_add (hf.ofReal_mul_measure_exists_lt_norm_birkhoffAverage_le ℝ (hφ.sub hψ).1 c)
          (ofReal_mul_measure_le_norm_condExp_le (hφ.sub hψ) c)
    _ = 2 * ∫⁻ x, ‖φ x - ψ x‖ₑ ∂μ := (two_mul _).symm

theorem measure_frequently_lt_norm_birkhoffAverage_sub_condExp_eq_zero
    (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ)
    (happrox : ∀ ε : ℝ≥0∞, 0 < ε → ∃ ψ : α → E, Integrable ψ μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f ψ n x) atTop
        (𝓝 (μ[ψ | invariants f] x))) ∧ ∫⁻ x, ‖φ x - ψ x‖ₑ ∂μ < ε) {c : ℝ} (hc : 0 < c) :
    μ {x | ∃ᶠ n in atTop,
      3 * c < ‖birkhoffAverage ℝ f φ n x - μ[φ | invariants f] x‖} = 0 := by
  refine (mul_eq_zero.1 (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    zero_le)).resolve_left (ENNReal.ofReal_pos.2 hc).ne'
  obtain ⟨ψ, hψ, hP, hlt⟩ := happrox (ε / 2) (ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne'))
  calc ENNReal.ofReal c * μ {x | ∃ᶠ n in atTop,
        3 * c < ‖birkhoffAverage ℝ f φ n x - μ[φ | invariants f] x‖}
      ≤ 2 * ∫⁻ x, ‖φ x - ψ x‖ₑ ∂μ :=
        hf.ofReal_mul_measure_frequently_lt_norm_birkhoffAverage_sub_condExp_le hφ hψ hP c
    _ ≤ 2 * (ε / 2) := mul_le_mul' le_rfl hlt.le
    _ = 0 + ε := by rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, zero_add]

/-- The integrable functions whose Birkhoff averages tend almost everywhere to the conditional
expectation given the invariant σ-algebra are closed under limits in `L¹`. -/
theorem ae_tendsto_birkhoffAverage_condExp_of_forall_exists_lintegral_lt
    (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ)
    (happrox : ∀ ε : ℝ≥0∞, 0 < ε → ∃ ψ : α → E, Integrable ψ μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f ψ n x) atTop
        (𝓝 (μ[ψ | invariants f] x))) ∧ ∫⁻ x, ‖φ x - ψ x‖ₑ ∂μ < ε) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop
      (𝓝 (μ[φ | invariants f] x)) := by
  have hnull : ∀ k : ℕ, ∀ᵐ x ∂μ, ¬ ∃ᶠ n in atTop, 3 * (1 / ((k : ℝ) + 1)) <
      ‖birkhoffAverage ℝ f φ n x - μ[φ | invariants f] x‖ := fun k ↦
    measure_eq_zero_iff_ae_notMem.1
      (hf.measure_frequently_lt_norm_birkhoffAverage_sub_condExp_eq_zero hφ happrox
        (by positivity))
  filter_upwards [ae_all_iff.2 hnull] with x hx
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε three_pos)
  refine (not_frequently.1 (hx k)).mono fun n hn ↦ ?_
  rw [dist_eq_norm]
  linarith [not_lt.1 hn]

/-- **Birkhoff's pointwise ergodic theorem**: for a map `f` preserving a measure `μ` that is
σ-finite on the invariant sets (for instance a finite measure) and an integrable `φ` with values
in a Banach space, the Birkhoff averages of `φ` tend almost everywhere to the conditional
expectation of `φ` given the invariant σ-algebra. -/
theorem ae_tendsto_birkhoffAverage_condExp (hf : MeasurePreserving f μ μ)
    [SigmaFinite (μ.trim (invariants_le f))] (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop
      (𝓝 (μ[φ | invariants f] x)) := by
  refine Integrable.induction (P := fun φ : α → E ↦ ∀ᵐ x ∂μ,
    Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 (μ[φ | invariants f] x)))
    (fun e s hs hμs ↦ ?_) (fun φ₁ φ₂ _ h₁ h₂ hP₁ hP₂ ↦ ?_) ?_ (fun φ₁ φ₂ h12 _ hP ↦ ?_) hφ
  · have hint : Integrable (s.indicator (1 : α → ℝ)) μ :=
      (integrable_indicator_iff hs).2 (integrableOn_const hμs.ne)
    have heq : (s.indicator fun _ ↦ e) =
        ContinuousLinearMap.toSpanSingleton ℝ e ∘ s.indicator (1 : α → ℝ) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    filter_upwards [hf.ae_tendsto_birkhoffAverage_of_setIntegral_eq_real hint integrable_condExp
        (comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable)
        fun t ht _ ↦ setIntegral_condExp (invariants_le f) hint ht,
      (ContinuousLinearMap.toSpanSingleton ℝ e).comp_condExp_comm hint (m := invariants f)]
      with x hx hT
    rw [heq, ← hT]
    exact (((ContinuousLinearMap.toSpanSingleton ℝ e).continuous.tendsto _).comp hx).congr
      fun n ↦ map_birkhoffAverage ℝ ℝ (ContinuousLinearMap.toSpanSingleton ℝ e) f _ n x
  · filter_upwards [hP₁, hP₂, condExp_add h₁ h₂ (invariants f)] with x h1 h2 hadd
    rw [hadd]
    exact (h1.add h2).congr fun n ↦ (birkhoffAverage_add_apply ℝ n x).symm
  · refine isClosed_of_closure_subset fun g hg ↦
      hf.ae_tendsto_birkhoffAverage_condExp_of_forall_exists_lintegral_lt (L1.integrable_coeFn g)
        fun ε hε ↦ ?_
    obtain ⟨g', hg', hlt⟩ := EMetric.mem_closure_iff.1 hg ε hε
    exact ⟨g', L1.integrable_coeFn g', hg', (lintegral_congr fun x ↦
      (edist_eq_enorm_sub _ _).symm).trans_lt ((L1.edist_def g g').symm.trans_lt hlt)⟩
  · filter_upwards [hP, condExp_congr_ae h12 (m := invariants f), ae_all_iff.2 fun n ↦
      hf.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ h12 n] with x hx hc hn
    rw [← hc]
    exact hx.congr hn

/-- Birkhoff's theorem on an invariant set `s` of finite measure, with the conditional expectation
for the restriction of `μ` to `s`. -/
theorem ae_tendsto_birkhoffAverage_condExp_restrict (hf : MeasurePreserving f μ μ) {s : Set α}
    (hs : MeasurableSet[invariants f] s) (hμs : μ s < ∞) (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, x ∈ s → Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop
      (𝓝 ((μ.restrict s)[φ | invariants f] x)) := by
  have hres := hf.restrict_preimage hs.1
  rw [hs.2] at hres
  have : IsFiniteMeasure (μ.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hμs⟩
  exact (ae_restrict_iff' hs.1).1 (hres.ae_tendsto_birkhoffAverage_condExp hφ.restrict)

omit [CompleteSpace E] in
/-- For any measure: off countably many invariant sets of finite measure, the Birkhoff averages
of an integrable function tend to `0`. -/
theorem exists_invariants_measure_lt_top_ae_tendsto_birkhoffAverage_zero
    (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) :
    ∃ D : ℕ → Set α, (∀ k, MeasurableSet[invariants f] (D k)) ∧ (∀ k, μ (D k) < ∞) ∧
      ∀ᵐ x ∂μ, (∀ k, x ∉ D k) → Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 0) := by
  refine ⟨fun k ↦ {x | ((1 / ((k : ℝ) + 1) : ℝ) : EReal) < limsup (fun n ↦
      ((birkhoffAverage ℝ f (fun x ↦ ‖hφ.1.mk φ x‖) n x : ℝ) : EReal)) atTop},
    fun k ↦ measurableSet_invariants_setOf_lt_limsup_birkhoffAverage hf.measurable
      hφ.1.stronglyMeasurable_mk.norm.measurable _,
    fun k ↦ (measure_mono (setOf_lt_limsup_birkhoffAverage_subset f _ _)).trans_lt
      (hf.measure_exists_lt_birkhoffAverage_lt_top (hφ.congr hφ.1.ae_eq_mk).norm
        (by positivity)), ?_⟩
  filter_upwards [ae_all_iff.2 fun n ↦
    hf.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hφ.1.ae_eq_mk n] with x hn hx
  refine squeeze_zero_norm (fun n ↦ (congrArg norm (hn n)).trans_le
      (norm_birkhoffAverage_le ℝ f (hφ.1.mk φ) n x))
    (tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le ?_, fun a ha ↦ ?_⟩)
  · exact mul_nonneg (inv_nonneg.2 n.cast_nonneg) (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
  · obtain ⟨k, hk'⟩ := exists_nat_one_div_lt ha
    exact (eventually_lt_of_limsup_lt ((not_lt.1 (hx k)).trans_lt
      (EReal.coe_lt_coe_iff.2 hk'))).mono fun n hn ↦ EReal.coe_lt_coe_iff.1 hn

/-- **Birkhoff's pointwise ergodic theorem, for any measure**: the Birkhoff averages of an
integrable function with values in a Banach space converge almost everywhere. -/
theorem ae_exists_tendsto_birkhoffAverage (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 l) := by
  obtain ⟨D, hD, hfin, h0⟩ :=
    hf.exists_invariants_measure_lt_top_ae_tendsto_birkhoffAverage_zero hφ
  filter_upwards [h0, ae_all_iff.2 fun k ↦
    hf.ae_tendsto_birkhoffAverage_condExp_restrict (hD k) (hfin k) hφ] with x hx0 hxk
  by_cases hx : ∃ k, x ∈ D k
  · exact hx.elim fun k hk ↦ ⟨_, hxk k hk⟩
  · exact ⟨0, hx0 fun k hk ↦ hx ⟨k, hk⟩⟩

/-- For any measure: if the integral of an integrable `ψ` vanishes on every invariant set of
finite measure, its Birkhoff averages tend to `0` almost everywhere. -/
theorem ae_tendsto_birkhoffAverage_zero (hf : MeasurePreserving f μ μ) (hψ : Integrable ψ μ)
    (h0 : ∀ s, MeasurableSet[invariants f] s → μ s < ∞ → ∫ x in s, ψ x ∂μ = 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f ψ n x) atTop (𝓝 0) := by
  obtain ⟨D, hD, hfin, hz⟩ :=
    hf.exists_invariants_measure_lt_top_ae_tendsto_birkhoffAverage_zero hψ
  have : ∀ k, IsFiniteMeasure (μ.restrict (D k)) := fun k ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin k⟩
  have hc : ∀ k, ∀ᵐ x ∂μ, x ∈ D k → (0 : α → E) x = (μ.restrict (D k))[ψ | invariants f] x :=
    fun k ↦ (ae_restrict_iff' (hD k).1).1 (ae_eq_condExp_of_forall_setIntegral_eq
      (invariants_le f) hψ.restrict (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ by
        rw [Measure.restrict_restrict hs.1, h0 _ (hs.inter (hD k))
          ((measure_mono inter_subset_right).trans_lt (hfin k))]
        simp) stronglyMeasurable_zero.aestronglyMeasurable)
  filter_upwards [hz, ae_all_iff.2 hc, ae_all_iff.2 fun k ↦
    hf.ae_tendsto_birkhoffAverage_condExp_restrict (hD k) (hfin k) hψ] with x hx0 hxc hxk
  by_cases hx : ∃ k, x ∈ D k
  · obtain ⟨k, hk⟩ := hx
    have h1 := hxk k hk
    rw [← hxc k hk] at h1
    exact h1
  · exact hx0 fun k hk ↦ hx ⟨k, hk⟩

/-- For any measure: the Birkhoff averages of an integrable `φ` tend almost everywhere to every
integrable invariant `g` that has the integrals of `φ` on the invariant sets of finite
measure. -/
theorem ae_tendsto_birkhoffAverage_of_setIntegral_eq {g : α → E} (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hg : Integrable g μ) (hgf : g ∘ f = g)
    (h : ∀ s, MeasurableSet[invariants f] s → μ s < ∞ → ∫ x in s, g x ∂μ = ∫ x in s, φ x ∂μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 (g x)) := by
  have h0 : ∀ s, MeasurableSet[invariants f] s → μ s < ∞ → ∫ x in s, (φ - g) x ∂μ = 0 :=
    fun s hs hμs ↦ by
      simp only [Pi.sub_apply]
      rw [integral_sub hφ.integrableOn hg.integrableOn, h s hs hμs, sub_self]
  filter_upwards [hf.ae_tendsto_birkhoffAverage_zero (hφ.sub hg) h0] with x hx
  have h' := hx.add_const (g x)
  rw [zero_add] at h'
  refine h'.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  rw [birkhoffAverage_sub_apply, birkhoffAverage_apply_of_comp_eq ℝ hgf (Nat.cast_ne_zero.2 hn),
    sub_add_cancel]

end MeasureTheory.MeasurePreserving
