/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.Dynamics.BirkhoffSum.Pointwise
public import MCMC.ToMathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-!
# Birkhoff's pointwise ergodic theorem for functions with values in `[0, ∞]`

Let `f` preserve a measure `μ` that is σ-finite on the invariant sets (for instance a finite
measure) and let `φ : α → ℝ≥0∞` be a.e. measurable, with no integrability. For `μ`-almost every
`x` the averages `birkhoffAverage ℝ≥0 f φ n x` tend to `μ⁻[φ | MeasurableSpace.invariants f] x`,
the conditional Lebesgue expectation `MeasureTheory.condLExp` given the invariant σ-algebra, which
may be `∞` (`MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp`).

The proof: when `∫⁻ x, φ x ∂μ < ∞` this is the theorem for the integrable real function
`fun x ↦ (φ x).toReal` (`MeasureTheory.toReal_condLExp`); hence it holds on every invariant set on
which `φ` has a finite integral, applied to the indicator of the set. The sets where
`μ⁻[φ | invariants f] ≤ r`, inside the spanning sets of the trimmed measure, are such sets. Where
`μ⁻[φ | invariants f] = ∞`, the averages of `φ` are above those of the truncations `min φ r`,
whose limits `μ⁻[min φ r | invariants f]` increase to `∞` (`MeasureTheory.condLExp_iSup`).

Source: O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Theorem 25.6, read on the
page (p. 561): there `μ` is the law of a random element, a probability measure, and `f ≥ 0` is
measurable, with no integrability; the limit is a conditional expectation of `f ≥ 0`.

Searched on 2026-12-26 (Mathlib `v4.34.1`): `rg birkhoff` on the pin finds no statement with
`condLExp` or `ℝ≥0∞`. Control: `def birkhoffAverage` in `Average.lean`.
`rg 'birkhoffSum_mono|birkhoffAverage_mono'` finds nothing.
-/

@[expose] public section

open Filter MeasureTheory Set MeasurableSpace
open scoped NNReal ENNReal Topology

/-- The Birkhoff averages are monotone in the function. -/
theorem birkhoffAverage_mono {α R M : Type*} [Semifield R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] [Module R M] [PosSMulMono R M]
    {f : α → α} {φ ψ : α → M} (h : φ ≤ ψ) (n : ℕ) :
    birkhoffAverage R f φ n ≤ birkhoffAverage R f ψ n := fun _ ↦
  smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ h _) (inv_nonneg.2 n.cast_nonneg)

namespace MeasureTheory.MeasurePreserving

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} {φ : α → ℝ≥0∞}

/-- The case of a finite integral, from the theorem for integrable real functions. -/
theorem ae_tendsto_birkhoffAverage_condLExp_of_lintegral_ne_top (hf : MeasurePreserving f μ μ)
    [SigmaFinite (μ.trim (invariants_le f))] (hφ : AEMeasurable φ μ)
    (hint : ∫⁻ x, φ x ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ≥0 f φ n x) atTop
      (𝓝 (μ⁻[φ | invariants f] x)) := by
  have hae : φ =ᵐ[μ] fun x ↦ ((φ x).toNNReal : ℝ≥0∞) :=
    (ae_lt_top' hφ hint).mono fun x hx ↦ (ENNReal.coe_toNNReal hx.ne).symm
  filter_upwards [hf.ae_tendsto_birkhoffAverage_condExp
      (integrable_toReal_of_lintegral_ne_top hφ hint),
    toReal_condLExp (invariants f) hφ hint, condLExp_ne_top hint (mΩ := invariants f),
    ae_all_iff.2 fun n ↦ hf.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ≥0 hae n]
    with x hx hc hne hn
  have h1 := ENNReal.tendsto_ofReal hx
  rw [← hc, ENNReal.ofReal_toReal hne] at h1
  refine h1.congr fun n ↦ ?_
  have e1 := map_birkhoffAverage ℝ≥0 ℝ NNReal.toRealHom f (fun y ↦ (φ y).toNNReal) n x
  have e2 := map_birkhoffAverage ℝ≥0 ℝ≥0 ENNReal.ofNNRealHom f (fun y ↦ (φ y).toNNReal) n x
  rw [hn n]
  exact (congrArg ENNReal.ofReal e1.symm).trans (ENNReal.ofReal_coe_nnreal.trans e2)

/-- On an invariant set on which `φ` has a finite integral, the averages converge almost
everywhere to the conditional Lebesgue expectation. -/
theorem ae_tendsto_birkhoffAverage_condLExp_of_setLIntegral_ne_top
    (hf : MeasurePreserving f μ μ) [SigmaFinite (μ.trim (invariants_le f))]
    (hφ : AEMeasurable φ μ) {s : Set α} (hs : MeasurableSet[invariants f] s)
    (hint : ∫⁻ x in s, φ x ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, x ∈ s → Tendsto (fun n ↦ birkhoffAverage ℝ≥0 f φ n x) atTop
      (𝓝 (μ⁻[φ | invariants f] x)) := by
  filter_upwards [hf.ae_tendsto_birkhoffAverage_condLExp_of_lintegral_ne_top (hφ.indicator hs.1)
      (by rwa [lintegral_indicator hs.1]), condLExp_indicator hs φ] with x hx hc hxs
  rw [hc, indicator_of_mem hxs] at hx
  refine hx.congr fun n ↦ ?_
  rw [birkhoffAverage_indicator_of_preimage_eq ℝ≥0 hs.2, indicator_of_mem hxs]

/-- Where the conditional Lebesgue expectation is finite, the averages converge to it almost
everywhere. -/
theorem ae_tendsto_birkhoffAverage_condLExp_of_condLExp_ne_top (hf : MeasurePreserving f μ μ)
    [SigmaFinite (μ.trim (invariants_le f))] (hφ : AEMeasurable φ μ) :
    ∀ᵐ x ∂μ, μ⁻[φ | invariants f] x ≠ ∞ →
      Tendsto (fun n ↦ birkhoffAverage ℝ≥0 f φ n x) atTop (𝓝 (μ⁻[φ | invariants f] x)) := by
  have hS := measurableSet_spanningSets (μ.trim (invariants_le f))
  have hB : ∀ i r : ℕ, MeasurableSet[invariants f] (spanningSets (μ.trim (invariants_le f)) i ∩
      μ⁻[φ | invariants f] ⁻¹' Iic (r : ℝ≥0∞)) := fun i r ↦
    (hS i).inter (measurable_condLExp _ μ φ measurableSet_Iic)
  have hfin : ∀ i r : ℕ, ∫⁻ x in spanningSets (μ.trim (invariants_le f)) i ∩
      μ⁻[φ | invariants f] ⁻¹' Iic (r : ℝ≥0∞), φ x ∂μ ≠ ∞ := fun i r ↦ by
    rw [← setLIntegral_condLExp (invariants_le f) μ φ (hB i r)]
    refine (setLIntegral_lt_top_of_le_nnreal (ne_top_of_le_ne_top ?_
      (measure_mono inter_subset_left)) ⟨r, fun x hx ↦ by simpa using hx.2⟩).ne
    rw [← trim_measurableSet_eq (invariants_le f) (hS i)]
    exact (measure_spanningSets_lt_top _ i).ne
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun r ↦
    hf.ae_tendsto_birkhoffAverage_condLExp_of_setLIntegral_ne_top hφ (hB i r) (hfin i r)]
    with x hx hne
  obtain ⟨i, hi⟩ := mem_iUnion.1
    ((iUnion_spanningSets (μ.trim (invariants_le f))).symm ▸ mem_univ x)
  obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hne
  exact hx i r ⟨hi, hr.le⟩

/-- Where the conditional Lebesgue expectation is infinite, the averages tend to `∞` almost
everywhere. -/
theorem ae_tendsto_birkhoffAverage_nhds_top_of_condLExp_eq_top (hf : MeasurePreserving f μ μ)
    [SigmaFinite (μ.trim (invariants_le f))] (hφ : AEMeasurable φ μ) :
    ∀ᵐ x ∂μ, μ⁻[φ | invariants f] x = ∞ →
      Tendsto (fun n ↦ birkhoffAverage ℝ≥0 f φ n x) atTop (𝓝 ∞) := by
  have hS := measurableSet_spanningSets (μ.trim (invariants_le f))
  have hfin : ∀ i r : ℕ, ∫⁻ x in spanningSets (μ.trim (invariants_le f)) i,
      min (φ x) (r : ℝ≥0∞) ∂μ ≠ ∞ := fun i r ↦ by
    refine (setLIntegral_lt_top_of_le_nnreal ?_ ⟨r, fun x _ ↦ by simp⟩).ne
    rw [← trim_measurableSet_eq (invariants_le f) (hS i)]
    exact (measure_spanningSets_lt_top _ i).ne
  have hsup : ∀ x, φ x = ⨆ r : ℕ, min (φ x) (r : ℝ≥0∞) := fun x ↦ by
    refine le_antisymm ?_ (iSup_le fun r ↦ min_le_left _ _)
    rcases eq_or_ne (φ x) ∞ with h | h
    · simp [h, ENNReal.iSup_natCast]
    · exact (ENNReal.exists_nat_gt h).elim fun n hn ↦ le_iSup_of_le n (le_min le_rfl hn.le)
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun r : ℕ ↦
      hf.ae_tendsto_birkhoffAverage_condLExp_of_setLIntegral_ne_top
        (hφ.min aemeasurable_const) (hS i) (hfin i r),
    (condLExp_congr_ae (.of_forall hsup)).trans (condLExp_iSup (m := invariants f)
      (fun r : ℕ ↦ hφ.min aemeasurable_const)
      (ae_of_all _ fun x a b hab ↦ min_le_min le_rfl (Nat.cast_le.2 hab)))] with x hx hc htop
  obtain ⟨i, hi⟩ := mem_iUnion.1
    ((iUnion_spanningSets (μ.trim (invariants_le f))).symm ▸ mem_univ x)
  refine ENNReal.tendsto_nhds_top_iff_nat.2 fun c ↦ ?_
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 ((ENNReal.natCast_lt_top c).trans_eq (htop.symm.trans hc))
  exact ((hx i r hi).eventually (lt_mem_nhds hr)).mono fun n hn ↦
    hn.trans_le (birkhoffAverage_mono (fun y ↦ min_le_left _ _) n x)

/-- **Birkhoff's pointwise ergodic theorem for functions with values in `[0, ∞]`** (Kallenberg,
Theorem 25.6, as stated there): for a map `f` preserving a measure that is σ-finite on the
invariant sets and an a.e. measurable `φ` with values in `[0, ∞]`, with no integrability, the
Birkhoff averages of `φ` tend almost everywhere to the conditional Lebesgue expectation of `φ` given
the invariant σ-algebra. -/
theorem ae_tendsto_birkhoffAverage_condLExp (hf : MeasurePreserving f μ μ)
    [SigmaFinite (μ.trim (invariants_le f))] (hφ : AEMeasurable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ≥0 f φ n x) atTop
      (𝓝 (μ⁻[φ | invariants f] x)) := by
  filter_upwards [hf.ae_tendsto_birkhoffAverage_condLExp_of_condLExp_ne_top hφ,
    hf.ae_tendsto_birkhoffAverage_nhds_top_of_condLExp_eq_top hφ] with x h1 h2
  rcases eq_or_ne (μ⁻[φ | invariants f] x) ∞ with h | h
  · rw [h]
    exact h2 h
  · exact h1 h

end MeasureTheory.MeasurePreserving
