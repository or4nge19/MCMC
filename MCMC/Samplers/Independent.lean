/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.Probability.Kernel.AcceptReject
public import MCMC.ToMathlib.Probability.Kernel.Doeblin

/-!
# The independent Metropolis–Hastings sampler

The proposal is a fixed law `γ`, the kernel `Kernel.const X γ`; the target is `γ.withDensity w`
and the acceptance is `min 1 (w y / w x)`. The constant kernel is `γ`-reversible, so the sampler
is an instance of `ProbabilityTheory.Kernel.isReversible_acceptReject_min_one_div`. If `w ≤ M`,
the kernel dominates `M⁻¹` times the target from every point, and Doeblin's theorem
(`ProbabilityTheory.Kernel.abs_measureReal_comp_pow_sub_le_of_forall_smul_le`) gives convergence
at rate `(1 - 1/M)ⁿ` from every initial law.

## Main statements

* `inv_smul_withDensity_le_acceptReject_const`: the minorization, for every s-finite `γ`.
* `abs_measureReal_acceptReject_const_pow_sub_le`: `|(Pⁿ ∘ₘ μ)(s) - π(s)| ≤ (1 - 1/M)ⁿ` for
  probability measures `γ`, `π = γ.withDensity w` and `μ`.
* The bound on `w` at every point, not only `γ`-almost everywhere, is needed in both (two
  `example`s): where `w x = ∞` the chain started at `x` does not move. Measurability of `w` is
  needed in both, and each probability measure of the second statement is needed (`example`s).

## References

* C. P. Robert, G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer (2004),
  Theorem 7.8 with (7.8) (pp. 276–277), first half: uniform ergodicity when the density of the
  target with respect to the proposal is bounded by `M`. Their (7.8), `2 (1 - 1/M)ⁿ`, is stated in
  the total variation norm of p. 231, `sup_A |μ₁(A) - μ₂(A)|`; the bound here is half of it in
  that norm, and equals it in the norm `2 sup_A` of the first line of (7.9). Their (7.7) bounds
  `f/g` on the support of `f`, which is `w ≤ M` at every point for `w = f/g` set to `0` off that
  support. The minorization is in their proof (p. 277). The converse half (no geometric
  ergodicity for an unbounded density) is not here.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {X : Type*} {mX : MeasurableSpace X}

/-- **Minorization of the independent Metropolis–Hastings kernel.** If the density `w` of the
target with respect to the proposal law `γ` is at most `M`, the kernel dominates `M⁻¹` times the
target `γ.withDensity w`, from every point. -/
theorem inv_smul_withDensity_le_acceptReject_const {γ : Measure X} [SFinite γ] {w : X → ℝ≥0∞}
    (hw : Measurable w) {M : ℝ≥0∞} (hwM : ∀ x, w x ≤ M) (x : X) :
    M⁻¹ • γ.withDensity w ≤
      acceptReject (Kernel.const X γ) (fun x y ↦ min 1 (w y / w x)) x := by
  have ha : Measurable (Function.uncurry fun x y ↦ min 1 (w y / w x)) :=
    measurable_const.min ((hw.comp measurable_snd).div (hw.comp measurable_fst))
  have hle : ∀ y, M⁻¹ * w y ≤ min 1 (w y / w x) := fun y ↦ le_min
    (by rw [mul_comm]; exact ENNReal.div_le_of_le_mul (by simpa using hwM y))
    (by rw [mul_comm, div_eq_mul_inv]; exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 (hwM x)))
  rw [← MeasureTheory.withDensity_smul _ hw, acceptReject_apply ha x, Kernel.const_apply]
  exact (MeasureTheory.withDensity_mono (ae_of_all _ hle)).trans (Measure.le_add_right le_rfl)

/-- The independent Metropolis–Hastings kernel of a probability proposal is a Markov kernel. -/
theorem isMarkovKernel_acceptReject_const {γ : Measure X} [IsProbabilityMeasure γ]
    {w : X → ℝ≥0∞} (hw : Measurable w) :
    IsMarkovKernel (acceptReject (Kernel.const X γ) fun x y ↦ min 1 (w y / w x)) := by
  have ha : Measurable (Function.uncurry fun x y ↦ min 1 (w y / w x)) :=
    measurable_const.min ((hw.comp measurable_snd).div (hw.comp measurable_fst))
  refine isMarkovKernel_acceptReject_iff.2 fun x ↦ ?_
  rw [Kernel.withDensity_apply' _ ha, Measure.restrict_univ]
  exact (lintegral_mono fun y ↦ min_le_left _ _).trans (by simp)

/-- **The independent Metropolis–Hastings sampler is uniformly ergodic** when the density `w` of
the target with respect to the proposal is bounded by `M`: from every initial law `μ`,
`|(Pⁿ ∘ₘ μ)(s) - π(s)| ≤ (1 - 1/M)ⁿ` for every measurable set `s`. -/
theorem abs_measureReal_acceptReject_const_pow_sub_le {γ : Measure X} [IsProbabilityMeasure γ]
    {w : X → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (γ.withDensity w)] {M : ℝ≥0}
    (hwM : ∀ x, w x ≤ M) {μ : Measure X} [IsProbabilityMeasure μ] (n : ℕ)
    {s : Set X} (hs : MeasurableSet s) :
    |(((acceptReject (Kernel.const X γ) fun x y ↦ min 1 (w y / w x)) ^ n) ∘ₘ μ).real s -
      (γ.withDensity w).real s| ≤ (1 - (M⁻¹ : ℝ≥0)) ^ n := by
  have := isMarkovKernel_acceptReject_const (γ := γ) hw
  have hM : M ≠ 0 := fun h ↦ IsProbabilityMeasure.ne_zero (γ.withDensity w) (by
    rw [show w = 0 from funext fun x ↦ nonpos_iff_eq_zero.1 ((hwM x).trans_eq (by simp [h])),
      MeasureTheory.withDensity_zero])
  have hmin : ∀ x, (M⁻¹ : ℝ≥0) • γ.withDensity w ≤
      acceptReject (Kernel.const X γ) (fun x y ↦ min 1 (w y / w x)) x := fun x ↦
    Measure.le_iff.2 fun t ht ↦ by
      simpa [ENNReal.coe_inv hM] using
        Measure.le_iff.1 (inv_smul_withDensity_le_acceptReject_const hw hwM x) t ht
  exact abs_measureReal_comp_pow_sub_le_of_forall_smul_le hmin
    (isReversible_acceptReject_min_one_div (isReversible_const γ) hw
      (ae_of_all _ fun x ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hwM x))).invariant n hs

/-- The hypotheses hold together: the target is the proposal law, with the bound `2`. -/
example {γ μ : Measure X} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] (n : ℕ) {s : Set X}
    (hs : MeasurableSet s) :
    |(((acceptReject (Kernel.const X γ) fun _ _ ↦ min 1 ((1 : ℝ≥0∞) / 1)) ^ n) ∘ₘ μ).real s -
      (γ.withDensity fun _ ↦ 1).real s| ≤ (1 - ((2 : ℝ≥0)⁻¹ : ℝ≥0)) ^ n := by
  have : IsProbabilityMeasure (γ.withDensity fun _ ↦ 1) := by
    rw [show γ.withDensity (fun _ ↦ 1) = γ from MeasureTheory.withDensity_one]
    infer_instance
  exact abs_measureReal_acceptReject_const_pow_sub_le (w := fun _ ↦ 1) measurable_const
    (fun _ ↦ by norm_num) n hs

/-- The bound on `w` is needed at every point in `inv_smul_withDensity_le_acceptReject_const`, not
only `γ`-almost everywhere: on `Bool` with `γ = δ_false`, `w true = ∞`, `w false = 1` and `M = 1`,
the kernel at `true` is `δ_true`. -/
example : ∃ (γ : Measure Bool) (_ : IsProbabilityMeasure γ) (w : Bool → ℝ≥0∞) (M : ℝ≥0∞),
    Measurable w ∧ (∀ᵐ x ∂γ, w x ≤ M) ∧ ¬ M⁻¹ • γ.withDensity w ≤
      acceptReject (Kernel.const Bool γ) (fun x y ↦ min 1 (w y / w x)) true := by
  refine ⟨Measure.dirac false, inferInstance, fun b ↦ if b then ∞ else 1, 1,
    measurable_of_finite _, ?_, fun h ↦ ?_⟩
  · simp
  · have h1 := h {false}
    rw [acceptReject_apply (measurable_of_finite _)] at h1
    simp at h1

/-- The bound on `w` is needed at every point in `abs_measureReal_acceptReject_const_pow_sub_le`
too: for the same data, the chain started at `true` stays there, and the target `δ_false` gives
`{true}` no mass. -/
example : ∃ (γ : Measure Bool) (_ : IsProbabilityMeasure γ) (w : Bool → ℝ≥0∞) (M : ℝ≥0),
    Measurable w ∧ IsProbabilityMeasure (γ.withDensity w) ∧ (∀ᵐ x ∂γ, w x ≤ M) ∧
      ¬ |(((acceptReject (Kernel.const Bool γ) fun x y ↦ min 1 (w y / w x)) ^ (1 : ℕ)) ∘ₘ
        Measure.dirac true).real {true} - (γ.withDensity w).real {true}| ≤
          (1 - (M⁻¹ : ℝ≥0)) ^ (1 : ℕ) := by
  refine ⟨Measure.dirac false, inferInstance, fun b ↦ if b then ∞ else 1, 1,
    measurable_of_finite _, ⟨?_⟩, by simp, fun h ↦ ?_⟩
  · rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_dirac]
    simp
  · rw [pow_one, Measure.dirac_bind (Kernel.measurable _),
      acceptReject_apply (measurable_of_finite _)] at h
    simp [Measure.real, MeasureTheory.withDensity_apply _ (measurableSet_singleton _)] at h
    exact absurd h (by norm_num)

/-- `[IsProbabilityMeasure μ]` is needed in `abs_measureReal_acceptReject_const_pow_sub_le`: the
initial measure `0`, with every other hypothesis met (`γ` a probability, `w = 1`, `M = 2`). -/
example {γ : Measure X} [IsProbabilityMeasure γ] :
    ¬ |(((acceptReject (Kernel.const X γ) fun x y ↦ min 1 ((fun _ ↦ (1 : ℝ≥0∞)) y /
        (fun _ ↦ (1 : ℝ≥0∞)) x)) ^ (1 : ℕ)) ∘ₘ (0 : Measure X)).real univ -
      (γ.withDensity fun _ ↦ 1).real univ| ≤ (1 - ((2 : ℝ≥0)⁻¹ : ℝ≥0)) ^ 1 := by
  rw [Measure.bind_zero_left, MeasureTheory.withDensity_const, one_smul]
  simp only [Measure.real, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, measure_univ,
    ENNReal.toReal_one, zero_sub, abs_neg, abs_one, pow_one, not_le]
  norm_num

/-- `[IsProbabilityMeasure (γ.withDensity w)]` is needed in
`abs_measureReal_acceptReject_const_pow_sub_le`: `w = 2`, `M = 2`; the kernel is `γ` and the
target `2 • γ`. -/
example {γ μ : Measure X} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] :
    (∀ x, (fun _ : X ↦ (2 : ℝ≥0∞)) x ≤ ((2 : ℝ≥0) : ℝ≥0∞)) ∧
    ¬ |(((acceptReject (Kernel.const X γ) fun x y ↦ min 1 ((fun _ ↦ (2 : ℝ≥0∞)) y /
        (fun _ ↦ (2 : ℝ≥0∞)) x)) ^ (1 : ℕ)) ∘ₘ μ).real univ -
      (γ.withDensity fun _ ↦ 2).real univ| ≤ (1 - ((2 : ℝ≥0)⁻¹ : ℝ≥0)) ^ 1 := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  have := isMarkovKernel_acceptReject_const (γ := γ) (w := fun _ ↦ 2) measurable_const
  rw [pow_one, Measure.real, Measure.bind_apply .univ (Kernel.aemeasurable _)]
  simp only [measure_univ, MeasureTheory.lintegral_const, one_mul]
  simp [Measure.real]
  norm_num

/-- `[IsProbabilityMeasure γ]` is needed in `abs_measureReal_acceptReject_const_pow_sub_le`: on
`Unit`, `γ = 2 • δ`, `w = 1/2` (the target `δ` is a probability), `M = 1`. -/
example : (∀ x : Unit, (fun _ ↦ (2⁻¹ : ℝ≥0∞)) x ≤ ((1 : ℝ≥0) : ℝ≥0∞)) ∧
    IsProbabilityMeasure (((2 : ℝ≥0∞) • Measure.dirac ()).withDensity fun _ : Unit ↦ (2⁻¹ : ℝ≥0∞)) ∧
    ¬ |(((acceptReject (Kernel.const Unit ((2 : ℝ≥0∞) • Measure.dirac ())) fun x y ↦
        min 1 ((fun _ ↦ (2⁻¹ : ℝ≥0∞)) y / (fun _ ↦ (2⁻¹ : ℝ≥0∞)) x)) ^ (1 : ℕ)) ∘ₘ
          Measure.dirac ()).real univ -
      (((2 : ℝ≥0∞) • Measure.dirac ()).withDensity fun _ : Unit ↦ (2⁻¹ : ℝ≥0∞)).real univ| ≤
        (1 - ((1 : ℝ≥0)⁻¹ : ℝ≥0)) ^ 1 := by
  have hT : ((2 : ℝ≥0∞) • Measure.dirac ()).withDensity (fun _ : Unit ↦ (2⁻¹ : ℝ≥0∞)) =
      Measure.dirac () := by
    rw [MeasureTheory.withDensity_const, smul_smul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
  refine ⟨fun _ ↦ by norm_num, by rw [hT]; infer_instance, ?_⟩
  rw [hT, pow_one, Measure.dirac_bind (Kernel.measurable _),
    acceptReject_apply (measurable_const.min (measurable_const.div measurable_const))]
  simp [Measure.real, ENNReal.div_self]
  rw [tsub_eq_zero_of_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)]
  norm_num

end ProbabilityTheory.Kernel

/-! ### Measurability of `w` is needed

On `Pair`, two booleans whose measurable sets are those determined by the first, the density `w`
that is `2` at `⟨false, false⟩` and `1` elsewhere is not measurable, nor is the acceptance
`min 1 (w y / w x)`, so the accept–reject kernel is `Kernel.id`
(`ProbabilityTheory.Kernel.acceptReject_of_not_measurable`): the chain never moves. -/

namespace Counterexample

open ProbabilityTheory ProbabilityTheory.Kernel

/-- Two booleans; the measurable sets are those determined by the first. -/
structure Pair where
  /-- The first coordinate, which generates the σ-algebra. -/
  fst : Bool
  /-- The second coordinate. -/
  snd : Bool

instance : MeasurableSpace Pair := MeasurableSpace.comap Pair.fst inferInstance

/-- The density: `2` at `⟨false, false⟩`, `1` elsewhere. -/
noncomputable def pairW (p : Pair) : ℝ≥0∞ := if p.fst || p.snd then 1 else 2

/-- The map `b ↦ ⟨false, b⟩` is measurable from `Bool` with the trivial σ-algebra: the
σ-algebra of `Pair` does not see the second coordinate. -/
theorem measurable_pair_mk_false : Measurable[⊥] (Pair.mk false) := fun s ⟨t, _, ht⟩ ↦ by
  subst ht
  by_cases h : false ∈ t
  · convert MeasurableSet.univ (m := ⊥)
    ext b
    simpa [Set.preimage] using h
  · have h0 : Pair.mk false ⁻¹' (Pair.fst ⁻¹' t) = ∅ := by
      ext b
      simpa [Set.preimage] using h
    rw [h0]
    exact @MeasurableSet.empty _ ⊥

/-- Every set determined by the first coordinate is measurable. -/
theorem measurableSet_pair_fst_preimage (t : Set Bool) : MeasurableSet (Pair.fst ⁻¹' t) :=
  ⟨t, trivial, rfl⟩

/-- A function on `Pair` that separates `⟨false, false⟩` from `⟨false, true⟩` is not
measurable. -/
theorem not_measurable_pair_of_ne {f : Pair → ℝ≥0∞} (hf : f ⟨false, false⟩ ≠ f ⟨false, true⟩) :
    ¬ Measurable f := fun h ↦ by
  have hm := (h.comp measurable_pair_mk_false) (measurableSet_singleton (f ⟨false, false⟩))
  rcases MeasurableSpace.measurableSet_bot_iff.1 hm with h0 | h0
  · exact (Set.eq_empty_iff_forall_notMem.1 h0) false rfl
  · exact hf ((Set.ext_iff.1 h0 true).2 trivial).symm

/-- The acceptance `min 1 (pairW y / pairW x)` is not measurable. -/
theorem not_measurable_acceptance :
    ¬ Measurable (Function.uncurry fun x y : Pair ↦ min 1 (pairW y / pairW x)) := fun h ↦ by
  have hk : Measurable fun b : Pair ↦ (b, (⟨true, true⟩ : Pair)) :=
    measurable_id.prodMk measurable_const
  refine not_measurable_pair_of_ne (f := fun b ↦ min 1 (pairW ⟨true, true⟩ / pairW b)) ?_
    (h.comp hk)
  simp [pairW]

/-- The accept–reject kernel of the acceptance `min 1 (pairW y / pairW x)` never moves. -/
theorem acceptReject_pair :
    acceptReject (Kernel.const Pair (Measure.dirac ⟨true, true⟩))
      (fun x y ↦ min 1 (pairW y / pairW x)) = Kernel.id :=
  acceptReject_of_not_measurable not_measurable_acceptance

/-- `pairW` is at least `1`. -/
theorem one_le_pairW (p : Pair) : 1 ≤ pairW p := by
  unfold pairW; split_ifs <;> norm_num

/-- `pairW` is at most `2`. -/
theorem pairW_le_two (p : Pair) : pairW p ≤ (2 : ℝ≥0) := by
  unfold pairW; split_ifs <;> norm_num

/-- Measurability of `w` is needed in `inv_smul_withDensity_le_acceptReject_const`. -/
example : ∃ (X : Type) (_ : MeasurableSpace X) (γ : Measure X) (_ : IsProbabilityMeasure γ)
    (w : X → ℝ≥0∞) (M : ℝ≥0∞), (∀ x, w x ≤ M) ∧ ¬ Measurable w ∧
      ∃ x, ¬ M⁻¹ • γ.withDensity w ≤
        acceptReject (Kernel.const X γ) (fun x y ↦ min 1 (w y / w x)) x := by
  refine ⟨Pair, inferInstance, Measure.dirac ⟨true, true⟩, inferInstance, pairW,
    (2 : ℝ≥0), pairW_le_two, not_measurable_pair_of_ne (by simp [pairW]), ⟨false, true⟩,
    fun h ↦ ?_⟩
  have h1 := Measure.le_iff'.1 h (Pair.fst ⁻¹' {true})
  rw [acceptReject_pair, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_pair_fst_preimage _), Measure.smul_apply,
    withDensity_apply _ (measurableSet_pair_fst_preimage _)] at h1
  have h2 : (1 : ℝ≥0∞) ≤ ∫⁻ p in Pair.fst ⁻¹' {true}, pairW p ∂Measure.dirac ⟨true, true⟩ := by
    refine le_trans ?_ (lintegral_mono one_le_pairW)
    rw [MeasureTheory.setLIntegral_const,
      Measure.dirac_apply' _ (measurableSet_pair_fst_preimage _)]
    simp
  have h3 : (0 : ℝ≥0∞) < ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ •
      ∫⁻ p in Pair.fst ⁻¹' {true}, pairW p ∂Measure.dirac ⟨true, true⟩ := by
    rw [smul_eq_mul]
    exact ENNReal.mul_pos (by simp) (zero_lt_one.trans_le h2).ne'
  simp [Set.indicator] at h1
  exact absurd h1 (by simpa using h3.ne')

/-- Measurability of `w` is needed in `abs_measureReal_acceptReject_const_pow_sub_le`. -/
example : ∃ (X : Type) (_ : MeasurableSpace X) (γ : Measure X) (_ : IsProbabilityMeasure γ)
    (w : X → ℝ≥0∞) (_ : IsProbabilityMeasure (γ.withDensity w)) (M : ℝ≥0) (μ : Measure X)
    (_ : IsProbabilityMeasure μ) (s : Set X), (∀ x, w x ≤ M) ∧ MeasurableSet s ∧
      ¬ Measurable w ∧
      ¬ |(((acceptReject (Kernel.const X γ) fun x y ↦ min 1 (w y / w x)) ^ (1 : ℕ)) ∘ₘ
        μ).real s - (γ.withDensity w).real s| ≤ (1 - (M⁻¹ : ℝ≥0)) ^ 1 := by
  have hg : Measurable fun p : Pair ↦ if p.fst then (1 : ℝ≥0∞) else 2 :=
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ≥0∞) else 2)).comp
      (comap_measurable Pair.fst)
  have hs := measurableSet_pair_fst_preimage {true}
  have hle : ∀ t : Set Pair, MeasurableSet t → (⟨true, true⟩ : Pair) ∈ t →
      (Measure.dirac (⟨true, true⟩ : Pair)).withDensity pairW t = 1 := fun t ht htt ↦ by
    rw [withDensity_apply _ ht]
    refine le_antisymm ((setLIntegral_le_lintegral _ _).trans ?_) ?_
    · refine (lintegral_mono fun p ↦ ?_).trans_eq (lintegral_dirac' _ hg)
      · rcases p with ⟨_ | _, _ | _⟩ <;> simp [pairW]
    · refine le_trans ?_ (lintegral_mono one_le_pairW)
      rw [MeasureTheory.setLIntegral_const, Measure.dirac_apply' _ ht]
      simp [htt]
  have hP : IsProbabilityMeasure ((Measure.dirac (⟨true, true⟩ : Pair)).withDensity pairW) :=
    ⟨hle _ MeasurableSet.univ trivial⟩
  refine ⟨Pair, inferInstance, Measure.dirac ⟨true, true⟩, inferInstance, pairW, hP, 2,
    Measure.dirac ⟨false, true⟩, inferInstance, Pair.fst ⁻¹' {true}, pairW_le_two, hs,
    not_measurable_pair_of_ne (by simp [pairW]), ?_⟩
  rw [pow_one, acceptReject_pair, Measure.id_comp, Measure.real, Measure.real,
    hle _ hs rfl, Measure.dirac_apply' _ hs]
  simp

end Counterexample
