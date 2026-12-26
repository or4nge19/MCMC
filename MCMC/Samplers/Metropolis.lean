/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import MCMC.ToMathlib.Probability.Distributions.Gaussian.Reversible
public import MCMC.ToMathlib.Probability.Kernel.AcceptReject
public import MCMC.ToMathlib.Probability.Kernel.Disintegration.Basic
public import MCMC.ToMathlib.Probability.Kernel.Proper
public import MCMC.ToMathlib.Probability.Kernel.RandomWalk

/-!
# Metropolis samplers: random walk, preconditioned Crank–Nicolson, Gibbs updates

The first two are instances of `ProbabilityTheory.Kernel.isReversible_acceptReject_min_one_div`:
a proposal reversible for a reference measure `μ`, the acceptance `min 1 (f y / f x)`, and the
target `μ.withDensity f`.

* `isReversible_randomWalkMetropolis`: on a group with a right-invariant reference measure `μ`
  (Lebesgue measure on `ℝⁿ`, not finite; the counting measure on `ℤ`) and increments of any
  symmetric law, for every measurable density `f` finite `μ`-almost everywhere; on `ℝ` with
  Gaussian increments it is an `example`. No integrability of `f` is needed.
* `isReversible_pCN`: on a separable Banach space with a centered Gaussian reference `μ₀`, the
  proposal `cos θ • x + sin θ • W`, `W ∼ μ₀`, and the acceptance `min 1 (exp (Φ x - Φ y))` for the
  target `μ₀.withDensity (exp (-Φ))`, for every measurable potential `Φ`.
* `Kernel.mhAcceptance_id_prod_comap_fst_ae_eq_one`: the Gibbs update of one coordinate of a
  σ-finite measure on a product is a Metropolis–Hastings step of acceptance `1`, an instance of
  `ProbabilityTheory.Kernel.mhAcceptance_ae_eq_one`.

## References

* M. Hairer, A. M. Stuart, S. J. Vollmer, *Spectral gaps for a Metropolis–Hastings algorithm in
  infinite dimensions*, Ann. Appl. Probab. 24 (2014); arXiv:1112.1392 (the pCN algorithm).
* C. P. Robert, G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer (2004), §7.5,
  Algorithm [A.29] (p. 288); Theorem 10.13 (p. 381): Gibbs sampling as Metropolis–Hastings steps
  of acceptance `1`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021), Lemma 34.28
  (time reversal, Doob): Brownian motion started from Lebesgue measure.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section RandomWalk

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]

/-- **Random-walk Metropolis** is reversible: on a group with an s-finite right-invariant
reference measure `μ` and increments of a symmetric law `ν`, the kernel with acceptance
`min 1 (f y / f x)` is reversible for `μ.withDensity f`, for every measurable `f` finite
`μ`-almost everywhere. -/
theorem isReversible_randomWalkMetropolis {μ ν : Measure G} [SFinite μ] [SFinite ν]
    [μ.IsAddRightInvariant] (hν : ν.map Neg.neg = ν) {f : G → ℝ≥0∞} (hf : Measurable f)
    (hf_top : ∀ᵐ x ∂μ, f x ≠ ∞) :
    (Kernel.acceptReject ((Kernel.id ×ₖ Kernel.const G ν).map fun p : G × G ↦ p.1 + p.2)
      fun x y ↦ min 1 (f y / f x)).IsReversible (μ.withDensity f) :=
  Kernel.isReversible_acceptReject_min_one_div (Kernel.isReversible_map_add_of_map_neg hν) hf
    hf_top

end RandomWalk

/-- Random-walk Metropolis on `ℝ` with increments `N(0, v)` is reversible for
`volume.withDensity f`, for every measurable `f` finite almost everywhere. -/
example (v : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hf_top : ∀ᵐ x, f x ≠ ∞) :
    (Kernel.acceptReject ((Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map
      fun p : ℝ × ℝ ↦ p.1 + p.2) fun x y ↦ min 1 (f y / f x)).IsReversible (volume.withDensity f) :=
  isReversible_randomWalkMetropolis (by simpa using gaussianReal_map_neg (μ := 0) (v := v)) hf
    hf_top

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

/-- **The preconditioned Crank–Nicolson sampler is reversible** for `μ₀.withDensity (exp (-Φ))`,
for every centered Gaussian `μ₀`, every angle `θ` and every measurable potential `Φ`. -/
theorem isReversible_pCN {μ₀ : Measure E} [IsGaussian μ₀] (hμ₀ : μ₀[id] = 0) (θ : ℝ) {Φ : E → ℝ}
    (hΦ : Measurable Φ) :
    (Kernel.acceptReject ((Kernel.id ×ₖ Kernel.const E μ₀).map
      fun p : E × E ↦ Real.cos θ • p.1 + Real.sin θ • p.2)
        fun x y ↦ min 1 (ENNReal.ofReal (Real.exp (Φ x - Φ y)))).IsReversible
      (μ₀.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) := by
  have hacc : (fun x y ↦ min 1 (ENNReal.ofReal (Real.exp (Φ x - Φ y)))) =
      fun x y ↦ min 1 (ENNReal.ofReal (Real.exp (-Φ y)) / ENNReal.ofReal (Real.exp (-Φ x))) := by
    funext x y
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub, neg_sub_neg]
  rw [hacc]
  exact Kernel.isReversible_acceptReject_min_one_div (isReversible_map_cos_smul_add_sin_smul hμ₀ θ)
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-! ### Gibbs updates are Metropolis–Hastings steps of acceptance `1` -/

namespace Kernel

section Gibbs

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- **A Gibbs update is a Metropolis–Hastings step that is always accepted**: for a σ-finite `ρ`
on a product and a conditional kernel `ρCond` of `ρ`, the Metropolis–Hastings acceptance
of the update of the second coordinate is `1`, almost everywhere for the proposed flow. -/
theorem mhAcceptance_id_prod_comap_fst_ae_eq_one {ρ : Measure (α × β)} {ρCond : Kernel α β}
    [SigmaFinite ρ] [ρ.IsCondKernel ρCond] :
    Function.uncurry (ρ.mhAcceptance ((Kernel.id ×ₖ ρCond).comap Prod.fst measurable_fst))
      =ᵐ[ρ ⊗ₘ (Kernel.id ×ₖ ρCond).comap Prod.fst measurable_fst] fun _ ↦ 1 := by
  by_cases hρ : ρ = 0
  · subst hρ
    rw [Filter.EventuallyEq, Measure.compProd_zero_left, ae_zero]
    exact Filter.eventually_bot
  have := Measure.IsCondKernel.isSFiniteKernel ρ ρCond hρ
  have := Measure.sigmaFinite_fst_compProd (μ := ρ)
    (κ := (Kernel.id ×ₖ ρCond).comap Prod.fst measurable_fst) (by
      filter_upwards [Measure.IsCondKernel.ae_apply_univ_ne_top (ρCond := ρCond)] with p hp
      rwa [id_prod_comap_fst_apply, Measure.map_apply measurable_prodMk_left .univ,
        Set.preimage_univ])
  exact mhAcceptance_ae_eq_one isReversible_id_prod_comap_fst

/-- The hypotheses of `mhAcceptance_id_prod_comap_fst_ae_eq_one` hold together: for a product
measure `μ.prod ν`, the second coordinate is resampled from `ν`. -/
example {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [IsProbabilityMeasure ν] :
    Function.uncurry ((μ.prod ν).mhAcceptance
        ((Kernel.id ×ₖ Kernel.const α ν).comap Prod.fst measurable_fst))
      =ᵐ[(μ.prod ν) ⊗ₘ (Kernel.id ×ₖ Kernel.const α ν).comap Prod.fst measurable_fst]
        fun _ ↦ 1 := by
  have : (μ.prod ν).IsCondKernel (Kernel.const α ν) :=
    ⟨by rw [Measure.fst_prod, Measure.compProd_const]⟩
  exact mhAcceptance_id_prod_comap_fst_ae_eq_one

/-- Without σ-finiteness of `ρ`, `mhAcceptance_id_prod_comap_fst_ae_eq_one` is a statement about
an unspecified value of `rnDeriv`: on `Unit × Unit`, `Kernel.const Unit δ` is a conditional kernel
of `ρ = ∞ • δ`, which is not σ-finite; for the update `κ` of the second coordinate, the proposed
flow `ν = ρ ⊗ₘ κ` is `∞ • δ`, the conclusion is `1 ≤ ν.rnDeriv ν (((), ()), ((), ()))`, and every
positive constant is the density of a Lebesgue decomposition of `ν` with respect to itself. -/
example {ρ : Measure (Unit × Unit)} (hρ : ρ = ∞ • Measure.dirac ((), ()))
    {κ : Kernel (Unit × Unit) (Unit × Unit)}
    (hκ : κ = (Kernel.id ×ₖ Kernel.const Unit (Measure.dirac ())).comap Prod.fst measurable_fst) :
    ρ.IsCondKernel (Kernel.const Unit (Measure.dirac ())) ∧ ¬ SigmaFinite ρ ∧
    (Function.uncurry (ρ.mhAcceptance κ) =ᵐ[ρ ⊗ₘ κ] (fun _ ↦ 1) ↔
      1 ≤ (ρ ⊗ₘ κ).rnDeriv (ρ ⊗ₘ κ) (((), ()), ((), ()))) ∧
    ∀ c : ℝ≥0∞, c ≠ 0 → (0 : Measure ((Unit × Unit) × (Unit × Unit))) ⟂ₘ ρ ⊗ₘ κ ∧
      ρ ⊗ₘ κ = 0 + (ρ ⊗ₘ κ).withDensity fun _ ↦ c := by
  subst hρ hκ
  have hcond : (∞ • Measure.dirac ((), ()) : Measure (Unit × Unit)).IsCondKernel
      (Kernel.const Unit (Measure.dirac ())) := ⟨by
    refine Measure.ext fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    rw [hne.eq_univ, Measure.compProd_apply_univ, Measure.fst_univ]⟩
  have hν : (∞ • Measure.dirac ((), ()) : Measure (Unit × Unit)) ⊗ₘ
      (Kernel.id ×ₖ Kernel.const Unit (Measure.dirac ())).comap Prod.fst measurable_fst =
        ∞ • Measure.dirac (((), ()), ((), ())) := by
    refine Measure.ext fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    rw [hne.eq_univ, Measure.compProd_apply_univ]
    simp
  have hswap : ((∞ • Measure.dirac ((), ()) : Measure (Unit × Unit)) ⊗ₘ
      (Kernel.id ×ₖ Kernel.const Unit (Measure.dirac ())).comap Prod.fst measurable_fst).map
        Prod.swap = (∞ • Measure.dirac ((), ()) : Measure (Unit × Unit)) ⊗ₘ
      (Kernel.id ×ₖ Kernel.const Unit (Measure.dirac ())).comap Prod.fst measurable_fst := by
    rw [hν, Measure.map_smul, Measure.map_dirac' measurable_swap]
    exact measurable_swap.aemeasurable
  refine ⟨hcond, fun h ↦ ?_, ?_, fun c hc ↦ ⟨Measure.MutuallySingular.zero_left, ?_⟩⟩
  · have := Measure.sigmaFinite_iff_measure_singleton_lt_top.1 h ((), ())
    simp at this
  · simp only [Function.uncurry_def, Measure.mhAcceptance]
    rw [hswap, inf_idem, Filter.EventuallyEq, ae_iff_of_countable]
    refine ⟨fun h ↦ min_eq_left_iff.1 (h (((), ()), ((), ())) (by rw [hν]; simp)),
      fun h x _ ↦ ?_⟩
    exact min_eq_left h
  · rw [zero_add, MeasureTheory.withDensity_const, hν, smul_smul, ENNReal.mul_top hc]

end Gibbs

end Kernel

/-! ### The hypotheses of the general theorems hold together

Each `example` below applies a general theorem of
`MCMC/ToMathlib/Probability/Kernel/{Invariance, AcceptReject}.lean` with all its hypotheses met by
the random-walk proposal on `ℝ` and Lebesgue measure, which is σ-finite and not finite. -/

section Examples

variable (v : ℝ≥0) {f : ℝ → ℝ≥0∞}

/-- `isReversible_iff_map_swap_compProd`, in its nontrivial direction, for Lebesgue measure. -/
example : (volume ⊗ₘ (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map
      fun p : ℝ × ℝ ↦ p.1 + p.2).map Prod.swap =
    volume ⊗ₘ (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map fun p : ℝ × ℝ ↦ p.1 + p.2 := by
  have := Measure.sigmaFinite_fst_compProd (μ := volume)
    (κ := (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map fun p : ℝ × ℝ ↦ p.1 + p.2)
    (ae_of_all _ fun _ ↦ measure_ne_top _ _)
  exact Kernel.isReversible_iff_map_swap_compProd.1
    (Kernel.isReversible_map_add_of_map_neg
      (by simpa using gaussianReal_map_neg (μ := 0) (v := v)))

/-- `mhAcceptance_ae_eq_one` for Lebesgue measure: the random-walk proposal is always accepted
when the target is the reference measure. -/
example : Function.uncurry (volume.mhAcceptance ((Kernel.id ×ₖ
      Kernel.const ℝ (gaussianReal 0 v)).map fun p : ℝ × ℝ ↦ p.1 + p.2)) =ᵐ[volume ⊗ₘ
      (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map fun p : ℝ × ℝ ↦ p.1 + p.2]
      fun _ ↦ 1 := by
  have := Measure.sigmaFinite_fst_compProd (μ := volume)
    (κ := (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map fun p : ℝ × ℝ ↦ p.1 + p.2)
    (ae_of_all _ fun _ ↦ measure_ne_top _ _)
  exact Kernel.mhAcceptance_ae_eq_one (Kernel.isReversible_map_add_of_map_neg
    (by simpa using gaussianReal_map_neg (μ := 0) (v := v)))

/-- The accepted-flow criterion, in its nontrivial direction, for random-walk Metropolis. -/
example (hf : Measurable f) (hf_top : ∀ᵐ x, f x ≠ ∞) :
    (((volume.withDensity f) ⊗ₘ (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map
      fun p : ℝ × ℝ ↦ p.1 + p.2).withDensity
        (Function.uncurry fun x y ↦ min 1 (f y / f x))).map Prod.swap =
      ((volume.withDensity f) ⊗ₘ (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map
        fun p : ℝ × ℝ ↦ p.1 + p.2).withDensity (Function.uncurry fun x y ↦ min 1 (f y / f x)) := by
  have := SigmaFinite.withDensity_of_ne_top hf_top
  refine (Kernel.isReversible_acceptReject_iff_map_swap_of_sigmaFinite
    (measurable_const.min ((hf.comp measurable_snd).div (hf.comp measurable_fst)))
    (ae_of_all _ fun x ↦ ?_)).1 (isReversible_randomWalkMetropolis
      (by simpa using gaussianReal_map_neg (μ := 0) (v := v)) hf hf_top)
  exact ((lintegral_mono fun _ ↦ min_le_left _ _).trans_lt (by simp)).ne

/-- Maximality for random-walk Metropolis: its acceptance is at most the Metropolis–Hastings
acceptance, almost everywhere for the proposed flow. -/
example (hf : Measurable f) (hf_top : ∀ᵐ x, f x ≠ ∞) :
    Function.uncurry (fun x y ↦ min 1 (f y / f x)) ≤ᵐ[(volume.withDensity f) ⊗ₘ
      (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map fun p : ℝ × ℝ ↦ p.1 + p.2]
      Function.uncurry ((volume.withDensity f).mhAcceptance
        ((Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map fun p : ℝ × ℝ ↦ p.1 + p.2)) := by
  have := SigmaFinite.withDensity_of_ne_top hf_top
  exact Kernel.ae_le_mhAcceptance_of_isReversible_acceptReject_of_ae_ne_top
    (ae_of_all _ fun _ ↦ measure_ne_top _ _)
    (measurable_const.min ((hf.comp measurable_snd).div (hf.comp measurable_fst)))
    (ae_of_all _ fun _ ↦ min_le_left _ _) (isReversible_randomWalkMetropolis
      (by simpa using gaussianReal_map_neg (μ := 0) (v := v)) hf hf_top)

/-- The Metropolis–Hastings kernel of the random-walk proposal for `volume.withDensity f` is
reversible. -/
example :
    (Kernel.acceptReject ((Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map
      fun p : ℝ × ℝ ↦ p.1 + p.2) ((volume.withDensity f).mhAcceptance
        ((Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map
          fun p : ℝ × ℝ ↦ p.1 + p.2))).IsReversible (volume.withDensity f) :=
  Kernel.isReversible_acceptReject_mhAcceptance

end Examples

end ProbabilityTheory
