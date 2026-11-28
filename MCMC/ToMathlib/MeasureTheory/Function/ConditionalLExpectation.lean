/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-!
# The conditional Lebesgue expectation of indicators, on restrictions, and of suprema

Staged for `Mathlib/MeasureTheory/Function/ConditionalLExpectation.lean`: the counterparts for
`MeasureTheory.condLExp` (notation `μ⁻[φ | m]`) of `MeasureTheory.condExp_indicator` and
`MeasureTheory.condExp_restrict_ae_eq_restrict`, and the conditional monotone convergence theorem.

* `MeasureTheory.condLExp_indicator`: `μ⁻[s.indicator φ | m] =ᵐ[μ] s.indicator (μ⁻[φ | m])` for
  an `m`-measurable set `s`, with no hypothesis.
* `MeasureTheory.condLExp_restrict_ae_eq_restrict`: on an `m`-measurable set `s`, the conditional
  expectation for `μ.restrict s` is that for `μ`, when `μ` is σ-finite on `m`.
* `MeasureTheory.condLExp_iSup`: `μ⁻[⨆ r, φ r | m] =ᵐ[μ] ⨆ r, μ⁻[φ r | m]` for an almost
  everywhere monotone sequence of a.e. measurable functions, with no hypothesis on `m`.

Searched on 2026-11-28 (Mathlib `v4.34.1`): `grep -rln "condLExp" Mathlib` finds
`MeasureTheory/Function/ConditionalLExpectation.lean` and
`MeasureTheory/Function/ConditionalExpectation/{LebesgueBochner, RadonNikodym}.lean`;
`grep -n "indicator\|restrict\|iSup"` in the three files finds no statement about `condLExp` of an
indicator, for a restricted measure or of a supremum (the hits are in proofs, and
`MeasureTheory.lintegral_enorm_condExp_indicator` is about `condExp`); the countable sum is
`MeasureTheory.condLExp_tsum`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {m m0 : MeasurableSpace α} {μ : Measure α}

/-- The conditional Lebesgue expectation of the indicator of a set of the sub-σ-algebra is the
indicator of the conditional Lebesgue expectation. -/
theorem condLExp_indicator {s : Set α} (hs : MeasurableSet[m] s) (φ : α → ℝ≥0∞) :
    μ⁻[s.indicator φ | m] =ᵐ[μ] s.indicator (μ⁻[φ | m]) := by
  by_cases hm : m ≤ m0
  swap; · simp_rw [condLExp_of_not_le hm, indicator_zero']; rfl
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap; · simp_rw [condLExp_of_not_sigmaFinite hm hσ, indicator_zero']; rfl
  have : SigmaFinite (μ.trim hm) := hσ
  refine (ae_eq_condLExp hm μ _ ((measurable_condLExp m μ φ).indicator hs) fun t ht ↦ ?_).symm
  rw [setLIntegral_indicator (hm s hs), setLIntegral_indicator (hm s hs),
    setLIntegral_condLExp hm μ φ (hs.inter ht)]

/-- The conditional Lebesgue expectation for the restriction of the measure to a set of the
sub-σ-algebra agrees on that set with the conditional Lebesgue expectation for the measure. -/
theorem condLExp_restrict_ae_eq_restrict (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] {s : Set α}
    (hs : MeasurableSet[m] s) (φ : α → ℝ≥0∞) :
    (μ.restrict s)⁻[φ | m] =ᵐ[μ.restrict s] μ⁻[φ | m] := by
  have : SigmaFinite ((μ.restrict s).trim hm) := by rw [← restrict_trim hm _ hs]; infer_instance
  refine (ae_eq_condLExp hm (μ.restrict s) _ (measurable_condLExp m μ φ) fun t ht ↦ ?_).symm
  rw [Measure.restrict_restrict (hm t ht), setLIntegral_condLExp hm μ φ (ht.inter hs)]

/-- **The conditional monotone convergence theorem**: the conditional Lebesgue expectation of the
supremum of an almost everywhere monotone sequence of a.e. measurable functions is the supremum of
their conditional Lebesgue expectations. -/
theorem condLExp_iSup {φ : ℕ → α → ℝ≥0∞} (hφ : ∀ r, AEMeasurable (φ r) μ)
    (hmono : ∀ᵐ x ∂μ, Monotone fun r ↦ φ r x) :
    μ⁻[fun x ↦ ⨆ r, φ r x | m] =ᵐ[μ] fun x ↦ ⨆ r, μ⁻[φ r | m] x := by
  by_cases hm : m ≤ m0
  swap; · simp_rw [condLExp_of_not_le hm]; exact .of_forall fun x ↦ by simp
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap; · simp_rw [condLExp_of_not_sigmaFinite hm hσ]; exact .of_forall fun x ↦ by simp
  have : SigmaFinite (μ.trim hm) := hσ
  have hc : ∀ᵐ x ∂μ, Monotone fun r ↦ μ⁻[φ r | m] x := by
    filter_upwards [ae_all_iff.2 fun r : ℕ ↦ condLExp_mono (mΩ := m)
      (hmono.mono fun x hx ↦ hx (Nat.le_succ r))] with x hx
    exact monotone_nat_of_le_succ hx
  refine (ae_eq_condLExp hm μ _ (.iSup fun r ↦ measurable_condLExp m μ (φ r))
    fun s hs ↦ ?_).symm
  rw [lintegral_iSup' (fun r ↦ (measurable_condLExp' m μ (φ r)).aemeasurable)
      (ae_restrict_of_ae hc), lintegral_iSup' (fun r ↦ (hφ r).restrict) (ae_restrict_of_ae hmono)]
  exact iSup_congr fun r ↦ setLIntegral_condLExp hm μ (φ r) hs

end MeasureTheory
