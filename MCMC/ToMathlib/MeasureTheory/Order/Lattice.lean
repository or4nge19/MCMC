/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.Order.PartialSups

/-!
# Almost everywhere measurability of partial suprema

Staged for `Mathlib/MeasureTheory/Order/Lattice.lean`: the partial suprema of a sequence of a.e.
measurable functions with values in a lattice with a measurable supremum are a.e. measurable
(`aemeasurable_partialSups`).

Searched on 2026-11-28 (Mathlib `v4.34.1`): `grep -rln "partialSups" Mathlib/MeasureTheory` finds
set semirings, outer measures, vector measures, Prokhorov's theorem and additive contents, with no
measurability statement.
-/

@[expose] public section

open MeasureTheory

/-- The partial suprema of a sequence of a.e. measurable functions are a.e. measurable. -/
theorem aemeasurable_partialSups {α β : Type*} [MeasurableSpace α] [SemilatticeSup β]
    [MeasurableSpace β] [MeasurableSup₂ β] {μ : Measure α} {F : ℕ → α → β}
    (hF : ∀ n, AEMeasurable (F n) μ) (N : ℕ) : AEMeasurable (partialSups F N) μ := by
  induction N with
  | zero => simpa using hF 0
  | succ N ih => exact partialSups_succ F N ▸ ih.sup (hF _)
