/-
Copyright (c) 2025 Lua Viana Reis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lua Viana Reis
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Measurability and integrability of Birkhoff sums

Backport of Mathlib's `Mathlib/Dynamics/BirkhoffSum/Integrable.lean` at commit 994fb8edc8
(#34031); delete when the Mathlib pin passes it. Adapted to Mathlib `v4.34.1` (`d13f23b`):
`fun_prop` does not unfold `birkhoffSum`, so the proofs use the finite-sum lemmas.

In this file we prove that Birkhoff sums and Birkhoff averages are (almost everywhere) measurable
or integrable, depending on the properties of the underlying observable and on whether the dynamics
is measure-preserving.
-/

@[expose] public section

open MeasureTheory Measure

variable {α β R : Type*} [MeasurableSpace α] [AddCommMonoid β] {f : α → α} {g : α → β} {n : ℕ}
  {μ : Measure α} [DivisionSemiring R] [Module R β]

section Measurable

variable [MeasurableSpace β] [MeasurableAdd₂ β] [MeasurableConstSMul R β]

@[fun_prop]
lemma measurable_birkhoffSum (hf : Measurable f) (hg : Measurable g) :
    Measurable (birkhoffSum f g n) :=
  Finset.measurable_sum _ fun k _ ↦ hg.comp (hf.iterate k)

@[fun_prop]
lemma measurable_birkhoffAverage (hf : Measurable f) (hg : Measurable g) :
    Measurable (birkhoffAverage R f g n) :=
  (measurable_birkhoffSum hf hg).const_smul _

end Measurable

section AEStronglyMeasurable

variable [TopologicalSpace β] [ContinuousAdd β] [ContinuousConstSMul R β]

@[fun_prop]
lemma aestronglyMeasurable_birkhoffSum (hf : QuasiMeasurePreserving f μ μ)
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (birkhoffSum f g n) μ :=
  Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    hg.comp_quasiMeasurePreserving (hf.iterate k)

@[fun_prop]
lemma aestronglyMeasurable_birkhoffAverage (hf : QuasiMeasurePreserving f μ μ)
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (birkhoffAverage R f g n) μ :=
  (aestronglyMeasurable_birkhoffSum hf hg).const_smul _

end AEStronglyMeasurable

variable {β R : Type*} [NormedAddCommGroup β] [NormedDivisionRing R] [Module R β]
  [IsBoundedSMul R β] {g : α → β}

@[fun_prop]
lemma integrable_birkhoffSum (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    Integrable (birkhoffSum f g n) μ :=
  integrable_finsetSum _ fun _ _ ↦ (hf.iterate _).integrable_comp_of_integrable hg

@[fun_prop]
lemma integrable_birkhoffAverage (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    Integrable (birkhoffAverage R f g n) μ :=
  (integrable_birkhoffSum hf hg).smul ((n : R)⁻¹)
