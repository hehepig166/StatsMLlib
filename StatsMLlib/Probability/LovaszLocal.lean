/-
Copyright (c) 2026 Zhu Zekai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhu Zekai
-/
import Mathlib.Probability.Independence.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.ENNReal.Real

/-!
# Lovász Local Lemma

This file formalizes the asymmetric Lovász local lemma: bad events on a probability space that
satisfy a dependency-graph hypothesis and a smallness condition can all be avoided with positive
probability.

## Main definitions

* `bset`: the event that none of the bad events indexed by a finset occurs. More definitions
  (`IsDependencyGraph` and the weights) are coming in later items.

## Main results

Coming in later items.

## References

We follow [alonSpencer2016] and [edmondsPaulson2024] for the proof of the Lovász local lemma;
see [erdosLovasz1975] for the original result.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace LovaszLocal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [DecidableEq ι]

/-- For a family of bad events `A : ι → Set Ω` and a finite index set `S`, `bset A S` is the
event that none of the bad events indexed by `S` occurs:
`bset A S = ⋂ j ∈ S, (A j)ᶜ` (with the convention `bset A ∅ = Set.univ`). -/
def bset (A : ι → Set Ω) (S : Finset ι) : Set Ω := ⋂ j ∈ S, (A j)ᶜ

end LovaszLocal
