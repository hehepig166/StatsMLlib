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

/-- `IsDependencyGraph G A` is the weak dependency-graph hypothesis of the Lovász local lemma:
for every index `i` and every finite set `S` of non-neighbors of `i` with `i ∉ S`, the bad event
`A i` is independent of the event `bset A S` that none of the bad events indexed by `S` occurs. -/
def IsDependencyGraph (G : SimpleGraph ι) (A : ι → Set Ω) : Prop :=
  ∀ i (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ G.Adj i j) → IndepSet (A i) (bset A S) μ

omit [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] in
/-- The bad-event set of the empty index set is the whole space. -/
lemma bset_empty (A : ι → Set Ω) : bset A ∅ = Set.univ := by
  simp [bset]

attribute [simp] bset_empty

omit [MeasurableSpace Ω] [Fintype ι] in
/-- Inserting an index prepends the complement of its bad event: the event that none of the bad
events indexed by `insert r S` occurs is the intersection of `(A r)ᶜ` with `bset A S`. -/
lemma bset_insert (A : ι → Set Ω) (r : ι) (S : Finset ι) :
    bset A (insert r S) = (A r)ᶜ ∩ bset A S := by
  simp [bset]

attribute [simp] bset_insert

omit [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] in
/-- `bset` is antitone in the index set: enlarging the index set shrinks the event that none of
the bad events indexed by `S` occurs. -/
lemma bset_subset_bset_of_subset (A : ι → Set Ω) {S T : Finset ι} (h : S ⊆ T) :
    bset A T ⊆ bset A S := by
  intro ω hω
  simp only [bset, Set.mem_iInter] at hω ⊢
  intro j hj
  exact hω j (h hj)

omit [MeasurableSpace Ω] [Fintype ι] in
/-- Avoiding all bad events indexed by a union is the same as avoiding those indexed by each
part: `bset A (S ∪ T) = bset A S ∩ bset A T`. -/
lemma bset_union (A : ι → Set Ω) {S T : Finset ι} :
    bset A (S ∪ T) = bset A S ∩ bset A T := by
  ext ω
  simp only [bset, Set.mem_iInter, Set.mem_inter_iff]
  constructor <;> intro hω
  · constructor <;> intro j hj
    · exact hω j (Finset.mem_union.mpr (Or.inl hj))
    · exact hω j (Finset.mem_union.mpr (Or.inr hj))
  · intro j hj
    rcases Finset.mem_union.mp hj with hjS | hjT
    · exact hω.1 j hjS
    · exact hω.2 j hjT

attribute [simp] bset_union

omit [MeasurableSpace Ω] [DecidableEq ι] in
/-- the bridge between the Finset-indexed and unbounded forms — `bset` over all
indices is the intersection of all complements. -/
lemma bset_univ_eq_iInter (A : ι → Set Ω) : bset A Finset.univ = ⋂ i, (A i)ᶜ := by
  ext ω
  simp [bset]

attribute [simp] bset_univ_eq_iInter

omit [Fintype ι] [DecidableEq ι] in
/-- If every bad event is measurable, so is every `bset`. -/
lemma measurableSet_bset (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (S : Finset ι) :
    MeasurableSet (bset A S) := by
  simp only [bset]
  exact Finset.measurableSet_biInter S (fun i _ => (hA i).compl)

attribute [measurability] measurableSet_bset

/-- The ENNReal glue: `ofReal (1 - x) = 1 - ofReal x` for `0 ≤ x`. -/
lemma ofReal_one_sub {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (1 - x) = 1 - ENNReal.ofReal x := by
  simpa using (ENNReal.ofReal_sub 1 hx)

omit [Fintype ι] in
/-- Peeling identity: inserting an index into the index set peels off its bad event — the measure
of the event that none of the bad events indexed by `insert r S` occurs equals the measure of
`bset A S` minus the "bad part" `A r ∩ bset A S` (a disjoint splitting, valid since `μ` is a
probability measure). -/
lemma measure_bset_insert (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    {S : Finset ι} {r : ι} :
    μ (bset A (insert r S)) = μ (bset A S) - μ (A r ∩ bset A S) := by
  rw [bset_insert]
  rw [ENNReal.sub_eq_of_eq_add (measure_ne_top μ (A r ∩ bset A S))]
  rw [← measure_inter_add_sdiff (bset A S) (hA r)]
  rw [Set.inter_comm, Set.sdiff_eq, Set.inter_comm]
  ac_rfl

omit [Fintype ι] in
/-- One-step peeling bound: if the "bad part" of the peel is controlled at `(r, S)` via `hP2`,
the measure of `bset A (insert r S)` is at least `ofReal (1 - x r) * μ (bset A S)`. -/
lemma measure_bset_insert_le (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    {x : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x i) {S : Finset ι} {r : ι}
    (hP2 : μ (A r ∩ bset A S) ≤ ENNReal.ofReal (x r) * μ (bset A S)) :
    ENNReal.ofReal (1 - x r) * μ (bset A S) ≤ μ (bset A (insert r S)) := by
  rw [ofReal_one_sub (hx₀ r)]
  rw [ENNReal.sub_mul (fun _ _ => measure_ne_top μ (bset A S))]
  rw [one_mul, measure_bset_insert A hA]
  exact tsub_le_tsub_left hP2 (μ (bset A S))

omit [Fintype ι] in
/-- Product-chain bound — the order-free replacement for the classical chain rule: for disjoint
`N, M`, the product bound at `M` lifts to `N ∪ M`. `hP2` is the P2-invariant at every subset
`U ⊆ M ∪ N` (the shape the strong-induction IH of item 60.1 provides). -/
lemma prob_bset_inter_prod (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    {x : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i < 1)
    {N M : Finset ι} (hNM : Disjoint N M)
    (hP2 : ∀ (U : Finset ι), U ⊆ M ∪ N → ∀ i, i ∈ N → i ∉ U →
      μ (A i ∩ bset A U) ≤ ENNReal.ofReal (x i) * μ (bset A U)) :
    ENNReal.ofReal (∏ j ∈ N, (1 - x j)) * μ (bset A M) ≤ μ (bset A (N ∪ M)) := by
  induction N using Finset.induction with
  | empty =>
      simp
  | insert r N' hr ih =>
      have hpeel : ENNReal.ofReal (1 - x r) * μ (bset A (N' ∪ M)) ≤
          μ (bset A (insert r (N' ∪ M))) := by
        refine measure_bset_insert_le A hA hx₀ ?_
        have hUsub : N' ∪ M ⊆ M ∪ insert r N' := by
          rw [Finset.union_comm]
          exact Finset.union_subset_union_right (Finset.subset_insert r N')
        have hrM : r ∉ M := (Finset.disjoint_left.mp hNM) (Finset.mem_insert_self r N')
        have hrU : r ∉ N' ∪ M := by
          simp [hr, hrM]
        exact hP2 (N' ∪ M) hUsub r (Finset.mem_insert_self r N') hrU
      have hih : ENNReal.ofReal (∏ j ∈ N', (1 - x j)) * μ (bset A M) ≤ μ (bset A (N' ∪ M)) := by
        refine ih (Disjoint.mono_left (Finset.subset_insert r N') hNM) ?_
        intro U hU i hi hiu
        exact hP2 U (hU.trans (Finset.union_subset_union_right (Finset.subset_insert r N'))) i
          (Finset.mem_insert.mpr (Or.inr hi)) hiu
      calc
        ENNReal.ofReal (∏ j ∈ insert r N', (1 - x j)) * μ (bset A M)
            = ENNReal.ofReal ((1 - x r) * ∏ j ∈ N', (1 - x j)) * μ (bset A M) := by
                rw [Finset.prod_insert hr]
        _ = (ENNReal.ofReal (1 - x r) * ENNReal.ofReal (∏ j ∈ N', (1 - x j))) * μ (bset A M) := by
                rw [ENNReal.ofReal_mul (sub_nonneg.mpr (le_of_lt (hx₁ r)))]
        _ = ENNReal.ofReal (1 - x r) * (ENNReal.ofReal (∏ j ∈ N', (1 - x j)) * μ (bset A M)) := by
                rw [mul_assoc]
        _ ≤ ENNReal.ofReal (1 - x r) * μ (bset A (N' ∪ M)) := by
                exact mul_le_mul_right hih (ENNReal.ofReal (1 - x r))
        _ ≤ μ (bset A (insert r (N' ∪ M))) := hpeel
        _ = μ (bset A (insert r N' ∪ M)) := by
                rw [← Finset.insert_union]

end LovaszLocal
