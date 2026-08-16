/-
Copyright (c) 2026 Zhu Zekai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhu Zekai
-/
import StatsMLlib.Probability.MoserTardos.WitnessTree
import StatsMLlib.Probability.MoserTardos.VariableModel

/-!
# Galton–Watson weight algebra

This file develops the Galton–Watson weight of a witness tree used in the proof of the
Moser–Tardos resampling bound: the per-label LLL multiplier `x'`, the structural vertex fold
`x'Prod`, the branching weight `gwWeight` of (17.3), and the telescope identity collapsing it
to the `x'`-fold (Lemma 17.1), and the finite set `treesFinset i N` of bounded proper
witness trees. It hosts items 50.1–50.3 (the sum bound `gwWeight_sum_le_one` of 50.3
follows in a later item).

## Main definitions

* `x' vbl x i`: the notes' (17.1) multiplier `x i * ∏_{j ∈ Γ(i)} (1 - x j)` — the product
  over the open neighborhood `(overlapGraph vbl).neighborFinset i`.
* `x'Prod vbl x`: the structural fold realizing `∏_{u ∈ V τ} x' ([u])` — a recursion over
  all vertices of the tree.
* `gwWeight vbl x`: the (17.3) branching weight — at each vertex the accepted child labels
  `C_τ(u)` contribute `x j` each (a `List` product, equal to the Finset product by
  `Proper`) and the rejected labels `Γ⁺([u]) \ C_τ(u)` contribute `1 - x j` each (a Finset
  filter). No division anywhere in the definition.
* `IsWitnessTree vbl`: every child label lies in `Γ⁺(parent)` (inclusive — the same-label
  `treeElig` disjunct lands in the `i ∈ insert i …` piece and is harmless for the
  telescope).
* `fintypeProperSizeLE N`: a `Fintype` for the proper witness trees with at most `N`
  vertices — the survey A §3.2 encoding, by induction on `N` (`Fintype.ofInjective`
  into `ι × (Fin n → Option T)`, children padded with `none`).
* `treesFintype i N`: a `Fintype` for `𝒯_i(N)`, the root-label restriction of
  `fintypeProperSizeLE`.
* `treesFinset i N`: the finite set `𝒯_i(N) := {τ // Proper τ ∧ size τ ≤ N ∧
  labelOf τ = i}`.

## Main results

* `gwWeight_telescope`: for a proper witness tree rooted at `i` with `x i ≠ 0` and all
  non-root labels nonzero, `gwWeight vbl x τ = ((1 - x i) / x i) * x'Prod vbl x τ`.

## References

The weight algebra follows the Moser–Tardos notes, §17 ([moserTardos2010]).
-/

set_option autoImplicit false
set_option pp.unicode.fun true

noncomputable section

namespace MoserTardos

universe u

open WitnessTree
open scoped BigOperators

variable {ι κ : Type u}

/-! ## Helper lemmas (instance-free) -/

/-- The root label occurs in `labels`. -/
@[simp]
lemma labelOf_mem_labels (τ : WitnessTree ι) : labelOf τ ∈ labels τ := by
  cases τ with
  | mk a cs => simp [labels]

/-- A child's label occurs in the parent's `labels`. -/
lemma labelOf_mem_labels_of_mem_childrenOf {τ : WitnessTree ι} {c : WitnessTree ι}
    (hc : c ∈ childrenOf τ) : labelOf c ∈ labels τ := by
  cases τ with
  | mk a cs =>
      rw [childrenOf_mk] at hc
      simp only [labels, List.mem_cons]
      exact Or.inr (List.mem_flatMap.mpr ⟨c, hc, labelOf_mem_labels c⟩)

/-- `labels` of a child are contained in the parent's `labels`. -/
lemma labels_subset_of_mem_childrenOf {τ : WitnessTree ι} {c : WitnessTree ι}
    (hc : c ∈ childrenOf τ) : labels c ⊆ labels τ := by
  cases τ with
  | mk a cs =>
      rw [childrenOf_mk] at hc
      intro j hj
      simp only [labels, List.mem_cons]
      exact Or.inr (List.mem_flatMap.mpr ⟨c, hc, hj⟩)

/-- The hypothesis transfer to a child: `hx0` for the parent plus `hxi` (when the
child's label equals the root `i`) yield `x (labelOf c) ≠ 0`. -/
lemma x_labelOf_ne_zero_of_mem_childrenOf {x : ι → ℝ} {i : ι} (hxi : x i ≠ 0)
    {τ : WitnessTree ι} (hx0 : ∀ ⦃j⦄, j ∈ labels τ → j ≠ i → x j ≠ 0)
    {c : WitnessTree ι} (hc : c ∈ childrenOf τ) : x (labelOf c) ≠ 0 := by
  by_cases h : labelOf c = i
  · rwa [h]
  · exact hx0 (labelOf_mem_labels_of_mem_childrenOf hc) h

/-- The `hx0` transfer to a child (with the child's own root excluded instead of `i`). -/
lemma hx0_transfer {x : ι → ℝ} {i : ι} (hxi : x i ≠ 0) {τ : WitnessTree ι}
    (hx0 : ∀ ⦃j⦄, j ∈ labels τ → j ≠ i → x j ≠ 0) {c : WitnessTree ι}
    (hc : c ∈ childrenOf τ) : ∀ ⦃j⦄, j ∈ labels c → j ≠ labelOf c → x j ≠ 0 := by
  intro j hj _hjl
  by_cases hji : j = i
  · subst j
    exact hxi
  · exact hx0 (labels_subset_of_mem_childrenOf hc hj) hji

/-- A child has size at most the size-sum of the children list. -/
lemma size_le_sum_of_mem {cs : List (WitnessTree ι)} {c : WitnessTree ι}
    (hc : c ∈ cs) : size c ≤ (cs.map size).sum := by
  induction cs generalizing c with
  | nil => cases hc
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons] at hc ⊢
    rcases hc with rfl | hc
    · exact Nat.le_add_right _ _
    · exact le_trans (ih hc) (Nat.le_add_left _ _)

/-- Length of a children list is bounded by the size-sum (every size is positive). -/
lemma length_le_sizeSum {cs : List (WitnessTree ι)} :
    cs.length ≤ (cs.map size).sum := by
  simpa [List.length_map] using List.length_le_sum_of_one_le (cs.map size) (by
    intro i hi
    rcases List.mem_map.mp hi with ⟨c, hc, rfl⟩
    exact size_pos c)

variable [DecidableEq ι] [DecidableEq κ] [Fintype ι]

/-! ## The LLL multiplier, the vertex fold, and the branching weight -/

/-- The notes' (17.1) multiplier `x' B := x B · ∏_{C ∈ Γ(B)} (1 - x C)`. -/
def x' (vbl : ι → Finset κ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j)

/-- The structural form of `∏_{u ∈ V τ} x' ([u])`: a fold over all vertices. -/
def x'Prod (vbl : ι → Finset κ) (x : ι → ℝ) : WitnessTree ι → ℝ
  | WitnessTree.mk a cs => x' vbl x a * (cs.map (x'Prod vbl x)).prod

/-- The Galton–Watson weight (17.3): the genuine branching probability of the tree
`τ`. At each vertex the accepted child labels `C_τ(u)` contribute `x B` each and the
rejected labels `Γ⁺([u]) \ C_τ(u)` contribute `(1 - x B)` each. The accepted product is
the **List** product over the children (equal to the Finset product by `Proper`), the
rejected product is a Finset filter — no division anywhere. -/
def gwWeight (vbl : ι → Finset κ) (x : ι → ℝ) : WitnessTree ι → ℝ
  | WitnessTree.mk a cs =>
      (cs.map (fun c => x (labelOf c))).prod *
        (((gammaPlus vbl a).filter (fun j => j ∉ cs.map labelOf)).prod (fun j => 1 - x j)) *
        (cs.map (gwWeight vbl x)).prod

/-- The (17.3) witness condition: every child label lies in `Γ⁺(parent)` (inclusive —
the same-label `treeElig` disjunct lands in the `i ∈ insert i …` piece and is harmless
for the telescope). -/
def IsWitnessTree (vbl : ι → Finset κ) : WitnessTree ι → Prop
  | WitnessTree.mk a cs =>
      (∀ c ∈ cs, labelOf c ∈ gammaPlus vbl a) ∧
        ∀ c ∈ cs, IsWitnessTree vbl c

/-! ## The telescope -/

/-- (17.3)→(17.2): the branching weight telescopes to the `x'`-fold. The
hypotheses are the notes' assumptions: `τ` is proper and a witness tree (`C_τ(u) ⊆
Γ⁺([u])`), `x i ≠ 0` (the division on the RHS), and `x j ≠ 0` for the non-root labels
(the divisions in the inductive cancellation). -/
theorem gwWeight_telescope {vbl : ι → Finset κ} {x : ι → ℝ} {i : ι} (hxi : x i ≠ 0)
    {τ : WitnessTree ι} (hroot : labelOf τ = i) (hprop : Proper τ) (hwit : IsWitnessTree vbl τ)
    (hx0 : ∀ ⦃j⦄, j ∈ labels τ → j ≠ i → x j ≠ 0) :
    gwWeight vbl x τ = ((1 - x i) / x i) * x'Prod vbl x τ := by
  refine WitnessTree.rec
    (motive_1 := fun τ => ∀ ⦃i⦄, x i ≠ 0 → labelOf τ = i → Proper τ →
      IsWitnessTree vbl τ → (∀ ⦃j⦄, j ∈ labels τ → j ≠ i → x j ≠ 0) →
      gwWeight vbl x τ = ((1 - x i) / x i) * x'Prod vbl x τ)
    (motive_2 := fun cs => ∀ c ∈ cs, ∀ ⦃i⦄, x i ≠ 0 → labelOf c = i → Proper c →
      IsWitnessTree vbl c → (∀ ⦃j⦄, j ∈ labels c → j ≠ i → x j ≠ 0) →
      gwWeight vbl x c = ((1 - x i) / x i) * x'Prod vbl x c)
    (fun a cs ih => ?mk) (by intro c hc; cases hc) (fun c cs ihc ihcs => ?cons) τ
    hxi hroot hprop hwit hx0
  · intro i hxi hroot hprop hwit hx0
    have hia : i = a := by simpa using hroot.symm
    subst hia
    rcases (proper_mk i cs).mp hprop with ⟨hcnodup, hcprop⟩
    have hcwit_and : (∀ c ∈ cs, labelOf c ∈ gammaPlus vbl i) ∧
        ∀ c ∈ cs, IsWitnessTree vbl c := by simpa [IsWitnessTree] using hwit
    rcases hcwit_and with ⟨hcwit, hcwit'⟩
    have hxc : ∀ c ∈ cs, x (labelOf c) ≠ 0 := fun c hc =>
      x_labelOf_ne_zero_of_mem_childrenOf hxi hx0 hc
    have ihc : ∀ c ∈ cs, gwWeight vbl x c =
        ((1 - x (labelOf c)) / x (labelOf c)) * x'Prod vbl x c :=
      fun c hc => ih c hc (hxc c hc) rfl (hcprop c hc) (hcwit' c hc)
        (hx0_transfer hxi hx0 hc)
    let rej : ℝ := ((gammaPlus vbl i).filter (fun j => j ∉ cs.map labelOf)).prod
      (fun j => 1 - x j)
    -- Step A: the child products cancel: `∏_c x[c'] · ∏_c gwWeight c =
    -- ∏_c (1 - x[c']) · ∏_c x'Prod c`.
    have hA : (cs.map (fun c => x (labelOf c))).prod *
        (cs.map (gwWeight vbl x)).prod =
        (cs.map (fun c => 1 - x (labelOf c))).prod *
          (cs.map (x'Prod vbl x)).prod := by
      rw [← List.prod_map_mul, ← List.prod_map_mul]
      refine congrArg List.prod (List.map_congr_left ?_)
      intro c hc
      rw [ihc c hc]
      field_simp [hxc c hc]
    -- Step B: `∏_c (1 - x[c']) · rej = (1 - x i) · ∏_{j ∈ Γ(i)} (1 - x j)` via the
    -- filter decomposition of Γ⁺ over the child-label finset.
    have hB : (cs.map (fun c => 1 - x (labelOf c))).prod * rej =
        (1 - x i) * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j) := by
      have hprodC : (cs.map (fun c => 1 - x (labelOf c))).prod =
          ∏ j ∈ (cs.map labelOf).toFinset, (1 - x j) := by
        calc
          (cs.map (fun c => 1 - x (labelOf c))).prod
              = (cs.map (fun c => (fun j => 1 - x j) (labelOf c))).prod := by
                refine congrArg List.prod (List.map_congr_left ?_)
                intro c _hc
                rfl
          _ = ((cs.map labelOf).map (fun j => 1 - x j)).prod := by
            rw [List.map_map]
            rfl
          _ = ∏ j ∈ (cs.map labelOf).toFinset, (1 - x j) :=
            (List.prod_toFinset (fun j => 1 - x j) hcnodup).symm
      have hs : (gammaPlus vbl i).filter (fun j => j ∈ cs.map labelOf) =
          (cs.map labelOf).toFinset := by
        ext j
        constructor
        · intro hj
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2
        · intro hj
          refine Finset.mem_filter.mpr ⟨?_, List.mem_toFinset.mp hj⟩
          rcases List.mem_map.mp (List.mem_toFinset.mp hj) with ⟨c, hc, rfl⟩
          exact hcwit c hc
      have hsplit : (∏ j ∈ (cs.map labelOf).toFinset, (1 - x j)) * rej =
          ∏ j ∈ gammaPlus vbl i, (1 - x j) := by
        rw [← hs]
        rw [← Finset.prod_filter_mul_prod_filter_not (gammaPlus vbl i)
          (fun j => j ∈ cs.map labelOf) (fun j => 1 - x j)]
      have hgamma : ∏ j ∈ gammaPlus vbl i, (1 - x j) =
          (1 - x i) * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j) := by
        unfold gammaPlus
        rw [Finset.prod_insert]
        intro h
        exact ((mem_overlap_neighborFinset vbl).mp h).1 rfl
      calc
        (cs.map (fun c => 1 - x (labelOf c))).prod * rej
            = (∏ j ∈ (cs.map labelOf).toFinset, (1 - x j)) * rej := by rw [hprodC]
        _ = ∏ j ∈ gammaPlus vbl i, (1 - x j) := hsplit
        _ = (1 - x i) * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j) := hgamma
    -- Step C: the RHS unfolds and the `x i` cancels.
    have hC : (1 - x i) * (∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j)) *
        (cs.map (x'Prod vbl x)).prod =
        ((1 - x i) / x i) * x'Prod vbl x (mk i cs) := by
      unfold x'Prod x'
      field_simp [hxi]
    calc
      gwWeight vbl x (mk i cs)
          = (cs.map (fun c => x (labelOf c))).prod * rej *
              (cs.map (gwWeight vbl x)).prod := by rw [gwWeight]
      _ = (cs.map (fun c => 1 - x (labelOf c))).prod * rej *
              (cs.map (x'Prod vbl x)).prod := by
        rw [show (cs.map (fun c => x (labelOf c))).prod * rej *
            (cs.map (gwWeight vbl x)).prod =
            (cs.map (fun c => x (labelOf c))).prod *
            (cs.map (gwWeight vbl x)).prod * rej by ring]
        rw [hA]
        ring
      _ = ((1 - x i) * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j)) *
              (cs.map (x'Prod vbl x)).prod := by
        rw [hB]
      _ = ((1 - x i) / x i) * x'Prod vbl x (mk i cs) := hC
  · intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact ihc
    · exact ihcs c' hc'

/-! ## Fintype of bounded proper trees -/

/-- Proper witness trees with at most `N` vertices form a finite type. The proof is the
survey A §3.2 encoding, by induction on `N`: a tree of size ≤ n + 1 is its root label plus
at most `n` children (each of size ≤ n), encoded into `ι × (Fin n → Option T)` by padding
the children with `none`; injectivity via `List.ext_getElem?'` + `Option.some.inj`. -/
@[implicit_reducible]
def fintypeProperSizeLE (N : ℕ) :
    Fintype {τ : WitnessTree ι // Proper τ ∧ size τ ≤ N} := by
  induction N with
  | zero =>
    exact ⟨∅, by
      rintro ⟨τ, _hτp, hτs⟩
      rcases τ with ⟨_, cs⟩
      simp [size_mk] at hτs⟩
  | succ n ih =>
    classical
    let T := {t : WitnessTree ι // Proper t ∧ t.size ≤ n}
    letI := ih
    let f : {t : WitnessTree ι // Proper t ∧ t.size ≤ n + 1} → ι × (Fin n → Option T) :=
      fun t => by
        rcases t with ⟨τ, ht⟩
        rcases τ with ⟨l, cs⟩
        let childrenT : List T := cs.attach.map (fun c => (⟨c.1, by
          have hle : size (mk l cs) ≤ n + 1 := ht.2
          simp [size_mk] at hle
          exact ⟨((proper_mk l cs).mp ht.1).2 c.1 c.2,
            Nat.le_trans (size_le_sum_of_mem c.2) (by omega)⟩⟩ : T))
        exact (l, fun k =>
          if hk : k.1 < childrenT.length then some (childrenT.get ⟨k.1, hk⟩) else none)
    have hf_injective : Function.Injective f := by
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ h
      rcases t₁ with ⟨l₁, cs₁⟩
      rcases t₂ with ⟨l₂, cs₂⟩
      simp [f] at h
      rcases h with ⟨rfl, hpad⟩
      have hlen₁ : cs₁.length ≤ n := by
        have hle : size (mk l₁ cs₁) ≤ n + 1 := ht₁.2
        simp [size_mk] at hle
        exact le_trans length_le_sizeSum (by omega)
      have hlen₂ : cs₂.length ≤ n := by
        have hle : size (mk l₁ cs₂) ≤ n + 1 := ht₂.2
        simp [size_mk] at hle
        exact le_trans length_le_sizeSum (by omega)
      have hcs : cs₁ = cs₂ := by
        apply List.ext_getElem?'
        intro i hi
        have hi' : i < n := lt_of_lt_of_le hi (max_le hlen₁ hlen₂)
        have e := congrFun hpad ⟨i, hi'⟩
        by_cases hi₁ : i < cs₁.length
        · have hi₂ : i < cs₂.length := by
            by_contra hni
            have : ¬ i < cs₂.length := hni
            simp [hi₁, this] at e
          rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂]
          exact congrArg Option.some (congrArg (fun t : T => t.1) (Option.some.inj (by
            simpa [hi₁, hi₂] using e)))
        · have hi₂ : ¬ i < cs₂.length := by
            by_contra hi₂'
            simp [hi₁, hi₂'] at e
          simp [hi₁, hi₂]
      apply Subtype.ext
      exact congrArg (mk l₁) hcs
    exact Fintype.ofInjective f hf_injective

/-- Fintype of `𝒯_i(N)`: proper witness trees rooted at `i` with at most `N` vertices —
the root-label restriction of `fintypeProperSizeLE` (one `Fintype.ofInjective` step). -/
@[implicit_reducible]
def treesFintype (i : ι) (N : ℕ) :
    Fintype {τ : WitnessTree ι // Proper τ ∧ size τ ≤ N ∧ labelOf τ = i} := by
  classical
  letI : Fintype {τ : WitnessTree ι // Proper τ ∧ size τ ≤ N} := fintypeProperSizeLE N
  let f : {τ : WitnessTree ι // Proper τ ∧ size τ ≤ N ∧ labelOf τ = i} →
      {τ : WitnessTree ι // Proper τ ∧ size τ ≤ N} :=
    fun τ => ⟨τ.1, ⟨τ.2.1, τ.2.2.1⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    simpa using congrArg Subtype.val h
  exact Fintype.ofInjective f hf

/-- The finite set `𝒯_i(N)` of proper witness trees rooted at `i` with at most `N`
vertices. -/
def treesFinset (i : ι) (N : ℕ) : Finset (WitnessTree ι) :=
  (treesFintype i N).elems.map ⟨Subtype.val, Subtype.val_injective⟩

end MoserTardos

end
