/-
Copyright (c) 2026 Zhu Zekai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhu Zekai
-/
import StatsMLlib.Probability.MoserTardos.WitnessTree
import StatsMLlib.Probability.MoserTardos.GaltonWatson

/-!
# The canonical witness tree and the counting identity

This file defines the canonical form of a witness tree — at every node the children
reordered into the internal order of their label finset, the same order `gwFinsetHeight`
assembles with (60.1) — and proves the counting identity: the number of resamplings of
event `i` equals the sum over the canonical Galton–Watson domain
`gwFinsetHeight vbl i (N - 1)` of the fiber sizes of `t ↦ canon (T ω t)` over
`t < R ω` (the fiber-card form — no injectivity machinery needed).

## Main definitions

* `canon`: the canonical form of a witness tree (only `[DecidableEq ι]`; well-founded
  on `size`).

## Main results

* `labelOf_canon`: the canonical form preserves the root label (unconditional).
* `size_canon`: the canonical form preserves the size on proper trees (`Proper` is
  load-bearing: `canon` drops duplicate-label children).
* `height_le_size_pred`: the height of a tree is bounded by its size minus one.
* `treeAt_isWitnessTree`/`T_isWitnessTree`: the time-labeled witness tree and the
  occurring tree of the execution table satisfy the witness condition.
* `canon_mem_gwFinsetHeight`: the canonical form of a proper witness tree of height at
  most `h` lies in `gwFinsetHeight vbl (labelOf τ) h`.
* `log_eq_some_iff_labelOf_T`: before the stopping time, the log resampled `i` exactly
  when the witness tree is rooted at `i`.
* `countLog_eq_sum_card`: the counting identity (fiber-card form).
-/

set_option autoImplicit false
set_option pp.unicode.fun true

noncomputable section

namespace MoserTardos

universe u v

open WitnessTree
open scoped List
open scoped BigOperators
open MeasureTheory
open scoped ENNReal

/-! ## The canonical form of a witness tree -/

/-- The canonical form of a witness tree: at every node the children are reordered into
the internal order of their label finset, each child replaced by its own canonical form;
the duplicate-label fallback `getD (mk x.1 [])` is unreachable on proper trees.
Well-founded on `size`. -/
noncomputable def canon {ι : Type u} [DecidableEq ι] : WitnessTree ι → WitnessTree ι
  | WitnessTree.mk a cs =>
      WitnessTree.mk a
        (((cs.map labelOf).toFinset).attach.toList.map
          (fun x =>
            canon ((cs.find? (fun c => labelOf c = x.1)).getD (WitnessTree.mk x.1 []))))
termination_by τ => size τ
decreasing_by
  simp_wf
  have hle :
      size ((cs.find? (fun c => labelOf c = x.1)).getD (WitnessTree.mk x.1 [])) ≤
        (cs.map size).sum := by
    cases hf : cs.find? (fun c => labelOf c = x.1) with
    | none =>
        simp
        rcases List.mem_map.mp (List.mem_toFinset.mp x.2) with ⟨c, hc, _⟩
        exact le_trans (Nat.succ_le_of_lt (size_pos c)) (size_le_sum_of_mem hc)
    | some c =>
        simp
        exact size_le_sum_of_mem (List.mem_of_find?_eq_some hf)
  exact Nat.lt_of_le_of_lt hle (by omega)

/-- On a nodup list of child labels, two members of `cs` with the same label are
equal (the child-label Nodup that `Proper` provides). -/
private lemma eq_of_labelOf_eq_of_nodup {ι : Type u} {cs : List (WitnessTree ι)} :
    (cs.map labelOf).Nodup → ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, labelOf c₁ = labelOf c₂ →
      c₁ = c₂ := by
  intro h
  induction cs with
  | nil => intro c₁ hc₁; cases hc₁
  | cons c cs ih =>
      intro c₁ hc₁ c₂ hc₂ hlab
      rw [List.mem_cons] at hc₁ hc₂
      rcases hc₁ with rfl | hc₁ <;> rcases hc₂ with rfl | hc₂
      · rfl
      · have hnot : labelOf c₁ ∉ cs.map labelOf := (List.nodup_cons.mp (by simpa using h)).1
        exact (hnot (by rw [hlab]; exact List.mem_map_of_mem hc₂)).elim
      · have hnot : labelOf c₂ ∉ cs.map labelOf := (List.nodup_cons.mp (by simpa using h)).1
        exact (hnot (by rw [← hlab]; exact List.mem_map_of_mem hc₁)).elim
      · exact ih ((List.nodup_cons.mp (by simpa using h)).2) c₁ hc₁ c₂ hc₂ hlab

/-- The canonical child selection: each selected child lies in `cs` and carries the
label it was selected for. -/
private lemma canonChild_spec {ι : Type u} [DecidableEq ι] {cs : List (WitnessTree ι)} {B : ι}
    (hB : B ∈ (cs.map labelOf).toFinset) :
    ((cs.find? (fun c => labelOf c = B)).getD (WitnessTree.mk B [])) ∈ cs ∧
      labelOf ((cs.find? (fun c => labelOf c = B)).getD (WitnessTree.mk B [])) = B := by
  have hf : cs.find? (fun c => labelOf c = B) ≠ none := by
    intro hf
    rw [List.find?_eq_none] at hf
    rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨c, hc, hcl⟩
    exact False.elim (by simpa [hcl] using hf c hc)
  cases hfind : cs.find? (fun c => labelOf c = B) with
  | none => exact (hf hfind).elim
  | some c =>
      refine ⟨?_, ?_⟩
      · simpa [hfind] using List.mem_of_find?_eq_some hfind
      · have hcl : labelOf c = B := by simpa using List.find?_some hfind
        simpa [hfind] using hcl

/-- A list of trees whose labels mirror a nodup list is nodup. -/
private lemma nodup_map_of_labelOf_inj {ι : Type u} {α : Type u} {f : α → ι}
    {g : ι → WitnessTree ι} {l : List α}
    (hgl : ∀ x ∈ l, labelOf (g (f x)) = f x) (hfl : (l.map f).Nodup) :
    (l.map (fun x => g (f x))).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (fun y hy => hgl y (by simp [hy])) ((List.nodup_cons.mp hfl).2)⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hxy⟩
      have hx : f x ∉ l.map f := (List.nodup_cons.mp hfl).1
      have hxy' : f x = f y := by
        have h₁ := hgl x (by simp)
        have h₂ := hgl y (by simp [hy])
        rw [← hxy] at h₁
        simpa [h₂] using h₁.symm
      exact hx (by simpa [hxy'] using List.mem_map_of_mem hy)

/-- The canonical children of a proper tree form a permutation of the original
children (the label Nodup makes the label-set selection a bijection). -/
private lemma canonChildren_perm {ι : Type u} [DecidableEq ι] {cs : List (WitnessTree ι)}
    (hnodup : (cs.map labelOf).Nodup) :
    ((cs.map labelOf).toFinset).attach.toList.map
      (fun x => (cs.find? (fun c => labelOf c = x.1)).getD (WitnessTree.mk x.1 [])) ~ cs := by
  let C : Finset ι := (cs.map labelOf).toFinset
  let g : ι → WitnessTree ι :=
    fun B => (cs.find? (fun c => labelOf c = B)).getD (WitnessTree.mk B [])
  have hnod1 : (C.attach.toList.map (fun x => g x.1)).Nodup := by
    apply nodup_map_of_labelOf_inj (f := fun x : {y // y ∈ C} => x.1) (g := g)
    · intro x hx
      exact (canonChild_spec x.2).2
    · exact List.Nodup.map Subtype.coe_injective (Finset.nodup_toList C.attach)
  have htoFinset : (C.attach.toList.map (fun x => g x.1)).toFinset = cs.toFinset := by
    ext a
    rw [List.mem_toFinset, List.mem_toFinset]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨x, hx, ha⟩
      have hs := canonChild_spec x.2
      simpa [g, ha] using hs.1
    · intro ha
      rw [List.mem_map]
      refine ⟨⟨labelOf a, List.mem_toFinset.mpr (List.mem_map_of_mem ha)⟩, ?_, ?_⟩
      · exact Finset.mem_toList.mpr (Finset.mem_attach C
          ⟨labelOf a, List.mem_toFinset.mpr (List.mem_map_of_mem ha)⟩)
      · cases hfind : cs.find? (fun c => labelOf c = labelOf a) with
        | none =>
            rw [List.find?_eq_none] at hfind
            exact False.elim (by simpa using hfind a ha)
        | some c =>
            have hcl : labelOf c = labelOf a := by simpa using List.find?_some hfind
            have hca : c = a := eq_of_labelOf_eq_of_nodup hnodup c
              (List.mem_of_find?_eq_some hfind) a ha hcl
            simp [g, hfind, hca]
  exact List.perm_of_nodup_nodup_toFinset_eq hnod1 (List.Nodup.of_map labelOf hnodup) htoFinset

/-- The canonical form preserves the root label. -/
lemma labelOf_canon {ι : Type u} [DecidableEq ι] (τ : WitnessTree ι) :
    labelOf (canon τ) = labelOf τ := by
  cases τ with
  | mk a cs => rw [canon.eq_1]; rfl

/-- The canonical form preserves the size on proper trees (`Proper` is load-bearing:
canon drops duplicate-label children). -/
lemma size_canon {ι : Type u} [DecidableEq ι] {τ : WitnessTree ι} (hprop : Proper τ) :
    size (canon τ) = size τ := by
  refine WitnessTree.rec
      (motive_1 := fun τ => Proper τ → size (canon τ) = size τ)
      (motive_2 := fun cs => ∀ c ∈ cs, Proper c → size (canon c) = size c)
      ?_ ?_ ?_ τ hprop
  · intro a cs ih hprop
    have hnodup : (cs.map labelOf).Nodup := ((WitnessTree.proper_mk a cs).mp hprop).1
    have hproper : ∀ c ∈ cs, Proper c := ((WitnessTree.proper_mk a cs).mp hprop).2
    have hperm := canonChildren_perm hnodup
    have hsum :
        ((((cs.map labelOf).toFinset).attach.toList.map
          (fun x => canon ((cs.find? (fun c => labelOf c = x.1)).getD
            (WitnessTree.mk x.1 [])))).map size).sum = (cs.map size).sum := by
      have hmap :
          ((((cs.map labelOf).toFinset).attach.toList.map
            (fun x => canon ((cs.find? (fun c => labelOf c = x.1)).getD
              (WitnessTree.mk x.1 [])))).map size) =
          ((((cs.map labelOf).toFinset).attach.toList.map
            (fun x => (cs.find? (fun c => labelOf c = x.1)).getD
              (WitnessTree.mk x.1 []))).map size) := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left ?_
        intro x hx
        have hs := canonChild_spec x.2
        exact ih ((cs.find? (fun c => labelOf c = x.1)).getD (WitnessTree.mk x.1 [])) hs.1
          (hproper ((cs.find? (fun c => labelOf c = x.1)).getD (WitnessTree.mk x.1 [])) hs.1)
      rw [hmap]
      exact List.Perm.sum_eq (List.Perm.map size hperm)
    rw [canon.eq_1]
    rw [WitnessTree.size_mk, WitnessTree.size_mk]
    rw [hsum]
  · intro c hc; cases hc
  · intro c cs ihc ihcs c' hc'
    rw [List.mem_cons] at hc'
    rcases hc' with rfl | hc' <;> [exact ihc; exact ihcs c' hc']

/-- A `foldl max` accumulator is bounded by the accumulator plus the sum. -/
private lemma foldl_max_le_add_sum {α : Type u} {f : α → ℕ} {l : List α} :
    ∀ m : ℕ, (l.map f).foldl max m ≤ m + (l.map f).sum := by
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
      intro m
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      have h₁ := ih (max m (f a))
      have hm : max m (f a) ≤ m + f a :=
        Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
      omega

/-- Pointwise smaller functions give pointwise smaller sums. -/
private lemma sum_le_sum_of_pointwise {α : Type u} {f g : α → ℕ} {l : List α}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : f a ≤ g a := h a (by simp)
      have ih' : (l.map f).sum ≤ (l.map g).sum :=
        ih (fun a' ha' => h a' (List.mem_cons_of_mem a ha'))
      simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add ha ih'

/-- The max of a `foldl max` is bounded by the sum of a pointwise-larger list. -/
private lemma foldl_max_le_sum {α : Type u} {f g : α → ℕ} {l : List α}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).foldl max 0 ≤ (l.map g).sum := by
  have h₁ : (l.map f).foldl max 0 ≤ 0 + (l.map f).sum := foldl_max_le_add_sum (f := f) 0
  have h₂ : (l.map f).sum ≤ (l.map g).sum := sum_le_sum_of_pointwise h
  omega

/-- `sum + 1 ≤` the sum of a pointwise `+1`-larger list. -/
private lemma sum_succ_le_sum {α : Type u} {f g : α → ℕ} {a : α} {l : List α}
    (h : ∀ b ∈ a :: l, f b + 1 ≤ g b) :
    ((a :: l).map f).sum + 1 ≤ ((a :: l).map g).sum := by
  induction l with
  | nil => simpa using h a (by simp)
  | cons b l ih =>
      have ha : f a + 1 ≤ g a := h a (by simp)
      have hb : f b + 1 ≤ g b := h b (by simp)
      have ih' : ((a :: l).map f).sum + 1 ≤ ((a :: l).map g).sum :=
        ih (fun b' hb' => h b' (by
          rcases (List.mem_cons.mp hb') with hEq | hIn
          · simp [hEq]
          · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hIn)))
      simp only [List.map_cons, List.sum_cons] at ih' ⊢
      omega

/-- The foldl-max of a nonempty child list plus one is bounded by the size sum. -/
private lemma foldl_max_succ_le_sum {ι : Type u} {cs : List (WitnessTree ι)} {c : WitnessTree ι}
    (h : ∀ d ∈ c :: cs, height d + 1 ≤ size d) :
    ((c :: cs).map height).foldl max 0 + 1 ≤ ((c :: cs).map size).sum := by
  have hfold : ((c :: cs).map height).foldl max 0 ≤ ((c :: cs).map height).sum :=
    foldl_max_le_sum (f := height) (g := height) (by intro a ha; rfl)
  have hsum : ((c :: cs).map height).sum + 1 ≤ ((c :: cs).map size).sum :=
    sum_succ_le_sum (f := height) (g := size) h
  omega

/-- The `foldl max` accumulator is a lower bound of the fold result. -/
private lemma le_foldl_max {α : Type u} {f : α → ℕ} {l : List α} :
    ∀ m : ℕ, m ≤ (l.map f).foldl max m := by
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
      intro m
      simp only [List.map_cons, List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih (max m (f a)))

/-- Each child's height is bounded by the children-height foldl-max. -/
private lemma height_le_foldl_max {ι : Type u} {cs : List (WitnessTree ι)} {c : WitnessTree ι}
    (hc : c ∈ cs) :
    height c ≤ (cs.map height).foldl max 0 := by
  have h : ∀ m : ℕ, height c ≤ (cs.map height).foldl max m := by
    induction cs with
    | nil => cases hc
    | cons d ds ih =>
        intro m
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · rw [List.map_cons, List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_right _ _) (le_foldl_max (f := height) (max m (height c)))
        · rw [List.map_cons, List.foldl_cons]
          exact ih hc (max m (height d))
  exact h 0

/-- The children-height foldl-max is bounded by the tree height. -/
private lemma foldl_max_height_le {ι : Type u} {a : ι} {cs : List (WitnessTree ι)} :
    (cs.map height).foldl max 0 ≤ height (WitnessTree.mk a cs) := by
  cases cs with
  | nil => simp [height]
  | cons c cs' => simp [height]

/-- The height of a tree is bounded by its size minus one. -/
lemma height_le_size_pred {ι : Type u} (τ : WitnessTree ι) :
    height τ ≤ size τ - 1 := by
  refine WitnessTree.rec
      (motive_1 := fun τ => height τ ≤ size τ - 1)
      (motive_2 := fun cs => ∀ c ∈ cs, height c ≤ size c - 1)
      ?_ ?_ ?_ τ
  · intro a cs ih
    cases cs with
    | nil => simp [height]
    | cons c cs' =>
        have hb : ((c :: cs').map height).foldl max 0 + 1 ≤ ((c :: cs').map size).sum := by
          apply foldl_max_succ_le_sum
          intro d hd
          have hpos : 0 < size d := size_pos d
          have hih := ih d hd
          omega
        simp [height] at hb ⊢
        omega
  · intro c hc; cases hc
  · intro c cs ihc ihcs c' hc'
    rw [List.mem_cons] at hc'
    rcases hc' with rfl | hc' <;> [exact ihc; exact ihcs c' hc']

/-! ## The statement set of the counting identity -/

section CountLogIdentity

variable {ι : Type u} [DecidableEq ι] [Inhabited ι] [Fintype ι]
variable {κ : Type u} [DecidableEq κ]
variable {Ω : κ → Type v}
variable {N : ℕ}
variable (vbl : ι → Finset κ)
variable (A : ι → Set (Π j, Ω j))
variable (pick : {S : Set ι // S.Nonempty} → ι)
variable (hpick : ∀ S, pick S ∈ S.1)

/-! ## Witness condition of the construction -/

/-- Definitional copy of 30.2's `maxOption` (namespace-private). -/
private def mtMaxOption (m o : Option ℕ) : Option ℕ :=
  match m, o with
  | none, o => o
  | m, none => m
  | some a, some b => some (max a b)

omit [Inhabited ι] [Fintype ι] in
/-- The `attachBelow` equation, re-expressed with the local `mtMaxOption` (definitionally
equal to 30.2's private `maxOption`, so `rfl` closes it after the equation-lemma rewrite). -/
private lemma attachBelow_mk_treeElig (a : ℕ × ι) {s : ℕ} {i : ι}
    (cs : List (WitnessTree (ℕ × ι))) :
    WitnessTree.attachBelow (treeElig vbl) (s, i) (WitnessTree.mk a cs) =
      (let d := cs.foldl (fun m c => mtMaxOption m
        ((WitnessTree.deepestEligible (treeElig vbl) (s, i) c).map (· + 1))) none
      match d with
      | none =>
          if treeElig vbl (s, i) a then
            WitnessTree.mk a (cs ++ [WitnessTree.mk (s, i) []])
          else WitnessTree.mk a cs
      | some dd => WitnessTree.mk a (WitnessTree.attachInFirst (treeElig vbl) (s, i) dd cs)) := by
  rw [WitnessTree.attachBelow.eq_1]
  rfl

omit [Inhabited ι] in
/-- Eligibility transport: `treeElig (s,i) (s',i')` implies `i ∈ gammaPlus vbl i'`. -/
private lemma treeElig_gammaPlus {s s' : ℕ} {i i' : ι} (h : treeElig vbl (s, i) (s', i')) :
    i ∈ gammaPlus vbl i' := by
  unfold treeElig at h
  rcases h with rfl | h
  · simp [gammaPlus]
  · by_cases hii : i = i'
    · simp [gammaPlus, hii]
    · have : i ∈ insert i' ((overlapGraph vbl).neighborFinset i') := by
        rw [Finset.mem_insert]
        right
        rw [mem_overlap_neighborFinset]
        exact ⟨by intro h; exact hii h.symm, by simpa [Finset.inter_comm] using h⟩
      simpa [gammaPlus] using this

omit [Inhabited ι] [Fintype ι] in
/-- `attachBelow` preserves the root label (re-derived: 30.3's in-section version is
private). -/
private lemma labelOf_attachBelow_treeElig (p : ℕ × ι) (τ : WitnessTree (ℕ × ι)) :
    WitnessTree.labelOf (WitnessTree.attachBelow (treeElig vbl) p τ) =
      WitnessTree.labelOf τ := by
  rcases WitnessTree.labelAt_attachBelow (elig := treeElig vbl) (i := p) (τ := τ) (p := [])
      (hp := .root) with ⟨hp', h⟩
  simpa using h

omit [Inhabited ι] [Fintype ι] in
/-- The abstract child-label list is unchanged under the `attachInFirst` step. -/
private lemma forgetTime_attachInFirst_map_labelOf {s : ℕ} {i : ι}
    {dd : ℕ} (cs : List (WitnessTree (ℕ × ι))) :
    ((WitnessTree.attachInFirst (treeElig vbl) (s, i) dd cs).map forgetTime).map
        WitnessTree.labelOf = (cs.map forgetTime).map WitnessTree.labelOf := by
  induction cs with
  | nil => simp [WitnessTree.attachInFirst]
  | cons c cs ih =>
      by_cases hd : WitnessTree.deepestEligible (treeElig vbl) (s, i) c = some (dd - 1)
      · simp [WitnessTree.attachInFirst, hd, labelOf_forgetTime, labelOf_attachBelow_treeElig]
      · simp [WitnessTree.attachInFirst, hd, ih, labelOf_forgetTime]

omit [Inhabited ι] in
/-- Recursive witness condition of the `attachInFirst` step at the abstract level: the
kept children are witnesses by hypothesis, the replaced child by the induction hypothesis. -/
private lemma forgetTime_attachInFirst_isWitness {s : ℕ} {i : ι}
    {dd : ℕ} (cs : List (WitnessTree (ℕ × ι)))
    (hih : ∀ c ∈ cs, IsWitnessTree vbl (forgetTime c) →
      IsWitnessTree vbl (forgetTime (WitnessTree.attachBelow (treeElig vbl) (s, i) c)))
    (hwit : ∀ c ∈ cs, IsWitnessTree vbl (forgetTime c)) :
    ∀ c' ∈ (WitnessTree.attachInFirst (treeElig vbl) (s, i) dd cs).map forgetTime,
      IsWitnessTree vbl c' := by
  induction cs with
  | nil => simp [WitnessTree.attachInFirst]
  | cons c cs ih =>
      by_cases hd : WitnessTree.deepestEligible (treeElig vbl) (s, i) c = some (dd - 1)
      · simp only [WitnessTree.attachInFirst, hd, if_true]
        intro c' hc'
        rw [List.mem_map] at hc'; rcases hc' with ⟨d, hdmem, rfl⟩
        rw [List.mem_cons] at hdmem
        rcases hdmem with hEq | hdmem
        · subst d
          exact hih c (by simp) (hwit c (by simp))
        · exact hwit d (by simp [hdmem])
      · simp only [WitnessTree.attachInFirst, hd, if_false]
        intro c' hc'
        rw [List.mem_map] at hc'; rcases hc' with ⟨d, hdmem, rfl⟩
        rw [List.mem_cons] at hdmem
        rcases hdmem with hEq | hdmem
        · subst d
          exact hwit c (by simp)
        · exact ih (fun c₀ hc₀ => hih c₀ (by simp [hc₀]))
            (fun c₀ hc₀ => hwit c₀ (by simp [hc₀])) (forgetTime d)
            (by rw [List.mem_map]; exact ⟨d, hdmem, rfl⟩)

omit [Inhabited ι] in
/-- One insertion step preserves the witness condition: if the `forgetTime`-image of `τ`
is a witness tree, so is that of `attachBelow (treeElig vbl) (s, i) τ`. -/
private theorem forgetTime_attachBelow_isWitness {s : ℕ} {i : ι}
    (τ : WitnessTree (ℕ × ι)) (hτ : IsWitnessTree vbl (forgetTime τ)) :
    IsWitnessTree vbl (forgetTime (WitnessTree.attachBelow (treeElig vbl) (s, i) τ)) := by
  refine WitnessTree.rec
      (motive_1 := fun τ => IsWitnessTree vbl (forgetTime τ) →
        IsWitnessTree vbl (forgetTime (WitnessTree.attachBelow (treeElig vbl) (s, i) τ)))
      (motive_2 := fun cs => ∀ c ∈ cs, IsWitnessTree vbl (forgetTime c) →
        IsWitnessTree vbl (forgetTime (WitnessTree.attachBelow (treeElig vbl) (s, i) c)))
      ?_ ?_ ?_ τ hτ
  · intro a cs ih hτ
    cases hd : cs.foldl (fun m c => mtMaxOption m
        ((WitnessTree.deepestEligible (treeElig vbl) (s, i) c).map (· + 1))) none with
    | none =>
        by_cases ha : treeElig vbl (s, i) a
        · have hτ' : (∀ c ∈ cs.map forgetTime, labelOf c ∈ gammaPlus vbl a.2) ∧
              ∀ c ∈ cs.map forgetTime, IsWitnessTree vbl c := by
            simpa [forgetTime, IsWitnessTree] using hτ
          have hlabels : ∀ c ∈ cs.map forgetTime ++ [WitnessTree.mk i []],
              labelOf c ∈ gammaPlus vbl a.2 := by
            intro c hc
            rw [List.mem_append] at hc
            rcases hc with hc | hc
            · exact hτ'.1 c hc
            · rw [List.mem_singleton] at hc; subst c
              simpa [WitnessTree.labelOf] using treeElig_gammaPlus vbl ha
          have hwits : ∀ c ∈ cs.map forgetTime ++ [WitnessTree.mk i []],
              IsWitnessTree vbl c := by
            intro c hc
            rw [List.mem_append] at hc
            rcases hc with hc | hc
            · exact hτ'.2 c hc
            · rw [List.mem_singleton] at hc; subst c
              simp [IsWitnessTree]
          have hgoal : IsWitnessTree vbl (WitnessTree.mk a.2
              (cs.map forgetTime ++ [WitnessTree.mk i []])) := by
            rw [IsWitnessTree]
            constructor
            · exact hlabels
            · exact hwits
          simpa [attachBelow_mk_treeElig vbl a cs, hd, ha, forgetTime] using hgoal
        · simpa [attachBelow_mk_treeElig vbl a cs, hd, ha] using hτ
    | some dd =>
        have hτ' : (∀ c ∈ cs.map forgetTime, labelOf c ∈ gammaPlus vbl a.2) ∧
            ∀ c ∈ cs.map forgetTime, IsWitnessTree vbl c := by
          simpa [forgetTime, IsWitnessTree] using hτ
        have hlabels :
            ∀ c' ∈ (WitnessTree.attachInFirst (treeElig vbl) (s, i) dd cs).map forgetTime,
            labelOf c' ∈ gammaPlus vbl a.2 := by
          intro c' hc'
          have hmem : labelOf c' ∈ (((WitnessTree.attachInFirst (treeElig vbl) (s, i) dd cs).map
              forgetTime).map WitnessTree.labelOf) := by
            rw [List.mem_map]
            exact ⟨c', hc', rfl⟩
          rw [forgetTime_attachInFirst_map_labelOf vbl cs] at hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨d, hd, hdl⟩
          rw [← hdl]
          exact hτ'.1 d hd
        have hwits_all : ∀ c ∈ cs, IsWitnessTree vbl (forgetTime c) := by
          intro c hc
          exact hτ'.2 (forgetTime c) (by rw [List.mem_map]; exact ⟨c, hc, rfl⟩)
        have hwits :
            ∀ c' ∈ (WitnessTree.attachInFirst (treeElig vbl) (s, i) dd cs).map forgetTime,
            IsWitnessTree vbl c' := forgetTime_attachInFirst_isWitness vbl cs ih hwits_all
        have hgoal : IsWitnessTree vbl (WitnessTree.mk a.2
            ((WitnessTree.attachInFirst (treeElig vbl) (s, i) dd cs).map forgetTime)) := by
          rw [IsWitnessTree]
          constructor
          · exact hlabels
          · exact hwits
        simpa [attachBelow_mk_treeElig vbl a cs, hd, forgetTime] using hgoal
  · intro c hc; cases hc
  · intro c cs ihc ihcs c' hc'
    rw [List.mem_cons] at hc'
    rcases hc' with rfl | hc' <;> [exact ihc; exact ihcs c' hc']

omit [Inhabited ι] in
/-- The reverse-scan fold preserves the witness condition (list induction on the fold's
range list, with the accumulated tree generalized). -/
private theorem foldr_forgetTime_isWitness {Λ : ℕ → Option ι} :
    ∀ l : List ℕ, ∀ τ : WitnessTree (ℕ × ι), IsWitnessTree vbl (forgetTime τ) →
      IsWitnessTree vbl (forgetTime (l.foldr
        (fun s τ => match Λ s with
          | none => τ
          | some i => WitnessTree.attachBelow (treeElig vbl) (s, i) τ) τ)) := by
  intro l
  induction l with
  | nil => intro τ hτ; simpa using hτ
  | cons s l ih =>
      intro τ hτ
      rw [List.foldr_cons]
      cases h : Λ s with
      | none => simpa using ih τ hτ
      | some i => apply forgetTime_attachBelow_isWitness; exact ih τ hτ

/-- The time-labeled witness tree satisfies the witness condition. -/
lemma treeAt_isWitnessTree {Λ : ℕ → Option ι} {t : ℕ} :
    IsWitnessTree vbl (forgetTime (treeAt vbl Λ t)) := by
  unfold treeAt
  apply foldr_forgetTime_isWitness
  cases h : Λ t <;> simp [forgetTime, IsWitnessTree]

/-- The witness tree of the execution table satisfies the witness condition. -/
lemma T_isWitnessTree {ω : ΩN N Ω} {t : ℕ} :
    IsWitnessTree vbl (T vbl A pick hpick ω t) := by
  unfold T
  exact treeAt_isWitnessTree vbl

omit [Inhabited ι] in
/-- The canonical form of a proper witness tree of height at most `h` lies in
`gwFinsetHeight vbl (labelOf τ) h`. -/
lemma canon_mem_gwFinsetHeight {τ : WitnessTree ι} {h : ℕ} (hprop : Proper τ)
    (hwit : IsWitnessTree vbl τ) (hheight : height τ ≤ h) :
    canon τ ∈ gwFinsetHeight vbl (labelOf τ) h := by
  induction h generalizing τ with
  | zero =>
      cases τ with
      | mk a cs =>
          cases cs with
          | nil =>
              have hcanon : canon (WitnessTree.mk a []) = WitnessTree.mk a [] := by
                rw [canon.eq_1]
                simp
              rw [hcanon, WitnessTree.labelOf_mk]
              exact Finset.mem_singleton_self _
          | cons c cs' =>
              have hh : height (WitnessTree.mk a (c :: cs')) ≤ 0 := by simpa using hheight
              simp [height] at hh
  | succ h₀ ih =>
      cases τ with
      | mk a cs =>
          refine Finset.mem_biUnion.mpr ⟨(cs.map labelOf).toFinset, ?_, ?_⟩
          · rw [Finset.mem_powerset]
            intro B hB
            rw [List.mem_toFinset] at hB
            rcases List.mem_map.mp hB with ⟨c, hc, rfl⟩
            have hw : ∀ c ∈ cs, labelOf c ∈ gammaPlus vbl a := by
              have hwit_and : (∀ c ∈ cs, labelOf c ∈ gammaPlus vbl a) ∧
                  ∀ c ∈ cs, IsWitnessTree vbl c := by
                simpa [IsWitnessTree] using hwit
              exact hwit_and.1
            exact hw c hc
          · refine Finset.mem_image.mpr ⟨
              (fun B _hB => canon ((cs.find? (fun c => labelOf c = B)).getD (WitnessTree.mk B []))),
              ?_, ?_⟩
            · rw [Finset.mem_pi]
              intro B hB
              have hf : cs.find? (fun c => labelOf c = B) ≠ none := by
                intro hnone
                rw [List.find?_eq_none] at hnone
                rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨c, hc, hcl⟩
                exact False.elim (by simpa [hcl] using hnone c hc)
              rcases hfind : cs.find? (fun c => labelOf c = B) with _ | c'
              · exact (hf hfind).elim
              · have hc' : c' ∈ cs := List.mem_of_find?_eq_some hfind
                have hcl' : labelOf c' = B := by simpa using List.find?_some hfind
                have hprop' : Proper c' := ((WitnessTree.proper_mk a cs).mp hprop).2 c' hc'
                have hwit' : IsWitnessTree vbl c' := by
                  have hw : (∀ c ∈ cs, labelOf c ∈ gammaPlus vbl a) ∧
                      ∀ c ∈ cs, IsWitnessTree vbl c := by
                    simpa [IsWitnessTree] using hwit
                  exact hw.2 c' hc'
                have hheight' : height c' ≤ h₀ := by
                  have hle : height c' ≤ (cs.map height).foldl max 0 := height_le_foldl_max hc'
                  have hcons : ∃ c₀ cs₀, cs = c₀ :: cs₀ := by
                    rcases List.mem_iff_append.mp hc' with ⟨as, bs, hcs⟩
                    rw [hcs]
                    cases as with
                    | nil => exact ⟨c', bs, rfl⟩
                    | cons c₀ as' => exact ⟨c₀, as' ++ c' :: bs, rfl⟩
                  rcases hcons with ⟨c₀, cs₀, hcons⟩
                  rw [hcons] at hle
                  have hh : ((c₀ :: cs₀).map height).foldl max 0 ≤ h₀ := by
                    have hh' : height (WitnessTree.mk a (c₀ :: cs₀)) ≤ h₀ + 1 := by
                      simpa [hcons] using hheight
                    have hh'' : ((c₀ :: cs₀).map height).foldl max 0 + 1 ≤ h₀ + 1 := by
                      simpa [WitnessTree.height] using hh'
                    omega
                  exact Nat.le_trans hle hh
                have hmem : canon c' ∈ gwFinsetHeight vbl (labelOf c') h₀ :=
                  ih (τ := c') hprop' hwit' hheight'
                simpa [hfind, hcl'] using hmem
            · change WitnessTree.mk a (((cs.map labelOf).toFinset).attach.toList.map
                (fun x =>
                  canon ((cs.find? (fun c => labelOf c = x.1)).getD (WitnessTree.mk x.1 [])))) =
                canon (WitnessTree.mk a cs)
              simp [canon]

omit [Fintype ι] in
/-- Before the stopping time, the log resampled `i` exactly when the witness tree is
rooted at `i`. -/
lemma log_eq_some_iff_labelOf_T {ω : ΩN N Ω} {t : ℕ}
    (ht : t < R vbl A pick hpick ω) (i : ι) :
    log vbl A pick hpick ω t = some i ↔ labelOf (T vbl A pick hpick ω t) = i := by
  constructor
  · intro h
    exact T_root_label vbl A pick hpick h
  · intro h
    have hne : log vbl A pick hpick ω t ≠ none :=
      (log_ne_none_iff_lt_R vbl A pick hpick ω).mpr ht
    rcases hlog : log vbl A pick hpick ω t with _ | j
    · exact (hne hlog).elim
    · have hroot : labelOf (treeAt vbl (log vbl A pick hpick ω) t) = (t, j) :=
        treeAt_root_label vbl hlog
      have hj : j = i := by
        have hL : (labelOf (treeAt vbl (log vbl A pick hpick ω) t)).2 = i := by
          simpa [T, labelOf_forgetTime] using h
        simpa [hroot] using hL
      exact congrArg some hj

/-- The counting identity (fiber-card form): the number of resamplings of event `i`
equals the sum over the canonical Galton–Watson domain of the fiber sizes of
`t ↦ canon (T ω t)`. -/
lemma countLog_eq_sum_card {ω : ΩN N Ω} (i : ι) :
    countLog (log vbl A pick hpick) ω i =
      ∑ σ ∈ gwFinsetHeight vbl i (N - 1),
        ((Finset.range (R vbl A pick hpick ω)).filter
          (fun t => canon (T vbl A pick hpick ω t) = σ)).card := by
  let Rω := R vbl A pick hpick ω
  let S := (Finset.range Rω).filter (fun t => log vbl A pick hpick ω t = some i)
  have hcount : countLog (log vbl A pick hpick) ω i = S.card := by
    unfold countLog
    apply congrArg Finset.card
    apply Finset.ext; intro t
    simp only [S, Rω, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      rcases h with ⟨htN, hlog⟩
      have htR : t < R vbl A pick hpick ω :=
        (log_ne_none_iff_lt_R vbl A pick hpick ω).mp (by
          intro hnone
          rw [hnone] at hlog
          cases hlog)
      exact ⟨htR, hlog⟩
    · intro h
      rcases h with ⟨htR, hlog⟩
      exact ⟨Nat.lt_of_lt_of_le htR (R_le vbl A pick hpick ω), hlog⟩
  have hfib : S.card = ∑ σ ∈ gwFinsetHeight vbl i (N - 1),
      (S.filter (fun t => canon (T vbl A pick hpick ω t) = σ)).card := by
    refine Finset.card_eq_sum_card_fiberwise (s := S) (t := gwFinsetHeight vbl i (N - 1))
      (f := fun t => canon (T vbl A pick hpick ω t)) ?_
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htR, hlog⟩
    have htR' : t < R vbl A pick hpick ω := by simpa [Rω] using (Finset.mem_range.mp htR)
    have hroot : labelOf (T vbl A pick hpick ω t) = i := T_root_label vbl A pick hpick hlog
    have hproper : Proper (T vbl A pick hpick ω t) := (T_isGood vbl A pick hpick).1
    have hwit : IsWitnessTree vbl (T vbl A pick hpick ω t) := T_isWitnessTree vbl A pick hpick
    have hh : height (T vbl A pick hpick ω t) ≤ N - 1 :=
      Nat.le_trans (height_le_size_pred (T vbl A pick hpick ω t))
        (Nat.sub_le_sub_right (T_size_le_N vbl A pick hpick htR') 1)
    have hmem : canon (T vbl A pick hpick ω t) ∈
        gwFinsetHeight vbl (labelOf (T vbl A pick hpick ω t)) (N - 1) :=
      canon_mem_gwFinsetHeight vbl hproper hwit hh
    simpa [hroot] using hmem
  have hfiber : ∀ σ ∈ gwFinsetHeight vbl i (N - 1),
      (S.filter (fun t => canon (T vbl A pick hpick ω t) = σ)) =
        ((Finset.range Rω).filter (fun t => canon (T vbl A pick hpick ω t) = σ)) := by
    intro σ hσ
    apply Finset.ext; intro t
    simp only [S, Finset.mem_filter, Finset.mem_range, and_assoc]
    constructor
    · intro h
      exact ⟨h.1, h.2.2⟩
    · intro h
      refine ⟨h.1, ?_, h.2⟩
      have hσl : labelOf σ = i := labelOf_mem_gwFinsetHeight vbl i (N - 1) hσ
      have hT : labelOf (T vbl A pick hpick ω t) = i := by
        rw [← hσl, ← labelOf_canon (T vbl A pick hpick ω t)]
        exact congrArg labelOf h.2
      exact (log_eq_some_iff_labelOf_T vbl A pick hpick h.1 i).mpr hT
  rw [hcount]
  calc
    S.card = ∑ σ ∈ gwFinsetHeight vbl i (N - 1),
        (S.filter (fun t => canon (T vbl A pick hpick ω t) = σ)).card := hfib
    _ = ∑ σ ∈ gwFinsetHeight vbl i (N - 1),
        ((Finset.range Rω).filter (fun t => canon (T vbl A pick hpick ω t) = σ)).card := by
        refine Finset.sum_congr rfl ?_
        intro σ hσ
        rw [hfiber σ hσ]

end CountLogIdentity

section MeasurableOccurrence

variable {ι : Type u} [DecidableEq ι] [Inhabited ι] [Fintype ι]
variable {κ : Type u} [DecidableEq κ] [Fintype κ]
variable {Ω : κ → Type v} [∀ j, MeasurableSpace (Ω j)]
variable {N : ℕ}
variable (vbl : ι → Finset κ)
variable (A : ι → Set (Π j, Ω j))
variable (hA : ∀ i, MeasurableSet (A i))
variable (pick : {S : Set ι // S.Nonempty} → ι)
variable (hpick : ∀ S, pick S ∈ S.1)

/-- Lift a finite log pattern `p : Fin (t + 1) → Option ι` to the ℕ-indexed log
`treeAt` consumes (`treeAt … t` only scans `range t` plus the seed at `t`, so the `none`
pad beyond `t + 1` is never read). -/
private def extendPattern {t : ℕ} (p : Fin (t + 1) → Option ι) : ℕ → Option ι :=
  fun u => if hu : u < t + 1 then p ⟨u, hu⟩ else none

omit [DecidableEq ι] [Inhabited ι] [Fintype ι] in
/-- `extendPattern` at times below `t + 1` recovers the pattern entry. -/
private lemma extendPattern_of_lt {t : ℕ} (p : Fin (t + 1) → Option ι) {u : ℕ}
    (hu : u < t + 1) : extendPattern p u = p ⟨u, hu⟩ := by
  unfold extendPattern
  rw [dif_pos hu]

omit [Fintype ι] [Fintype κ] in
/-- `treeAt` depends on the log only through its values at times `≤ t` (the fold over
`List.range t` is congruent pointwise via `List.foldr_ext`; the seed at `t` via `h`). -/
private lemma treeAt_congr {Λ₁ Λ₂ : ℕ → Option ι} {t : ℕ}
    (h : ∀ s, s ≤ t → Λ₁ s = Λ₂ s) :
    treeAt vbl Λ₁ t = treeAt vbl Λ₂ t := by
  unfold treeAt
  rw [h t (Nat.le_refl t)]
  refine List.foldr_ext _ _ _ ?_
  intro s hs b
  change (match Λ₁ s with
    | none => b
    | some i => WitnessTree.attachBelow (treeElig vbl) (s, i) b) =
    (match Λ₂ s with
    | none => b
    | some i => WitnessTree.attachBelow (treeElig vbl) (s, i) b)
  rw [h s (Nat.le_of_lt (List.mem_range.mp hs))]

include hA in
/-- The set of tables where at time `t < R` the canonical occurring tree is `σ` is
measurable: by_cases `t ≤ N` (empty beyond `N`); the main case is a finite union over log
patterns `p : Fin (t + 1) → Option ι` of `⋂_{s ≤ t} {ω | log … ω s = p s}` intersected
with the ω-free condition `p t ≠ none ∧ canon (forgetTime (treeAt vbl pℕ t)) = σ` (on the
fiber `t < R ⟺ log ω t ≠ none` via `log_ne_none_iff_lt_R`; per-`s` fibers from
`measurableSet_log_eq_some` and `{log = none} = {s < R}ᶜ`, plus the private
treeAt-prefix congruence). -/
theorem measurableSet_occ_canon {t : ℕ} (σ : WitnessTree ι) :
    MeasurableSet {ω : ΩN N Ω |
      t < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t) = σ} := by
  classical
  by_cases htN : t ≤ N
  · have htN1 : t < N + 1 := Nat.lt_succ_of_le htN
    have hset : {ω : ΩN N Ω |
        t < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t) = σ} =
        ⋃ p : Fin (t + 1) → Option ι,
          (⋂ s : Fin (t + 1), {ω : ΩN N Ω | log vbl A pick hpick ω s.1 = p s}) ∩
          (if p ⟨t, Nat.lt_succ_self t⟩ ≠ none ∧
              canon (forgetTime (treeAt vbl (extendPattern p) t)) = σ then
            (Set.univ : Set (ΩN N Ω)) else ∅) := by
      ext ω
      constructor
      · intro hω
        rcases hω with ⟨hR, hcan⟩
        rw [Set.mem_iUnion]
        refine ⟨fun s : Fin (t + 1) => log vbl A pick hpick ω s.1, ?_⟩
        rw [Set.mem_inter_iff]
        constructor
        · rw [Set.mem_iInter]
          intro s
          change log vbl A pick hpick ω s.1 = log vbl A pick hpick ω s.1
          rfl
        · have hcond :
              (fun s : Fin (t + 1) => log vbl A pick hpick ω s.1)
                ⟨t, Nat.lt_succ_self t⟩ ≠ none ∧
              canon (forgetTime (treeAt vbl
                (extendPattern (fun s : Fin (t + 1) => log vbl A pick hpick ω s.1)) t)) = σ := by
            constructor
            · change log vbl A pick hpick ω t ≠ none
              exact (log_ne_none_iff_lt_R (vbl := vbl) (A := A) (pick := pick) (hpick := hpick) ω
                (t := t)).mpr hR
            · have hcongr : treeAt vbl
                  (extendPattern (fun s : Fin (t + 1) => log vbl A pick hpick ω s.1)) t =
                treeAt vbl (log vbl A pick hpick ω) t := by
                apply treeAt_congr
                intro u hu
                have hu' : u < t + 1 := Nat.lt_succ_of_le hu
                rw [extendPattern_of_lt (fun s : Fin (t + 1) => log vbl A pick hpick ω s.1) hu']
              calc
                canon (forgetTime (treeAt vbl
                    (extendPattern (fun s : Fin (t + 1) => log vbl A pick hpick ω s.1)) t))
                    = canon (forgetTime (treeAt vbl (log vbl A pick hpick ω) t)) := by
                      exact congrArg canon (congrArg forgetTime hcongr)
                _ = canon (T vbl A pick hpick ω t) := rfl
                _ = σ := hcan
          rw [if_pos hcond]
          exact Set.mem_univ ω
      · intro hω
        rw [Set.mem_iUnion] at hω
        rcases hω with ⟨p, hpω⟩
        rw [Set.mem_inter_iff] at hpω
        rcases hpω with ⟨hfib, hif⟩
        rw [Set.mem_iInter] at hfib
        by_cases hcond : p ⟨t, Nat.lt_succ_self t⟩ ≠ none ∧
            canon (forgetTime (treeAt vbl (extendPattern p) t)) = σ
        · rw [if_pos hcond] at hif
          have hlogt : log vbl A pick hpick ω t = p ⟨t, Nat.lt_succ_self t⟩ := by
            simpa using hfib ⟨t, Nat.lt_succ_self t⟩
          have hne : log vbl A pick hpick ω t ≠ none := by
            rw [hlogt]
            exact hcond.1
          have hR : t < R vbl A pick hpick ω :=
            (log_ne_none_iff_lt_R (vbl := vbl) (A := A) (pick := pick) (hpick := hpick) ω
              (t := t)).mp hne
          have hcongr : treeAt vbl (log vbl A pick hpick ω) t =
              treeAt vbl (extendPattern p) t := by
            apply treeAt_congr
            intro u hu
            have hu' : u < t + 1 := Nat.lt_succ_of_le hu
            rw [extendPattern_of_lt p hu']
            simpa using hfib ⟨u, hu'⟩
          refine ⟨hR, ?_⟩
          calc
            canon (T vbl A pick hpick ω t)
                = canon (forgetTime (treeAt vbl (log vbl A pick hpick ω) t)) := rfl
            _ = canon (forgetTime (treeAt vbl (extendPattern p) t)) := by
                exact congrArg canon (congrArg forgetTime hcongr)
            _ = σ := hcond.2
        · rw [if_neg hcond] at hif
          exact False.elim hif
    rw [hset]
    haveI : Finite (Fin (t + 1) → Option ι) := Finite.of_fintype (Fin (t + 1) → Option ι)
    haveI : Countable (Fin (t + 1) → Option ι) := Finite.to_countable
    refine MeasurableSet.iUnion (fun p : Fin (t + 1) → Option ι => ?_)
    refine MeasurableSet.inter ?_ ?_
    · haveI : Finite (Fin (t + 1)) := Finite.of_fintype (Fin (t + 1))
      haveI : Countable (Fin (t + 1)) := Finite.to_countable
      refine MeasurableSet.iInter (fun s : Fin (t + 1) => ?_)
      by_cases hs : p s = none
      · rw [hs]
        rw [show {ω : ΩN N Ω | log vbl A pick hpick ω s.1 = none} =
            ({ω : ΩN N Ω | s.1 < R vbl A pick hpick ω})ᶜ from by
          ext ω
          constructor
          · intro hlog
            rw [Set.mem_compl_iff]
            intro hmem
            change s.1 < R vbl A pick hpick ω at hmem
            exact ((log_ne_none_iff_lt_R (vbl := vbl) (A := A) (pick := pick) (hpick := hpick) ω
              (t := s.1)).mpr hmem) hlog
          · intro hmem
            rw [Set.mem_compl_iff] at hmem
            change ¬ s.1 < R vbl A pick hpick ω at hmem
            exact log_eq_none_of_R_le (vbl := vbl) (A := A) (pick := pick) (hpick := hpick) ω
              (Nat.le_of_not_gt hmem)]
        exact (measurableSet_lt_R (vbl := vbl) (A := A) (pick := pick) (hpick := hpick) (hA := hA)
          (t := ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) htN1⟩)).compl
      · rcases hps : p s with _ | i
        · exact False.elim (hs hps)
        · exact measurableSet_log_eq_some (vbl := vbl) (A := A) (pick := pick) (hpick := hpick)
            (hA := hA) (t := ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) htN1⟩) (i := i)
    · by_cases hcond : p ⟨t, Nat.lt_succ_self t⟩ ≠ none ∧
          canon (forgetTime (treeAt vbl (extendPattern p) t)) = σ
      · rw [if_pos hcond]
        exact MeasurableSet.univ
      · rw [if_neg hcond]
        exact MeasurableSet.empty
  · have hset : {ω : ΩN N Ω |
        t < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t) = σ} =
        (∅ : Set (ΩN N Ω)) := by
      ext ω
      change (t < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t) = σ) ↔ False
      constructor
      · rintro ⟨hR, _⟩
        exact htN (le_trans (Nat.le_of_lt hR) (R_le vbl A pick hpick ω))
      · intro h
        exact h.elim
    rw [hset]
    exact MeasurableSet.empty

include hA in
/-- The 60.2 `E_σ`: the set of tables where `σ` occurs as the canonical occurring tree
before `R` is measurable (iUnion over `Fin N` of `measurableSet_occ_canon`, since
`t < R ≤ N`). -/
theorem measurableSet_occ (σ : WitnessTree ι) :
    MeasurableSet {ω : ΩN N Ω |
      ∃ t < R vbl A pick hpick ω, canon (T vbl A pick hpick ω t) = σ} := by
  classical
  have hset : {ω : ΩN N Ω |
      ∃ t < R vbl A pick hpick ω, canon (T vbl A pick hpick ω t) = σ} =
      ⋃ t : Fin N, {ω : ΩN N Ω |
        t.1 < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t.1) = σ} := by
    ext ω
    constructor
    · intro hω
      rcases hω with ⟨t, htR, hcan⟩
      rw [Set.mem_iUnion]
      refine ⟨⟨t, Nat.lt_of_lt_of_le htR (R_le vbl A pick hpick ω)⟩, ?_⟩
      change t < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t) = σ
      exact ⟨htR, hcan⟩
    · intro hω
      rw [Set.mem_iUnion] at hω
      rcases hω with ⟨t, ht⟩
      change t.1 < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t.1) = σ at ht
      exact ⟨t.1, ht.1, ht.2⟩
  rw [hset]
  haveI : Finite (Fin N) := Finite.of_fintype (Fin N)
  haveI : Countable (Fin N) := Finite.to_countable
  exact MeasurableSet.iUnion (fun t : Fin N =>
    measurableSet_occ_canon (vbl := vbl) (A := A) (pick := pick) (hpick := hpick) (hA := hA)
      (t := t.1) σ)

include hA in
/-- The fiber size of `t ↦ canon (T ω t)` over `t < R` is a.e.-measurable in the table
(the ℕ-valued fiber count is measurable via the indicator-sum identity over `range N` +
`Measurable.indicator` + `Finset.measurable_sum`, and the cast into `ℝ≥0∞` is measurable
from the discrete measurable space on `ℕ`). -/
theorem aemeasurable_card_fiber (μ : Measure (ΩN N Ω)) (σ : WitnessTree ι) :
    AEMeasurable (fun ω =>
      (((Finset.range (R vbl A pick hpick ω)).filter
        (fun t => canon (T vbl A pick hpick ω t) = σ)).card : ℝ≥0∞)) μ := by
  classical
  let S (t : ℕ) : Set (ΩN N Ω) :=
    {ω | t < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t) = σ}
  have hS (t : ℕ) : MeasurableSet (S t) :=
    measurableSet_occ_canon (vbl := vbl) (A := A) (pick := pick) (hpick := hpick) (hA := hA)
      (t := t) σ
  have hcard : Measurable (fun ω : ΩN N Ω =>
      ((Finset.range (R vbl A pick hpick ω)).filter
        (fun t => canon (T vbl A pick hpick ω t) = σ)).card) := by
    have hfiber : Measurable (fun ω : ΩN N Ω =>
        ∑ t ∈ Finset.range N, (S t).indicator (fun _ => (1 : ℕ)) ω) := by
      refine Finset.measurable_sum (Finset.range N) ?_
      intro t ht
      exact Measurable.indicator measurable_const (hS t)
    have hcongr : (fun ω : ΩN N Ω =>
        ((Finset.range (R vbl A pick hpick ω)).filter
          (fun t => canon (T vbl A pick hpick ω t) = σ)).card) =
        (fun ω : ΩN N Ω => ∑ t ∈ Finset.range N,
          (S t).indicator (fun _ => (1 : ℕ)) ω) := by
      funext ω
      calc
        ((Finset.range (R vbl A pick hpick ω)).filter
            (fun t => canon (T vbl A pick hpick ω t) = σ)).card
            = ∑ t ∈ Finset.range (R vbl A pick hpick ω),
                (if canon (T vbl A pick hpick ω t) = σ then (1 : ℕ) else 0) := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ∑ t ∈ Finset.range (R vbl A pick hpick ω),
                (if t < R vbl A pick hpick ω then
                  (if canon (T vbl A pick hpick ω t) = σ then (1 : ℕ) else 0) else 0) := by
              apply Finset.sum_congr rfl
              intro t ht
              rw [if_pos (Finset.mem_range.mp ht)]
        _ = ∑ t ∈ Finset.range N,
                (if t < R vbl A pick hpick ω then
                  (if canon (T vbl A pick hpick ω t) = σ then (1 : ℕ) else 0) else 0) := by
              rw [Finset.sum_subset
                (show Finset.range (R vbl A pick hpick ω) ⊆ Finset.range N from by
                intro t ht
                rw [Finset.mem_range] at ht ⊢
                exact Nat.lt_of_lt_of_le ht (R_le vbl A pick hpick ω))]
              intro t htN htR
              rw [if_neg (mt (Finset.mem_range.mpr) htR)]
        _ = ∑ t ∈ Finset.range N, (S t).indicator (fun _ => (1 : ℕ)) ω := by
              apply Finset.sum_congr rfl
              intro t ht
              unfold Set.indicator
              by_cases hR : t < R vbl A pick hpick ω
              · rw [if_pos hR]
                by_cases hcan : canon (T vbl A pick hpick ω t) = σ
                · rw [if_pos hcan, if_pos ?_]
                  change t < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t) = σ
                  exact ⟨hR, hcan⟩
                · rw [if_neg hcan, if_neg ?_]
                  intro hmem
                  change t < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t) = σ at hmem
                  exact hcan hmem.2
              · rw [if_neg hR, if_neg ?_]
                intro hmem
                change t < R vbl A pick hpick ω ∧ canon (T vbl A pick hpick ω t) = σ at hmem
                exact hR hmem.1
    rw [hcongr]
    exact hfiber
  have hcast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := by
    intro s hs
    change True
    trivial
  exact (hcast.comp hcard).aemeasurable

end MeasurableOccurrence

end MoserTardos

end
