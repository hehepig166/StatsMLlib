/-
Copyright (c) 2026 Zhu Zekai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhu Zekai
-/
import StatsMLlib.Probability.MoserTardos.WitnessTree

/-!
# The τ-check and the profile inequality

This file defines the structural τ-check used by the Moser–Tardos witness-tree coupling: the
depth-thresholded profile counts `treeProfile`/`treeProfileAtDepth`, the Fin-row-certified
`checkAux`/`check`, and the profile inequality making the check's table indices injective
across different depths (40.1).

## Main definitions

* `treeProfile`: the number of vertices of a witness tree at depth at least `d` whose label's
  variable set contains `j` (the notes' `|S_X(u)|`).
* `treeProfileAtDepth`: the same count at depth exactly `d`.
* `checkAux`/`check`: the structural τ-check — at every vertex `v`, the `DeterminedBy` witness
  of `label v` holds of the table entries `(j, treeProfile j (d(v) + 1))` for
  `j ∈ vbl (label v)` — exactly the notes' `(X, |S_X(u)|)` indices (14.4).

## Main results

* `treeProfile_le_size`/`treeProfile_lt_succ_of_size_le`: the profile is bounded by the tree
  size, so `size τ ≤ N` puts the check's row indices below `N + 1`.
* `treeProfile_add_succ`: the threshold-`d` profile splits as exact-depth-`d` plus threshold
  `d + 1`.
* `one_le_treeProfileAtDepth_of_mem`: a vertex at a valid path whose label contains `j`
  contributes to the exact-depth count at its own depth.
* `treeProfile_le_of_le`: the profile is antitone in the threshold.
* `treeProfile_gt_of_depth_lt`: the profile inequality (deeper case) — for valid-path vertices
  at `depth p < depth q` sharing `j`, the shallow vertex's index is strictly larger.

## References

The τ-check follows the Moser–Tardos notes, §14 ([moserTardos2010]).
-/

set_option autoImplicit false
set_option pp.unicode.fun true

namespace MoserTardos

universe u v w

/-! ## The structural τ-check (40.1): treeProfile / treeProfileAtDepth / checkAux / check -/

section TreeProfile

variable {ι : Type u} {κ : Type v} [DecidableEq κ]
variable {Ω : κ → Type w}
variable {N : ℕ}
variable (vbl : ι → Finset κ)
variable (A : ι → Set (Π j, Ω j))
variable (hdet : ∀ i, DeterminedBy (A i) (vbl i))

/-- `treeProfile vbl τ j d` — the number of vertices of `τ` at depth at least `d` whose
label's variable set contains `j` (the notes' `|S_X(u)|` read at `d = depth u + 1`). -/
def treeProfile (vbl : ι → Finset κ) : WitnessTree ι → κ → ℕ → ℕ
  | WitnessTree.mk a cs, j, 0 =>
      (if j ∈ vbl a then 1 else 0) + (cs.map (fun c => treeProfile vbl c j 0)).sum
  | WitnessTree.mk _ cs, j, d + 1 =>
      (cs.map (fun c => treeProfile vbl c j d)).sum

/-- `treeProfileAtDepth vbl τ j d` — the number of vertices of `τ` at depth exactly `d`
whose label's variable set contains `j`. -/
def treeProfileAtDepth (vbl : ι → Finset κ) : WitnessTree ι → κ → ℕ → ℕ
  | WitnessTree.mk a _, j, 0 => if j ∈ vbl a then 1 else 0
  | WitnessTree.mk _ cs, j, d + 1 => (cs.map (fun c => treeProfileAtDepth vbl c j d)).sum

/-- The profile counts a subset of the vertices. -/
theorem treeProfile_le_size (τ : WitnessTree ι) (j : κ) (d : ℕ) :
    treeProfile vbl τ j d ≤ WitnessTree.size τ := by
  refine WitnessTree.rec
      (motive_1 := fun τ => ∀ d, treeProfile vbl τ j d ≤ WitnessTree.size τ)
      (motive_2 := fun cs => ∀ c ∈ cs, ∀ d, treeProfile vbl c j d ≤ WitnessTree.size c)
      ?_ ?_ ?_ τ d
  · intro a cs ih d
    cases d with
    | zero =>
        have hs : (cs.map (fun c => treeProfile vbl c j 0)).sum ≤
            (cs.map WitnessTree.size).sum := by
          exact List.sum_le_sum (by intro c hc; exact ih c hc 0)
        simp [treeProfile, WitnessTree.size_mk]
        split_ifs with h <;> omega
    | succ d =>
        have hs : (cs.map (fun c => treeProfile vbl c j d)).sum ≤
            (cs.map WitnessTree.size).sum := by
          exact List.sum_le_sum (by intro c hc; exact ih c hc d)
        simp [treeProfile, WitnessTree.size_mk]
        omega
  · intro c hc
    cases hc
  · intro c cs ihc ihcs c' hc'
    rw [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact ihc
    · exact ihcs c' hc'

/-- The bound making the check's row index a valid `Fin (N + 1)`: the check reads rows
`treeProfile vbl τ j (d + 1)`, and `size τ ≤ N` puts them below `N + 1`. -/
theorem treeProfile_lt_succ_of_size_le {τ : WitnessTree ι} (hN : WitnessTree.size τ ≤ N)
    {j : κ} {d : ℕ} :
    treeProfile vbl τ j (d + 1) < N + 1 := by
  exact Nat.lt_of_le_of_lt (Nat.le_trans (treeProfile_le_size vbl τ j (d + 1)) hN)
    (Nat.lt_succ_self N)

/-- The τ-check at the root of the current subtree `cur`, viewed at depth `d` inside the
whole tree `whole`: the `DeterminedBy` witness of the root's label holds of the table
entries `(j, treeProfile vbl whole j (d + 1))` for `j ∈ vbl (label)`, and the children are
checked at depth `d + 1`. The profile of the WHOLE tree is threaded down unchanged. -/
noncomputable def checkAux (whole : WitnessTree ι) (hN : WitnessTree.size whole ≤ N) :
    WitnessTree ι → ℕ → ΩN N Ω → Prop
  | WitnessTree.mk a cs, d, ω =>
      Classical.choose (hdet a)
          (fun j => ω ⟨j, ⟨treeProfile vbl whole ↑j (d + 1),
            treeProfile_lt_succ_of_size_le vbl hN⟩⟩) ∧
        ∀ c ∈ cs, checkAux whole hN c (d + 1) ω

/-- The structural τ-check: the check succeeds iff for every vertex `v` at depth `d(v)`,
the `DeterminedBy` witness of `label v` holds of the table entries
`(j, treeProfile vbl τ j (d(v) + 1))` for `j ∈ vbl (label v)` — exactly the notes'
`(X, |S_X(u)|)` indices (14.4). -/
noncomputable def check {τ : WitnessTree ι} (hN : WitnessTree.size τ ≤ N) (ω : ΩN N Ω) :
    Prop :=
  checkAux vbl A hdet τ hN τ 0 ω

/-- Profile at threshold `d` splits as exact-depth-`d` plus threshold `d + 1`. -/
theorem treeProfile_add_succ (τ : WitnessTree ι) (j : κ) (d : ℕ) :
    treeProfile vbl τ j d =
      treeProfileAtDepth vbl τ j d + treeProfile vbl τ j (d + 1) := by
  refine WitnessTree.rec
      (motive_1 := fun τ => ∀ j d, treeProfile vbl τ j d =
        treeProfileAtDepth vbl τ j d + treeProfile vbl τ j (d + 1))
      (motive_2 := fun cs => ∀ c ∈ cs, ∀ j d, treeProfile vbl c j d =
        treeProfileAtDepth vbl c j d + treeProfile vbl c j (d + 1))
      ?_ ?_ ?_ τ j d
  · intro a cs ih j d
    cases d with
    | zero => simp [treeProfile, treeProfileAtDepth]
    | succ d =>
        have hmap : (cs.map (fun c => treeProfile vbl c j d)).sum =
            (cs.map (fun c => treeProfileAtDepth vbl c j d + treeProfile vbl c j (d + 1))).sum :=
          congrArg List.sum (List.map_congr_left (fun c hc => ih c hc j d))
        simp [treeProfile, treeProfileAtDepth, hmap, List.sum_map_add]
  · intro c hc
    cases hc
  · intro c cs ihc ihcs c' hc'
    rw [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact ihc
    · exact ihcs c' hc'

/-- A vertex at path `p` whose label's variable set contains `j` contributes to the
exact-depth count at its own depth. -/
theorem one_le_treeProfileAtDepth_of_mem {τ : WitnessTree ι} {p : List ℕ}
    (hp : WitnessTree.ValidPath τ p) {j : κ} (hj : j ∈ vbl (WitnessTree.labelAt hp)) :
    1 ≤ treeProfileAtDepth vbl τ j (WitnessTree.depth τ p) := by
  induction p generalizing τ with
  | nil =>
      cases hp with
      | root =>
          cases τ with
          | mk a cs =>
              have ha : j ∈ vbl a := by simpa using hj
              simp [treeProfileAtDepth, WitnessTree.depth, ha]
  | cons i p' ih =>
      cases hp with
      | cons i c hc hvp =>
          cases τ with
          | mk a cs =>
              have hmem : c ∈ cs := List.mem_of_getElem? (by simpa using hc)
              have hsum : treeProfileAtDepth vbl c j p'.length ≤
                  (cs.map (fun c' => treeProfileAtDepth vbl c' j p'.length)).sum :=
                List.le_sum_of_mem (List.mem_map.mpr ⟨c, hmem, rfl⟩)
              have ih' : 1 ≤ treeProfileAtDepth vbl c j p'.length :=
                ih (τ := c) hvp (by simpa [WitnessTree.labelAt_cons] using hj)
              exact le_trans ih' hsum

/-- The profile is antitone in the threshold: `d ≤ d'` gives
`treeProfile vbl τ j d' ≤ treeProfile vbl τ j d`. -/
theorem treeProfile_le_of_le (τ : WitnessTree ι) (j : κ) {d d' : ℕ} (h : d ≤ d') :
    treeProfile vbl τ j d' ≤ treeProfile vbl τ j d := by
  refine Nat.le_induction
      (P := fun m _ => treeProfile vbl τ j m ≤ treeProfile vbl τ j d) ?_ ?_ d' h
  · exact le_rfl
  · intro m _hm ih
    have hstep : treeProfile vbl τ j (m + 1) ≤ treeProfile vbl τ j m := by
      rw [treeProfile_add_succ vbl τ j m]
      omega
    exact le_trans hstep ih

/-- The profile inequality (40.2's different-depth injectivity case): for vertices at
paths `p` and `q` with `depth p < depth q` and shared variable `j` (in the deeper vertex's
`vbl`), the shallow vertex's index is strictly larger — `treeProfile j (depth q + 1) <
treeProfile j (depth p + 1)`. No `IsGood` needed: the deeper vertex `q` itself lies in
`{depth ≥ depth q}` but not `{depth ≥ depth q + 1}`, and `{depth ≥ depth p + 1}` contains
`{depth ≥ depth q}`. -/
theorem treeProfile_gt_of_depth_lt {τ : WitnessTree ι} {p q : List ℕ}
    (hq : WitnessTree.ValidPath τ q) (hdp : WitnessTree.depth τ p < WitnessTree.depth τ q)
    {j : κ} (hjq : j ∈ vbl (WitnessTree.labelAt hq)) :
    treeProfile vbl τ j (WitnessTree.depth τ q + 1) <
      treeProfile vbl τ j (WitnessTree.depth τ p + 1) := by
  have hle : treeProfile vbl τ j (WitnessTree.depth τ q) ≤
      treeProfile vbl τ j (WitnessTree.depth τ p + 1) :=
    treeProfile_le_of_le vbl τ j (Nat.succ_le_of_lt hdp)
  have hsplit : treeProfile vbl τ j (WitnessTree.depth τ q) =
      treeProfileAtDepth vbl τ j (WitnessTree.depth τ q) +
        treeProfile vbl τ j (WitnessTree.depth τ q + 1) :=
    treeProfile_add_succ vbl τ j (WitnessTree.depth τ q)
  have hone : 1 ≤ treeProfileAtDepth vbl τ j (WitnessTree.depth τ q) :=
    one_le_treeProfileAtDepth_of_mem vbl hq hjq
  omega

end TreeProfile

end MoserTardos
