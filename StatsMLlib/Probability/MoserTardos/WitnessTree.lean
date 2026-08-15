/-
Copyright (c) 2026 Zhu Zekai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhu Zekai
-/
import StatsMLlib.Probability.MoserTardos.VariableModel

/-!
# Witness trees

This file defines the witness-tree type used by the Moser–Tardos witness-tree coupling:
a rooted tree whose vertices carry labels in `ι` and whose children form an ordered list.
Vertices are addressed by paths (lists of child indices); it also defines the structural
predicates `Proper` and `IsGood` (the hypothesis the coupling consumes) and a manually
written `DecidableEq` instance.

## Main definitions

* `WitnessTree`: a rooted, ordered, labelled tree — constructor `mk`, accessors
  `labelOf`/`childrenOf`, and the structural measures `size`/`height`.
* `ValidPath`: a data-valued certificate that a list of child indices addresses a vertex.
* `treeAt`/`labelAt`: the subtree / label at a valid path.
* `depth`: the depth of the vertex at a path — the path length.
* `Proper`: the children of every vertex carry pairwise distinct labels.
* `IsGood`: `Proper` plus pairwise-disjoint variable sets for vertices at the same depth.
* `instDecidableEq`: decidable equality by mutual structural recursion
  (`eqDecTree`/`eqDecList`), computable and usable by `decide`.

## Main results

* `treeAt_nil`/`treeAt_cons`, `labelAt_nil`/`labelAt_cons`: `rfl` round-trips of the
  path API.
* `depth_nil`/`depth_cons`: the depth unfolds as the path length.
* `labelOf_mk`/`childrenOf_mk`/`size_mk`: `simp` unfoldings of the structural API.
* `size_pos`: every tree has at least one vertex.
* `proper_mk`: the `simp` unfolding of `Proper` at the root.

## References

The witness-tree type follows the Moser–Tardos notes, §8 ([moserTardos2010]).
-/

set_option autoImplicit false
set_option pp.unicode.fun true

namespace MoserTardos

universe u v

/-- A rooted tree whose vertices carry labels in `ι` and whose children form an ordered
list. Vertices are addressed by paths (lists of child indices); the root has label `label`
and children `children`. -/
inductive WitnessTree (ι : Type u) where
  | mk : (label : ι) → (children : List (WitnessTree ι)) → WitnessTree ι

namespace WitnessTree

variable {ι : Type u}
variable {κ : Type v}

/-- The label of the root. -/
def labelOf : WitnessTree ι → ι
  | mk a _ => a

/-- The children of the root, as a list. -/
def childrenOf : WitnessTree ι → List (WitnessTree ι)
  | mk _ cs => cs

/-- The number of vertices. -/
def size : WitnessTree ι → ℕ
  | mk _ cs => 1 + (cs.map size).sum

/-- The height: 0 for a leaf, 1 + the max height of the children otherwise. -/
def height : WitnessTree ι → ℕ
  | mk _ [] => 0
  | mk _ cs => (cs.map height).foldl max 0 + 1

/-! ## Path API -/

/-- A list of child indices addressing a vertex: `[]` is the root, `i :: p` is the vertex
reached from the `i`-th child by `p`. Data-valued so that `treeAt` can eliminate it
(a Prop `ValidPath` could not: eliminating a membership `Exists` into data needs choice). -/
inductive ValidPath : WitnessTree ι → List ℕ → Type u where
  | root {τ : WitnessTree ι} : ValidPath τ []
  | cons {τ : WitnessTree ι} {p : List ℕ} (i : ℕ) (c : WitnessTree ι)
      (hc : τ.childrenOf[i]? = some c) :
      ValidPath c p → ValidPath τ (i :: p)

/-- The subtree at path `p`, when `p` is a valid path. -/
def treeAt {τ : WitnessTree ι} {p : List ℕ} (hp : ValidPath τ p) : WitnessTree ι :=
  match p with
  | [] => τ
  | _i :: p' => by
      cases hp with
      | cons i c hc hvp => exact treeAt hvp

/-- The label of the vertex at path `p`, when `p` is a valid path. -/
def labelAt {τ : WitnessTree ι} {p : List ℕ} (hp : ValidPath τ p) : ι :=
  labelOf (treeAt hp)

/-- The depth of the vertex at path `p`: the path length (the tree argument is decorative,
kept for API uniformity). -/
def depth (_τ : WitnessTree ι) (p : List ℕ) : ℕ := p.length

/-- `Proper τ`: the children of every vertex carry pairwise distinct labels. -/
def Proper : WitnessTree ι → Prop
  | mk _ cs => (cs.map labelOf).Nodup ∧ ∀ c ∈ cs, Proper c

/-- `IsGood vbl τ`: `τ` is proper and vertices at the same depth have disjoint variable
sets (the hypothesis the coupling consumes; survey B §4.2-4.3). -/
def IsGood (vbl : ι → Finset κ) (τ : WitnessTree ι) : Prop :=
  Proper τ ∧
    ∀ p q (hp : ValidPath τ p) (hq : ValidPath τ q),
      p ≠ q → depth τ p = depth τ q →
        Disjoint (vbl (labelAt hp)) (vbl (labelAt hq))

/-! ## Round-trip lemmas -/

@[simp] theorem treeAt_nil (τ : WitnessTree ι) (hp : ValidPath τ []) :
    treeAt hp = τ := rfl

@[simp] theorem treeAt_cons (τ : WitnessTree ι) (i : ℕ) (p : List ℕ) (c : WitnessTree ι)
    (hc : τ.childrenOf[i]? = some c) (hvp : ValidPath c p) :
    treeAt (.cons i c hc hvp : ValidPath τ (i :: p)) = treeAt hvp := rfl

@[simp] theorem labelAt_nil (τ : WitnessTree ι) (hp : ValidPath τ []) :
    labelAt hp = labelOf τ := rfl

@[simp] theorem labelAt_cons (τ : WitnessTree ι) (i : ℕ) (p : List ℕ) (c : WitnessTree ι)
    (hc : τ.childrenOf[i]? = some c) (hvp : ValidPath c p) :
    labelAt (.cons i c hc hvp : ValidPath τ (i :: p)) = labelAt hvp := rfl

@[simp] theorem depth_nil (τ : WitnessTree ι) : depth τ [] = 0 := rfl

@[simp] theorem depth_cons (τ : WitnessTree ι) (i : ℕ) (p : List ℕ) :
    depth τ (i :: p) = depth τ p + 1 := by
  simp [depth]

@[simp] theorem labelOf_mk (l : ι) (cs : List (WitnessTree ι)) : labelOf (mk l cs) = l := rfl

@[simp] theorem childrenOf_mk (l : ι) (cs : List (WitnessTree ι)) :
    childrenOf (mk l cs) = cs := rfl

@[simp] theorem size_mk (l : ι) (cs : List (WitnessTree ι)) :
    size (mk l cs) = 1 + (cs.map size).sum := by
  simp [size]

theorem size_pos (τ : WitnessTree ι) : 0 < size τ := by
  cases τ with
  | mk l cs => simp

@[simp] theorem proper_mk (l : ι) (cs : List (WitnessTree ι)) :
    Proper (mk l cs) ↔ (cs.map labelOf).Nodup ∧ ∀ c ∈ cs, Proper c := by
  simp [Proper]

/-! ## Decidable equality (manual; `deriving DecidableEq` fails in v4.32.0) -/

mutual
  /-- Tree equality step of the manual `DecidableEq`: two trees are equal iff their labels
  and children are equal. -/
  def eqDecTree [DecidableEq ι] (a : WitnessTree ι) (b : WitnessTree ι) : Decidable (a = b) :=
    match a with
    | mk l₁ cs₁ =>
        match b with
        | mk l₂ cs₂ =>
            match decEq l₁ l₂ with
            | isTrue hl =>
                match eqDecList cs₁ cs₂ with
                | isTrue hcs => isTrue (by subst hl; subst hcs; rfl)
                | isFalse hcs => isFalse (by
                    intro h
                    exact hcs (congrArg childrenOf h))
            | isFalse hl => isFalse (by
                intro h
                exact hl (congrArg labelOf h))
  /-- List equality step of the manual `DecidableEq`, via `eqDecTree` on the heads. -/
  def eqDecList [DecidableEq ι] (l₁ : List (WitnessTree ι)) (l₂ : List (WitnessTree ι)) :
      Decidable (l₁ = l₂) :=
    match l₁ with
    | [] =>
        match l₂ with
        | [] => isTrue rfl
        | _ :: _ => isFalse (by intro h; cases h)
    | a :: as =>
        match l₂ with
        | [] => isFalse (by intro h; cases h)
        | b :: bs =>
            match eqDecTree a b with
            | isTrue hab =>
                match eqDecList as bs with
                | isTrue has => isTrue (by subst hab; subst has; rfl)
                | isFalse has => isFalse (by
                    intro h
                    exact has (List.cons.inj h).2)
            | isFalse hab => isFalse (by
                intro h
                exact hab (List.cons.inj h).1)
end

/-- Decidable equality for witness trees (manual: the `deriving` handler rejects this
inductive in v4.32.0, and the nested recursor `WitnessTree.rec` is not codegen-supported).
Mutual structural recursion with the list step, so it computes (usable by `decide`). -/
instance instDecidableEq [DecidableEq ι] : DecidableEq (WitnessTree ι) :=
  eqDecTree

end WitnessTree

end MoserTardos
