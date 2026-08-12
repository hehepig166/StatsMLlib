import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Talagrand's Convex-Distance Inequality

Definitions and theorems for Talagrand's convex-distance concentration inequality
on finite discrete product probability spaces.

## Main definitions

* `mismatchVector` — the coordinate-wise mismatch indicator between two points
  in a product space, as an `EuclideanSpace ℝ (Fin n)` value.
* `convexMismatchSet` — the convex hull of mismatch vectors from a point to a set.
-/

open Set

noncomputable section

/-- The mismatch vector `v(x,y) ∈ EuclideanSpace ℝ (Fin n)` defined coordinate-wise by
`v(x,y)_i = 0` if `x_i = y_i`, and `1` otherwise. -/
def mismatchVector {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω i) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if x i = y i then (0 : ℝ) else (1 : ℝ))

@[simp]
theorem mismatchVector_self {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) : mismatchVector x x = 0 := by
  ext i
  simp [mismatchVector]

/-- The i-th coordinate of `mismatchVector x y` is 0 iff `x_i = y_i`, and 1 iff `x_i ≠ y_i`. -/
@[simp]
theorem mismatchVector_apply {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω i) (i : Fin n) : mismatchVector x y i = if x i = y i then (0 : ℝ) else (1 : ℝ) := by
  simp [mismatchVector, PiLp.toLp_apply]

/-- The squared Euclidean norm of `mismatchVector` equals the count of mismatches. -/
theorem norm_sq_mismatchVector {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω i) : ‖mismatchVector x y‖ ^ 2 = ∑ i, (if x i = y i then 0 else 1) := by
  simp [mismatchVector_apply, EuclideanSpace.real_norm_sq_eq]

/-- `Fin.snoc` lemma for `mismatchVector` at a non-last coordinate.
The mismatch vector at `Fin.castSucc i` of the snoc-ed vectors equals
the mismatch vector at `i` of the original vectors. -/
@[simp]
theorem mismatchVector_snoc_castSucc {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω (Fin.castSucc i)) (ω ω' : Ω (Fin.last n)) (i : Fin n) :
    (mismatchVector (Fin.snoc x ω) (Fin.snoc y ω')) (Fin.castSucc i) =
    (mismatchVector x y) i := by
  simp [mismatchVector]

/-- `Fin.snoc` lemma for `mismatchVector` at the last coordinate.
The mismatch vector at `Fin.last n` of the snoc-ed vectors is `0` if `ω = ω'`, `1` otherwise. -/
@[simp]
theorem mismatchVector_snoc_last {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω (Fin.castSucc i)) (ω ω' : Ω (Fin.last n)) :
    (mismatchVector (Fin.snoc x ω) (Fin.snoc y ω')) (Fin.last n) =
    if ω = ω' then (0 : ℝ) else (1 : ℝ) := by
  simp [mismatchVector]

/-- Combined `Fin.snoc` lemma for `mismatchVector` using `EuclideanSpace.equiv`.
Under the identification `EuclideanSpace ℝ (Fin (n+1)) ≃ (Fin (n+1)) → ℝ`,
the mismatch vector of snoc-ed vectors decomposes as the snoc of
the mismatch vector of the prefix with the last-coordinate mismatch indicator. -/
theorem mismatchVector_snoc {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω (Fin.castSucc i)) (ω ω' : Ω (Fin.last n)) :
    EuclideanSpace.equiv (Fin (n+1)) ℝ (mismatchVector (Fin.snoc x ω) (Fin.snoc y ω')) =
    Fin.snoc (EuclideanSpace.equiv (Fin n) ℝ (mismatchVector x y))
      (if ω = ω' then (0 : ℝ) else (1 : ℝ)) := by
  ext i; induction i using Fin.lastCases <;> simp [mismatchVector]

/-- The convex hull of mismatch vectors from `x` to points in `A`. -/
def convexMismatchSet {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) (A : Set ((i : Fin n) → Ω i)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (mismatchVector x '' A)

/-- The convex distance from `x` to `A`.
Defined as the infimum distance from the origin to the convex hull
of mismatch vectors from `x` to points in `A`.
When `A` is empty, `convexMismatchSet x A` is empty and
`Metric.infDist` returns `0` (mathlib convention: infimum over empty set is 0). -/
def convexDistance {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) (A : Set ((i : Fin n) → Ω i)) : ℝ :=
  Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (convexMismatchSet x A)

/-- The convex distance is always nonnegative. -/
theorem convexDistance_nonneg {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) (A : Set ((i : Fin n) → Ω i)) : 0 ≤ convexDistance x A :=
  Metric.infDist_nonneg

/-- If `x ∈ A`, then `convexDistance x A = 0`. -/
theorem convexDistance_zero_of_mem {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) (A : Set ((i : Fin n) → Ω i)) (h : x ∈ A) : convexDistance x A = 0 := by
  rw [convexDistance]
  apply Metric.infDist_zero_of_mem
  apply subset_convexHull ℝ
  exact ⟨x, h, mismatchVector_self x⟩

/-- Monotonicity of convex distance: if `A ⊆ B` and `A` is nonempty, then
`convexDistance x B ≤ convexDistance x A`. The `A.Nonempty` hypothesis is required
because `Metric.infDist_le_infDist_of_subset` requires the smaller set to be nonempty. -/
theorem convexDistance_mono {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) (A B : Set ((i : Fin n) → Ω i)) (h : A ⊆ B) (hA : A.Nonempty) :
    convexDistance x B ≤ convexDistance x A := by
  rw [convexDistance, convexDistance]
  refine Metric.infDist_le_infDist_of_subset ?_ ?_
  · apply convexHull_mono
    exact Set.image_mono h
  · rcases hA with ⟨y, hy⟩
    refine ⟨mismatchVector x y, subset_convexHull ℝ _ ?_⟩
    exact ⟨y, hy, rfl⟩

/-- The convex distance to the empty set is 0 (by mathlib convention for `Metric.infDist`). -/
@[simp]
theorem convexDistance_empty {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) : convexDistance x (∅ : Set ((i : Fin n) → Ω i)) = 0 := by
  simp [convexDistance, convexMismatchSet, Metric.infDist_empty]

/-- The convex distance to a singleton `{y}` equals the norm of the mismatch vector `v(x,y)`.
This follows because the mismatch set for a singleton is just that single mismatch vector,
whose convex hull is itself. -/
@[simp]
theorem convexDistance_singleton {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω i) : convexDistance x {y} = ‖mismatchVector x y‖ := by
  simp [convexDistance, convexMismatchSet, Set.image_singleton, convexHull_singleton,
    Metric.infDist_singleton, dist_zero_left]

/-- The ω-section of A: `{x | Fin.snoc x ω ∈ A}`.

For `A ⊆ Ω^{(n+1)}` and `ω` in the last coordinate, the ω-section `A_ω` consists of
all prefix vectors `x ∈ Ω^{(n)}` such that the snoc-ed vector `(x, ω)` belongs to `A`. -/
def sectionSet {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (A : Set ((i : Fin (n+1)) → Ω i)) (ω : Ω (Fin.last n)) :
    Set ((i : Fin n) → Ω (Fin.castSucc i)) :=
  {x | Fin.snoc x ω ∈ A}

/-- The projection of A: `{x | ∃ ω, Fin.snoc x ω ∈ A}`.

For `A ⊆ Ω^{(n+1)}`, the projection `B = π(A)` consists of all prefix vectors
`x ∈ Ω^{(n)}` such that there exists some `ω` in the last coordinate
with the snoc-ed vector `(x, ω) ∈ A`. -/
def projectionSet {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (A : Set ((i : Fin (n+1)) → Ω i)) :
    Set ((i : Fin n) → Ω (Fin.castSucc i)) :=
  {x | ∃ ω, Fin.snoc x ω ∈ A}
