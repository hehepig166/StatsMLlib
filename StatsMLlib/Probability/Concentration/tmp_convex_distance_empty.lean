import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set

noncomputable section

def mismatchVector {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω i) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if x i = y i then (0 : ℝ) else (1 : ℝ))

def convexMismatchSet {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) (A : Set ((i : Fin n) → Ω i)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (mismatchVector x '' A)

def convexDistance {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) (A : Set ((i : Fin n) → Ω i)) : ℝ :=
  Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (convexMismatchSet x A)

/-- The convex distance to the empty set is 0 (by mathlib convention for `Metric.infDist`). -/
@[simp]
theorem convexDistance_empty {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω i) : convexDistance x (∅ : Set ((i : Fin n) → Ω i)) = 0 := by
  simp [convexDistance, convexMismatchSet, Metric.infDist_empty]
