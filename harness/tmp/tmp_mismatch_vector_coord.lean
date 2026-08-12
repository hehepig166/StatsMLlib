import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set

noncomputable section

def mismatchVector {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω i) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if x i = y i then (0 : ℝ) else (1 : ℝ))

/-- The i-th coordinate of mismatchVector x y is 0 iff x_i = y_i, and 1 iff x_i ≠ y_i. -/
@[simp]
theorem mismatchVector_apply {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω i) (i : Fin n) : mismatchVector x y i = if x i = y i then (0 : ℝ) else (1 : ℝ) := by
  simp [mismatchVector, PiLp.toLp_apply]

/-- The squared Euclidean norm of mismatchVector equals the count of mismatches. -/
theorem norm_sq_mismatchVector {n : ℕ} {Ω : Fin n → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω i) : ‖mismatchVector x y‖ ^ 2 = ∑ i, (if x i = y i then 0 else 1) := by
  simp [mismatchVector_apply, EuclideanSpace.real_norm_sq_eq]
