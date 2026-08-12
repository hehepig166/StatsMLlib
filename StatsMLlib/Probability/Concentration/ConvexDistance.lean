/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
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
