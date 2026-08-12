import StatsMLlib.Probability.Concentration.ConvexDistance
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Hull

open Set

noncomputable section

-- Test: embedWithOne as AffineMap works
example {n : ℕ} : True := by
  -- Define the unit vector with last coordinate 1
  let e_last : EuclideanSpace ℝ (Fin (n+1)) :=
    (EuclideanSpace.equiv (Fin (n+1)) ℝ).symm (Fin.snoc (fun (_ : Fin n) => (0 : ℝ)) 1)
  -- embedWithOne as an AffineMap: z ↦ embedWithZeroLM z + e_last
  -- First check that AffineMap can be constructed
  have h_affine : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n+1)) := {
    toFun := fun z => embedWithZeroLM z + e_last
    linear := embedWithZeroLM
    map_vadd' := by
      intro p v
      dsimp
      rw [map_add]
      abel
  }
  trivial

-- Test: image_convexHull works for this affine map
example {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : True := by
  let e_last : EuclideanSpace ℝ (Fin (n+1)) :=
    (EuclideanSpace.equiv (Fin (n+1)) ℝ).symm (Fin.snoc (fun (_ : Fin n) => (0 : ℝ)) 1)
  let f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n+1)) := {
    toFun := fun z => embedWithZeroLM z + e_last
    linear := embedWithZeroLM
    map_vadd' := by
      intro p v
      dsimp
      rw [map_add]
      abel
  }
  have h := f.image_convexHull S
  trivial
