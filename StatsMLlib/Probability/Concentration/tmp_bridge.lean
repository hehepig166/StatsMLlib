/-
Temporary working file for BLUEPRINT items 90.1-90.3 (bridge to the classical dual form)
Attempt: 1 / 15
Goal (90.1): prove iInf_inner_convexHull: the infimum of w ⬝ᵥ · over convexHull ℝ M
  equals the infimum over M.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import StatsMLlib.Probability.Concentration.ConvexDistance

open Set
open MeasureTheory

local notation "⟪" x ", " y "⟫_ℝ" => inner ℝ x y

/-- The dot product `w ⬝ᵥ x` equals the real inner product `⟪x, w⟫`. -/
private lemma dot_eq_inner {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) :
    w ⬝ᵥ x = ⟪x, w⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- A pointwise `iInf` over an inhabited proposition is the constant value. -/
private lemma iInf_prop_const_of_mem {a : ℝ} {p : Prop} (hp : p) : (⨅ _ : p, a) = a := by
  letI : Nonempty p := ⟨hp⟩
  simp

/-- A pointwise `iInf` over a false proposition is `0`. -/
private lemma iInf_prop_const_of_not {a : ℝ} {p : Prop} (hp : ¬p) : (⨅ _ : p, a) = 0 := by
  haveI : IsEmpty p := ⟨hp⟩
  rw [iInf_of_isEmpty (fun _ : p => a), Real.sInf_empty]

/-- Linearity of the inner product `⟪·, w⟫` through a finite convex combination. -/
private lemma inner_sum_smul {n : ℕ} {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ (Fin n))
    (a : ι → ℝ) (z : ι → EuclideanSpace ℝ (Fin n)) :
    ⟪∑ i, a i • z i, w⟫_ℝ = ∑ i, a i * ⟪z i, w⟫_ℝ := by
  calc
    ⟪∑ i, a i • z i, w⟫_ℝ = ∑ i, ⟪a i • z i, w⟫_ℝ := by
      simpa using sum_inner Finset.univ (fun i => a i • z i) w
    _ = ∑ i, a i * ⟪z i, w⟫_ℝ := by
      simp_rw [inner_smul_left]
      simp

theorem iInf_inner_convexHull {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) :
    (⨅ z ∈ convexHull ℝ M, w ⬝ᵥ z) = ⨅ v ∈ M, w ⬝ᵥ v := by
  change sInf (Set.range (fun z : EuclideanSpace ℝ (Fin n) => ⨅ _ : z ∈ convexHull ℝ M, w ⬝ᵥ z))
      = sInf (Set.range (fun v : EuclideanSpace ℝ (Fin n) => ⨅ _ : v ∈ M, w ⬝ᵥ v))
  have hsubset : Set.range (fun v : EuclideanSpace ℝ (Fin n) => ⨅ _ : v ∈ M, w ⬝ᵥ v) ⊆
      Set.range (fun z : EuclideanSpace ℝ (Fin n) => ⨅ _ : z ∈ convexHull ℝ M, w ⬝ᵥ z) := by
    intro b hb
    rcases hb with ⟨v, rfl⟩
    by_cases hv : v ∈ M
    · refine ⟨v, ?_⟩
      dsimp
      rw [iInf_prop_const_of_mem hv, iInf_prop_const_of_mem (subset_convexHull ℝ M hv)]
    · refine ⟨0, ?_⟩
      dsimp
      rw [iInf_prop_const_of_not hv]
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ M
      · rw [iInf_prop_const_of_mem h0]
        simp
      · rw [iInf_prop_const_of_not h0]
  by_cases hB : BddBelow (Set.range (fun v : EuclideanSpace ℝ (Fin n) => ⨅ _ : v ∈ M, w ⬝ᵥ v))
  · -- bounded below: standard convex-combination argument
    have hcalc : ∀ z, z ∈ convexHull ℝ M →
        (⨅ v ∈ M, w ⬝ᵥ v) ≤ w ⬝ᵥ z := by
      intro z hz
      rcases (mem_convexHull_iff_exists_fintype (R := ℝ) (E := EuclideanSpace ℝ (Fin n))
          (s := M) (x := z)).mp hz with ⟨ι, _hι, a, z', ha₀, ha₁, hz', hz_eq⟩
      have hterm (i : ι) : (⨅ v ∈ M, w ⬝ᵥ v) ≤ w ⬝ᵥ z' i := by
        calc
          (⨅ v ∈ M, w ⬝ᵥ v) ≤ ⨅ _ : z' i ∈ M, w ⬝ᵥ z' i := ciInf_le hB (z' i)
          _ = w ⬝ᵥ z' i := iInf_prop_const_of_mem (hz' i)
      calc
        (⨅ v ∈ M, w ⬝ᵥ v) = (∑ i, a i) * (⨅ v ∈ M, w ⬝ᵥ v) := by rw [ha₁, one_mul]
        _ = ∑ i, a i * (⨅ v ∈ M, w ⬝ᵥ v) := by rw [Finset.sum_mul]
        _ ≤ ∑ i, a i * (w ⬝ᵥ z' i) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact mul_le_mul_of_nonneg_left (hterm i) (ha₀ i)
        _ = ⟪∑ i, a i • z' i, w⟫_ℝ := by
          calc
            ∑ i, a i * (w ⬝ᵥ z' i) = ∑ i, a i * ⟪z' i, w⟫_ℝ := by
              simp_rw [dot_eq_inner w]
            _ = ⟪∑ i, a i • z' i, w⟫_ℝ := by rw [← inner_sum_smul w a z']
        _ = w ⬝ᵥ z := by
          rw [hz_eq]
          exact (dot_eq_inner w z).symm
    have hc_le_zero : (⨅ v ∈ M, w ⬝ᵥ v) ≤ 0 := by
      have h0mem : 0 ∈ Set.range (fun v : EuclideanSpace ℝ (Fin n) => ⨅ _ : v ∈ M, w ⬝ᵥ v) := by
        refine ⟨0, ?_⟩
        dsimp
        by_cases h0M : (0 : EuclideanSpace ℝ (Fin n)) ∈ M
        · rw [iInf_prop_const_of_mem h0M]
          simp
        · rw [iInf_prop_const_of_not h0M]
      change sInf (Set.range (fun v : EuclideanSpace ℝ (Fin n) => ⨅ _ : v ∈ M, w ⬝ᵥ v)) ≤ 0
      exact csInf_le hB h0mem
    have hge : sInf (Set.range (fun v : EuclideanSpace ℝ (Fin n) => ⨅ _ : v ∈ M, w ⬝ᵥ v))
        ≤ sInf (Set.range (fun z : EuclideanSpace ℝ (Fin n) => ⨅ _ : z ∈ convexHull ℝ M, w ⬝ᵥ z)) := by
      refine le_ciInf ?_
      intro z
      by_cases hz : z ∈ convexHull ℝ M
      · calc
          (⨅ v ∈ M, w ⬝ᵥ v) ≤ w ⬝ᵥ z := hcalc z hz
          _ = ⨅ _ : z ∈ convexHull ℝ M, w ⬝ᵥ z := (iInf_prop_const_of_mem hz).symm
      · calc
          (⨅ v ∈ M, w ⬝ᵥ v) ≤ 0 := hc_le_zero
          _ = ⨅ _ : z ∈ convexHull ℝ M, w ⬝ᵥ z := (iInf_prop_const_of_not hz).symm
    have hle : sInf (Set.range (fun z : EuclideanSpace ℝ (Fin n) => ⨅ _ : z ∈ convexHull ℝ M, w ⬝ᵥ z))
        ≤ sInf (Set.range (fun v : EuclideanSpace ℝ (Fin n) => ⨅ _ : v ∈ M, w ⬝ᵥ v)) := by
      have htg : BddBelow (Set.range (fun z : EuclideanSpace ℝ (Fin n) => ⨅ _ : z ∈ convexHull ℝ M, w ⬝ᵥ z)) := by
        refine ⟨⨅ v ∈ M, w ⬝ᵥ v, ?_⟩
        intro b hb
        rcases hb with ⟨z, rfl⟩
        dsimp
        by_cases hz : z ∈ convexHull ℝ M
        · rw [iInf_prop_const_of_mem hz]
          exact hcalc z hz
        · rw [iInf_prop_const_of_not hz]
          exact hc_le_zero
      have hnon : (Set.range (fun v : EuclideanSpace ℝ (Fin n) => ⨅ _ : v ∈ M, w ⬝ᵥ v)).Nonempty :=
        Set.range_nonempty (fun v : EuclideanSpace ℝ (Fin n) => ⨅ _ : v ∈ M, w ⬝ᵥ v)
      exact csInf_le_csInf htg hnon hsubset
    exact le_antisymm hle hge
  · -- not bounded below: both sides are 0
    have hg_not : ¬BddBelow (Set.range (fun z : EuclideanSpace ℝ (Fin n) => ⨅ _ : z ∈ convexHull ℝ M, w ⬝ᵥ z)) :=
      fun hg => hB (BddBelow.mono hsubset hg)
    rw [csInf_of_not_bddBelow hg_not, csInf_of_not_bddBelow hB]
