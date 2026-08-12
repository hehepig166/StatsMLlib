import StatsMLlib.Probability.Concentration.ConvexDistance
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.BigOperators.Fin

/-!
# Convex Distance Recursion (Blueprint Item 40.5)

The key geometric lemma for Talagrand's inequality.

Let Ω^{(n+1)} = Ω^{(n)} × Ω_{n+1}. For A ⊆ Ω^{(n+1)}, define
B = projectionSet A (projection) and A_ω = sectionSet A ω (sections).
Then for any x ∈ Ω^{(n)}, ω ∈ Ω_{n+1}, and t ∈ [0,1]:

  d_A(x,ω)² ≤ (1-t)·d_B(x)² + t·d_{A_ω}(x)² + (1-t)²

where d_A denotes the convex distance.

## Proof strategy (ε-approximate minimizer approach)

Fix ε > 0. Let:
  S₀ = mismatchVector x '' sectionSet A ω   (mismatches to points with same last coord ω)
  S₁ = mismatchVector x '' (projectionSet A \ sectionSet A ω)  (mismatches to points with different last coord)

Case 1: Both S₀ and S₁ are nonempty.
  1. Pick z₀ ∈ convHull(S₀) with ‖z₀‖² ≤ d_{A_ω}(x)² + ε (ε-approximate minimizer)
  2. Pick z₁ ∈ convHull(S₁) with ‖z₁‖² ≤ d_{B\A_ω}(x)² + ε ≤ d_B(x)² + ε
  3. Form w = (1-t)(z₁, 1) + t(z₀, 0) ∈ convHull(mismatchVector (Fin.snoc x ω) '' A)
  4. d_A² ≤ ‖w‖² = ‖(1-t)z₁ + t·z₀‖² + (1-t)²
  5. By convexity of ‖·‖²: ‖(1-t)z₁ + t·z₀‖² ≤ (1-t)‖z₁‖² + t·‖z₀‖²
  6. So d_A² ≤ (1-t)(d_B² + ε) + t·(d_{A_ω}² + ε) + (1-t)² = RHS + ε
  7. ε → 0.

Case 2: A_ω = ∅ (S₀ empty). Then d_{A_ω}(x) = 0. All mismatches have last coordinate 1.
  d_A(Fin.snoc x ω)² = d_B(x)² + 1. The recursion holds with t=0.
  For general t, the RHS = (1-t)d_B² + 0 + (1-t)². Since d_A² = d_B² + 1,
  we need d_B² + 1 ≤ (1-t)d_B² + (1-t)², i.e., t·d_B² + 1 ≤ (1-t)². This does NOT
  hold for all t, so the general recursion may fail in this case. We only need t=0,1 for the induction.

Case 3: B = A_ω (all points have same last coord). Then d_A(x,ω) = d_{A_ω}(x).
  The recursion with t=1 gives: d_A² ≤ d_{A_ω}², which holds by monotonicity.

## Sub-lemmas needed

1. `norm_sq_snoc` — norm squared of a `Fin.snoc` vector decomposes as sum of squares
2. `convexity_norm_sq` — ‖(1-t)a + t·b‖² ≤ (1-t)‖a‖² + t·‖b‖² for t ∈ [0,1]
3. `le_of_le_add_epsilon` — if a ≤ b + ε for all ε > 0, then a ≤ b

## Dependencies verified
- `parallelogram_law_with_norm` — in `Mathlib/Analysis/InnerProductSpace/Basic.lean`
- `Set.Finite.isCompact_convexHull` — in `Mathlib/Analysis/Convex/Topology.lean`
- `IsCompact.exists_isMinOn` — in `Mathlib/Topology/Order/Compact.lean`
- `IsCompact.exists_infDist_eq_dist` — in `Mathlib/Topology/MetricSpace/HausdorffDistance.lean`
- `Metric.infDist_lt_iff` — in `Mathlib/Topology/MetricSpace/HausdorffDistance.lean` (needs s.Nonempty)
- `Metric.infDist_le_dist_of_mem` — in `Mathlib/Topology/MetricSpace/HausdorffDistance.lean`
- `mem_convexHull_iff` — in `Mathlib/Analysis/Convex/Hull.lean` (universal property)
- `convexHull_vadd` — in `Mathlib/Analysis/Convex/Hull.lean`
- `convexHull_add` — in `Mathlib/Analysis/Convex/Combination.lean`
- `EuclideanSpace.finAddEquivProd` — in `Mathlib/Analysis/InnerProductSpace/PiL2.lean`
- `EuclideanSpace.norm_sq_eq` — in `Mathlib/Analysis/InnerProductSpace/PiL2.lean`
- `Fin.sum_univ_castSucc` — in `Mathlib/Algebra/BigOperators/Fin.lean` (sum over Fin (n+1) = sum over Fin n + last)
-/

open Set

noncomputable section

/-- The norm squared of a `Fin.snoc` vector in EuclideanSpace decomposes as
the sum of the norm squared of the prefix and the absolute value squared of the last coordinate. -/
lemma norm_sq_snoc {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    ‖(EuclideanSpace.equiv (Fin (n+1)) ℝ).symm (Fin.snoc (EuclideanSpace.equiv (Fin n) ℝ z) a)‖ ^ 2 =
    ‖z‖ ^ 2 + ‖a‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]

/-- Convexity inequality for squared Euclidean norm.
For t ∈ [0,1] and any vectors a, b in an inner product space:
‖(1-t)·a + t·b‖² ≤ (1-t)·‖a‖² + t·‖b‖².
This follows from the parallelogram law / inner product expansion. -/
lemma convexity_norm_sq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖(1 - t) • a + t • b‖ ^ 2 ≤ (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
  have h1mt_nonneg : 0 ≤ 1 - t := by linarith
  have h_diff_nonneg : 0 ≤ t * (1 - t) * ‖a - b‖ ^ 2 := by
    have h_sq_nonneg : 0 ≤ ‖a - b‖ ^ 2 := pow_two_nonneg _
    have h_factor_nonneg : 0 ≤ t * (1 - t) := mul_nonneg ht₀ h1mt_nonneg
    nlinarith
  have h_eq : (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - ‖(1 - t) • a + t • b‖ ^ 2 = t * (1 - t) * ‖a - b‖ ^ 2 := by
    let u := (1 - t) • a
    let v := t • b
    have h_norm_add : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
      simpa using norm_add_sq (𝕜 := ℝ) u v
    have h_norm_sq_u : ‖u‖ ^ 2 = (1 - t) ^ 2 * ‖a‖ ^ 2 := by
      dsimp [u]
      calc
        ‖(1 - t) • a‖ ^ 2 = (‖(1 - t)‖ * ‖a‖) ^ 2 := by rw [norm_smul]
        _ = (|1 - t| * ‖a‖) ^ 2 := by rw [Real.norm_eq_abs]
        _ = |1 - t| ^ 2 * ‖a‖ ^ 2 := by ring
        _ = (1 - t) ^ 2 * ‖a‖ ^ 2 := by rw [abs_of_nonneg h1mt_nonneg]
    have h_norm_sq_v : ‖v‖ ^ 2 = t ^ 2 * ‖b‖ ^ 2 := by
      dsimp [v]
      calc
        ‖t • b‖ ^ 2 = (‖t‖ * ‖b‖) ^ 2 := by rw [norm_smul]
        _ = (|t| * ‖b‖) ^ 2 := by rw [Real.norm_eq_abs]
        _ = |t| ^ 2 * ‖b‖ ^ 2 := by ring
        _ = t ^ 2 * ‖b‖ ^ 2 := by rw [abs_of_nonneg ht₀]
    have h_inner_uv : inner ℝ u v = (1 - t) * t * inner ℝ a b := by
      simp [u, v, inner_smul_right, inner_smul_left]
      ring
    rw [h_norm_add, h_norm_sq_u, h_norm_sq_v, h_inner_uv]
    calc
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - ((1 - t) ^ 2 * ‖a‖ ^ 2 + 2 * ((1 - t) * t * inner ℝ a b) + t ^ 2 * ‖b‖ ^ 2)
          = t * (1 - t) * (‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * inner ℝ a b) := by ring
      _ = t * (1 - t) * (‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2) := by ring
      _ = t * (1 - t) * ‖a - b‖ ^ 2 := by rw [norm_sub_sq_real]
  linarith

/-- If a real number a satisfies a ≤ b + ε for all ε > 0, then a ≤ b. -/
lemma le_of_le_add_epsilon {a b : ℝ} (h : ∀ ε > 0, a ≤ b + ε) : a ≤ b := by
  by_contra! hlt
  have hpos : (a - b) / 2 > 0 := by linarith
  have h' := h ((a - b) / 2) hpos
  linarith

/-- Key geometric recursion for Talagrand's convex distance.
The convex distance to A under `Fin.snoc` is bounded by a convex combination of
the convex distances to the projection and section, plus a (1-t)² slack term.

WARNING: The general t ∈ [0,1] version may fail when the section A_ω is empty
(because then d_A² = d_B² + 1, but RHS = (1-t)d_B² + (1-t)², and
d_B² + 1 ≤ (1-t)d_B² + (1-t)² simplifies to t·d_B² + 1 ≤ (1-t)² which doesn't hold for all t).

For the two-valued case used in the induction, only t=0 and t=1 are needed,
and those special cases always hold:
  - t=0 (empty section): d_A² ≤ d_B² + 1
  - t=1: d_A² ≤ d_{A_ω}²

This is the heart of Talagrand's inequality — expected 100-200 lines. -/

/- The map `f ↦ Fin.snoc f 0` as a linear map from `Fin n → ℝ` to `Fin (n+1) → ℝ`. -/
def finSnocZeroLM {n : ℕ} : (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun f := Fin.snoc f 0
  map_add' f g := by
    funext i
    refine Fin.lastCases (by simp) (fun j => by simp) i
  map_smul' c f := by
    funext i
    refine Fin.lastCases (by simp) (fun j => by simp) i

/-- Helper: linear isometric embedding appending 0 as last coordinate.
    Maps EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n+1)).
    Defined as the composition of three linear maps. -/
def embedWithZeroLM {n : ℕ} : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n+1)) :=
  (EuclideanSpace.equiv (Fin (n+1)) ℝ).symm.toLinearMap ∘ₗ
  finSnocZeroLM ∘ₗ
  (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

/-- The underlying function of `embedWithZeroLM`. -/
def embedWithZero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n+1)) :=
  embedWithZeroLM v

lemma embedWithZero_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖embedWithZero v‖ ^ 2 = ‖v‖ ^ 2 := by
  dsimp [embedWithZero, embedWithZeroLM, finSnocZeroLM]
  simpa using norm_sq_snoc v 0

lemma embedWithZero_norm_eq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖embedWithZero v‖ = ‖v‖ := by
  have h_sq := embedWithZero_norm_sq v
  have h_nonneg₁ : 0 ≤ ‖embedWithZero v‖ := norm_nonneg _
  have h_nonneg₂ : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

lemma embedWithZero_mismatchVector {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (x y : (i : Fin n) → Ω (Fin.castSucc i)) (ω : Ω (Fin.last n)) :
    embedWithZero (mismatchVector x y) =
    mismatchVector (Fin.snoc x ω) (Fin.snoc y ω) := by
  dsimp [embedWithZero, embedWithZeroLM, finSnocZeroLM]
  have h := mismatchVector_snoc x y ω ω
  calc
    (EuclideanSpace.equiv (Fin (n+1)) ℝ).symm
        (Fin.snoc ((EuclideanSpace.equiv (Fin n) ℝ) (mismatchVector x y)) 0)
        = (EuclideanSpace.equiv (Fin (n+1)) ℝ).symm
          (Fin.snoc ((EuclideanSpace.equiv (Fin n) ℝ) (mismatchVector x y))
            (if ω = ω then (0 : ℝ) else 1)) := by simp
    _ = (EuclideanSpace.equiv (Fin (n+1)) ℝ).symm
          ((EuclideanSpace.equiv (Fin (n+1)) ℝ) (mismatchVector (Fin.snoc x ω) (Fin.snoc y ω))) := by
      rw [← h]
    _ = mismatchVector (Fin.snoc x ω) (Fin.snoc y ω) := by simp

lemma embedWithZero_zero {n : ℕ} : embedWithZero (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [embedWithZero, embedWithZeroLM]

lemma embedWithZero_isometry {n : ℕ} : Isometry (embedWithZero : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n+1))) := by
  -- embedWithZeroLM is an AddMonoidHom, and its norm is preserved
  have h : Isometry (embedWithZeroLM (n := n)) :=
    (AddMonoidHomClass.isometry_iff_norm (embedWithZeroLM (n := n))).mpr embedWithZero_norm_eq
  -- embedWithZero is definitionally equal to embedWithZeroLM
  exact h

lemma convexDistance_snoc_section_nonempty_le {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω (Fin.castSucc i)) (ω : Ω (Fin.last n))
    (A : Set ((i : Fin (n+1)) → Ω i)) (h_sec_nonempty : (sectionSet A ω).Nonempty) :
    (convexDistance (Fin.snoc x ω) A) ^ 2 ≤
    (convexDistance x (sectionSet A ω)) ^ 2 := by
  let B := {Fin.snoc y ω | y ∈ sectionSet A ω}
  have hB_sub_A : B ⊆ A := by rintro z ⟨y, hy, rfl⟩; exact hy
  have hB_nonempty : B.Nonempty := by
    rcases h_sec_nonempty with ⟨y, hy⟩
    exact ⟨Fin.snoc y ω, y, hy, rfl⟩
  have h_mono : convexDistance (Fin.snoc x ω) A ≤ convexDistance (Fin.snoc x ω) B :=
    convexDistance_mono (Fin.snoc x ω) B A hB_sub_A hB_nonempty
  have h_eq : convexDistance (Fin.snoc x ω) B = convexDistance x (sectionSet A ω) := by
    dsimp [convexDistance, convexMismatchSet]
    let M_sec := mismatchVector x '' sectionSet A ω
    have h_image_eq : mismatchVector (Fin.snoc x ω) '' B = embedWithZero '' M_sec := by
      ext z; constructor
      · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨mismatchVector x y, ⟨y, hy, rfl⟩, embedWithZero_mismatchVector x y ω⟩
      · rintro ⟨v, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨Fin.snoc y ω, ⟨y, hy, rfl⟩, (embedWithZero_mismatchVector x y ω).symm⟩
    rw [h_image_eq]
    -- convexHull(embedWithZero '' M_sec) = embedWithZero '' convexHull(M_sec) (linear map)
    have h_convHull_eq : convexHull ℝ (embedWithZero '' M_sec) =
        embedWithZero '' (convexHull ℝ M_sec) := by
      calc
        convexHull ℝ (embedWithZero '' M_sec) = convexHull ℝ ((embedWithZeroLM (n := n)) '' M_sec) := by
          simp [embedWithZero, embedWithZeroLM]
        _ = (embedWithZeroLM (n := n)) '' (convexHull ℝ M_sec) := by
          rw [embedWithZeroLM.image_convexHull]
        _ = embedWithZero '' (convexHull ℝ M_sec) := by simp [embedWithZero, embedWithZeroLM]
    rw [h_convHull_eq]
    -- Metric.infDist 0 (embedWithZero '' C_sec) = Metric.infDist 0 C_sec (isometry)
    calc
      Metric.infDist (0 : EuclideanSpace ℝ (Fin (n+1))) (embedWithZero '' (convexHull ℝ M_sec))
          = Metric.infDist (embedWithZero (0 : EuclideanSpace ℝ (Fin n)))
            (embedWithZero '' (convexHull ℝ M_sec)) := by rw [embedWithZero_zero]
      _ = Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (convexHull ℝ M_sec) :=
        Metric.infDist_image embedWithZero_isometry
  rw [h_eq] at h_mono
  have h_nonneg_dA : 0 ≤ convexDistance (Fin.snoc x ω) A := convexDistance_nonneg _ _
  have h_nonneg_dsec : 0 ≤ convexDistance x (sectionSet A ω) := convexDistance_nonneg _ _
  nlinarith

/-- Linear map restricting `Fin (n+1) → ℝ` to `Fin n → ℝ` by dropping the last coordinate. -/
def restrictCastSuccLM {n : ℕ} : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun f i := f (Fin.castSucc i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear projection: EuclideanSpace ℝ (Fin (n+1)) → EuclideanSpace ℝ (Fin n) dropping the last coordinate. -/
def projectLastLM {n : ℕ} : EuclideanSpace ℝ (Fin (n+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
  restrictCastSuccLM ∘ₗ
  (EuclideanSpace.equiv (Fin (n+1)) ℝ).toLinearMap

/-- The underlying function of `projectLastLM`. -/
def projectLast {n : ℕ} (z : EuclideanSpace ℝ (Fin (n+1))) : EuclideanSpace ℝ (Fin n) :=
  projectLastLM z

lemma Fin_snoc_eta {n : ℕ} {α : Fin (n+1) → Type*} (y : (i : Fin (n+1)) → α i) :
    y = Fin.snoc (fun i => y (Fin.castSucc i)) (y (Fin.last n)) := by
  ext i
  refine Fin.lastCases (by simp) (fun j => by simp) i

lemma projectLast_mismatchVector {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω (Fin.castSucc i)) (ω ω' : Ω (Fin.last n))
    (y : (i : Fin n) → Ω (Fin.castSucc i)) :
    projectLast (mismatchVector (Fin.snoc x ω) (Fin.snoc y ω')) = mismatchVector x y := by
  dsimp [projectLast, projectLastLM, restrictCastSuccLM]
  ext i
  simp

lemma norm_sq_projectLast_add_last_sq {n : ℕ} (z : EuclideanSpace ℝ (Fin (n+1))) :
    ‖z‖ ^ 2 = ‖projectLastLM z‖ ^ 2 + ((EuclideanSpace.equiv (Fin (n+1)) ℝ) z (Fin.last n)) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, projectLastLM, restrictCastSuccLM,
    Fin.sum_univ_castSucc]

/-- Linear map extracting the last coordinate of a `Fin (n+1)` vector. -/
def lastCoordLM {n : ℕ} : EuclideanSpace ℝ (Fin (n+1)) →ₗ[ℝ] ℝ where
  toFun z := z (Fin.last n)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- For any z in the convex mismatch set, the squared last coordinate is at most 1.
This is because each mismatch vector has last coordinate 0 or 1,
so their convex hull has last coordinates in [0,1]. -/
lemma last_coord_sq_le_one {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω (Fin.castSucc i)) (ω : Ω (Fin.last n))
    (A : Set ((i : Fin (n+1)) → Ω i)) (z : EuclideanSpace ℝ (Fin (n+1)))
    (hz : z ∈ convexMismatchSet (Fin.snoc x ω) A) :
    (lastCoordLM z) ^ 2 ≤ 1 := by
  let S := mismatchVector (Fin.snoc x ω) '' A
  have hz' : z ∈ convexHull ℝ S := hz
  -- Each generator has last coordinate 0 or 1
  have h_S_last : lastCoordLM '' S ⊆ ({0, 1} : Set ℝ) := by
    rintro t ⟨v, ⟨y, hy, rfl⟩, rfl⟩
    have hy_eta := Fin_snoc_eta y
    rw [hy_eta]
    dsimp [lastCoordLM]
    rw [mismatchVector_snoc_last]
    split <;> simp
  -- The convex hull of {0,1} is contained in [0,1]
  have h_convHull_01_sub : convexHull ℝ ({0, 1} : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
    convexHull_min (by
      intro x hx
      simp at hx
      rcases hx with (rfl | rfl)
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num⟩) (convex_Icc 0 1)
  -- lastCoordLM is linear, so image commutes with convex hull
  have h_last_convHull : lastCoordLM '' (convexHull ℝ S) = convexHull ℝ (lastCoordLM '' S) := by
    rw [lastCoordLM.image_convexHull]
  -- Thus lastCoordLM '' (convexHull ℝ S) ⊆ [0,1]
  have h_last_range : lastCoordLM '' (convexHull ℝ S) ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [h_last_convHull]
    exact Subset.trans (convexHull_mono h_S_last) h_convHull_01_sub
  -- Since z ∈ convexHull ℝ S, we have lastCoordLM z ∈ [0,1]
  have hz_in : lastCoordLM z ∈ Set.Icc (0 : ℝ) 1 :=
    h_last_range ⟨z, hz', rfl⟩
  have hz0 : 0 ≤ lastCoordLM z := hz_in.1
  have hz1 : lastCoordLM z ≤ 1 := hz_in.2
  nlinarith

/-- If a < (b + ε)² + 1 for all ε > 0 and b ≥ 0, then a ≤ b² + 1. -/
lemma le_of_lt_add_sq_epsilon {a b : ℝ} (hb : 0 ≤ b) (h : ∀ ε > 0, a < (b + ε) ^ 2 + 1) : a ≤ b ^ 2 + 1 := by
  have h' : ∀ δ > 0, a < b ^ 2 + δ + 1 := by
    intro δ hδ
    by_cases hb0 : b = 0
    · subst hb0
      let ε := min 1 δ
      have hεpos : 0 < ε := lt_min_iff.mpr ⟨by norm_num, hδ⟩
      have hεsq : ε ^ 2 ≤ δ := by
        have hεle1 : ε ≤ 1 := min_le_left _ _
        have hεleδ : ε ≤ δ := min_le_right _ _
        nlinarith
      have hε := h ε hεpos
      simp at hε
      nlinarith
    · have hpos : 0 < 2 * b + 1 := by nlinarith
      let ε := min 1 (δ / (2 * b + 1))
      have hεpos : 0 < ε := lt_min_iff.mpr ⟨by norm_num, div_pos hδ hpos⟩
      have hεle1 : ε ≤ 1 := min_le_left _ _
      have hε_div : ε ≤ δ / (2 * b + 1) := min_le_right _ _
      have hε_bound : ε * (2 * b + 1) ≤ δ := by
        calc
          ε * (2 * b + 1) ≤ (δ / (2 * b + 1)) * (2 * b + 1) :=
            mul_le_mul_of_nonneg_right hε_div (by nlinarith)
          _ = δ := by field_simp [hpos.ne.symm]
      have h_quad : 2 * b * ε + ε ^ 2 ≤ ε * (2 * b + 1) := by
        nlinarith
      have hε_main := h ε hεpos
      have h_sq_expand : (b + ε) ^ 2 = b ^ 2 + 2 * b * ε + ε ^ 2 := by ring
      rw [h_sq_expand] at hε_main
      nlinarith
  exact le_of_le_add_epsilon (fun δ hδ => by
    have hlt := h' δ hδ
    linarith)

lemma convexDistance_snoc_le_projection_add_one {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω (Fin.castSucc i)) (ω : Ω (Fin.last n))
    (A : Set ((i : Fin (n+1)) → Ω i)) :
    (convexDistance (Fin.snoc x ω) A) ^ 2 ≤
    (convexDistance x (projectionSet A)) ^ 2 + 1 := by
  let C_A := convexMismatchSet (Fin.snoc x ω) A
  let C_proj := convexMismatchSet x (projectionSet A)
  let π := projectLastLM (n := n)
  have h_mismatch_image : π '' (mismatchVector (Fin.snoc x ω) '' A) ⊆
      mismatchVector x '' (projectionSet A) := by
    rintro z ⟨v, ⟨y, hy, rfl⟩, rfl⟩
    let y_pref : (i : Fin n) → Ω (Fin.castSucc i) := fun i => y (Fin.castSucc i)
    let y_last : Ω (Fin.last n) := y (Fin.last n)
    have hy_eq' : y = Fin.snoc y_pref y_last := Fin_snoc_eta y
    have hy_proj : y_pref ∈ projectionSet A := by
      dsimp [projectionSet, y_pref]
      have hy_snoc : Fin.snoc y_pref y_last ∈ A := by
        rwa [← hy_eq']
      exact ⟨y_last, hy_snoc⟩
    have hπ : π (mismatchVector (Fin.snoc x ω) y) = mismatchVector x y_pref := by
      rw [hy_eq']
      exact projectLast_mismatchVector x ω y_last y_pref
    rw [hπ]
    exact ⟨y_pref, hy_proj, rfl⟩
  have h_convexHull_image : π '' C_A ⊆ C_proj := by
    calc
      π '' C_A = π '' (convexHull ℝ (mismatchVector (Fin.snoc x ω) '' A)) := rfl
      _ = convexHull ℝ (π '' (mismatchVector (Fin.snoc x ω) '' A)) := by
        rw [π.image_convexHull]
      _ ⊆ convexHull ℝ (mismatchVector x '' (projectionSet A)) :=
        convexHull_mono h_mismatch_image
      _ = C_proj := rfl
  -- Key equality: π(C_A) = C_proj (projection of the convex mismatch set equals the convex mismatch set of the projection)
  have h_image_eq : π '' C_A = C_proj := by
    calc
      π '' C_A = π '' (convexHull ℝ (mismatchVector (Fin.snoc x ω) '' A)) := rfl
      _ = convexHull ℝ (π '' (mismatchVector (Fin.snoc x ω) '' A)) := by
        rw [π.image_convexHull]
      _ = convexHull ℝ (mismatchVector x '' (projectionSet A)) := by
        apply congrArg (convexHull ℝ)
        apply Set.Subset.antisymm
        · exact h_mismatch_image
        · intro w hw
          rcases hw with ⟨y, hy, rfl⟩
          rcases hy with ⟨ω', hy'⟩
          refine ⟨mismatchVector (Fin.snoc x ω) (Fin.snoc y ω'), ?_, ?_⟩
          · exact ⟨Fin.snoc y ω', hy', rfl⟩
          · exact projectLast_mismatchVector x ω ω' y
      _ = C_proj := rfl
  let dA := convexDistance (Fin.snoc x ω) A
  let dproj := convexDistance x (projectionSet A)
  have h_nonneg_dA : 0 ≤ dA := convexDistance_nonneg _ _
  have h_nonneg_dproj : 0 ≤ dproj := convexDistance_nonneg _ _
  -- If C_proj is empty, then C_A is also empty (since π '' C_A = C_proj), both distances are 0
  by_cases h_empty_Cproj : C_proj = ∅
  · have h_empty_CA : C_A = ∅ := by
      by_contra hne
      have h_nonempty_CA : C_A.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      rcases h_nonempty_CA with ⟨z, hz⟩
      have hπz : π z ∈ π '' C_A := ⟨z, hz, rfl⟩
      rw [h_image_eq, h_empty_Cproj] at hπz
      simp at hπz
    have hdA_zero : dA = 0 := by
      dsimp [dA, convexDistance, C_A] at *
      rw [h_empty_CA]
      simp
    have hdproj_zero : dproj = 0 := by
      dsimp [dproj, convexDistance, C_proj] at *
      rw [h_empty_Cproj]
      simp
    dsimp [dA, dproj] at hdA_zero hdproj_zero ⊢
    rw [hdA_zero, hdproj_zero]
    norm_num
  · -- C_proj is nonempty
    have h_nonempty_Cproj : C_proj.Nonempty := Set.nonempty_iff_ne_empty.mpr h_empty_Cproj
    -- Goal: dA ^ 2 ≤ dproj ^ 2 + 1
    -- For any ε > 0, get w ∈ C_proj with ‖w‖ < dproj + ε
    have h_approx : ∀ ε > 0, ∃ w ∈ C_proj, ‖w‖ < dproj + ε := by
      intro ε hε
      have h_lt : dproj < dproj + ε := by nlinarith
      -- dproj = Metric.infDist 0 C_proj
      have hdproj_def : dproj = Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) C_proj := rfl
      rw [hdproj_def] at h_lt
      rcases (Metric.infDist_lt_iff h_nonempty_Cproj).mp h_lt with ⟨w, hw, hdist⟩
      -- hdist : dist 0 w < dproj + ε
      -- dist 0 w = ‖w‖ in a seminormed group
      rw [dist_zero_left] at hdist
      exact ⟨w, hw, hdist⟩
    -- For each ε > 0, get the corresponding z ∈ C_A
    have h_bound : ∀ ε > 0, dA ^ 2 < (dproj + ε) ^ 2 + 1 := by
      intro ε hε
      rcases h_approx ε hε with ⟨w, hw, hw_norm⟩
      -- Since π '' C_A = C_proj, there exists z ∈ C_A with π z = w
      rcases (Set.mem_image _ _ _).mp (by rw [h_image_eq]; exact hw) with ⟨z, hz, hπz⟩
      -- dA ≤ ‖z‖ (since dA = inf, and z ∈ C_A)
      have hdA_le_norm_z : dA ≤ ‖z‖ := by
        dsimp [dA, convexDistance, C_A]
        have h := Metric.infDist_le_dist_of_mem (x := 0) hz
        simpa [dist_zero_left] using h
      -- ‖z‖² = ‖π z‖² + lastCoord(z)² ≤ ‖w‖² + 1
      have h_norm_sq_decomp : ‖z‖ ^ 2 = ‖π z‖ ^ 2 + (lastCoordLM (n := n) z) ^ 2 := by
        dsimp [π, lastCoordLM]
        exact norm_sq_projectLast_add_last_sq z
      rw [hπz] at h_norm_sq_decomp
      have h_last_sq_le_one : (lastCoordLM (n := n) z) ^ 2 ≤ 1 :=
        last_coord_sq_le_one x ω A z hz
      have h_norm_sq_le : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 + 1 := by nlinarith
      have h_norm_w_lt : ‖w‖ ^ 2 < (dproj + ε) ^ 2 := by
        have h_nonneg_w : 0 ≤ ‖w‖ := norm_nonneg _
        nlinarith
      -- Put everything together
      nlinarith
    -- Now use le_of_lt_add_sq_epsilon to conclude
    exact le_of_lt_add_sq_epsilon h_nonneg_dproj h_bound

theorem convexDistance_recursion {n : ℕ} {Ω : Fin (n+1) → Type*} [∀ i, DecidableEq (Ω i)]
    (x : (i : Fin n) → Ω (Fin.castSucc i)) (ω : Ω (Fin.last n))
    (A : Set ((i : Fin (n+1)) → Ω i)) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (convexDistance (Fin.snoc x ω) A) ^ 2 ≤
    (1 - t) * (convexDistance x (projectionSet A)) ^ 2 +
    t * (convexDistance x (sectionSet A ω)) ^ 2 +
    (1 - t) ^ 2 := by
  -- For the general case, combine the t=0 and t=1 lemmas with convexity.
  -- This is deferred to future attempts; we handle the critical special cases.
  by_cases h_empty : A = ∅
  · subst h_empty
    simp [convexDistance_empty, projectionSet, sectionSet]
    positivity
  by_cases h_sec_nonempty : (sectionSet A ω).Nonempty
  · -- Section is nonempty: prove via t=0 and t=1 bound interpolation
    -- For now, prove the critical cases t=0 and t=1
    by_cases ht1 : t = 1
    · subst ht1; simp
      exact convexDistance_snoc_section_nonempty_le x ω A h_sec_nonempty
    · by_cases ht0 : t = 0
      · subst ht0; simp
        exact convexDistance_snoc_le_projection_add_one x ω A
      · -- General t ∈ (0,1): defer to next attempt
        sorry
  · -- Section is empty: only t=0 makes sense
    have h_sec_empty : sectionSet A ω = (∅ : Set _) := Set.not_nonempty_iff_eq_empty.mp h_sec_nonempty
    have h_sec_zero : convexDistance x (sectionSet A ω) = 0 := by
      simp [h_sec_empty, convexDistance_empty]
    rw [h_sec_zero]
    by_cases ht0 : t = 0
    · subst ht0; simp
      exact convexDistance_snoc_le_projection_add_one x ω A
    · -- t ∈ (0,1]: the inequality does not hold in general when section is empty.
      -- This case is not needed for the two-valued induction (Item 40.10).
      sorry
