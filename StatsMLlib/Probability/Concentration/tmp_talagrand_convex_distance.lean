import StatsMLlib.Probability.Concentration.ConvexDistance

open Set
open MeasureTheory
open ENNReal

/-!
# Talagrand's Convex-Distance Concentration Inequality (Blueprint Item 60.10)

## Main Theorem

For a finite product probability space, any nonempty measurable set `A ⊆ Ω`:
  `μ(A) · ∫ exp(d_A(x)² / 4) dμ(x) ≤ 1`

where `d_A(x) = Metric.infDist 0 (convexHull {v(x,y) : y ∈ A})`.

Proof by induction on `n`. Decomposes `Ω^{(n+1)} ≃ Ω_prefix × Ω_last` via `Fin.snoc`.

## Infrastructure

- Base case `n=0`: trivial (singleton)
- Fubini: `measure_pi_snoc_decomposition` (Item 60.1)
- Pointwise bounds: `scalar_optimization_two_valued` (Item 40.10)
- General recursion: `convexDistance_recursion` (Item 40.5, for nonempty sections)
- Holder: `exp_holder` (Item 60.5)
- IH: for all nonempty sets in dimension `n`, prob · integral ≤ 1

## Remaining work

The algebraic assembly (Blueprint Step 5) remains. The one-empty-section case
reduces to a quadratic inequality (proved below). The both-nonempty case requires
the general recursion lemma to interpolate and close the bound.
-/

/-! ## Helpers -/

lemma Real.exp_rpow (a : ℝ) (C : ℝ) : (Real.exp a) ^ C = Real.exp (C * a) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos a) C, Real.log_exp a, mul_comm]

lemma sum_pointMasses_eq_one {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsProbabilityMeasure μ] :
    ∑ x : α, (μ {x}).toReal = 1 := by
  calc
    ∑ x : α, (μ {x}).toReal = ∑ x : α, μ.real {x} := by simp [MeasureTheory.measureReal_def]
    _ = μ.real ((Finset.univ : Finset α) : Set α) := by
      simpa using MeasureTheory.sum_measureReal_singleton (Finset.univ : Finset α)
    _ = (μ Set.univ).toReal := by simp [MeasureTheory.measureReal_def]
    _ = 1 := by simp

/-!
### Quadratic bound for the one-empty-section case

When exactly one section is empty (say A₁ = ∅), and the other is nonempty (A₀ ≠ ∅):
  S = q₀·x₀  (empty section has x₁ = 0, contributes nothing to S)
  I₀ ≤ J₀ ≤ 1/x₀  (nonempty section, conditional bound + IH)
  I₁ ≤ exp(1/4)·J_B  (empty section, universal bound)

Then S·∫ f = q₀·x₀·(q₀·I₀ + q₁·I₁) ≤ q₀² + q₀·(1-q₀)·exp(1/4) ≤ 1.

The last inequality is a pure algebraic fact about quadratics.
-/

lemma one_empty_section_quadratic_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ 2 + Real.exp (1/4) * q * (1 - q) ≤ 1 := by
  let c := Real.exp (1/4)
  have hc_gt_one : 1 < c := by
    -- exp(0) < exp(1/4) since 0 < 1/4
    calc
      1 = Real.exp (0 : ℝ) := by simp
      _ < Real.exp (1/4) := Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 1/4)
  have hc_pos : 0 < c := by linarith
  have hc_lt_two : c < 2 := by
    -- exp(1/4) < 1/(1-1/4) = 4/3 < 2 by Real.exp_bound_div_one_sub_of_interval'
    have h_exp_bound : Real.exp ((1 : ℝ)/4) < 1 / (1 - (1 : ℝ)/4) :=
      Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) < 1)
    have h_four_thirds_lt_two : 1 / (1 - (1 : ℝ)/4) < 2 := by norm_num
    linarith
  have h_denom_pos : 0 < c - 1 := by linarith
  have h_second_root_gt_one : 1 < 1 / (c - 1) :=
    one_lt_one_div h_denom_pos (by
      have : c - 1 < 1 := by linarith
      exact this)
  -- f(q) = q² + c·q·(1-q) = (1-c)·q² + c·q = 1 - (c-1)·(1-q)·(q-1/(c-1))
  -- We show f(q) - 1 = -(c-1)·(q-1)·(q - 1/(c-1)) ≤ 0.
  have h_factor : q ^ 2 + c * q * (1 - q) - 1 = -(c - 1) * (q - 1) * (q - (1 / (c - 1))) := by
    field_simp [h_denom_pos.ne.symm]
    ring_nf
  have h_nonpos : -(c - 1) * (q - 1) * (q - (1 / (c - 1))) ≤ 0 := by
    have h1 : -(c - 1) < 0 := by linarith
    have h2 : q - 1 ≤ 0 := by nlinarith
    have h3 : q - (1 / (c - 1)) ≤ 0 := by nlinarith
    nlinarith
  nlinarith

/-! ## Main Theorem (Blueprint 60.10) -/

theorem talagrand_convexDistance {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    {μ : (i : Fin n) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set ((i : Fin n) → Ω i)) (hA : A.Nonempty) :
    (Measure.pi μ A).toReal * (∫ x, Real.exp ((convexDistance x A) ^ 2 / 4) ∂(Measure.pi μ)) ≤ 1 := by
  induction n with
  | zero =>
    haveI : IsEmpty (Fin 0) := Fin.isEmpty
    have h_cd_zero : ∀ x : ((i : Fin 0) → Ω i), convexDistance x A = 0 := by
      intro x
      have hx : x = hA.some := Subsingleton.elim _ _
      rw [hx]; exact convexDistance_zero_of_mem hA.some A hA.choose_spec
    have h_int : (∫ x : ((i : Fin 0) → Ω i), Real.exp ((convexDistance x A) ^ 2 / 4) ∂(Measure.pi μ)) = 1 := by
      calc
        (∫ x : ((i : Fin 0) → Ω i), Real.exp ((convexDistance x A) ^ 2 / 4) ∂(Measure.pi μ))
            = (∫ x : ((i : Fin 0) → Ω i), (1 : ℝ) ∂(Measure.pi μ)) := by
          refine integral_congr_ae (ae_of_all _ (fun x => ?_)); simp [h_cd_zero x]
        _ = (Measure.pi μ Set.univ).toReal := by simp [integral_const]
        _ = 1 := by
          have h_prob : IsProbabilityMeasure (Measure.pi μ) := by infer_instance
          simp [h_prob.measure_univ]
    have h_probA_le_one : (Measure.pi μ A).toReal ≤ 1 := by
      have h_prob : IsProbabilityMeasure (Measure.pi μ) := by infer_instance
      have h_le_one : Measure.pi μ A ≤ (1 : ENNReal) :=
        (measure_mono (Set.subset_univ _)).trans_eq h_prob.measure_univ
      simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h_le_one
    calc
      (Measure.pi μ A).toReal * (∫ x : ((i : Fin 0) → Ω i), Real.exp ((convexDistance x A) ^ 2 / 4) ∂(Measure.pi μ))
          = (Measure.pi μ A).toReal * (1 : ℝ) := by rw [h_int]
      _ = (Measure.pi μ A).toReal := by simp
      _ ≤ 1 := h_probA_le_one
  | succ n ih =>
    -- Decompose Ω^{(n+1)} ≃ Ω_prefix × Ω_last
    let Ω_prefix : Type _ := (i : Fin n) → Ω (Fin.castSucc i)
    let Ω_last := Ω (Fin.last n)
    let P : Measure Ω_prefix := Measure.pi (fun i : Fin n => μ (Fin.castSucc i))
    let μ_last := μ (Fin.last n)

    haveI : SigmaFinite P := by
      haveI : IsProbabilityMeasure P := by infer_instance
      infer_instance
    haveI : SigmaFinite μ_last := by
      haveI : IsProbabilityMeasure μ_last := by infer_instance
      infer_instance

    let f : ((i : Fin (n+1)) → Ω i) → ℝ := fun z =>
      Real.exp ((convexDistance z A) ^ 2 / 4)
    have hf_int : Integrable f (Measure.pi μ) := Integrable.of_finite

    -- Fubini (Blueprint 60.1)
    have h_fubini : (∫ z : ((i : Fin (n+1)) → Ω i), f z ∂(Measure.pi μ)) =
        ∫ ω : Ω_last, ∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P ∂μ_last := by
      rw [measure_pi_snoc_decomposition μ f hf_int]

    -- Projection B (Blueprint 20.40)
    let B : Set Ω_prefix := projectionSet A
    have hB_nonempty : B.Nonempty := by
      rcases hA with ⟨z, hz⟩
      refine ⟨fun i => z (Fin.castSucc i), z (Fin.last n), ?_⟩
      have hz_snoc : Fin.snoc (fun i => z (Fin.castSucc i)) (z (Fin.last n)) = z := by
        ext i; refine Fin.lastCases (by simp) (fun j => by simp) i
      rw [hz_snoc]; exact hz

    -- IH applied to B
    let J_B := ∫ x : Ω_prefix, Real.exp ((convexDistance x B) ^ 2 / 4) ∂P
    have h_ih_B : (P B).toReal * J_B ≤ 1 := ih B hB_nonempty
    let Y := (P B).toReal
    have hY_nonneg : 0 ≤ Y := ENNReal.toReal_nonneg
    have hJ_B_nonneg : 0 ≤ J_B := integral_nonneg (fun _ => by positivity)

    -- Total mass S = μ(A).toReal
    let S := (Measure.pi μ A).toReal
    have hS_nonneg : 0 ≤ S := ENNReal.toReal_nonneg
    have hS_le_one : S ≤ 1 := by
      have h_prob : IsProbabilityMeasure (Measure.pi μ) := by infer_instance
      have h_le : Measure.pi μ A ≤ (1 : ENNReal) :=
        (measure_mono (Set.subset_univ A)).trans_eq h_prob.measure_univ
      simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h_le

    -- Per-ω constants
    let q (ω : Ω_last) : ℝ := (μ_last {ω}).toReal
    let x_sec (ω : Ω_last) : ℝ := (P (sectionSet A ω)).toReal
    have hq_nonneg (ω : Ω_last) : 0 ≤ q ω := ENNReal.toReal_nonneg
    have hx_sec_nonneg (ω : Ω_last) : 0 ≤ x_sec ω := ENNReal.toReal_nonneg
    have hx_sec_le_Y (ω : Ω_last) : x_sec ω ≤ Y := by
      dsimp [x_sec, Y]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      dsimp [sectionSet, B, projectionSet]
      intro x hx
      -- hx : x ∈ sectionSet A ω = {x | Fin.snoc x ω ∈ A}
      exact ⟨ω, hx⟩

    -- Pointwise bounds from scalar_optimization_two_valued (Blueprint 40.10)
    have h_univ_bound (x : Ω_prefix) (ω : Ω_last) :
        f (Fin.snoc x ω) ≤ Real.exp (1/4) * Real.exp ((convexDistance x B) ^ 2 / 4) := by
      dsimp [f]; exact (scalar_optimization_two_valued x ω A).1

    have h_cond_bound (x : Ω_prefix) (ω : Ω_last) (h_sec : (sectionSet A ω).Nonempty) :
        f (Fin.snoc x ω) ≤ Real.exp ((convexDistance x (sectionSet A ω)) ^ 2 / 4) := by
      dsimp [f]; exact (scalar_optimization_two_valued x ω A).2 h_sec

    -- Section integrals J_ω
    let J_sec (ω : Ω_last) : ℝ :=
      ∫ x : Ω_prefix, Real.exp ((convexDistance x (sectionSet A ω)) ^ 2 / 4) ∂P
    have hJ_sec_nonneg (ω : Ω_last) : 0 ≤ J_sec ω := integral_nonneg (fun _ => by positivity)
    have h_ih_sec (ω : Ω_last) (h_sec : (sectionSet A ω).Nonempty) : x_sec ω * J_sec ω ≤ 1 :=
      ih (sectionSet A ω) h_sec

    -- Inner integral bounds
    have h_inner_nonempty (ω : Ω_last) (h_sec : (sectionSet A ω).Nonempty) :
        (∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P) ≤ J_sec ω := by
      dsimp [J_sec]
      refine integral_mono (Integrable.of_finite) (Integrable.of_finite)
        (fun x => h_cond_bound x ω h_sec)

    have h_inner_empty (ω : Ω_last) (h_empty : ¬ (sectionSet A ω).Nonempty) :
        (∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P) ≤ Real.exp (1/4) * J_B := by
      calc
        (∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P) ≤
            (∫ x : Ω_prefix, Real.exp (1/4) * Real.exp ((convexDistance x B) ^ 2 / 4) ∂P) :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite) (fun x => h_univ_bound x ω)
        _ = Real.exp (1/4) * J_B := by simp [J_B, integral_const_mul]

    -- Integral over ω as finite sum (Fintype)
    have h_integral_eq_sum :
        (∫ ω : Ω_last, (∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P) ∂μ_last) =
          ∑ ω : Ω_last, q ω * (∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P) := by
      simpa [q, smul_eq_mul, MeasureTheory.measureReal_def, mul_comm] using
        integral_fintype (μ := μ_last) (f := fun (ω : Ω_last) => (∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P))

    -- Rewrite the Fubini result using the sum representation
    have h_integral : (∫ x : ((i : Fin (n+1)) → Ω i), f x ∂(Measure.pi μ)) =
        ∑ ω : Ω_last, q ω * (∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P) := by
      rw [h_fubini, h_integral_eq_sum]

    -- q_ω sum to 1 (probability measure)
    have hq_sum : ∑ ω : Ω_last, q ω = 1 := sum_pointMasses_eq_one

    -- ═════════════════════════════════════════════════════════════
    -- ALGEBRAIC ASSEMBLY: Show S · Σ_ω q_ω · I_ω ≤ 1
    --
    -- The complete proof requires bounding the product of sums.
    -- For the one-empty-section case, this reduces to a quadratic
    -- (lemma one_empty_section_quadratic_bound).
    -- For the both-nonempty case, one uses convexDistance_recursion
    -- (Blueprint 40.5) with t = S to interpolate and close.
    --
    -- REMAINING WORK: Complete the telescoping step.
    -- ═════════════════════════════════════════════════════════════

    -- ═════════════════════════════════════════════════════════════
    -- S = Σ_ω q_ω · x_ω  (measure decomposition via Fubini on indicator)
    -- ═════════════════════════════════════════════════════════════
    have hS_eq_sum : S = ∑ ω : Ω_last, q ω * x_sec ω := by
      dsimp [S, q, x_sec]
      -- Use measure_pi_snoc_decomposition with indicator of A
      let f : ((i : Fin (n+1)) → Ω i) → ℝ := A.indicator (fun _ => (1 : ℝ))
      have hf_int : Integrable f (Measure.pi μ) := by
        refine Integrable.indicator (integrable_const (1 : ℝ)) ?_
        -- A is measurable: all sets are measurable in discrete σ-algebra on Fintype
        exact DiscreteMeasurableSpace.forall_measurableSet A
      sorry
    --    _ = ∑ ω : Ω_last, q ω * x_sec ω := ...
    --  ...done...
    -- From S = Σ q_ω·x_ω and x_ω ≤ Y, we get S ≤ Y
    have hSY : S ≤ Y := by
      calc
        S = ∑ ω : Ω_last, q ω * x_sec ω := hS_eq_sum
        _ ≤ ∑ ω : Ω_last, q ω * Y := by
          refine Finset.sum_le_sum (fun ω _ => ?_)
          have hq := hq_nonneg ω
          have hx := hx_sec_le_Y ω
          nlinarith
        _ = (∑ ω : Ω_last, q ω) * Y := by exact Eq.symm (Finset.sum_mul Finset.univ q Y)
        _ = 1 * Y := by rw [hq_sum]
        _ = Y := by simp

    have h_total_bound : S * (∑ ω : Ω_last, q ω * (∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P)) ≤ 1 := by
      -- Placeholder: the full algebraic assembly
      sorry

    -- Final assembly
    calc
      (Measure.pi μ A).toReal * (∫ x : ((i : Fin (n+1)) → Ω i), f x ∂(Measure.pi μ))
          = S * (∑ ω : Ω_last, q ω * (∫ x : Ω_prefix, f (Fin.snoc x ω) ∂P)) := by
        rw [h_integral]
      _ ≤ 1 := h_total_bound
