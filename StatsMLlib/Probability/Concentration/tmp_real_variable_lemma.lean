import StatsMLlib.Probability.Concentration.ConvexDistance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring.RingNF

/-!
# Talagrand real-variable lemma (Blueprint item 60.7)

Classical real-variable lemma of Talagrand's convex distance inequality:
for `0 < r ≤ 1` there exists `t ∈ [0,1]` with `exp ((1-t)²/4) · r^(-t) ≤ 2 - r`.

The optimal choice is `t = max 0 (1 + 2·log r)`, with a case split at `r = e^(-1/2)`.

## Main statement

* `talagrand_real_variable_lemma` — the real-variable lemma.
-/

open Set

noncomputable section

/-- The function `u ↦ exp (u - u²) + exp (-u)` appearing in the case-2 inequality
of Talagrand's real-variable lemma. -/
noncomputable def talagrandCase2Fun (x : ℝ) : ℝ :=
  Real.exp (x - x^2) + Real.exp (-x)

/-- For `0 ≤ u ≤ 1/2`, `exp (u - u²) + exp (-u) ≤ 2`.
This is the key case-2 inequality of the real-variable lemma, proved via
`antitoneOn_of_deriv_nonpos` applied to `talagrandCase2Fun`:
`h'(u) = (1-2u)·exp(u-u²) - exp(-u) ≤ 0` since `log(1-2u) ≤ -2u ≤ u² - 2u`. -/
lemma talagrand_real_variable_case2 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1/2) :
    Real.exp (u - u^2) + Real.exp (-u) ≤ 2 := by
  have hconv : Convex ℝ (Icc (0:ℝ) (1/2:ℝ)) := convex_Icc (0:ℝ) (1/2:ℝ)
  have hdiff_all : Differentiable ℝ talagrandCase2Fun := by
    unfold talagrandCase2Fun
    exact (Real.differentiable_exp.comp (differentiable_id.sub (differentiable_pow 2))).add
      (Real.differentiable_exp.comp differentiable_neg)
  have hcont : ContinuousOn talagrandCase2Fun (Icc (0:ℝ) (1/2:ℝ)) :=
    hdiff_all.continuous.continuousOn
  have hdiff : DifferentiableOn ℝ talagrandCase2Fun (interior (Icc (0:ℝ) (1/2:ℝ))) :=
    hdiff_all.differentiableOn
  have hderiv : ∀ x ∈ interior (Icc (0:ℝ) (1/2:ℝ)), deriv talagrandCase2Fun x ≤ 0 := by
    intro x hx
    have hx1 : x < 1/2 := by
      have hx' : x ∈ Ioo (0:ℝ) (1/2:ℝ) := by
        simpa [interior_Icc] using hx
      exact hx'.2
    have hinner : HasDerivAt (fun y : ℝ => y - y^2) (1 - 2*x) x := by
      have hpow : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
        simpa using (hasDerivAt_pow 2 x)
      exact (hasDerivAt_id' x).sub hpow
    have h1 := HasDerivAt.exp hinner
    have h2 := HasDerivAt.exp (hasDerivAt_neg' (x := x))
    have hderiv_eq : deriv talagrandCase2Fun x =
        (1 - 2*x) * Real.exp (x - x^2) - Real.exp (-x) := by
      unfold talagrandCase2Fun
      have hfeq : (fun y : ℝ => Real.exp (y - y^2) + Real.exp (-y)) =
          (fun y : ℝ => Real.exp (y - y^2)) + (fun y : ℝ => Real.exp (-y)) := by
        ext y
        simp
      rw [hfeq]
      simpa [sub_eq_add_neg, mul_comm, mul_neg] using (h1.add h2).deriv
    have hpos : 0 < 1 - 2*x := by nlinarith [hx1]
    have hlog1 : Real.log (1 - 2*x) ≤ -2*x := by
      simpa using Real.log_le_sub_one_of_pos hpos
    have hlog2 : Real.log (1 - 2*x) ≤ x^2 - 2*x := by nlinarith [hlog1, sq_nonneg x]
    have hexp : (1 - 2*x) * Real.exp (x - x^2) ≤ Real.exp (-x) := by
      have h' : Real.exp (Real.log (1 - 2*x) + (x - x^2)) ≤ Real.exp (-x) :=
        Real.exp_le_exp.mpr (by nlinarith [hlog2])
      rwa [Real.exp_add, Real.exp_log hpos] at h'
    nlinarith [hderiv_eq, hexp]
  have hanti : AntitoneOn talagrandCase2Fun (Icc (0:ℝ) (1/2:ℝ)) :=
    antitoneOn_of_deriv_nonpos hconv hcont hdiff hderiv
  have h0mem : (0:ℝ) ∈ Icc (0:ℝ) (1/2:ℝ) := ⟨by norm_num, by norm_num⟩
  have humem : u ∈ Icc (0:ℝ) (1/2:ℝ) := ⟨hu0, hu1⟩
  have hle := hanti h0mem humem hu0
  change Real.exp (u - u^2) + Real.exp (-u) ≤ Real.exp (0 - 0^2) + Real.exp (-0) at hle
  norm_num [Real.exp_zero] at hle
  exact hle

/-- Talagrand's real-variable lemma (Blueprint item 60.7):
for `0 < r ≤ 1` there exists `t ∈ [0,1]` such that
`exp ((1-t)²/4) · r^(-t) ≤ 2 - r`. -/
lemma talagrand_real_variable_lemma {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ t ∈ Icc (0:ℝ) 1, Real.exp ((1 - t)^2 / 4) * r ^ (-t) ≤ 2 - r := by
  let t : ℝ := max 0 (1 + 2 * Real.log r)
  refine ⟨t, ?_, ?_⟩
  · constructor
    · exact le_max_left 0 (1 + 2 * Real.log r)
    · rw [max_le_iff]
      exact ⟨by norm_num, by
        have hlog : Real.log r ≤ 0 := (Real.log_le_iff_le_exp hr0).2 (by simpa using hr1)
        nlinarith⟩
  · by_cases hcase : r ≤ Real.exp (-(1/2:ℝ))
    · -- Case 1: r ≤ e^(-1/2), so t = 0 and it suffices to show exp(1/4) ≤ 2 - r
      have ht0 : t = 0 := by
        dsimp [t]
        have hlog : Real.log r ≤ -(1/2:ℝ) := (Real.log_le_iff_le_exp hr0).2 hcase
        exact max_eq_left (by nlinarith [hlog] : 1 + 2 * Real.log r ≤ 0)
      have h_exp_quarter : Real.exp ((1:ℝ)/4) < (4/3:ℝ) := by
        have := Real.exp_bound_div_one_sub_of_interval' (x := (1/4:ℝ)) (by norm_num) (by norm_num)
        norm_num at this
        exact this
      have h_exp_half : (3/2:ℝ) ≤ Real.exp (1/2) := by
        have := Real.add_one_le_exp (1/2 : ℝ)
        norm_num at this ⊢
        exact this
      have h_exp_neg_half : Real.exp (-(1/2:ℝ)) ≤ (2/3:ℝ) := by
        have h := Real.add_one_le_exp (1/2 : ℝ)
        have hmul : Real.exp (-(1/2:ℝ)) * (3/2:ℝ) ≤ 1 := by
          calc
            Real.exp (-(1/2:ℝ)) * (3/2:ℝ) ≤ Real.exp (-(1/2:ℝ)) * Real.exp (1/2) := by
              exact mul_le_mul_of_nonneg_left (by norm_num at h ⊢; exact h) (Real.exp_pos _).le
            _ = 1 := by
              rw [← Real.exp_add]
              norm_num
        nlinarith [hmul]
      have h_main : (4/3:ℝ) ≤ 2 - r := by nlinarith [h_exp_neg_half, hcase]
      calc
        Real.exp ((1 - t)^2 / 4) * r ^ (-t) = Real.exp ((1:ℝ)/4) := by
          rw [ht0]
          norm_num
        _ ≤ 2 - r := by nlinarith [h_exp_quarter, h_main]
    · -- Case 2: r > e^(-1/2), so t = 1 + 2·log r; set u = -log r ∈ [0, 1/2]
      have hlog_ge : -(1/2:ℝ) ≤ Real.log r := by
        have h' : ¬ Real.log r ≤ -(1/2:ℝ) := by
          intro hh
          exact hcase ((Real.log_le_iff_le_exp hr0).1 hh)
        exact le_of_lt (lt_of_not_ge h')
      have hteq : t = 1 + 2 * Real.log r := by
        dsimp [t]
        rw [max_comm]
        exact max_eq_left (by nlinarith [hlog_ge] : 0 ≤ 1 + 2 * Real.log r)
      let u : ℝ := -Real.log r
      have hu0 : 0 ≤ u := by
        dsimp [u]
        have hlog : Real.log r ≤ 0 := (Real.log_le_iff_le_exp hr0).2 (by simpa using hr1)
        nlinarith
      have hu1 : u ≤ 1/2 := by
        dsimp [u]
        nlinarith [hlog_ge]
      have haux : Real.exp (u - u^2) + Real.exp (-u) ≤ 2 :=
        talagrand_real_variable_case2 hu0 hu1
      calc
        Real.exp ((1 - t)^2 / 4) * r ^ (-t)
            = Real.exp ((Real.log r)^2) * Real.exp (Real.log r * -t) := by
          have hsq : (1 - t)^2 / 4 = (Real.log r)^2 := by
            rw [hteq]
            ring_nf
          rw [hsq, Real.rpow_def_of_pos hr0]
        _ = Real.exp ((Real.log r)^2 + Real.log r * -t) := by rw [Real.exp_add]
        _ = Real.exp (u - u^2) := by
          dsimp [u]
          rw [hteq]
          congr 1
          ring
        _ ≤ 2 - Real.exp (-u) := by nlinarith [haux]
        _ = 2 - r := by
          rw [← Real.exp_log hr0]
          congr 1
          dsimp [u]
          congr 1
          ring
