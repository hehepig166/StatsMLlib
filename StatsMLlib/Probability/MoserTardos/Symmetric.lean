/-
Copyright (c) 2026 Zhu Zekai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhu Zekai
-/
import StatsMLlib.Probability.MoserTardos.Basic

/-!
# The symmetric form of the Moser–Tardos Lovász Local Lemma

This file proves the symmetric form of the constructive Lovász Local Lemma
(`moserTardos_symmetric`, blueprint item 70.1): if every bad event has probability at
most `p`, every event has overlap-graph degree at most `d ≥ 1`, and
`e * p * (d + 1) ≤ 1`, then some full assignment avoids every bad event. The proof
instantiates `moserTardos_exists` (60.5) with the constant Moser–Tardos vector
`x i = 1 / (d + 1)`, discharging its LLL condition from the symmetric bound
`p ≤ (1 / (d + 1)) * (d / (d + 1)) ^ d`.

## Main results

* `moserTardos_symmetric`: the symmetric form — under `hp`, `hd`, `hd1` and `hcond`
  above, there exists an assignment `σ : Π j, Ω j` avoiding every bad event `A i`.
-/

set_option autoImplicit false
set_option pp.unicode.fun true

noncomputable section

namespace MoserTardos

universe u v

open scoped BigOperators
open MeasureTheory
open scoped ENNReal

/-! ## The symmetric form (70.1) -/

section Symmetric

variable {ι : Type u} [instDecidableEqι : DecidableEq ι] [instInhabitedι : Inhabited ι]
  [Fintype ι]
variable {κ : Type u} [DecidableEq κ] [Fintype κ]
variable {Ω : κ → Type v} [∀ j, MeasurableSpace (Ω j)]
variable (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
variable (vbl : ι → Finset κ)
variable (A : ι → Set (Π j, Ω j))
variable (hA : ∀ i, MeasurableSet (A i))
variable (hdet : ∀ i, DeterminedBy (A i) (vbl i))
variable (pick : {S : Set ι // S.Nonempty} → ι)
variable (hpick : ∀ S, pick S ∈ S.1)

/-- The symmetric form of the constructive Lovász Local Lemma: if every bad event has
probability at most `p`, every event has overlap-graph degree at most `d ≥ 1`, and
`e * p * (d + 1) ≤ 1`, then some full assignment avoids every bad event. The
Moser–Tardos vector is the constant vector `1 / (d + 1)`. -/
theorem moserTardos_symmetric (Ω : κ → Type v) [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (vbl : ι → Finset κ) (A : ι → Set (Π j, Ω j)) (hA : ∀ i, MeasurableSet (A i))
    (hdet : ∀ i, DeterminedBy (A i) (vbl i))
    {p : ℝ} {d : ℕ} (hp : ∀ i, μπ μ (A i) ≤ ENNReal.ofReal p)
    (hd : ∀ i, (overlapGraph vbl).degree i ≤ d) (hd1 : 1 ≤ d)
    (hcond : Real.exp 1 * p * (d + 1) ≤ 1)
    (pick : {S : Set ι // S.Nonempty} → ι) (hpick : ∀ S, pick S ∈ S.1) :
    ∃ σ : Π j, Ω j, ∀ i, σ ∉ A i := by
  classical
  let x : ι → ℝ := fun _ => ((d : ℝ) + 1)⁻¹
  have hx₀ : ∀ i, 0 ≤ x i := by
    intro i
    exact inv_nonneg.mpr (by positivity)
  have hx₁ : ∀ i, x i < 1 := by
    intro i
    exact inv_lt_one_of_one_lt₀ (by
      have hdpos : (0 : ℝ) < (d : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
      linarith)
  have hLLL : ∀ i, μπ μ (A i) ≤ ENNReal.ofReal
      (x i * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j)) := by
    intro i
    have hchain : p ≤ x i * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j) := by
      have hstep1 : p ≤ 1 / (Real.exp 1 * ((d : ℝ) + 1)) := by
        rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) (by positivity))]
        nlinarith [hcond]
      have hd0 : (d : ℝ) ≠ 0 := by
        have hdpos : (0 : ℝ) < (d : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
        exact ne_of_gt hdpos
      have hdeq : (d : ℝ) / ((d : ℝ) + 1) = 1 / (1 + (d : ℝ)⁻¹) := by
        field_simp [hd0]
      have hbase : 0 < 1 + (d : ℝ)⁻¹ := by positivity
      have hstep2 : 1 / (Real.exp 1 * ((d : ℝ) + 1)) ≤
          ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
        have hrecip : 1 / Real.exp 1 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
          calc
            1 / Real.exp 1 ≤ 1 / (1 + (d : ℝ)⁻¹) ^ d :=
              one_div_le_one_div_of_le (pow_pos hbase d)
                (Real.one_add_inv_pow_le_exp (n := d))
            _ = ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
              rw [← one_div_pow, hdeq]
        calc
          1 / (Real.exp 1 * ((d : ℝ) + 1)) = ((d : ℝ) + 1)⁻¹ * (1 / Real.exp 1) := by
            rw [← one_div_mul_one_div]
            ring
          _ ≤ ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) + 1)) ^ d :=
            mul_le_mul_of_nonneg_left hrecip (inv_nonneg.mpr (by positivity))
      have hstep3 : ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) + 1)) ^ d ≤
          x i * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j) := by
        have hbase0 : 0 ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
        have hbase1 : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have hpow : ((d : ℝ) / ((d : ℝ) + 1)) ^ d ≤
            ((d : ℝ) / ((d : ℝ) + 1)) ^ ((overlapGraph vbl).neighborFinset i).card :=
          pow_le_pow_of_le_one hbase0 hbase1 (by simpa using (hd i))
        have hmul : ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) + 1)) ^ d ≤
            ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) + 1)) ^
              ((overlapGraph vbl).neighborFinset i).card :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (by positivity))
        have hsub : 1 - ((d : ℝ) + 1)⁻¹ = (d : ℝ) / ((d : ℝ) + 1) := by
          field_simp
          ring
        calc
          ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) + 1)) ^ d
              ≤ ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) + 1)) ^
                ((overlapGraph vbl).neighborFinset i).card := hmul
          _ = x i * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j) := by
            change ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) + 1)) ^
                ((overlapGraph vbl).neighborFinset i).card =
              ((d : ℝ) + 1)⁻¹ * ∏ j ∈ (overlapGraph vbl).neighborFinset i,
                (1 - ((d : ℝ) + 1)⁻¹)
            rw [Finset.prod_const, hsub]
      calc
        p ≤ 1 / (Real.exp 1 * ((d : ℝ) + 1)) := hstep1
        _ ≤ ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) + 1)) ^ d := hstep2
        _ ≤ x i * ∏ j ∈ (overlapGraph vbl).neighborFinset i, (1 - x j) := hstep3
    exact (hp i).trans (ENNReal.ofReal_le_ofReal hchain)
  exact moserTardos_exists Ω μ vbl A hA hdet x hx₀ hx₁ hLLL pick hpick

end Symmetric

end MoserTardos

end
