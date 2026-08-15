/-
Copyright (c) 2026 Zhu Zekai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhu Zekai
-/
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Variable model for the Moser–Tardos algorithm

This file sets up the random variables of the Moser–Tardos resampling algorithm: for each
variable `j : κ` there is a value space `Ω j` with probability law `μ j`, and the algorithm
runs against a **truncated resampling table** `ΩN N Ω` with `N + 1` rows per variable (the
cumulative-row convention of the notes §7: a variable resampled `s` times holds the value of
row `s`, so an execution of up to `N` steps can reach row `N`).

## Main definitions

* `ΩN N Ω`: the truncated resampling table — for every pair `(j, r)` of a variable `j : κ` and
  a row `r : Fin (N + 1)`, one value in `Ω j`. The table is indexed by the sigma type
  `Σ _ : κ, Fin (N + 1)` so that its law is literally `Measure.pi` (survey A §5.5).
* `ΩN.instMeasurableSpace`: the product measurable space on the table (needed because typeclass
  search does not unfold the semireducible `def ΩN` when elaborating `Measure (ΩN N Ω)`).
* `μN N μ`: the law of the table — the product measure over the pairs `(j, r)`, where the
  coordinate `(j, r)` has law `μ j`.
* `μπ μ`: the joint law on `Π j, Ω j` — the product measure over the variables.

## Main results

* `μN.instIsProbabilityMeasure`: if every `μ j` is a probability measure, so is `μN N μ`.
* `μπ.instIsProbabilityMeasure`: if every `μ j` is a probability measure, so is `μπ μ`.

## References

The resampling-table model follows the Moser–Tardos notes, §7 ([moserTardos2010]).
-/

set_option autoImplicit false
set_option pp.unicode.fun true

open MeasureTheory

universe u v

namespace MoserTardos

variable {κ : Type u} [Fintype κ]
variable {Ω : κ → Type v} [∀ j, MeasurableSpace (Ω j)]
variable {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]

/-- The truncated resampling table for `N` steps: one value in `Ω j` for every pair `(j, r)`
of a variable `j : κ` and a row `r : Fin (N + 1)`. The extra row (`N + 1` instead of `N`)
is the cumulative-row convention: a variable resampled `s` times holds the value of row `s`,
and an execution of up to `N` steps can resample one variable `N` times, reaching row `N`.

The table is indexed by the sigma type `Σ _ : κ, Fin (N + 1)` (not the curried
`Π j : κ, Fin (N + 1) → Ω j`) so that its law `μN` is literally `Measure.pi` over the pairs —
the curried form would need a pushforward equivalence for the measure (survey A §5.5). -/
def ΩN (N : ℕ) (Ω : κ → Type v) : Type (max u v) :=
  Π p : Σ _ : κ, Fin (N + 1), Ω p.1

/-- The product measurable space on the truncated resampling table. Needed because typeclass
search does not unfold the (semireducible) `def ΩN` when synthesizing the instance argument of
`Measure (ΩN N Ω)`. -/
instance ΩN.instMeasurableSpace (N : ℕ) : MeasurableSpace (ΩN N Ω) := by
  dsimp [ΩN]
  infer_instance

/-- The law of the truncated resampling table: the product measure over the pairs `(j, r)`,
with each pair having law `μ j`. -/
noncomputable def μN (N : ℕ) (μ : ∀ j, Measure (Ω j)) : Measure (ΩN N Ω) :=
  Measure.pi (fun p : Σ _ : κ, Fin (N + 1) => μ p.1)

instance μN.instIsProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (μN N μ) := by
  -- `change` is needed: after unfolding `μN`, the goal's *class* argument is still the
  -- constant `ΩN N Ω`, which typeclass search does not reduce, so it misses the instance
  -- `Measure.pi.instIsProbabilityMeasure` (whose class argument is a literal Pi type).
  change IsProbabilityMeasure (Measure.pi (fun p : Σ _ : κ, Fin (N + 1) => μ p.1))
  infer_instance

/-- The joint law on `Π j, Ω j`: the product measure over the variables. -/
noncomputable def μπ (μ : ∀ j, Measure (Ω j)) : Measure (Π j, Ω j) := Measure.pi μ

instance μπ.instIsProbabilityMeasure : IsProbabilityMeasure (μπ μ) := by
  dsimp [μπ]
  infer_instance

end MoserTardos
