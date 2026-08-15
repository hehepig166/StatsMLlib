/-
Copyright (c) 2026 Zhu Zekai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhu Zekai
-/
import StatsMLlib.Probability.MoserTardos.VariableModel

/-!
# Resampling step of the Moser–Tardos algorithm

This file defines the one-step transition of the truncated Moser–Tardos resampling
algorithm: the state counts how many rows each variable has consumed, `assign` reads the
table at the current rows, and `step` resamples one violated event whose variable rows are
all still available, carrying the picked event as a certificate. It also defines the
truncated run (`run`/`count`) and the stopping time `R` at which the run first has no
violated event, together with the padded execution log (`log`/`countLog`): the event
resampled at each integer time before `R`, and `none` at and after `R`.

## Main definitions

* `State N`: the state of the truncated run — for each variable `j : κ` the number of rows
  it has consumed, as a row index `Fin (N + 1)`.
* `assign`: the assignment determined by a state `c` on a table `ω` — variable `j` holds
  the value in row `c j` of the table (`ω ⟨j, c j⟩`, total by `c j : Fin (N + 1)`).
* `Avail`: the events that are currently violated and whose variable rows are all still
  available (`(c j : ℕ) < N`).
* `Payload`: the certificate carried by a step that resamples event `e` — `e` is violated
  under the current assignment and all its variable rows are still available.
* `step`: one step of the resampling algorithm — if some event is available, pick one via
  `pick`/`hpick`, advance the row counts of exactly its variables by one (the certificate
  supplies the `Fin` bound), and return the new state with the picked event; otherwise
  freeze.
* `run`: the truncated run of the resampling algorithm — entry `t : Fin (N + 1)` is the
  pair (counts *before* step `t`, event of step `t` as the certificate-carrying `Option`),
  built by `Fin.induction`; once the option is `none` the recursion freezes.
* `count`: the row counts before step `t` — the state component of `run ω t`.
* `Violated`: some event is violated at state `c` — the compressed concept behind the
  per-event predicate `assign ω c ∈ A i`.
* `NoViolation`: at (integer) time `t`, no event is violated by the assignment of the run's
  state before step `t` — the ℕ-typed ∃-`ht` predicate `R`'s `Nat.find` searches over.
* `R`: the stopping time — the least `t ≤ N` with no violated event, or `N` if the run
  stays violated through step `N`.
* `log`: the padded execution log — the event resampled at (integer) time `t`, or `none`
  once the run has reached the stopping time (the pinned `if t < R` form; see the
  declaration docstring).
* `countLog`: the number of times a log resampled event `i` — `#{t < N : Λ ω t = some i}`.

## Main results

* `step_fst_val_eq_of_mem`: when the step resampled event `e`, the row count of each
  variable of `e` advanced by exactly one.
* `step_fst_eq_of_not_mem`: variables outside `vbl e` keep their row counts.
* `step_fst_eq_of_none`: when no event is available the state freezes.
* `run_count_le`: the rows-never-run-out invariant — after `t` steps each variable has
  consumed at most `t` rows, so the availability guard never bites before `N` steps.
* `R_le`: the stopping time never exceeds `N`.
* `NoViolation_fin_iff`: the `Fin`-indexed form of `NoViolation` is definitionally the
  finite boolean combination `∀ i, assign ω (count ω t) ∉ A i`.
* `R_lt_N_iff`: `R < N` holds exactly when some proper time `t : Fin N` already has no
  violated event.
* `run_snd_eq_step`: the run's option at `t` is the step at the run's state before `t`.
* `run_snd_eq_some_of_Avail_ne`: an available event makes the run's option `some`.
* `run_step_of_lt_R`: before the stopping time the run takes a genuine step.
* `log_eq_none_of_R_le`: the log is `none` at and after the stopping time.
* `log_ne_none_iff_lt_R`: `log ω t ≠ none` exactly before the stopping time.

## References

The one-step transition follows the Moser–Tardos notes, §4 ([moserTardos2010]).
-/

set_option autoImplicit false
set_option pp.unicode.fun true

open MeasureTheory

universe u v

namespace MoserTardos

section Step

variable {ι : Type u}
variable {κ : Type u} [Fintype κ]
variable {Ω : κ → Type v} [∀ j, MeasurableSpace (Ω j)]
variable {N : ℕ}
variable (vbl : ι → Finset κ)
variable (A : ι → Set (Π j, Ω j))
variable (pick : {S : Set ι // S.Nonempty} → ι)
variable (hpick : ∀ S, pick S ∈ S.1)

-- No declaration in this section needs `[Fintype κ]` or `[∀ j, MeasurableSpace (Ω j)]`
-- (none of the defs below uses them, and Lean's theorem auto-include would still add the
-- instance binders to every theorem whose header mentions `κ`/`Ω` — cf. the
-- `section OverlapGraph` omit in `VariableModel`), so omit them for clean signatures.
omit [Fintype κ]
omit [∀ j, MeasurableSpace (Ω j)]

/-- The state of the truncated run: for each variable `j`, the number of rows it has
consumed, i.e. how many times it has been resampled so far, as a row index `Fin (N + 1)`.
The `N + 1` rows match the table `ΩN N Ω`: a variable resampled at every one of `N` steps
reaches row `N` and must not overflow. -/
def State (N : ℕ) := κ → Fin (N + 1)

/-- The assignment determined by a state `c` on a table `ω`: variable `j` holds the value in
row `c j` of the table. The table is Sigma-indexed (`ΩN`), so the row is read as
`ω ⟨j, c j⟩` — total because `c j : Fin (N + 1)`, and `⟨j, c j⟩.1 = j` definitionally. -/
def assign (ω : ΩN N Ω) (c : State (κ := κ) N) : Π j, Ω j := fun j => ω ⟨j, c j⟩

/-- The events that are currently violated (`assign ω c ∈ A i`) and whose variable rows are
all still available (`(c j : ℕ) < N`). The availability guard exists only to keep `step`
total; by `run_count_le` (20.2) it never bites before `N` steps. The explicit `ℕ` coercion
is mandatory: mathlib v4.32.0 has no heterogeneous `LT (Fin n) ℕ` instance. -/
def Avail (ω : ΩN N Ω) (c : State (κ := κ) N) : Set ι :=
  {i | assign ω c ∈ A i ∧ ∀ j ∈ vbl i, (c j : ℕ) < N}

/-- The certificate carried by a step that resamples event `e`: `e` is violated under the
current assignment and all its variable rows are still available. Defeq to
`{e : ι // e ∈ Avail vbl A ω c}` (the `Avail` membership predicate is exactly this
predicate). -/
def Payload (ω : ΩN N Ω) (c : State N) :=
  {e : ι // assign ω c ∈ A e ∧ ∀ j ∈ vbl e, (c j : ℕ) < N}

/-- One step of the resampling algorithm: if some event is available (`Avail` nonempty),
pick one via `pick`/`hpick`, advance the row counts of exactly its variables by one (the
availability certificate supplies the `Fin` bound `Nat.succ_lt_succ (e.2.2 j hj)`), and
return the new state together with the picked event; otherwise freeze (`(c, none)`).
`classical` supplies the dite decidability, so no `[DecidableEq ι]`/`[DecidableEq κ]`
hypotheses are required. -/
noncomputable def step (ω : ΩN N Ω) (c : State (κ := κ) N) :
    State (κ := κ) N × Option (Payload vbl A ω c) := by
  classical
  exact
    if h : (Avail vbl A ω c).Nonempty then
      let e : Payload vbl A ω c :=
        ⟨pick ⟨Avail vbl A ω c, h⟩, hpick ⟨Avail vbl A ω c, h⟩⟩
      (fun j => if hj : j ∈ vbl e.1 then
          ⟨(c j : ℕ) + 1, Nat.succ_lt_succ (e.2.2 j hj)⟩
        else c j, some e)
    else (c, none)

/-- Step spec: when the step resampled event `e`, the row count of each variable of `e`
advanced by exactly one. (`if`-free conclusion, so no `Decidable` hypotheses.) -/
theorem step_fst_val_eq_of_mem {ω : ΩN N Ω} {c : State N} {e : Payload vbl A ω c} {j : κ}
    (h : (step vbl A pick hpick ω c).2 = some e) (hj : j ∈ vbl e.1) :
    (((step vbl A pick hpick ω c).1 j : Fin (N + 1)) : ℕ) = (c j : ℕ) + 1 := by
  unfold step at h ⊢
  split_ifs at h ⊢ with hAv
  · simp at h
    subst e
    simp [hj]

/-- Step spec: variables outside `vbl e` keep their row counts. -/
theorem step_fst_eq_of_not_mem {ω : ΩN N Ω} {c : State N} {e : Payload vbl A ω c} {j : κ}
    (h : (step vbl A pick hpick ω c).2 = some e) (hj : j ∉ vbl e.1) :
    (step vbl A pick hpick ω c).1 j = c j := by
  unfold step at h ⊢
  split_ifs at h ⊢ with hAv
  · simp at h
    subst e
    simp [hj]

/-- Step spec: when no event is available the state freezes. -/
theorem step_fst_eq_of_none {ω : ΩN N Ω} {c : State N}
    (h : (step vbl A pick hpick ω c).2 = none) :
    (step vbl A pick hpick ω c).1 = c := by
  unfold step at h ⊢
  split_ifs at h ⊢ with hAv
  · rfl

end Step

section Run

variable {ι : Type u}
variable {κ : Type u} [Fintype κ]
variable {Ω : κ → Type v} [∀ j, MeasurableSpace (Ω j)]
variable {N : ℕ}
variable (vbl : ι → Finset κ)
variable (A : ι → Set (Π j, Ω j))
variable (pick : {S : Set ι // S.Nonempty} → ι)
variable (hpick : ∀ S, pick S ∈ S.1)

-- No declaration in this section needs `[Fintype κ]` or `[∀ j, MeasurableSpace (Ω j)]`,
-- so omit them for clean signatures (matching `section Step`).
omit [Fintype κ]
omit [∀ j, MeasurableSpace (Ω j)]

/-- The truncated run: entry `t` is the pair (counts *before* step `t`, event of step `t`),
carried as the dependent Sigma `Σ c, Option (Payload vbl A ω c)` because `Payload` is
indexed by the state `c`. Once the option is `none` the recursion freezes (the `match`
keeps the same `c`) — exactly "the algorithm stops". `Fin.induction` over `Fin (N + 1)`;
`classical` supplies the dite decidability (the section carries no `[DecidableEq κ]`). -/
noncomputable def run (ω : ΩN N Ω) :
    Fin (N + 1) → Σ c : State (κ := κ) N, Option (Payload vbl A ω c) := by
  classical
  exact Fin.induction
    (⟨fun _ => 0, (step vbl A pick hpick ω (fun _ => 0)).2⟩)
    (fun _ (rec : Σ c : State (κ := κ) N, Option (Payload vbl A ω c)) =>
      let c := rec.1
      let c' := match rec.2 with
        | none => c
        | some e => fun j => if hj : j ∈ vbl e.1 then
            ⟨(c j : ℕ) + 1, Nat.succ_lt_succ (e.2.2 j hj)⟩
          else c j
      ⟨c', (step vbl A pick hpick ω c').2⟩)

/-- The row counts before step `t`: the state component of `run ω t`. -/
noncomputable def count (ω : ΩN N Ω) (t : Fin (N + 1)) : State (κ := κ) N :=
  (run vbl A pick hpick ω t).1

/-- The rows-never-run-out invariant: after `t` steps each variable has consumed at most
`t` rows, so at any time `t < N` every violated event is available and the availability
guard of `step` never bites before `N` steps. -/
theorem run_count_le (ω : ΩN N Ω) (t : Fin (N + 1)) (j : κ) :
    ((count vbl A pick hpick ω t) j : ℕ) ≤ t.val := by
  classical
  induction t using Fin.induction with
  | zero => simp [count, run]
  | succ i ih =>
      rcases h : (run vbl A pick hpick ω i.castSucc).2 with _ | ⟨e, he⟩
      · simp [count, run] at h ⊢
        rw [h]
        simp
        simp [count] at ih
        exact Nat.le_trans ih (by simp)
      · simp [count, run] at h ⊢
        rw [h]
        by_cases hj : j ∈ vbl e
        · simp [hj]
          simp [count] at ih
          exact ih
        · simp [hj]
          simp [count] at ih
          exact Nat.le_trans ih (by simp)

end Run

section Stopping

variable {ι : Type u}
variable {κ : Type u} [Fintype κ]
variable {Ω : κ → Type v} [∀ j, MeasurableSpace (Ω j)]
variable {N : ℕ}
variable (vbl : ι → Finset κ)
variable (A : ι → Set (Π j, Ω j))
variable (pick : {S : Set ι // S.Nonempty} → ι)
variable (hpick : ∀ S, pick S ∈ S.1)

-- No declaration in this section needs `[Fintype κ]` or `[∀ j, MeasurableSpace (Ω j)]`,
-- so omit them for clean signatures (matching `section Run`).
omit [Fintype κ]
omit [∀ j, MeasurableSpace (Ω j)]

/-- Some event is violated at state `c`: the compressed concept behind the per-event
predicate `assign ω c ∈ A i` (which stays the workhorse everywhere); consumed by 20.5's
prose and by `¬ Violated … ↔ ∀ i, …`. -/
def Violated (ω : ΩN N Ω) (c : State (κ := κ) N) : Prop := ∃ i, assign ω c ∈ A i

/-- At (integer) time `t`, no event is violated by the assignment of the run's state
before step `t`: the ℕ-typed ∃-`ht` predicate that `R`'s `Nat.find` searches over — the
`ht` witness carries `t ≤ N`, so `∃ t, NoViolation ω t` is exactly "some `t ≤ N` has no
violated event". -/
def NoViolation (ω : ΩN N Ω) (t : ℕ) : Prop :=
  ∃ ht : t < N + 1, ∀ i, assign ω (count vbl A pick hpick ω ⟨t, ht⟩) ∉ A i

/-- The stopping time: the least `t ≤ N` with no violated event, or `N` if the run stays
violated through step `N` (the fallback covers both "still violated at N" and the
row-exhausted-at-N state). `classical` supplies the dite decidability. -/
noncomputable def R (ω : ΩN N Ω) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, NoViolation vbl A pick hpick ω t then Nat.find h else N

/-- The stopping time never exceeds `N`. -/
theorem R_le (ω : ΩN N Ω) : R vbl A pick hpick ω ≤ N := by
  classical
  by_cases h : ∃ t : ℕ, NoViolation vbl A pick hpick ω t
  · simp [R, h]
    rcases Nat.find_spec h with ⟨hlt, hv⟩
    exact ⟨Nat.find h, Nat.le_of_lt_succ hlt, ⟨hlt, hv⟩⟩
  · simp [R, h]

/-- Glue for 20.5: the Fin-indexed form of `NoViolation` is definitionally the finite
boolean combination `∀ i, assign ω (count ω t) ∉ A i` (`count ω ⟨t.val, ht⟩` and
`count ω t` are defeq — the `Fin.isLt` proofs are proof-irrelevant). -/
theorem NoViolation_fin_iff (ω : ΩN N Ω) {t : Fin (N + 1)} :
    NoViolation vbl A pick hpick ω t.val ↔
      ∀ i, assign ω (count vbl A pick hpick ω t) ∉ A i := by
  constructor
  · rintro ⟨ht, hnv⟩
    simpa using hnv
  · intro hnv
    exact ⟨t.isLt, by simpa using hnv⟩

/-- Glue for 20.5: `R < N` holds exactly when some proper time `t : Fin N` already has no
violated event (finite boolean combination free of `Nat.find`/classical). -/
theorem R_lt_N_iff (ω : ΩN N Ω) :
    R vbl A pick hpick ω < N ↔ ∃ t : Fin N, NoViolation vbl A pick hpick ω t.val := by
  classical
  constructor
  · intro hR
    unfold R at hR
    split_ifs at hR with h
    · exact ⟨⟨Nat.find h, hR⟩, Nat.find_spec h⟩
    · simp at hR
  · intro hnv
    rcases hnv with ⟨t, hnv⟩
    unfold R
    split_ifs with h
    · exact Nat.lt_of_le_of_lt (Nat.find_min' h hnv) t.isLt
    · exfalso
      exact h ⟨t.val, hnv⟩

end Stopping

section Log

variable {ι : Type u}
variable {κ : Type u} [Fintype κ]
variable {Ω : κ → Type v} [∀ j, MeasurableSpace (Ω j)]
variable {N : ℕ}
variable (vbl : ι → Finset κ)
variable (A : ι → Set (Π j, Ω j))
variable (pick : {S : Set ι // S.Nonempty} → ι)
variable (hpick : ∀ S, pick S ∈ S.1)

-- No declaration in this section needs `[Fintype κ]` or `[∀ j, MeasurableSpace (Ω j)]`,
-- so omit them for clean signatures (matching `section Stopping`).
omit [Fintype κ]
omit [∀ j, MeasurableSpace (Ω j)]

/-- The defeq glue: the run's option at `t` is the step at the run's state before `t`.
Not `rfl` for a variable `t` (the `Fin.induction` match is stuck), but each case is `rfl`
after unfolding: `induction t using Fin.induction` + `simp [count, run]`. NOT `@[simp]`
(do not unfold `run`/`step` in the default simplifier). -/
theorem run_snd_eq_step (ω : ΩN N Ω) (t : Fin (N + 1)) :
    (run vbl A pick hpick ω t).2 =
      (step vbl A pick hpick ω (count vbl A pick hpick ω t)).2 := by
  induction t using Fin.induction <;> simp [count, run]

/-- An available event makes the run's option `some`. -/
theorem run_snd_eq_some_of_Avail_ne (ω : ΩN N Ω) {t : Fin (N + 1)} {i : ι}
    (hi : i ∈ Avail vbl A ω (count vbl A pick hpick ω t)) :
    ∃ e, (run vbl A pick hpick ω t).2 = some e := by
  let hne : (Avail vbl A ω (count vbl A pick hpick ω t)).Nonempty := ⟨i, hi⟩
  refine ⟨⟨pick ⟨Avail vbl A ω (count vbl A pick hpick ω t), hne⟩,
      hpick ⟨Avail vbl A ω (count vbl A pick hpick ω t), hne⟩⟩, ?_⟩
  rw [run_snd_eq_step vbl A pick hpick]
  unfold step
  rw [dif_pos hne]
  rfl

/-- The genuine-step lemma: before the stopping time, the run's option is `some`
(the inline `Fin` proof term is the derived `t < N + 1`). -/
theorem run_step_of_lt_R (ω : ΩN N Ω) {t : ℕ} (ht : t < R vbl A pick hpick ω) :
    ∃ e, (run vbl A pick hpick ω ⟨t, Nat.lt_of_lt_of_le ht
      (Nat.le_trans (R_le vbl A pick hpick ω) (Nat.le_succ N))⟩).2 = some e := by
  classical
  have ht' : t < N + 1 := Nat.lt_of_lt_of_le ht
    (Nat.le_trans (R_le vbl A pick hpick ω) (Nat.le_succ N))
  have hnv' : ¬ NoViolation vbl A pick hpick ω t := by
    unfold R at ht
    split_ifs at ht with h
    · exact Nat.find_min h ht
    · intro hn
      exact h ⟨t, hn⟩
  have hi' : ∃ i, assign ω (count vbl A pick hpick ω ⟨t, ht'⟩) ∈ A i := by
    unfold NoViolation at hnv'
    push Not at hnv'
    exact hnv' ht'
  have htN : t < N := Nat.lt_of_lt_of_le ht (R_le vbl A pick hpick ω)
  rcases hi' with ⟨i, hi⟩
  have hAvail : ∀ j ∈ vbl i, ((count vbl A pick hpick ω ⟨t, ht'⟩) j : ℕ) < N := by
    intro j hj
    exact Nat.lt_of_le_of_lt (run_count_le vbl A pick hpick ω ⟨t, ht'⟩ j) htN
  exact run_snd_eq_some_of_Avail_ne vbl A pick hpick ω ⟨hi, hAvail⟩

/-- The padded execution log: the event resampled at (integer) time `t`, or `none` once
the run has reached the stopping time. The `if t < R` form is load-bearing (NOT the
"read the run's option" form): at `t = R = N` in the fallback branch the run's option
can still be `some`, so the option-reading log would break `log_eq_none_of_R_le`. The
`Classical.choose` makes the `t < R` branch syntactically `some _`, so the pad lemmas
are one `rw` each. -/
noncomputable def log (ω : ΩN N Ω) (t : ℕ) : Option ι := by
  classical
  exact
    if h : t < R vbl A pick hpick ω then
      some ((Classical.choose (run_step_of_lt_R vbl A pick hpick ω h)).1)
    else none

/-- The log is `none` at and after the stopping time: `unfold log;
rw [dif_neg (Nat.not_lt_of_le ht)]`. -/
theorem log_eq_none_of_R_le (ω : ΩN N Ω) {t : ℕ} (ht : R vbl A pick hpick ω ≤ t) :
    log vbl A pick hpick ω t = none := by
  unfold log
  rw [dif_neg (Nat.not_lt_of_le ht)]

/-- The counting glue for 60.1/60.3: `log ω t ≠ none` exactly before the stopping time.
NOT `@[simp]` (deliberate — 60.1 rewrites explicitly). -/
theorem log_ne_none_iff_lt_R (ω : ΩN N Ω) {t : ℕ} :
    log vbl A pick hpick ω t ≠ none ↔ t < R vbl A pick hpick ω := by
  constructor
  · intro hne
    by_contra hlt
    exact hne (log_eq_none_of_R_le vbl A pick hpick ω (Nat.le_of_not_gt hlt))
  · intro ht
    unfold log
    rw [dif_pos ht]
    exact Option.some_ne_none _

/-- The number of times event `i` was resampled by the log `Λ`: survey B §1.1-exact.
The `[DecidableEq ι]` is an explicit binder (the sections carry none). -/
def countLog [DecidableEq ι] (Λ : ΩN N Ω → ℕ → Option ι) (ω : ΩN N Ω) (i : ι) : ℕ :=
  ((Finset.range N).filter fun t => Λ ω t = some i).card

end Log

end MoserTardos
