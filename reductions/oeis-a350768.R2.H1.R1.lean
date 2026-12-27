import OMAReductions.R_oeis_a350768_R2

/-!
# Reduction of `oeis-a350768.R2.H1` via Exact Step-Count Decomposition and Multiplicity Induction

Unconditionally proved in this file:
1. One-step arrival identity: appending `next (terms r)` to `terms r` increments the number of
   values reaching multiplicity at least `j` (`0 < j`) by `1` if and only if
   `(terms r).count (next (terms r)) + 1 = j`, and by `0` otherwise.
2. Exact block-increment identity: for all `0 < j` and `s ≤ t`,
   `A(j, t) = A(j, s) + |{r ∈ [s, t) : (terms r).count (next (terms r)) + 1 = j}|`,
   completely rewriting the cardinality increment in `H1` as an explicit step count over the
   cubic block `[n^3 / 512, (n + 1)^3 / 512)`.
3. For `j = 1`, the step condition simplifies to novelty `next (terms r) ∉ terms r`.

This reduces `OMA.R_oeis_a350768_R2.H1` inductively to two orthogonal step-counting hypotheses:
- `H1`: unbounded novel-value emissions (`next (terms r) ∉ terms r`) in each cubic block.
- `H2`: affine multiplicity-level transfer from `j`-th arrivals to `(j + 1)`-th arrivals.
-/

namespace OMA.R_oeis_a350768_R2_H1_R1

open OMA.S_oeis_a350768 Filter

private theorem step_arrivals_succ (j r : ℕ) (hj : 0 < j) :
    ((terms (r + 1)).toFinset.filter fun x => j ≤ (terms (r + 1)).count x).card =
    ((terms r).toFinset.filter fun x => j ≤ (terms r).count x).card +
      if (terms r).count (next (terms r)) + 1 = j then 1 else 0 := by
  set L := terms r
  set v := next L
  change ((v :: L).toFinset.filter fun x => j ≤ (v :: L).count x).card =
    (L.toFinset.filter fun x => j ≤ L.count x).card + if L.count v + 1 = j then 1 else 0
  by_cases hv : L.count v + 1 = j
  · rw [if_pos hv]
    have hnotmem : v ∉ L.toFinset.filter fun x => j ≤ L.count x := by
      simp only [Finset.mem_filter, List.mem_toFinset]
      rintro ⟨_, hle⟩
      omega
    have hset : (v :: L).toFinset.filter (fun x => j ≤ (v :: L).count x) =
        insert v (L.toFinset.filter fun x => j ≤ L.count x) := by
      ext x
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert]
      by_cases hx : x = v
      · subst hx
        simp [List.count_cons_self, hv]
      · simp [hx, List.count_cons_of_ne (Ne.symm hx)]
    rw [hset, Finset.card_insert_of_notMem hnotmem]
  · rw [if_neg hv, add_zero]
    have hset : (v :: L).toFinset.filter (fun x => j ≤ (v :: L).count x) =
        L.toFinset.filter fun x => j ≤ L.count x := by
      ext x
      simp only [Finset.mem_filter, List.mem_toFinset]
      by_cases hx : x = v
      · subst hx
        simp only [List.mem_cons_self, List.count_cons_self, true_and]
        constructor
        · intro hle
          have hge : j ≤ L.count v := by omega
          exact ⟨List.count_pos_iff.mp (by omega), hge⟩
        · rintro ⟨_, hge⟩
          omega
      · simp [hx, List.count_cons_of_ne (Ne.symm hx)]
    rw [hset]

private theorem arrivals_eq_add_step_count (j s t : ℕ) (hj : 0 < j) (hst : s ≤ t) :
    ((terms t).toFinset.filter fun x => j ≤ (terms t).count x).card =
    ((terms s).toFinset.filter fun x => j ≤ (terms s).count x).card +
      ((Finset.Ico s t).filter fun r => (terms r).count (next (terms r)) + 1 = j).card := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hle ih =>
    rw [step_arrivals_succ j t hj, ih, Nat.Ico_succ_right_eq_insert_Ico hle,
      Finset.filter_insert]
    have hnotmem : t ∉ (Finset.Ico s t).filter fun r =>
        (terms r).count (next (terms r)) + 1 = j := by
      simp
    split_ifs with h
    · rw [Finset.card_insert_of_notMem hnotmem]
      omega
    · omega

private theorem cubic_block_mono (n : ℕ) : n ^ 3 / 512 ≤ (n + 1) ^ 3 / 512 :=
  Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.le_succ n) 3)

/-- Unbounded novel-value emissions in each cubic block (`j = 1` arrival growth). -/
def H1 : Prop :=
  ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
    B ≤ ((Finset.Ico (n ^ 3 / 512) ((n + 1) ^ 3 / 512)).filter
      fun r => next (terms r) ∉ terms r).card

/-- Affine multiplicity-level transfer: for each `0 < j`, the count of `j`-th arrivals in the
cubic block `[n^3/512, (n+1)^3/512)` is eventually bounded by an affine multiple of the count
of `(j + 1)`-th arrivals. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ C D : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ((Finset.Ico (n ^ 3 / 512) ((n + 1) ^ 3 / 512)).filter
      fun r => (terms r).count (next (terms r)) + 1 = j).card ≤
    C * ((Finset.Ico (n ^ 3 / 512) ((n + 1) ^ 3 / 512)).filter
      fun r => (terms r).count (next (terms r)) + 1 = j + 1).card + D

theorem main : H1 → H2 → OMA.R_oeis_a350768_R2.H1 := by
  intro h1 h2
  have hstep : ∀ k : ℕ, ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
      B ≤ ((Finset.Ico (n ^ 3 / 512) ((n + 1) ^ 3 / 512)).filter
        fun r => (terms r).count (next (terms r)) + 1 = k + 1).card := by
    intro k
    induction k with
    | zero =>
      intro B
      filter_upwards [h1 B] with n hn
      have hcongr :
          (Finset.Ico (n ^ 3 / 512) ((n + 1) ^ 3 / 512)).filter
            (fun r => (terms r).count (next (terms r)) + 1 = 1) =
          (Finset.Ico (n ^ 3 / 512) ((n + 1) ^ 3 / 512)).filter
            (fun r => next (terms r) ∉ terms r) := by
        apply Finset.filter_congr
        intro r _
        rw [show ((terms r).count (next (terms r)) + 1 = 1) ↔ (terms r).count (next (terms r)) = 0 by omega,
          List.count_eq_zero]
      rw [hcongr]
      exact hn
    | succ k ih =>
      intro B
      obtain ⟨C, D, hC, htr⟩ := h2 (k + 1) (Nat.succ_pos k)
      filter_upwards [ih (C * B + D), htr] with n hn hle
      have hmul : C * B ≤ C * ((Finset.Ico (n ^ 3 / 512) ((n + 1) ^ 3 / 512)).filter
          fun r => (terms r).count (next (terms r)) + 1 = k + 1 + 1).card := by
        omega
      exact Nat.le_of_mul_le_mul_left hmul hC
  intro j hj B
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
  filter_upwards [hstep k B] with n hn
  rw [arrivals_eq_add_step_count (k + 1) (n ^ 3 / 512) ((n + 1) ^ 3 / 512)
    (Nat.succ_pos k) (cubic_block_mono n)]
  exact Nat.add_le_add_left hn _

end OMA.R_oeis_a350768_R2_H1_R1
