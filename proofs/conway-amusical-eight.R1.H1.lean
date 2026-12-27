import OMAReductions.R_conway_amusical_eight_R1

-- Proof of step conway-amusical-eight.R1.H1:
-- Invariant bridging the Option-monadic run/step machine to iteration of Conway's total map g,
-- plus Euclidean-division periodicity and Finset.sup boundedness of any returning orbit.

private def g (x : ℕ) : ℕ :=
  if x % 2 = 0 then 3 * (x / 2)
  else if x % 4 = 1 then 3 * (x / 4) + 1
  else 3 * (x / 4) + 2

private lemma run_inv (n : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ g^[k] 8 = 8) ∨
      OMA.S_conway_amusical_eight.run n = some (g^[n] 8) := by
  induction n with
  | zero =>
    right
    rfl
  | succ n ih =>
    rcases ih with hret | hrun
    · exact Or.inl hret
    · by_cases h8 : g (g^[n] 8) = 8
      · left
        refine ⟨n + 1, Nat.succ_pos n, ?_⟩
        rw [Function.iterate_succ_apply']
        exact h8
      · right
        change (OMA.S_conway_amusical_eight.run n).bind OMA.S_conway_amusical_eight.step =
          some (g^[n + 1] 8)
        rw [hrun]
        change (if g (g^[n] 8) = 8 then none else some (g (g^[n] 8))) = some (g^[n + 1] 8)
        rw [if_neg h8, Function.iterate_succ_apply']

private lemma iterate_mul_eq {k : ℕ} (hk8 : g^[k] 8 = 8) (q : ℕ) :
    g^[k * q] 8 = 8 := by
  induction q with
  | zero =>
    rw [mul_zero, Function.iterate_zero_apply]
  | succ q ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hk8, ih]

private lemma iterate_mod_eq {k : ℕ} (hk8 : g^[k] 8 = 8) (m : ℕ) :
    g^[m] 8 = g^[m % k] 8 := by
  have hdiv : m % k + k * (m / k) = m := by
    rw [add_comm]
    exact Nat.div_add_mod m k
  conv_lhs => rw [← hdiv]
  rw [Function.iterate_add_apply, iterate_mul_eq hk8 (m / k)]

theorem OMA.solution : OMA.R_conway_amusical_eight_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hnone
    rcases run_inv n with hret | hrun
    · exact hret
    · rw [hrun] at hnone
      cases hnone
  · intro k hk1 hk8
    refine ⟨(Finset.range k).sup (fun j => g^[j] 8), fun m => ?_⟩
    change g^[m] 8 ≤ _
    rw [iterate_mod_eq hk8 m]
    exact Finset.le_sup (f := fun j => g^[j] 8)
      (Finset.mem_range.mpr (Nat.mod_lt m (by omega)))
