import OMAStatements.S_oeis_a225577

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a225577.lean#L6-L41 (via LTS Wiki)
private theorem prime_q : Nat.Prime 3203431780337 := by
  refine lucas_primality 3203431780337 3 (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3203431780337 - 1 = 2 * 2 * 2 * 2 * 59 * 421 * 8060489 by decide] at hd
  simp only [hr.dvd_mul, or_self] at hd
  have eq {p : ℕ} (d : r ∣ p) (h : p.Prime) := (Nat.prime_dvd_prime_iff_eq hr h).mp d
  rcases hd with ((d | d) | d) | d <;>
    rw [eq d (by norm_num)] <;> reduce_mod_char <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225577.main) := by
  intro H
  obtain ⟨m, h₁, h₂⟩ := H 1073741824 (by decide)
  have upper : m ≤ 59 := h₁.2 ⟨by decide, by
    intro j k hj hjk hk h
    have d : 3203431780337 ∣ 2 ^ 59 - 1 := by decide
    have e := d.trans ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hjk.le 2)).mp h)
    rw [Nat.sq_sub_sq, prime_q.dvd_mul] at e
    rcases e with e | e <;> have := Nat.le_of_dvd (by omega) e <;> omega⟩
  obtain ⟨_, hM, hlt⟩ := h₂.1
  have lower : 32 ≤ m := (Nat.pow_lt_pow_iff_right one_lt_two).mp
    (by omega : 2 ^ 31 < 2 ^ m)
  interval_cases m <;> norm_num at hM
