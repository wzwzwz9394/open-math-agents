import OMAStatements.S_oeis_a290197

/- Rule 721 from Robert Price's OEIS A290197 and David A. Corneth's conjecture.
Statement #16862, first proof #24379, previous version #67027.
The light-cone proof of the stationary pattern also applies to the sister sequence A290196.
Outside the light cone the automaton follows its constant background.
This leaves just one finite patch to identify the stationary configuration. -/

namespace Rule721

open OMA.S_oeis_a290197

-- The light cone and stationary pattern proof follows proofs/oeis-a290196.lean.
private theorem outside (t : ℕ) (x y : ℤ) (h : t < x.natAbs + y.natAbs) :
    state t x y = decide (0 < t) := by
  induction t generalizing x y with
  | zero =>
    change decide (x = 0 ∧ y = 0) = false
    exact decide_eq_false (by omega)
  | succ t ih =>
    simp (disch := omega) only [state, ih]
    cases t <;> simp only [Nat.zero_lt_succ, decide_true] <;> rfl

private def pattern (x y : ℤ) : Bool := if x = 0 ∧ y = 0 then false else true

private theorem fourth (x y : ℤ) : state 4 x y = pattern x y := by
  by_cases h : 4 < x.natAbs + y.natAbs
  · rw [outside _ _ _ h, pattern, if_neg (by omega)]
    rfl
  obtain ⟨_, _⟩ : -4 ≤ x ∧ x ≤ 4 := by omega
  obtain ⟨_, _⟩ : -4 ≤ y ∧ y ≤ 4 := by omega
  interval_cases x <;> interval_cases y <;> rfl

/-- At the origin, the four neighbors are on. Away from the origin, at most one neighbor is off. -/
private theorem stable (t : ℕ) (x y : ℤ) : state (t + 4) x y = pattern x y := by
  induction t generalizing x y with
  | zero => exact fourth x y
  | succ t ih =>
    change state ((t+4)+1) x y = _
    rw [state]
    simp only [ih]
    unfold pattern
    split_ifs <;> first | rfl | omega

end Rule721

open OMA.S_oeis_a290197 Rule721 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290197.main := by
  rintro (_|_|_|_|m) hn <;> try omega
  rw [a, Finset.sum_range_succ']
  simp [stable,pattern]
  have g := Finset.sum_range_reflect (fun k => (10 : ℚ)^k) (m+4)
  rw [geom_sum_eq (by norm_num : (10 : ℚ) ≠ 1)] at g
  norm_num [Nat.sub_sub,Nat.add_comm 1] at g ⊢
  exact g
