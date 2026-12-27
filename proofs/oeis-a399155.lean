import OMAStatements.S_oeis_a399155

-- Greedy-largest takes at most (n+1)/2 steps; greedy-smallest from an even value takes exactly n/2.
open Nat OMA.S_oeis_a399155 in
theorem OMA.solution : type_of% @OMA.S_oeis_a399155.main := by
  let largest := greatestPrimeFactor
  have G n (h : 1 < n) : (largest n).Prime ∧ largest n ∣ n := by
    rw [← mem_primeFactorsList (by omega)]
    simp [largest, greatestPrimeFactor, h.ne', List.getLastI_eq_getLast?_getD, List.getLast?_eq_some_getLast ((primeFactorsList_ne_nil n).2 h)]
  have L f : ∀ n, steps largest f n ≤ (n + 1) / 2 := by
    induction f <;> intro n <;> rw [steps]
    · omega
    rename_i f ih
    have := ih (n - largest n)
    have : n = 1 → 1 ≤ largest n := by rintro rfl; decide
    have := fun h => (G n h).1.two_le
    split_ifs <;> omega
  have S f : ∀ n, 2 ∣ n → steps minFac f n = min f (n / 2) := by
    induction f <;> intro n he <;> rw [steps]
    · omega
    rename_i f ih
    rw [(minFac_eq_two_iff n).2 he, ih (n - 2) (by omega)]
    split_ifs <;> omega
  intro n hn
  change steps largest n n ≤ steps minFac n n
  rcases n with _ | m
  · omega
  simp [steps]
  obtain ⟨hp, hd⟩ := G _ hn
  have := minFac_le_of_dvd hp.two_le hd
  have := L m (m + 1 - largest (m + 1))
  have := minFac_eq_two_iff (m + 1)
  have := (minFac_prime (n := m + 1) (by omega)).eq_two_or_odd
  rw [S m _ (by omega)]
  omega
