import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1_H1_R1.H3 := by
  intro n hn h
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsmall := h n.minFac hp (Nat.minFac_dvd n)
  have bound (l : List ℕ) (hl : ∀ p ∈ l, n.minFac ≤ p) :
      n.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hmem => hl p (by simp [hmem]))
  have hprod := bound n.primeFactorsList fun p hmem =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hmem).two_le
      (Nat.dvd_of_mem_primeFactorsList hmem)
  rw [Nat.prod_primeFactorsList (by omega)] at hprod
  by_contra hlen
  exact (Nat.not_le_of_lt hsmall)
    ((Nat.pow_le_pow_right hp.pos (show 3 ≤ n.primeFactorsList.length by omega)).trans hprod)
