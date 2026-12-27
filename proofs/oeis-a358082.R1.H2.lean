import OMAReductions.R_oeis_a358082_R1

/-!
# Distinctness of the terms of A358082

A multiple of the running divisor sum, larger than the sum of all previous
terms, is always an admissible choice. This ensures that the infimum selects
a fresh entry. To compare indices, read both in the same finite prefix.
-/

-- Credit: @qwe75983 with OpenAI Codex

open OMA.S_oeis_a358082 ArithmeticFunction

namespace OMA.P_oeis_a358082_R1_H2

private lemma large_sum (n : ℕ) :
    1 < ((terms n).map fun x => sigma 1 x).sum := by
  induction n with
  | zero =>
    have h : sigma 1 2 = 3 := by
      simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    simp [terms, h]
  | succ n ih =>
    rw [terms, List.map_cons, List.sum_cons]
    omega

private lemma fresh (n : ℕ) : OMA.S_oeis_a358082.next (terms n) ∉ terms n := by
  let s := ((terms n).map fun x => sigma 1 x).sum
  have hs : 1 < s := large_sum n
  let m := s * ((terms n).sum + 1)
  have hm : (terms n).sum < m :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by omega))
  have unused : m ∉ terms n := fun h => hm.not_ge (List.le_sum_of_mem h)
  have shared : 1 < m.gcd s :=
    hs.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m (by omega : 0 < s))
      (Nat.dvd_gcd (dvd_mul_right _ _) (dvd_refl _)))
  have h : {x : ℕ | 0 < x ∧ x ∉ terms n ∧ 1 < x.gcd s}.Nonempty :=
    ⟨m, by omega, unused, shared⟩
  exact (Nat.sInf_mem h).2.1

private lemma distinct (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih => exact List.nodup_cons.mpr ⟨fresh n, ih⟩

private lemma len (n : ℕ) : (terms n).reverse.length = n + 2 := by
  rw [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih => rw [terms, List.length_cons, ih]

private lemma read_at {i n : ℕ} (hi : 1 ≤ i) (h : i ≤ n) :
    a i = (terms n).reverse.getD (i - 1) 0 := by
  induction n, h using Nat.le_induction with
  | base => exact if_neg (by omega : i ≠ 0)
  | succ n h ih =>
    have lt : i - 1 < (terms n).reverse.length := by rw [len]; omega
    rw [ih, terms, List.reverse_cons, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_left lt]

theorem main : OMA.R_oeis_a358082_R1.H2 := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let n := max i j
  have li : i ≤ n := le_max_left _ _
  have lj : j ≤ n := le_max_right _ _
  have l := len n
  rw [read_at hi li, read_at hj lj, List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega)] at eq
  have := (List.nodup_reverse.mpr (distinct n)).getElem_inj_iff.mp eq
  omega

end OMA.P_oeis_a358082_R1_H2

theorem OMA.solution : OMA.R_oeis_a358082_R1.H2 := OMA.P_oeis_a358082_R1_H2.main
