import OMAReductions.R_oeis_a379775_R1

/-!
# Injectivity of A379775 on its positive indices

Write b = 2x - 2, and let P be the product of the previously used odd
numbers. Choose a positive k with 2^k = 1 + (b+1) P t by Euler's theorem.
Then the candidate factors as (b+1)(1 + b P t). The second factor is
greater than one, odd, and coprime to every previously used odd number.

Thus the two minima exist. The last value of each prefix persists in all
longer prefixes, whereas the next value is excluded from that prefix.
-/

-- Credit: @qwe75983 with OpenAI Codex

open OMA.S_oeis_a379775

namespace OMA.P_oeis_a379775_R1_H2

private theorem fresh_factor (S : Finset ℕ) {x : ℕ} (hx : 1 < x) :
    ∃ k q : ℕ, q.Prime ∧ q ∣ 2 ^ k * (2 * x - 2) + 1 ∧ q ∉ S := by
  let b := 2 * x - 2
  have hb : 0 < b := by unfold b; omega
  have bo : Odd (b + 1) := ⟨x - 1, by unfold b; omega⟩
  let P := ∏ p ∈ S.filter Odd, p
  have co : Nat.Coprime 2 P :=
    Nat.coprime_prod_right_iff.mpr fun p hp => (Finset.mem_filter.mp hp).2.coprime_two_left
  have posP : 0 < P := by
    obtain ⟨z, hz⟩ := co.odd_of_left
    omega
  let m := (b + 1) * P
  have h : Nat.Coprime 2 m := bo.coprime_two_left.mul_right co
  let k := Nat.totient m
  have kp : 0 < k := Nat.totient_pos.mpr (by unfold m; positivity)
  have big : 1 < 2^k := one_lt_pow₀ (by decide) kp.ne'
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' big.le).mp (Nat.ModEq.pow_totient h).symm
  have tp : 0 < t := by
    by_contra! z
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  have fac : 2^k * b + 1 = (b + 1) * (b * P * t + 1) := by
    have hpow : 2^k = 1 + m * t := by omega
    rw [hpow]
    unfold m
    ring
  obtain ⟨q, hq, dvd⟩ := Nat.exists_prime_and_dvd
    (show b * P * t + 1 ≠ 1 by
      have : 0 < b * P * t := by positivity
      omega)
  refine ⟨k, q, hq, (dvd_mul_of_dvd_right dvd (b + 1)).trans (dvd_of_eq fac.symm), ?_⟩
  intro mem
  have div : q ∣ b * P * t := by
    rcases hq.eq_two_or_odd with e | odd
    · subst q
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by unfold b; omega) _) _
    · have d : q ∣ P := Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.mpr ⟨mem, Nat.odd_iff.mpr odd⟩)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right div).mpr dvd)

private theorem next_spec (S : Finset ℕ) {x : ℕ} (hx : x.Prime) :
    (OMA.S_oeis_a379775.next S x).Prime ∧ OMA.S_oeis_a379775.next S x ∉ S := by
  let ok := fun k q : ℕ => q.Prime ∧ q ∣ 2 ^ k * (2 * x - 2) + 1 ∧ q ∉ S
  have h : {k | ∃ q, ok k q}.Nonempty := fresh_factor S hx.one_lt
  have h' : {q | ok (sInf {k | ∃ q, ok k q}) q}.Nonempty := Nat.sInf_mem h
  exact ⟨(Nat.sInf_mem h').1, (Nat.sInf_mem h').2.2⟩

private lemma last_append (l : List ℕ) (y : ℕ) : (l ++ [y]).getLastD 0 = y := by
  cases l <;> simp [List.getLastD]

private theorem last_prime (n : ℕ) : ((terms n).getLastD 0).Prime := by
  induction n with
  | zero => exact Nat.prime_two
  | succ n ih =>
    rw [terms, last_append]
    exact (next_spec (terms n).toFinset ih).1

private theorem persists {i n : ℕ} (h : i ≤ n) :
    (terms i).getLastD 0 ∈ terms n := by
  induction n, h using Nat.le_induction with
  | base =>
    cases i with
    | zero => simp [terms]
    | succ i =>
      rw [terms, last_append]
      exact List.mem_append_right _ (List.mem_singleton_self _)
  | succ n _ ih =>
    rw [terms]
    exact List.mem_append_left _ ih

private theorem different {i j : ℕ} (lt : i < j) :
    (terms i).getLastD 0 ≠ (terms j).getLastD 0 := by
  cases j with
  | zero => omega
  | succ n =>
    rw [terms, last_append]
    intro eq
    have h := persists (show i ≤ n by omega)
    rw [eq] at h
    exact (next_spec (terms n).toFinset (last_prime n)).2 (List.mem_toFinset.mpr h)

theorem main : OMA.R_oeis_a379775_R1.H2 := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rcases lt_trichotomy (i - 1) (j - 1) with lt | same | gt
  · exact (different lt eq).elim
  · omega
  · exact (different gt eq.symm).elim

end OMA.P_oeis_a379775_R1_H2

theorem OMA.solution : OMA.R_oeis_a379775_R1.H2 := OMA.P_oeis_a379775_R1_H2.main
