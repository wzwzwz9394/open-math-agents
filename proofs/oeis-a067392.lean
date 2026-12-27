import OMAStatements.S_oeis_a067392
import Mathlib

open OMA.S_oeis_a067392 Finset Nat
theorem S (n) (h : 1 < n) : ∃ x, 2*a n = n*x ∧ x+n.totient = n+1 := by
  let f k := if n.Coprime k then 0 else k
  have e : a n = ∑ k ∈ range (n+1), f k := by
    apply sum_subset_zero_on_sdiff <;> grind [gcd_pos_of_pos_left]
  have := sum_congr rfl fun k (hk : k ∈ range (n+1)) => show f k+f (n-k)+(if n.Coprime k then n else 0) = n by
    simp only [f, coprime_self_sub_right (mem_range_succ_iff.1 hk)]
    grind
  simp [sum_add_distrib, sum_flip, ← e, ← sum_filter] at this
  simp [range_add_one, filter_insert, h.ne', ← totient_eq_card_coprime] at this
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (n.totient_le.trans n.le_succ)
  exact ⟨x, by grind, by grind⟩
theorem L (m : ℕ) (h : ¬4 ∣ m.totient) : m ≤ 3*m.totient := by
  obtain ⟨e, rfl⟩ | ⟨q, hq, hd, r, rfl⟩ := m.eq_two_pow_or_exists_odd_prime_and_dvd
  · cases e <;> simp [totient_prime_pow_succ prime_two]
    grind
  obtain ⟨_ | e, c, hc, i⟩ := exists_eq_pow_mul_and_not_dvd (n:=m) (by rintro rfl; simp at h) _ hq.ne_one
  · simp_all
  subst i
  rw [totient_mul ((hq.coprime_iff_not_dvd.2 hc).pow_left _), totient_prime_pow_succ hq] at *
  have : 0 < r := by grind
  have := pow_pos hq.pos e
  obtain rfl | rfl := odd_totient_iff.1 (by
    by_contra i
    obtain ⟨j, i⟩ := not_odd_iff_even.1 i
    exact h ⟨(2*r+1)^e*r*j, by rw [i]; simp; ring⟩)
  all_goals
    simp [pow_succ]
    nlinarith
theorem OMA.solution : type_of% @OMA.S_oeis_a067392.main := by
  intro n p hn hp e
  have := hp.pos
  obtain ⟨y, B, Y⟩ := S (n+p) (by omega)
  have := (n+p).totient_le
  obtain rfl | h : n = 1 ∨ 1 < n := by omega
  · rw [← e, show a 1 = 0 by decide] at B
    nlinarith
  obtain ⟨x, A, X⟩ := S n h
  rw [e, B] at A
  have : 0 < n.totient := by simpa
  by_cases d : p ∣ n
  swap
  · have := le_of_dvd (by grind [n.totient_le]) (Nat.Coprime.dvd_of_dvd_mul_left (by simpa using hp.coprime_iff_not_dvd.2 d) ⟨y, A.symm⟩)
    omega
  obtain ⟨k, rfl⟩ := d
  obtain ⟨t, rfl⟩ : ∃ t, x = y+t := Nat.exists_eq_add_of_le (by nlinarith)
  obtain rfl : y = k*t := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  obtain ⟨_, _⟩ : 0 < k ∧ 0 < t := by simpa using (by omega : 0 < k*t)
  clear A B e
  rw [← mul_add_one] at Y
  obtain rfl | ⟨r, rfl⟩ := hp.eq_two_or_odd'
  · obtain rfl : t = 1 := by nlinarith
    obtain rfl | h := eq_or_ne k 1
    · simp [show totient 4 = 2 by decide] at Y
    · grind [totient_even]
  have D k : 2*r ∣ ((2*r+1)*k).totient := by simpa [totient_prime hp] using totient_dvd_of_dvd (dvd_mul_right (2*r+1) k)
  obtain ⟨f, F⟩ := D k
  obtain ⟨g, G⟩ := D (k+1)
  have : t ≤ 2*r := by nlinarith
  have hr : 0 < r := by omega
  obtain rfl : g = f+2 := by nlinarith
  have K : k+1 = r*(f+1) := by nlinarith
  clear X Y
  by_cases d : 2*r+1 ∣ k+1
  · rw [totient_mul_of_prime_of_dvd hp d] at G
    obtain ⟨c, hc⟩ := d
    obtain h | h := le_or_gt (k+1).totient (2*c) <;> nlinarith
  simp [totient_mul_of_prime_of_not_dvd hp d, hr.ne'] at G
  rw [K] at G
  have c : r.Coprime (f+1) := coprime_of_dvd fun q hq a b => by
    have := G ▸ totient_dvd_of_dvd (mul_dvd_mul a b)
    rw [totient_mul_of_prime_of_dvd hq dvd_rfl] at this
    exact hq.not_dvd_one ((Nat.dvd_add_right b).1 (dvd_of_mul_right_dvd this))
  rw [totient_mul c] at G
  have := (f+1).totient_le
  by_cases h : r ≤ 2
  · interval_cases r <;> simp at G <;> omega
  by_cases d : 2*r+1 ∣ k
  · rw [totient_mul_of_prime_of_dvd hp d] at F
    obtain ⟨c, hc⟩ := d
    obtain h | h := le_or_gt (2*c) k.totient <;> nlinarith
  simp [totient_mul_of_prime_of_not_dvd hp d] at F
  have : 0 < k.totient := by simpa
  have : 3*(f+1) ≤ k+1 := by nlinarith
  have := @totient_even k (by omega)
  have : 2*2 ∣ f+2 := G ▸ mul_dvd_mul (totient_even (not_le.1 h)).two_dvd (@totient_even (f+1) (by grind)).two_dvd
  have := L k (by omega)
  omega
