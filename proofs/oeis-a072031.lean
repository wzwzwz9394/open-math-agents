import OMAStatements.S_oeis_a072031
import Mathlib

open OMA.S_oeis_a072031 Finset Nat
theorem C k l : tau (k*l) = #{p ∈ k.divisors ×ˢ l.divisors | (k/p.1).gcd p.2 = 1} := by
  apply card_nbij' (fun z => (z.gcd k, z/z.gcd k)) (fun p => p.1*p.2) <;> intro z h <;> simp at h ⊢
  · have g := z.gcd_pos_of_pos_right (pos_of_ne_zero h.2.1)
    simp [h, z.gcd_dvd_right, Nat.gcd_comm (k/_), coprime_div_gcd_div_gcd g, div_dvd_iff_dvd_mul (z.gcd_dvd_left k) g, dvd_gcd_mul_iff_dvd_mul]
  · simp [h, mul_dvd_mul]
  · simp [Nat.mul_div_cancel', Nat.gcd_dvd_left]
  · obtain ⟨x, y⟩ := z
    obtain ⟨⟨⟨⟨p, rfl⟩, h⟩, i⟩, j⟩ := h
    simp_all [gcd_mul_left, Nat.gcd_comm]
theorem OMA.solution : type_of% @OMA.S_oeis_a072031.main := by
  intro n h
  simp_rw [C, tau, ← card_product]
  rw [← card_sigma, ← sum_div_divisors, card_eq_sum_card_fiberwise (f := fun p => (p.1/p.2.1).gcd p.2.2) (t := n.divisors)]
  · refine sum_congr rfl fun g h => ?_
    simp at h
    obtain ⟨⟨d, rfl⟩, h⟩ := h
    have : 0 < g := by grind
    rw [← card_sigma, Nat.mul_div_cancel_left _ this]
    symm
    apply card_nbij (fun p => ⟨g*p.1, p.2.1, g*p.2.2⟩)
    · rintro ⟨k, x, y⟩ h
      simp at *
      have j := mul_pos this h.1.1
      simp [h, this, ← Nat.mul_sub, gcd_mul_left, Nat.mul_div_assoc, mul_dvd_mul_left]
      grind
    · rintro ⟨k, x, y⟩ _ ⟨k, x, y⟩ _
      simp [this.ne']
    · rintro ⟨k, x, y⟩ h
      simp at *
      obtain ⟨⟨a, ⟨⟨p, rfl⟩, b⟩, e, f⟩, i⟩ := h
      rw [Nat.mul_div_cancel_left _ (by grind)] at i
      obtain ⟨⟨p, rfl⟩, y, rfl⟩ := Nat.dvd_gcd_iff.1 i.symm.dvd
      rw [mul_left_comm, ← Nat.mul_sub] at *
      simp_all [gcd_mul_left, Nat.mul_dvd_mul_iff_left this, one_le_iff_ne_zero]
  · rintro ⟨k, x, y⟩ h
    simp at *
    exact ⟨(dvd_sub_iff_left h.1.2 ((Nat.gcd_dvd_left ..).trans (div_dvd_of_dvd h.2.1.1))).1 ((Nat.gcd_dvd_right ..).trans h.2.2.1), by grind⟩
