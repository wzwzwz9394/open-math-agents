import OMAReductions.R_oeis_a088280_R1_H2_R1
import Mathlib

private lemma ofDigits10_mod_three : ∀ L : List ℕ, Nat.ofDigits 10 L % 3 = L.sum % 3
  | [] => rfl
  | d :: ds => by
      have h10 : (d + 10 * Nat.ofDigits 10 ds) % 3 = (d + Nat.ofDigits 10 ds) % 3 := by omega
      simp only [Nat.ofDigits, Nat.cast_id, List.sum_cons]
      rw [h10, Nat.add_mod, ofDigits10_mod_three ds, ← Nat.add_mod]

theorem OMA.solution : OMA.R_oeis_a088280_R1_H2_R1.H1 := by
  intro n hn
  have hpow_pos : 1 ≤ 10 ^ (n - (Nat.digits 10 n).length) := Nat.one_le_pow _ 10 (by decide)
  have hge_n : n ≤ n * 10 ^ (n - (Nat.digits 10 n).length) :=
    le_mul_of_one_le_right (Nat.zero_le n) hpow_pos
  refine ⟨by omega, ?_⟩
  intro h3 hp
  by_cases hn3 : n = 3
  · subst hn3
    have hv3 : 3 * 10 ^ (3 - (Nat.digits 10 3).length) + Nat.ofDigits 10 (Nat.digits 10 3).reverse = 303 := by
      decide
    rw [hv3] at hp
    norm_num at hp
  · have hn_gt3 : 3 < n := by
      obtain ⟨c, rfl⟩ := h3
      omega
    have hrev_mod : Nat.ofDigits 10 (Nat.digits 10 n).reverse % 3 = n % 3 := by
      calc
        Nat.ofDigits 10 (Nat.digits 10 n).reverse % 3
            = (Nat.digits 10 n).reverse.sum % 3 := ofDigits10_mod_three _
        _ = (Nat.digits 10 n).sum % 3 := by rw [List.sum_reverse]
        _ = Nat.ofDigits 10 (Nat.digits 10 n) % 3 := (ofDigits10_mod_three _).symm
        _ = n % 3 := by rw [Nat.ofDigits_digits]
    have hn_mod : n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
    have hdvd3 :
        3 ∣ n * 10 ^ (n - (Nat.digits 10 n).length) + Nat.ofDigits 10 (Nat.digits 10 n).reverse := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, hn_mod, hrev_mod, hn_mod]
      simp
    have heq3 := (hp.eq_one_or_self_of_dvd 3 hdvd3).resolve_left (by decide)
    omega
