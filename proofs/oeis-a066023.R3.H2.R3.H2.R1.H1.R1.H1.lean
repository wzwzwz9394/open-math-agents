import OMAReductions.R_oeis_a066023_R3_H2_R3_H2_R1_H1_R1
import Mathlib

private lemma dvd_semiprime {S p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : S ∣ p * q) :
    S = 1 ∨ S = p ∨ S = q ∨ S = p * q := by
  have h1 : S.gcd p ∣ p := Nat.gcd_dvd_right S p
  rcases (Nat.dvd_prime hp).mp h1 with hg1 | hgp
  · have hq' : S ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hg1 h
    rcases (Nat.dvd_prime hq).mp hq' with rfl | rfl <;> simp
  · have hpd : p ∣ S := hgp ▸ Nat.gcd_dvd_left S p
    obtain ⟨k, rfl⟩ := hpd
    have hk : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp h
    rcases (Nat.dvd_prime hq).mp hk with rfl | rfl <;> simp

private lemma not_sq_between {t r : ℤ} (hr : 0 ≤ r) (h1 : r ^ 2 < t ^ 2)
    (h2 : t ^ 2 < (r + 1) ^ 2) : False := by
  rcases le_total 0 t with h | h
  · have : r < t := by nlinarith
    have : t < r + 1 := by nlinarith
    omega
  · have : r < -t := by nlinarith
    have : -t < r + 1 := by nlinarith
    omega

private lemma cyclo_div_eq (n : ℕ) (hn : 1 ≤ n) :
    (((n ^ 7 + 1) / (n + 1) : ℕ) : ℤ) =
      (n : ℤ) ^ 6 - (n : ℤ) ^ 5 + (n : ℤ) ^ 4 - (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) + 1 := by
  have h56 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
  have h34 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by decide)
  have h12 : n ≤ n ^ 2 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 2 by decide)
  let q : ℕ := n ^ 6 - n ^ 5 + n ^ 4 - n ^ 3 + n ^ 2 - n + 1
  have hqZ : (q : ℤ) =
      (n : ℤ) ^ 6 - (n : ℤ) ^ 5 + (n : ℤ) ^ 4 - (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) + 1 := by
    have h1 : n ^ 5 ≤ n ^ 6 := h56
    have h2 : n ^ 3 ≤ n ^ 6 - n ^ 5 + n ^ 4 := by omega
    have h3 : n ≤ n ^ 6 - n ^ 5 + n ^ 4 - n ^ 3 + n ^ 2 := by omega
    dsimp [q]
    rw [Nat.cast_sub h3, Nat.cast_add, Nat.cast_sub h2, Nat.cast_add, Nat.cast_sub h1]
    push_cast
    ring
  have hmulZ : ((n + 1 : ℕ) : ℤ) * (q : ℤ) = ((n ^ 7 + 1 : ℕ) : ℤ) := by
    rw [hqZ]; push_cast; ring
  have hmul : (n + 1) * q = n ^ 7 + 1 := by exact_mod_cast hmulZ
  have hdiv : (n ^ 7 + 1) / (n + 1) = q := by
    rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv, hqZ]

private lemma half_norm_dvd' {n S b : ℤ} (hSq : 2 * S = n ^ 2 + b * n + 1 - b)
    (hF : S ∣ n ^ 6 - n ^ 5 + n ^ 4 - n ^ 3 + n ^ 2 - n + 1) :
    S ∣ b ^ 6 + b ^ 5 + 15 * b ^ 4 - 13 * b ^ 3 + b ^ 2 + b + 1 := by
  let D := n ^ 2 + b * n + 1 - b
  let c := b ^ 5 + 3 * b ^ 4 - 3 * b ^ 3 - 3 * b ^ 2 + 3 * b
  let d := -b ^ 5 - 5 * b ^ 4 - 3 * b ^ 3 + 5 * b ^ 2 - b - 1
  let q := n ^ 4 - n ^ 3 * b - n ^ 3 + n ^ 2 * b ^ 2 + 2 * n ^ 2 * b -
    n * b ^ 3 - 3 * n * b ^ 2 + b ^ 4 + 4 * b ^ 3 + b ^ 2 - 2 * b + 1
  have hD : S ∣ D := ⟨2, by dsimp [D]; linear_combination -hSq⟩
  have hR : S ∣ c + n * d := by
    rw [show c + n * d = (n ^ 6 - n ^ 5 + n ^ 4 - n ^ 3 + n ^ 2 - n + 1) - D * q by
      dsimp [c, d, D, q]; ring]
    exact dvd_sub hF (hD.mul_right _)
  rw [show b ^ 6 + b ^ 5 + 15 * b ^ 4 - 13 * b ^ 3 + b ^ 2 + b + 1 =
      (c + n * d) * (c - (n + b) * d) + D * d ^ 2 by dsimp [c, d, D]; ring]
  exact dvd_add (hR.mul_right _) (hD.mul_right _)

theorem OMA.solution : OMA.R_oeis_a066023_R3_H2_R3_H2_R1_H1_R1.H1 := by
  intro n p r s hn _ _ N Q M F G S A _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSlo hGS _ _ _ _ _ _ _ _ _ _ hSquare
    b hb4 _ _ _ _ hb7 _
  have hSqZ : (S : ℤ) + ((n : ℤ) - 1) * (A : ℤ) = (n : ℤ) ^ 2 := by
    have hz := congrArg (fun z : ℕ => (z : ℤ)) hSquare
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hz
    exact hz
  have h2S : 2 * (S : ℤ) = (n : ℤ) ^ 2 + b * (n : ℤ) + 1 - b := by
    dsimp [b]; linear_combination 2 * hSqZ
  have hDisc : (2 * (n : ℤ) + b) ^ 2 = b ^ 2 + 4 * b - 4 + 8 * (S : ℤ) := by
    linear_combination -4 * h2S
  have hSF : (S : ℤ) ∣ (n : ℤ) ^ 6 - (n : ℤ) ^ 5 + (n : ℤ) ^ 4 -
      (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) + 1 := by
    rw [← cyclo_div_eq n (by omega)]
    exact ⟨(G : ℤ), by exact_mod_cast (mul_comm S G ▸ hGS).symm⟩
  have hNorm : (S : ℤ) ∣ b ^ 6 + b ^ 5 + 15 * b ^ 4 - 13 * b ^ 3 + b ^ 2 + b + 1 :=
    half_norm_dvd' h2S hSF
  interval_cases b
  · have hS : S ∣ 29 * 281 := by
      have : (S : ℤ) ∣ ((29 * 281 : ℕ) : ℤ) := by norm_num at hNorm ⊢; exact hNorm
      exact_mod_cast this
    rcases dvd_semiprime (by norm_num) (by norm_num) hS with h | h | h | h
    · omega
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 16) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 47) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 255) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
  · have hS : S ∣ 43 * 617 := by
      have : (S : ℤ) ∣ ((43 * 617 : ℕ) : ℤ) := by norm_num at hNorm ⊢; exact hNorm
      exact_mod_cast this
    rcases dvd_semiprime (by norm_num) (by norm_num) hS with h | h | h | h
    · omega
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 19) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 70) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 460) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
  · have hS : S ∣ 211 * 337 := by
      have : (S : ℤ) ∣ ((211 * 337 : ℕ) : ℤ) := by norm_num at hNorm ⊢; exact hNorm
      exact_mod_cast this
    rcases dvd_semiprime (by norm_num) (by norm_num) hS with h | h | h | h
    · omega
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 41) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 52) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 754) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
  · have hS : S ∣ 71 * 2339 := by
      have : (S : ℤ) ∣ ((71 * 2339 : ℕ) : ℤ) := by norm_num at hNorm ⊢; exact hNorm
      exact_mod_cast this
    rcases dvd_semiprime (by norm_num) (by norm_num) hS with h | h | h | h
    · omega
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 25) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 137) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
    · rw [h] at hDisc; norm_num at hDisc
      exact not_sq_between (r := 1152) (by norm_num) (by rw [hDisc]; norm_num) (by rw [hDisc]; norm_num)
