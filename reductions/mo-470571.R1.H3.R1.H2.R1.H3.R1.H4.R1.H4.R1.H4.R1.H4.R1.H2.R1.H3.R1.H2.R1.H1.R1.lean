import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1

private noncomputable def cycVal (k : ℕ) : ℕ :=
  (Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ)).toNat

private lemma mul_pred_succ (t : ℕ) : (2 ^ t - 1) * (2 ^ t + 1) = 2 ^ (2 * t) - 1 := by
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ t = a + 1 := ⟨2 ^ t - 1, by omega⟩
  have h2 : 2 ^ (2 * t) = (a + 1) * (a + 1) := by
    rw [two_mul, pow_add, ha]
  rw [ha, h2, Nat.add_sub_cancel]
  have h3 : (a + 1) * (a + 1) = a * (a + 1 + 1) + 1 := by ring
  rw [h3, Nat.add_sub_cancel]

private lemma cycVal_dvd (k : ℕ) (hk : 2 < 8 * k) : cycVal k ∣ 2 ^ (8 * k) - 1 := by
  have hpos : 0 < Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ) :=
    Polynomial.cyclotomic_pos hk 2
  have hdvd : Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ) ∣ (2 : ℤ) ^ (8 * k) - 1 := by
    simpa using
      Polynomial.eval_dvd (x := (2 : ℤ)) (Polynomial.cyclotomic.dvd_X_pow_sub_one (8 * k) ℤ)
  have hcast : ((cycVal k : ℕ) : ℤ) = Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ) :=
    Int.toNat_of_nonneg hpos.le
  have hone : (1 : ℕ) ≤ 2 ^ (8 * k) := Nat.one_le_two_pow
  have hgoal : ((cycVal k : ℕ) : ℤ) ∣ ((2 ^ (8 * k) - 1 : ℕ) : ℤ) := by
    rw [hcast, Nat.cast_sub hone]
    push_cast
    exact hdvd
  exact_mod_cast hgoal

/-- Branch where two is a square mod the candidate prime. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 255255 ∣ m → ((2 * m) ^ 4 + 1).Prime →
    ¬ ((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (8 * m ^ 4) - 1

/-- Branch where two is a non-square mod the candidate prime. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 255255 ∣ m → ((2 * m) ^ 4 + 1).Prime →
    ¬ ((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (8 * m ^ 4) + 1

set_option maxRecDepth 100000 in
lemma key (h1 : H1) (h2 : H2) (p m r : ℕ)
    (hp : p.Prime) (hN : cycVal 255255 = p ^ 2 * r)
    (hpm : p = (2 * m) ^ 4 + 1) (hm : Odd m) (hkm : 255255 ∣ m) : False := by
  obtain ⟨j, rfl⟩ := hkm
  have hk : 2 < 8 * 255255 := by norm_num
  have hdvdN : p ^ 2 ∣ cycVal 255255 := ⟨r, hN⟩
  have hp2 : p ^ 2 ∣ 2 ^ (8 * 255255) - 1 := hdvdN.trans (cycVal_dvd 255255 hk)
  have hfac : (2 * (255255 * j)) ^ 4 = 8 * 255255 * (2 * 255255 ^ 3 * j ^ 4) := by ring
  have hstep : (2 ^ (8 * 255255) - 1) ∣ 2 ^ ((2 * (255255 * j)) ^ 4) - 1 := by
    rw [hfac, pow_mul 2 (8 * 255255) (2 * 255255 ^ 3 * j ^ 4)]
    have hd := Nat.sub_dvd_pow_sub_pow (2 ^ (8 * 255255)) 1 (2 * 255255 ^ 3 * j ^ 4)
    rw [one_pow] at hd
    exact hd
  have hbig : p ^ 2 ∣ 2 ^ ((2 * (255255 * j)) ^ 4) - 1 := hp2.trans hstep
  have ht : (2 * (255255 * j)) ^ 4 = 2 * (8 * (255255 * j) ^ 4) := by ring
  rw [ht, ← mul_pred_succ] at hbig
  have hone : (1 : ℕ) ≤ 2 ^ (8 * (255255 * j) ^ 4) := Nat.one_le_two_pow
  have heven : (2 * (255255 * j)) ^ 4 = 2 * (8 * (255255 * j) ^ 4) := ht
  have hpne : p ≠ 2 := by
    rw [hpm, heven]
    omega
  have hprime : ((2 * (255255 * j)) ^ 4 + 1).Prime := by rw [← hpm]; exact hp
  have hpdvd : p ∣ (2 ^ (8 * (255255 * j) ^ 4) - 1) * (2 ^ (8 * (255255 * j) ^ 4) + 1) :=
    (dvd_pow_self p two_ne_zero).trans hbig
  rcases (Nat.Prime.dvd_mul hp).mp hpdvd with hA | hB
  · have hnB : ¬ p ∣ 2 ^ (8 * (255255 * j) ^ 4) + 1 := by
      intro hB
      have hsub : p ∣ 2 ^ (8 * (255255 * j) ^ 4) + 1 - (2 ^ (8 * (255255 * j) ^ 4) - 1) :=
        Nat.dvd_sub hB hA
      have htwo : 2 ^ (8 * (255255 * j) ^ 4) + 1 - (2 ^ (8 * (255255 * j) ^ 4) - 1) = 2 := by
        omega
      rw [htwo] at hsub
      exact hpne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hsub)
    have hcop : Nat.Coprime (p ^ 2) (2 ^ (8 * (255255 * j) ^ 4) + 1) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnB)
    have hfin : p ^ 2 ∣ 2 ^ (8 * (255255 * j) ^ 4) - 1 := hcop.dvd_of_dvd_mul_right hbig
    exact h1 (255255 * j) hm ⟨j, rfl⟩ hprime (by rw [← hpm]; exact hfin)
  · have hnA : ¬ p ∣ 2 ^ (8 * (255255 * j) ^ 4) - 1 := by
      intro hA
      have hsub : p ∣ 2 ^ (8 * (255255 * j) ^ 4) + 1 - (2 ^ (8 * (255255 * j) ^ 4) - 1) :=
        Nat.dvd_sub hB hA
      have htwo : 2 ^ (8 * (255255 * j) ^ 4) + 1 - (2 ^ (8 * (255255 * j) ^ 4) - 1) = 2 := by
        omega
      rw [htwo] at hsub
      exact hpne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hsub)
    have hcop : Nat.Coprime (p ^ 2) (2 ^ (8 * (255255 * j) ^ 4) - 1) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnA)
    have hfin : p ^ 2 ∣ 2 ^ (8 * (255255 * j) ^ 4) + 1 := hcop.dvd_of_dvd_mul_left hbig
    exact h2 (255255 * j) hm ⟨j, rfl⟩ hprime (by rw [← hpm]; exact hfin)

set_option maxRecDepth 100000 in
theorem main : H1 → H2 →
    OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 hc
  obtain ⟨-, -, -, hp, hN, -, hpm, hm, hkm⟩ := hc
  exact key h1 h2 _ _ _ hp hN hpm hm hkm

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
