import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

private theorem recover_branch {m n c : ℕ} {e z d k : ℤ}
    (hm : m % 2 = 1) (he : e ^ 2 = 1) (hz : z ^ 2 = 1)
    (hd : d * (n : ℤ) - 2 * k = z)
    (hk : (n : ℤ) * k = (2 : ℤ) ^ ((m + 1) / 2) - 2 * d + e)
    (hc : k ^ 2 + d ^ 2 = 2 * (c : ℤ)) :
    (4 + (n : ℤ) ^ 2) * c = (2 : ℤ) ^ m + e * (2 : ℤ) ^ ((m + 1) / 2) + 1 := by
  let X : ℤ := 2 ^ ((m + 1) / 2)
  have hX : X ^ 2 = 2 * (2 : ℤ) ^ m := by
    dsimp [X]
    rw [← pow_mul, show (m + 1) / 2 * 2 = m + 1 by omega, pow_succ, mul_comm]
  change (4 + (n : ℤ) ^ 2) * c = 2 ^ m + e * X + 1
  change (n : ℤ) * k = X - 2 * d + e at hk
  have hs : (d * (n : ℤ) - 2 * k) ^ 2 = 1 := by rwa [hd]
  have hdot : (n : ℤ) * k + 2 * d = X + e := by linarith
  have hdot2 := congrArg (fun w : ℤ => w ^ 2) hdot
  -- The norm identity combines the squared dot product and determinant.
  have hdouble : 2 * ((4 + (n : ℤ) ^ 2) * c) = 2 * (2 ^ m + e * X + 1) := by
    linear_combination -(4 + (n : ℤ) ^ 2) * hc + hs + hdot2 + hX + he
  linarith only [hdouble]

private theorem recover_quotient {m n : ℕ} {e s d k : ℤ}
    (hd : d * (n : ℤ) - 2 * k = e * s)
    (hk : (n : ℤ) * k = (2 : ℤ) ^ ((m + 1) / 2) - 2 * d + e) :
    (4 + (n : ℤ) ^ 2) * d = 2 * (2 : ℤ) ^ ((m + 1) / 2) + e * (s * n + 2) := by
  linear_combination (n : ℤ) * hd + 2 * hk

private theorem recover_alignment {m n c : ℕ} {e s d : ℤ}
    (he : e ^ 2 = 1)
    (hd : (4 + (n : ℤ) ^ 2) * d = 2 * (2 : ℤ) ^ ((m + 1) / 2) + e * (s * n + 2))
    (hB : (4 + (n : ℤ) ^ 2) * c = (2 : ℤ) ^ m +
      e * (2 : ℤ) ^ ((m + 1) / 2) + 1) :
    (4 + (n : ℤ) ^ 2) ∣ (2 : ℤ) ^ (m + 1) - s * n := by
  refine ⟨2 * (c : ℤ) - e * d, ?_⟩
  rw [pow_succ]
  linear_combination -2 * hB + e * hd + (s * (n : ℤ) + 2) * he

private theorem cofactor_lower {m n a b c : ℕ} {d k z : ℤ}
    (hm : 495 < m) (hn : n % 2 = 1) (ha : 1 ≤ a) (hab : a < b) (hprod : 6 ≤ a * b)
    (hdioph : 16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3)
    (hd : 0 < d) (hz : z = -1 ∨ z = 1)
    (hline : d * (n : ℤ) - 2 * k = z)
    (hnorm : k ^ 2 + d ^ 2 = 2 * (c : ℤ)) :
    12 * (m : ℤ) ^ 2 * d ^ 2 ≤ c := by
  have habsum : 5 ≤ a + b := by
    by_contra! h
    have ha4 : a < 5 := by omega
    have hb4 : b < 5 := by omega
    interval_cases a <;> interval_cases b <;> simp_all
  have hdb : 1 ≤ d := by omega
  have hzb : z ≤ 1 := by rcases hz with h | h <;> omega
  have hn1 : 1 ≤ (n : ℤ) := by omega
  have hdiophz : 16 * (m : ℤ) ^ 2 * (a : ℤ) * b + 4 * (m : ℤ) * ((a : ℤ) + b) =
      (n : ℤ) ^ 2 + 3 := by exact_mod_cast hdioph
  have hpz : (6 : ℤ) ≤ (a : ℤ) * b := by exact_mod_cast hprod
  have hsz : (5 : ℤ) ≤ (a : ℤ) + b := by exact_mod_cast habsum
  have hmz : (495 : ℤ) < m := by exact_mod_cast hm
  -- The factor parameters bound the gap from n to the preceding integer.
  have hgap : 96 * (m : ℤ) ^ 2 ≤ ((n : ℤ) - 1) ^ 2 := by
    by_cases h : (n : ℤ) < 10 * (m : ℤ)
    · have h1 := mul_nonneg (sq_nonneg (m : ℤ)) (sub_nonneg.mpr hpz)
      have h2 := mul_nonneg (show 0 ≤ (m : ℤ) by positivity) (sub_nonneg.mpr hsz)
      have hnmax : (n : ℤ) ≤ 10 * (m : ℤ) - 1 := by omega
      nlinarith only [hdiophz, h1, h2, hnmax]
    · have h1 : (10 * (m : ℤ) - 1) ^ 2 ≤ ((n : ℤ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by omega) (by omega) _
      have h2 := mul_nonneg (show 0 ≤ (m : ℤ) by positivity) (show 0 ≤ (m : ℤ) - 5 by omega)
      nlinarith only [h1, h2]
  have hkbound : d * ((n : ℤ) - 1) ≤ 2 * k := by
    linarith [hline, hzb, hdb]
  have hsq := pow_le_pow_left₀ (mul_nonneg hd.le (by omega : 0 ≤ (n : ℤ) - 1)) hkbound 2
  rw [mul_pow] at hsq
  have hscale := mul_le_mul_of_nonneg_left hgap (sq_nonneg d)
  nlinarith only [hsq, hscale, hnorm, sq_nonneg d]

private theorem nat_branch_dvd {m p q c : ℕ} {e : ℤ}
    (hm : m % 2 = 1) (he : e = -1 ∨ e = 1)
    (hB : (p * q : ℤ) * c =
      (2 : ℤ) ^ m + e * (2 : ℤ) ^ ((m + 1) / 2) + 1) :
    p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨
    p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 := by
  rcases he with rfl | rfl
  · left
    refine ⟨c, ?_⟩
    have hpow : (2 : ℕ) ^ ((m + 1) / 2) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    have h : ((2 ^ m - 2 ^ ((m + 1) / 2) + 1 : ℕ) : ℤ) = (p * q : ℤ) * c := by
      push_cast [Nat.cast_sub hpow]
      simpa [sub_eq_add_neg] using hB.symm
    exact_mod_cast h
  · right
    refine ⟨c, ?_⟩
    have h : ((2 ^ m + 2 ^ ((m + 1) / 2) + 1 : ℕ) : ℤ) = (p * q : ℤ) * c := by
      push_cast
      simpa using hB.symm
    exact_mod_cast h

/-!
The finite cases use branch factorizations. The tail carries the recovered
alignment congruence and a lower bound for the cofactor.
-/
private def Window (lo hi : ℕ) : Prop := ∀ m p q n : ℕ,
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  lo < m → m ≤ hi → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  p * q ≠ 4 + n ^ 2

def H1 : Prop := Window 495 541
def H2 : Prop := Window 541 558
def H3 : Prop := Window 558 578

def H4 : Prop := ∀ m p q n c : ℕ, ∀ e s d : ℤ,
  n % 2 = 1 → m % 2 = 1 → ¬ 9 ∣ m →
  (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) → 578 < m →
  p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (e = -1 ∨ e = 1) → (s = 1 ∨ s = -1) →
  0 < d → d % 2 = 1 → (m.Prime → 39 ≤ d) →
  (p * q : ℤ) * c = (2 : ℤ) ^ m + e * (2 : ℤ) ^ ((m + 1) / 2) + 1 →
  (p * q : ℤ) * d = 2 * (2 : ℤ) ^ ((m + 1) / 2) + e * (s * n + 2) →
  (p * q : ℤ) ∣ (2 : ℤ) ^ (m + 1) - s * n →
  12 * (m : ℤ) ^ 2 * d ^ 2 ≤ c →
  c % 8 = 5 → ¬ 25 ∣ c →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro hwin1 hwin2 hwin3 htail m p q n a b c e s d hn hm hm9 hmr _ hmgt hp hq _ _ _ _ hpq hmod
    ha hab _ hprod hpa hqb _ _ hdioph _ _ he hs hd hdodd _ hsmall _ hstruct _
    hc8 hc25 _ _ _ hcprime heq
  obtain ⟨k, _, _, hline, hdot, hnorm, _, _, _⟩ := hstruct
  have he2 : e ^ 2 = 1 := by rcases he with h | h <;> norm_num [h]
  have hz : e * s = -1 ∨ e * s = 1 := by
    rcases he with h | h <;> rcases hs with hs' | hs' <;> norm_num [h, hs']
  have hz2 : (e * s) ^ 2 = 1 := by rcases hz with h | h <;> norm_num [h]
  have hbranch := recover_branch hm he2 hz2 hline hdot hnorm
  have hNatZ : (p * q : ℤ) = 4 + (n : ℤ) ^ 2 := by exact_mod_cast heq
  have hbranch' : (p * q : ℤ) * c =
      (2 : ℤ) ^ m + e * (2 : ℤ) ^ ((m + 1) / 2) + 1 := by rw [hNatZ]; exact hbranch
  have hp4 : 4 * m ∣ p - 1 := ⟨a, by omega⟩
  have hq4 : 4 * m ∣ q - 1 := ⟨b, by omega⟩
  have hbranchDvd := nat_branch_dvd hm he hbranch'
  by_cases h1 : m ≤ 541
  · exact hwin1 m p q n hm hm9 hmr hmgt h1 hp hq hpq hmod hp4 hq4 hbranchDvd heq
  by_cases h2 : m ≤ 558
  · exact hwin2 m p q n hm hm9 hmr (by omega) h2 hp hq hpq hmod hp4 hq4 hbranchDvd heq
  by_cases h3 : m ≤ 578
  · exact hwin3 m p q n hm hm9 hmr (by omega) h3 hp hq hpq hmod hp4 hq4 hbranchDvd heq
  · have hquot := recover_quotient hline hdot
    have halign := recover_alignment he2 hquot hbranch
    rw [← hNatZ] at hquot halign
    exact htail m p q n c e s d hn hm hm9 hmr (by omega) hp hq hpq hmod hp4 hq4 he hs hd
      hdodd hsmall hbranch' hquot halign (cofactor_lower hmgt hn ha hab hprod hdioph hd hz hline hnorm)
      hc8 hc25 hcprime heq

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
