import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1

private theorem branch_identities {m B : ℕ} {ε : ℤ} (hm : 367 < m)
    (hodd : m % 2 = 1) (hB : ((ε = -1 ∧ B = 2 ^ m - 2 ^ ((m + 1) / 2) + 1) ∨
    (ε = 1 ∧ B = 2 ^ m + 2 ^ ((m + 1) / 2) + 1))) :
    (ε = -1 ∨ ε = 1) ∧ B ≤ 2 ^ (m + 1) ∧
    0 ≤ (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) ∧
    2 * (B : ℤ) = (2 : ℤ) ^ (m + 1) + ε * (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) ∧
    (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) ^ 2 + 4 = 8 * (B : ℤ) := by
  set t := (m + 1) / 2
  have ht : t + 1 ≤ m := by omega
  have hle : (2 : ℕ) ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hle' : (2 : ℕ) ^ (t + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) ht
  have hpos : 0 < (2 : ℕ) ^ t := by positivity
  rw [pow_succ] at hle'
  have htpos : (0 : ℤ) < 2 ^ t := by positivity
  have hsquare : ((2 : ℤ) ^ t) ^ 2 = 2 ^ m * 2 := by
    rw [← pow_mul, show t * 2 = m + 1 by omega, pow_succ]
  change (ε = -1 ∧ B = 2 ^ m - 2 ^ t + 1) ∨
    (ε = 1 ∧ B = 2 ^ m + 2 ^ t + 1) at hB
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · linarith
    · push_cast [Nat.cast_sub hle, pow_succ (2 : ℤ) m]
      ring
    · push_cast [Nat.cast_sub hle]
      change (2 * (2 : ℤ) ^ t + 2 * (-1)) ^ 2 + 4 = 8 * (2 ^ m - 2 ^ t + 1)
      linear_combination 4 * hsquare
  · refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · positivity
    · push_cast [pow_succ (2 : ℤ) m]
      ring
    · push_cast
      change (2 * (2 : ℤ) ^ t + 2 * 1) ^ 2 + 4 = 8 * (2 ^ m + 2 ^ t + 1)
      linear_combination 4 * hsquare

private theorem shorter_divisibility {p B X n : ℕ} {ε D s : ℤ}
    (hε : ε = -1 ∨ ε = 1) (hX : 2 * (B : ℤ) = (X : ℤ) + ε * D)
    (hpB : p ∣ B) (h : (p : ℤ) ∣ (X : ℤ) - s * n) :
    (p : ℤ) ∣ D + ε * s * n := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hBz : (p : ℤ) ∣ (B : ℤ) := Int.natCast_dvd_natCast.mpr hpB
  have hsub := dvd_sub (dvd_mul_of_dvd_right hBz (2 : ℤ)) h
  have hmul := dvd_mul_of_dvd_right hsub ε
  have he : D + ε * s * n = ε * (2 * (B : ℤ) - ((X : ℤ) - s * n)) := by
    linear_combination -ε * hX - D * hε2
  rw [he]
  exact hmul

private theorem natural_quotient {p : ℕ} {x : ℤ} (hp : 0 < p) (hx : 0 ≤ x)
    (h : (p : ℤ) ∣ x) : ∃ j : ℕ, (p : ℤ) * j = x := by
  obtain ⟨j, hj⟩ := h
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hjpos : 0 ≤ j := by
    by_contra! hneg
    have := mul_neg_of_pos_of_neg hpz hneg
    omega
  exact ⟨j.toNat, by simpa only [Int.toNat_of_nonneg hjpos] using hj.symm⟩

private theorem difference_mod {m p q n a b j k : ℕ} {D σ : ℤ}
    (hp : p = 4 * m * a + 1) (hq : q = 4 * m * b + 1)
    (hn : 4 * m ∣ n ^ 2 + 3) (hσ : σ = 1 ∨ σ = -1)
    (hj : (p : ℤ) * j = D + σ * n) (hk : (q : ℤ) * k = D - σ * n) :
    ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12 := by
  have hpz : (p : ℤ) = 4 * (m : ℤ) * a + 1 := by exact_mod_cast hp
  have hqz : (q : ℤ) = 4 * (m : ℤ) * b + 1 := by exact_mod_cast hq
  have hnz : 4 * (m : ℤ) ∣ (n : ℤ) ^ 2 + 3 := by exact_mod_cast hn
  obtain ⟨u, hu⟩ := hnz
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let t : ℤ := (b : ℤ) * k - (a : ℤ) * j
  have hd : (j : ℤ) - k = 2 * σ * n + 4 * (m : ℤ) * t := by
    dsimp [t]
    linear_combination hj - hk - (j : ℤ) * hpz + (k : ℤ) * hqz
  push_cast
  refine ⟨4 * u + t * (4 * σ * n + 4 * (m : ℤ) * t), ?_⟩
  rw [hd]
  linear_combination 4 * (n : ℤ) ^ 2 * hs + 4 * hu

def H1 : Prop := ∀ m n c j k B : ℕ, ∀ ε : ℤ,
  367 < m → m % 2 = 1 → ¬ 9 ∣ m →
  (m % 9 = 3 → 3 ∣ n) →
  c % 8 = 5 →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  ((ε = -1 ∧ B = 2 ^ m - 2 ^ ((m + 1) / 2) + 1) ∨
    (ε = 1 ∧ B = 2 ^ m + 2 ^ ((m + 1) / 2) + 1)) → (4 + n ^ 2) * c = B →
  j * k + 1 = 8 * c →
  ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12 →
  45 < c

def H2 : Prop := ∀ m p q n a b c j k : ℕ, ∀ ε σ : ℤ,
  n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 367 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
  p = 4 * m * a + 1 → q = 4 * m * b + 1 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  (∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) →
  (ε = -1 ∨ ε = 1) → c % 8 = 5 → ¬ 25 ∣ c →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  45 < c →
  (σ = 1 ∨ σ = -1) →
  (p : ℤ) * j = (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) + σ * n →
  (q : ℤ) * k = (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) - σ * n →
  j * k + 1 = 8 * c →
  ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12 →
  p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro hsmall htail m p q n a b c B ε hn hm hm9 hmr hm3 hm367 hp hq hp4 hq4
    hdp hdq hpq hmod8 ha hab hpar hab6 hpeq hqeq hmod3 hmod9 hdioph _ hsquare
    hbranch hB hc8 hc25 hc5 hcnot5 hc13 hcr hsigns heq
  obtain ⟨hε, hBX, hDpos, hX, hD⟩ := branch_identities hm367 hm hbranch
  have hcpos : 0 < c := by omega
  have hB' : (4 + n ^ 2) * c = B := heq ▸ hB
  have hNle : 4 + n ^ 2 ≤ B := by
    rw [← hB']
    exact Nat.le_mul_of_pos_right _ hcpos
  have hnle : n ≤ 2 ^ (m + 1) := by
    have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    omega
  have hDgt : (n : ℤ) < (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) := by
    have hcast : (4 + (n : ℤ) ^ 2) ≤ (B : ℤ) := by exact_mod_cast hNle
    by_contra! hle
    have hprod := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ (n : ℤ) + (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) by positivity)
    nlinarith
  have hpB : p ∣ B := ⟨q * c, by rw [← hB, mul_assoc]⟩
  have hqB : q ∣ B := ⟨p * c, by rw [← hB]; ac_rfl⟩
  have hdvd_sub {r : ℕ} (h : r ∣ 2 ^ (m + 1) - n) :
      (r : ℤ) ∣ (2 : ℤ) ^ (m + 1) - (n : ℤ) := by
    have hz := Int.natCast_dvd_natCast.mpr h
    push_cast [Nat.cast_sub hnle] at hz
    exact hz
  have hdvd_add {r : ℕ} (h : r ∣ 2 ^ (m + 1) + n) :
      (r : ℤ) ∣ (2 : ℤ) ^ (m + 1) + (n : ℤ) := by exact_mod_cast h
  have hs : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (m + 1) - s * n ∧
      (q : ℤ) ∣ (2 : ℤ) ^ (m + 1) - (-s) * n := by
    rcases hsigns with ⟨hpm, hqp⟩ | ⟨hpp, hqm⟩
    · exact ⟨1, Or.inl rfl, by simpa using hdvd_sub hpm,
        by simpa [sub_neg_eq_add] using hdvd_add hqp⟩
    · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using hdvd_add hpp,
        by simpa using hdvd_sub hqm⟩
  obtain ⟨s, hs, hps, hqs⟩ := hs
  have hX' : 2 * (B : ℤ) = ((2 ^ (m + 1) : ℕ) : ℤ) + ε * (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) := by
    push_cast
    exact hX
  have hpD := shorter_divisibility hε hX' hpB (by push_cast; exact hps)
  have hqD := shorter_divisibility hε hX' hqB (by push_cast; exact hqs)
  let σ := ε * s
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hε with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num [σ]
  change (p : ℤ) ∣ (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) + σ * n at hpD
  have hqD' : (q : ℤ) ∣ (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) - σ * n := by
    have he : 2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε - σ * n =
        2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε + ε * (-s) * n := by
      dsimp [σ]
      ring
    rw [he]
    exact hqD
  have hposp : 0 ≤ (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) + σ * (n : ℤ) := by
    rcases hσ with hpσ | hpσ <;> rw [hpσ] <;> linarith
  have hposq : 0 ≤ (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) - σ * (n : ℤ) := by
    rcases hσ with hqσ | hqσ <;> rw [hqσ] <;> linarith
  obtain ⟨j, hj⟩ := natural_quotient hp.pos hposp hpD
  obtain ⟨k, hk⟩ := natural_quotient hq.pos hposq hqD'
  have hσsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hjkz : (p : ℤ) * q * ((j : ℤ) * k + 1) = 8 * (B : ℤ) := by
    have heqz : (p : ℤ) * q = 4 + (n : ℤ) ^ 2 := by exact_mod_cast heq
    calc
      _ = ((p : ℤ) * j) * ((q : ℤ) * k) + (p : ℤ) * q := by ring
      _ = (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) ^ 2 + 4 := by
        rw [hj, hk, heqz]
        linear_combination -(n : ℤ) ^ 2 * hσsq
      _ = _ := hD
  have hjkN : p * q * (j * k + 1) = 8 * B := by exact_mod_cast hjkz
  rw [← hB, mul_left_comm 8] at hjkN
  have hjk : j * k + 1 = 8 * c := Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos hp.pos hq.pos) hjkN
  have hnmod : 4 * m ∣ n ^ 2 + 3 := by
    refine ⟨4 * m * a * b + (a + b), ?_⟩
    rw [← hdioph]
    ring
  have hd := difference_mod hpeq hqeq hnmod hσ hj hk
  have hlarge := hsmall m n c j k B ε hm367 hm hm9 (fun h => (hmod9 h).1)
    hc8 hcr hbranch hB' hjk hd
  exact htail m p q n a b c j k ε σ hn hm hm9 hmr hm3 hm367 hp hq hp4 hq4
    hdp hdq hpq hmod8 ha hab hpar hab6 hpeq hqeq hmod3 hmod9 hsquare
    hε hc8 hc25 hcr hlarge hσ hj hk hjk hd heq

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1
