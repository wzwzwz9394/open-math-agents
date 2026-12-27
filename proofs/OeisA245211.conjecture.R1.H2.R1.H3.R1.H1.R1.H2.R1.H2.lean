import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2: `m = r^a s^b` with two distinct primes, not squarefree,
some prime of `m` dividing `F` of the other prime power (gcd(m, F m) > 1), every prime of `m` above `4K`, exponents
`≡ 0, 1 (mod 4)`, `p ≠ q` primes above `2τ(m)` (`K = 4τ(m) + 1`, `F(x) = ∑_{d ∣ x} d τ(d)`): no fixed point.
The argument does not use the gcd condition.

Proof (`n = m p q`, `F m (2p+1)(2q+1) = K m p q`, say `p < q`, `P = 2p+1`, `Q = 2q+1`).
* S1. `D = K m - 4 F m` satisfies `m/2 < D < m` (`F(r^a) > (a+1) r^a`, `(r-1) F(r^a) < (a+1) r^(a+1)`, `r, s > 4K`).
* S2. `D P Q = K m (P + Q - 1)`, so `D P < 2 K m` and `P < 4K`; hence `P` is coprime to `m`.
* S3. `P ∣ 2 K m q`, so `P ∣ K q`; `P > K` forces `q ∣ P`, and `P < 2q + 1` gives `q = P`.
* S4. Then `D Q = 3 K m`. If `Q` is coprime to `m` then `Q ∣ 3K` and `D ≥ m`; so a prime `ρ` of `m` divides `Q`,
  `Q < 2ρ` gives `Q = ρ`, and `ρ < 6K`. This gives `4 F(r^a) F(s^b) = K (r - 3) r^(a-1) s^b` (`ρ = r`).
* S5. `s^b ∣ F(r^a) = s^b u`, `r^(a-1) ∣ F(s^b) = r^(a-1) v`, `4 u v = K (r - 3)`.
* S6. From the closed forms, `s^b ∣ r^2 ((a+1) r - (a+2)) + (s-1)^2 v`; sizes give `b ≤ 3`, so `b = 1` and `a ≥ 4`.
* S7. With `b = 1`, `W = K (r-3) r^(a-1) - 8 F(r^a)` has `W v = K (r - 3)` and
  `(r-1)^2 W = r^(a+1) (r - 32a - 29) + 7K r^a - 3K r^(a-1) - 8 ≥ 8 r^(a+1)`, impossible for `a ≥ 4`.
-/

namespace A245211OmegaTwoAll

open OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1

/-- S6 over `ℤ`, with `t = r^a'`, `w = s^b`: `b ≥ 4` is impossible. -/
lemma s6 (r s a' b u v K t w : ℤ)
    (F1 : (r - 1) ^ 2 * (w * u) = (a' + 2) * r ^ 2 * (t * r) - (a' + 3) * r * (t * r) + 1)
    (F2 : (s - 1) ^ 2 * (t * v) = (b + 1) * s ^ 2 * w - (b + 2) * s * w + 1)
    (F3 : 4 * u * v = K * (r - 3)) (hKZ : K = 4 * (a' + 2) * (b + 1) + 1)
    (hrK : 4 * K < r) (hsK : 4 * K < s) (hr6 : r < 6 * K) (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
    (ha0 : 0 ≤ a') (hb4 : 4 ≤ b) (hw4 : s ^ 4 ≤ w) : False := by
  have hK1 : 1 ≤ K := by nlinarith
  have hdvd : w ∣ r ^ 2 * ((a' + 2) * r - (a' + 3)) + (s - 1) ^ 2 * v := by
    refine ⟨(r - 1) ^ 2 * (s - 1) ^ 2 * u * v - r ^ 2 * ((a' + 2) * r - (a' + 3)) * s * ((b + 1) * s - (b + 2)), ?_⟩
    linear_combination (-(s - 1) ^ 2 * v) * F1 + (-r ^ 2 * ((a' + 2) * r - (a' + 3))) * F2
  have hα : 0 < (a' + 2) * r - (a' + 3) := by nlinarith
  have hT : 0 < r ^ 2 * ((a' + 2) * r - (a' + 3)) + (s - 1) ^ 2 * v := by
    have : 0 ≤ (s - 1) ^ 2 * v := mul_nonneg (sq_nonneg _) (by linarith)
    have : 0 < r ^ 2 * ((a' + 2) * r - (a' + 3)) := mul_pos (pow_pos (by linarith) 2) hα
    linarith
  have hwT := Int.le_of_dvd hT hdvd
  have hr0 : 0 ≤ r := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : r ^ 2 * ((a' + 2) * r - (a' + 3)) ≤ (a' + 2) * r ^ 3 := by
    have : r ^ 2 * ((a' + 2) * r - (a' + 3)) ≤ r ^ 2 * ((a' + 2) * r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h2 : r ^ 3 < (6 * K) ^ 3 := pow_lt_pow_left₀ hr6 hr0 (by norm_num)
  have h2' : (a' + 2) * r ^ 3 ≤ (a' + 2) * (6 * K) ^ 3 := mul_le_mul_of_nonneg_left h2.le (by linarith)
  have h3 : 4 * v ≤ 6 * K * K := by
    have e1 : 4 * v ≤ 4 * u * v := by nlinarith
    have e2 : K * (r - 3) ≤ K * (6 * K) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h4 : (s - 1) ^ 2 * v ≤ s ^ 2 * v := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h5 : s ^ 2 * (4 * v) ≤ s ^ 2 * (6 * K * K) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hsK2 : 16 * K * K < s ^ 2 := by
    have := mul_lt_mul'' hsK hsK (by linarith) (by linarith)
    nlinarith
  have h6 : 16 * K * K * s ^ 2 ≤ s ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hsK2.le (by positivity)
  have h7 : 16 * K * K * (16 * K * K) ≤ 16 * K * K * s ^ 2 :=
    mul_le_mul_of_nonneg_left hsK2.le (mul_nonneg (by linarith) (by linarith))
  have hK20 : 20 * (a' + 2) ≤ K := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ a' + 2) (by linarith : (0 : ℤ) ≤ b - 4)]
  have h8 : 20 * (a' + 2) * K ^ 3 ≤ K * K ^ 3 :=
    mul_le_mul_of_nonneg_right hK20 (pow_nonneg (by linarith) 3)
  have e4 : s ^ 4 = s ^ 2 * s ^ 2 := by ring
  have hK4 : 0 < K ^ 4 := pow_pos (by linarith) 4
  nlinarith

/-- S7 over `ℤ`, `b = 1`, with `t = r^a'`, `a' ≥ 3`: impossible. -/
lemma s7 (r s a' u v K t : ℤ)
    (F1 : (r - 1) ^ 2 * (s * u) = (a' + 2) * r ^ 2 * (t * r) - (a' + 3) * r * (t * r) + 1)
    (hBv : t * v = 1 + 2 * s) (F3 : 4 * u * v = K * (r - 3)) (hKZ1 : K = 8 * a' + 17)
    (hrK : 4 * K < r) (ht3 : r ^ 3 ≤ t) (hv1 : 1 ≤ v) (ha0 : 0 ≤ a') : False := by
  have hK1 : 1 ≤ K := by linarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℤ) ≤ r ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have hWv : (K * (r - 3) * t - 8 * s * u) * v = K * (r - 3) := by
    linear_combination K * (r - 3) * hBv - 2 * s * F3
  have hKr : 0 < K * (r - 3) := mul_pos (by linarith) (by linarith)
  have hW0 : 0 < K * (r - 3) * t - 8 * s * u := by
    by_contra h
    push Not at h
    have : (K * (r - 3) * t - 8 * s * u) * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  have hWle : K * (r - 3) * t - 8 * s * u ≤ K * (r - 3) := by
    have : (K * (r - 3) * t - 8 * s * u) * 1 ≤ (K * (r - 3) * t - 8 * s * u) * v :=
      mul_le_mul_of_nonneg_left hv1 hW0.le
    linarith
  have hid : (r - 1) ^ 2 * (K * (r - 3) * t - 8 * s * u) =
      r ^ 2 * t * (r - 32 * a' - 61) + 7 * K * r * t - 3 * K * t - 8 := by
    linear_combination (-8 : ℤ) * F1 + (r ^ 3 * t - 5 * r ^ 2 * t) * hKZ1
  have hr8 : 8 ≤ r - 32 * a' - 61 := by rw [hKZ1] at hrK; linarith
  have hKt : 17 ≤ K * t := by
    have hK17 : 17 ≤ K := by linarith
    have := mul_le_mul hK17 ht1 (by norm_num) (by linarith)
    linarith
  have hlow1 : r ^ 2 * t * 8 ≤ r ^ 2 * t * (r - 32 * a' - 61) :=
    mul_le_mul_of_nonneg_left hr8 (mul_nonneg (sq_nonneg r) (by linarith))
  have hlow2 : K * t * 4 ≤ (K * t) * (7 * r - 3) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hup1 : (r - 1) ^ 2 * (K * (r - 3) * t - 8 * s * u) ≤ (r - 1) ^ 2 * (K * (r - 3)) :=
    mul_le_mul_of_nonneg_left hWle (by positivity)
  have hup2 : (r - 1) ^ 2 * (K * (r - 3)) ≤ r ^ 2 * (K * r) :=
    mul_le_mul (by nlinarith) (by nlinarith) hKr.le (by positivity)
  have hr0 : 0 < r ^ 2 := pow_pos (by linarith) 2
  have h8t : r ^ 2 * (8 * t) ≤ r ^ 2 * (K * r) := by linarith
  have h8t' : 8 * t ≤ K * r := le_of_mul_le_mul_left h8t hr0
  have hrr : r ≤ r ^ 2 := by nlinarith
  have h9 : r * (8 * r ^ 2) ≤ r * K := by nlinarith
  have h10 : 8 * r ^ 2 ≤ K := le_of_mul_le_mul_left h9 (by linarith)
  nlinarith

/-- Last step. `m = r^(a'+1) s^b`, `4 F(r^(a'+1)) F(s^b) = K (r - 3) r^a' s^b`, `4K < r < 6K`, `4K < s`. -/
theorem final (r s a' b A B K : ℕ) (hr : r.Prime) (hs : s.Prime) (hb1 : 1 ≤ b)
    (hnsq : 2 ≤ a' + 1 ∨ 2 ≤ b) (ham : (a' + 1) % 4 = 0 ∨ (a' + 1) % 4 = 1) (hbm : b % 4 = 0 ∨ b % 4 = 1)
    (hA : A = ∑ j ∈ Finset.range (a' + 1 + 1), (j + 1) * r ^ j)
    (hB : B = ∑ j ∈ Finset.range (b + 1), (j + 1) * s ^ j)
    (hK : K = 4 * (a' + 1 + 1) * (b + 1) + 1)
    (hrK : 4 * K < r) (hsK : 4 * K < s) (hr6 : r < 6 * K)
    (heq : (4 : ℤ) * A * B = K * ((r : ℤ) - 3) * (r : ℤ) ^ a' * (s : ℤ) ^ b) : False := by
  have hK0 : 0 < K := by omega
  have hr3 : 3 ≤ r := by omega
  have cA := sum_closed r (a' + 1)
  rw [← hA] at cA
  have cB := sum_closed s b
  rw [← hB] at cB
  have mA := sum_mod_r r (a' + 1)
  rw [← hA] at mA
  have mB := sum_mod_r s b
  rw [← hB] at mB
  have heqN : 4 * A * B = K * (r - 3) * r ^ a' * s ^ b := by
    have : ((4 * A * B : ℕ) : ℤ) = ((K * (r - 3) * r ^ a' * s ^ b : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hr3]; linarith
    exact_mod_cast this
  have hr4 : ¬ r ∣ 4 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hs4 : ¬ s ∣ 4 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hrA : ¬ r ∣ A := by
    obtain ⟨M, hM⟩ := mA
    rw [hM]; intro h
    exact hr.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right r M)).mp h))
  have hsB : ¬ s ∣ B := by
    obtain ⟨M, hM⟩ := mB
    rw [hM]; intro h
    exact hs.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right s M)).mp h))
  have hsA : s ^ b ∣ A := by
    have h1 : s ^ b ∣ (4 * B) * A := by
      rw [show (4 * B) * A = 4 * A * B by ring, heqN]; exact Dvd.intro_left _ rfl
    have hc : Nat.Coprime (s ^ b) (4 * B) := Nat.Coprime.pow_left _
      (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hs).mpr hs4) ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsB))
    exact hc.dvd_of_dvd_mul_left h1
  have hrB : r ^ a' ∣ B := by
    have h1 : r ^ a' ∣ (4 * A) * B := by rw [heqN]; exact ⟨K * (r - 3) * s ^ b, by ring⟩
    have hc : Nat.Coprime (r ^ a') (4 * A) := Nat.Coprime.pow_left _
      (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hr).mpr hr4) ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrA))
    exact hc.dvd_of_dvd_mul_left h1
  obtain ⟨u, hu⟩ := hsA
  obtain ⟨v, hv⟩ := hrB
  have hsb0 : 0 < s ^ b := pow_pos hs.pos b
  have hra0 : 0 < r ^ a' := pow_pos hr.pos a'
  have huv : 4 * u * v = K * (r - 3) := by
    have h1 : (s ^ b * r ^ a') * (4 * u * v) = (s ^ b * r ^ a') * (K * (r - 3)) := by
      have e1 : (s ^ b * r ^ a') * (4 * u * v) = 4 * (s ^ b * u) * (r ^ a' * v) := by ring
      rw [e1, ← hu, ← hv, heqN]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hsb0 hra0) h1
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · obtain ⟨M, hM⟩ := mA; rw [h, mul_zero] at hu; omega
    · exact h
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · obtain ⟨M, hM⟩ := mB; rw [h, mul_zero] at hv; omega
    · exact h
  -- integer facts, with `t = r^a'`, `w = s^b`
  have hpow : (r : ℤ) ^ (a' + 1) = (r : ℤ) ^ a' * r := pow_succ _ _
  have F1 : ((r : ℤ) - 1) ^ 2 * (((s : ℤ) ^ b) * u) =
      ((a' : ℤ) + 2) * r ^ 2 * (((r : ℤ) ^ a') * r) - ((a' : ℤ) + 3) * r * (((r : ℤ) ^ a') * r) + 1 := by
    rw [hu] at cA; push_cast at cA; rw [hpow] at cA; linarith
  have F2 : ((s : ℤ) - 1) ^ 2 * (((r : ℤ) ^ a') * v) =
      ((b : ℤ) + 1) * s ^ 2 * ((s : ℤ) ^ b) - ((b : ℤ) + 2) * s * ((s : ℤ) ^ b) + 1 := by
    rw [hv] at cB; push_cast at cB; linarith
  have F3 : (4 : ℤ) * u * v = K * ((r : ℤ) - 3) := by
    have : ((4 * u * v : ℕ) : ℤ) = ((K * (r - 3) : ℕ) : ℤ) := by rw [huv]
    push_cast [Nat.cast_sub hr3] at this; linarith
  have hKZ : (K : ℤ) = 4 * ((a' : ℤ) + 2) * ((b : ℤ) + 1) + 1 := by rw [hK]; push_cast; ring
  have hrKZ : 4 * (K : ℤ) < r := by exact_mod_cast hrK
  have hsKZ : 4 * (K : ℤ) < s := by exact_mod_cast hsK
  have hr6Z : (r : ℤ) < 6 * K := by exact_mod_cast hr6
  have hu1Z : (1 : ℤ) ≤ u := by exact_mod_cast hu1
  have hv1Z : (1 : ℤ) ≤ v := by exact_mod_cast hv1
  have ha0 : (0 : ℤ) ≤ a' := by positivity
  have hb3 : b ≤ 3 := by
    by_contra hb4
    push Not at hb4
    have hw4 : (s : ℤ) ^ 4 ≤ (s : ℤ) ^ b := pow_le_pow_right₀ (by exact_mod_cast hs.one_lt.le) hb4
    exact s6 r s a' b u v K _ _ F1 F2 F3 hKZ hrKZ hsKZ hr6Z hu1Z hv1Z ha0 (by have h4 : 4 ≤ b := hb4; exact_mod_cast h4) hw4
  have hb' : b = 1 := by omega
  subst hb'
  have ha3 : 3 ≤ a' := by omega
  have hBv : (r : ℤ) ^ a' * v = 1 + 2 * s := by
    have h : B = 1 + 2 * s := by rw [hB, Finset.sum_range_succ, Finset.sum_range_one]; ring
    have : ((r ^ a' * v : ℕ) : ℤ) = ((1 + 2 * s : ℕ) : ℤ) := by rw [← hv, h]
    push_cast at this; linarith
  have hKZ1 : (K : ℤ) = 8 * (a' : ℤ) + 17 := by rw [hKZ]; push_cast; ring
  rw [pow_one] at F1
  have ht3 : (r : ℤ) ^ 3 ≤ (r : ℤ) ^ a' := pow_le_pow_right₀ (by exact_mod_cast hr.one_lt.le) ha3
  exact s7 r s a' u v K _ F1 hBv F3 hKZ1 hrKZ ht3 hv1Z ha0

/-- `(e+1) r^e < F(r^e)` and `(r-1) F(r^e) < (e+1) r^(e+1)`. -/
lemma fac_bounds (r e : ℕ) (hr : 2 ≤ r) (he : 1 ≤ e) :
    (e + 1) * r ^ e < ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j ∧
    (r - 1) * (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) < (e + 1) * r * r ^ e := by
  have hc := sum_closed r e
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := ⟨_, rfl⟩
  rw [← hS] at hc ⊢
  have ht1 : 1 ≤ r ^ e := Nat.one_le_pow _ _ (by omega)
  have htZ : (1 : ℤ) ≤ (r : ℤ) ^ e := by exact_mod_cast ht1
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have heZ : (1 : ℤ) ≤ e := by exact_mod_cast he
  constructor
  · by_contra h
    push Not at h
    have hZ : (S : ℤ) ≤ ((e : ℤ) + 1) * (r : ℤ) ^ e := by exact_mod_cast h
    have h1 := mul_le_mul_of_nonneg_left hZ (sq_nonneg ((r : ℤ) - 1))
    have h0 : 0 ≤ (r : ℤ) ^ e * ((e : ℤ) * r - e - 1) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  · by_contra h
    push Not at h
    have hZ : ((e : ℤ) + 1) * r * (r : ℤ) ^ e ≤ ((r : ℤ) - 1) * S := by
      have h' : (((e + 1) * r * r ^ e : ℕ) : ℤ) ≤ (((r - 1) * S : ℕ) : ℤ) := by exact_mod_cast h
      push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at h'
      exact h'
    have h1 := mul_le_mul_of_nonneg_left hZ (show (0 : ℤ) ≤ (r : ℤ) - 1 by linarith)
    have h2 : (2 : ℤ) ≤ r * (r : ℤ) ^ e := by nlinarith
    linarith

/-- The size part of S1: `8 F < (8τ+1) m` from `(r-1)(s-1) F < τ r s m`, `r, s > 16τ + 4`. -/
lemma up_core (r s T P Q : ℤ) (hT : 0 ≤ T) (hr : 16 * T + 4 < r) (hs : 16 * T + 4 < s) (hQ : 0 ≤ Q)
    (hX : (r - 1) * (s - 1) * P < T * r * s * Q) : 8 * P < (8 * T + 1) * Q := by
  have hx : 8 * T + 1 ≤ r - (8 * T + 1) := by linarith
  have hy : 8 * T + 1 ≤ s - (8 * T + 1) := by linarith
  have h := mul_le_mul hx hy (by linarith) (by linarith)
  have hkey : 8 * T * r * s ≤ (8 * T + 1) * (r - 1) * (s - 1) := by linarith
  have h3 := mul_le_mul_of_nonneg_right hkey hQ
  have h4 : ((r - 1) * (s - 1)) * (8 * P) < ((r - 1) * (s - 1)) * ((8 * T + 1) * Q) := by linarith
  exact lt_of_mul_lt_mul_left h4 (mul_nonneg (by linarith) (by linarith))

/-- S1-S4: `q = 2p+1` and `2q+1` is a prime `ρ` of `M` with `ρ < 6K` and `4 F ρ + 3 K M = K M ρ`. -/
theorem step (M F K τ p q : ℕ) (hK : K = 4 * τ + 1) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hτp : 2 * τ < p) (hbigM : ∀ ρ : ℕ, ρ.Prime → ρ ∣ M → 4 * K < ρ)
    (hlow : τ * M < F) (hup : 8 * F + M < 2 * K * M)
    (heq : F * (2 * p + 1) * (2 * q + 1) = K * M * p * q) :
    ∃ ρ : ℕ, ρ.Prime ∧ ρ ∣ M ∧ ρ < 6 * K ∧ 4 * F * ρ + 3 * K * M = K * M * ρ := by
  subst hK
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hup; simp at hup
    · exact h
  have hKM : 0 < (4 * τ + 1) * M := Nat.mul_pos (by omega) hM0
  have h4 : 4 * F < (4 * τ + 1) * M := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D + 4 * F = (4 * τ + 1) * M := ⟨_, Nat.sub_add_cancel h4.le⟩
  have hDM : D < M := by nlinarith
  have h2D : M < 2 * D := by nlinarith
  have E1 : D * (2 * p + 1) * (2 * q + 1) = (4 * τ + 1) * M * (2 * p + 2 * q + 1) := by
    have hDZ : (D : ℤ) + 4 * F = (4 * τ + 1) * M := by exact_mod_cast hD
    have heqZ : (F : ℤ) * (2 * p + 1) * (2 * q + 1) = (4 * τ + 1) * M * p * q := by exact_mod_cast heq
    have h : ((D * (2 * p + 1) * (2 * q + 1) : ℕ) : ℤ) =
        (((4 * τ + 1) * M * (2 * p + 2 * q + 1) : ℕ) : ℤ) := by
      push_cast
      linear_combination ((2 * (p : ℤ) + 1) * (2 * q + 1)) * hDZ - 4 * heqZ
    exact_mod_cast h
  -- S2: `2p+1 < 4K`
  have hDP : D * (2 * p + 1) < 2 * ((4 * τ + 1) * M) := by
    have h1 : D * (2 * p + 1) * (2 * q + 1) < 2 * ((4 * τ + 1) * M) * (2 * q + 1) := by
      rw [E1]
      have h' : 2 * p + 2 * q + 1 < 2 * (2 * q + 1) := by omega
      calc (4 * τ + 1) * M * (2 * p + 2 * q + 1) < (4 * τ + 1) * M * (2 * (2 * q + 1)) :=
            mul_lt_mul_of_pos_left h' hKM
        _ = 2 * ((4 * τ + 1) * M) * (2 * q + 1) := by ring
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  have hP4 : 2 * p + 1 < 4 * (4 * τ + 1) := by
    by_contra h
    push Not at h
    have h1 : M * (4 * (4 * τ + 1)) ≤ M * (2 * p + 1) := Nat.mul_le_mul_left M h
    have h2 : M * (2 * p + 1) < 2 * D * (2 * p + 1) := mul_lt_mul_of_pos_right h2D (by omega)
    nlinarith
  have hPM : Nat.Coprime (2 * p + 1) M := Nat.coprime_of_dvd fun k hk hkP hkM => by
    have := hbigM k hk hkM
    have := Nat.le_of_dvd (by omega) hkP
    omega
  -- S3: `q = 2p+1`
  have hdiv : 2 * p + 1 ∣ (2 * M) * ((4 * τ + 1) * q) := by
    have h : (4 * τ + 1) * M * (2 * p + 1) + (2 * M) * ((4 * τ + 1) * q) =
        D * (2 * p + 1) * (2 * q + 1) := by
      rw [E1]; ring
    have h' : 2 * p + 1 ∣ (4 * τ + 1) * M * (2 * p + 1) + (2 * M) * ((4 * τ + 1) * q) := by
      rw [h]; exact ⟨D * (2 * q + 1), by ring⟩
    exact (Nat.dvd_add_right ⟨(4 * τ + 1) * M, by ring⟩).mp h'
  have h2 : Nat.Coprime (2 * p + 1) 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have hPKq : 2 * p + 1 ∣ (4 * τ + 1) * q := (Nat.Coprime.mul_right h2 hPM).dvd_of_dvd_mul_left hdiv
  have hqP : q ∣ 2 * p + 1 := by
    by_contra h
    have hc : Nat.Coprime (2 * p + 1) q :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr h)
    have := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right hPKq)
    omega
  obtain ⟨c, hc⟩ := hqP
  have hc3 : c < 3 := by
    by_contra h
    push Not at h
    have : q * 3 ≤ q * c := Nat.mul_le_mul_left q h
    omega
  have hqeq : q = 2 * p + 1 := by interval_cases c <;> omega
  subst hqeq
  -- S4: `2q+1` is a prime of `M`
  have E2 : D * (2 * (2 * p + 1) + 1) = 3 * (4 * τ + 1) * M := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * p + 1 by omega)
    calc (2 * p + 1) * (D * (2 * (2 * p + 1) + 1)) = D * (2 * p + 1) * (2 * (2 * p + 1) + 1) := by ring
      _ = (4 * τ + 1) * M * (2 * p + 2 * (2 * p + 1) + 1) := E1
      _ = (2 * p + 1) * (3 * (4 * τ + 1) * M) := by ring
  have hQpos : 0 < 2 * (2 * p + 1) + 1 := by omega
  by_cases hQM : Nat.Coprime (2 * (2 * p + 1) + 1) M
  · exfalso
    have h1 : 2 * (2 * p + 1) + 1 ∣ 3 * (4 * τ + 1) * M := ⟨D, by rw [← E2]; ring⟩
    obtain ⟨c, hc⟩ := hQM.dvd_of_dvd_mul_right h1
    have hD' : D = c * M := by
      apply Nat.eq_of_mul_eq_mul_left hQpos
      rw [mul_comm _ D, E2, hc, mul_assoc]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hc; omega
    · have : M ≤ c * M := Nat.le_mul_of_pos_left M h0
      omega
  · obtain ⟨ρ, hρ, hρQ, hρM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hQM
    have hρbig := hbigM ρ hρ hρM
    obtain ⟨c, hc⟩ := hρQ
    have hc1 : c = 1 := by
      have hc2 : c < 2 := by
        by_contra h
        push Not at h
        have : ρ * 2 ≤ ρ * c := Nat.mul_le_mul_left ρ h
        omega
      interval_cases c <;> omega
    subst hc1
    rw [mul_one] at hc
    have h2' : D * ρ = 3 * (4 * τ + 1) * M := by rw [← hc]; exact E2
    refine ⟨ρ, hρ, hρM, ?_, ?_⟩
    · have h1 : M * ρ < 2 * D * ρ := mul_lt_mul_of_pos_right h2D hρ.pos
      by_contra h
      push Not at h
      have h3 : M * (6 * (4 * τ + 1)) ≤ M * ρ := Nat.mul_le_mul_left M h
      nlinarith
    · calc 4 * F * ρ + 3 * (4 * τ + 1) * M = 4 * F * ρ + D * ρ := by rw [h2']
        _ = (D + 4 * F) * ρ := by ring
        _ = (4 * τ + 1) * M * ρ := by rw [hD]

/-- S5: `ρ = r`; reduce to `final`. -/
theorem finish (r s a b A B K M : ℕ) (hr : r.Prime) (hs : s.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 2 ≤ a ∨ 2 ≤ b) (hamod : a % 4 = 0 ∨ a % 4 = 1) (hbmod : b % 4 = 0 ∨ b % 4 = 1)
    (hA : A = ∑ j ∈ Finset.range (a + 1), (j + 1) * r ^ j)
    (hB : B = ∑ j ∈ Finset.range (b + 1), (j + 1) * s ^ j)
    (hK : K = 4 * ((a + 1) * (b + 1)) + 1)
    (hrK : 4 * K < r) (hsK : 4 * K < s) (hr6 : r < 6 * K) (hM : M = r ^ a * s ^ b)
    (heqρ : 4 * (A * B) * r + 3 * K * M = K * M * r) : False := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hW : 4 * (A * B) + 3 * K * (r ^ a' * s ^ b) = K * (r ^ a' * s ^ b) * r := by
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    rw [hM, pow_succ] at heqρ
    calc r * (4 * (A * B) + 3 * K * (r ^ a' * s ^ b)) =
          4 * (A * B) * r + 3 * K * (r ^ a' * r * s ^ b) := by ring
      _ = K * (r ^ a' * r * s ^ b) * r := heqρ
      _ = r * (K * (r ^ a' * s ^ b) * r) := by ring
  refine final r s a' b A B K hr hs hb hab hamod hbmod hA hB (by rw [hK, ← mul_assoc]) hrK hsK hr6 ?_
  have h : ((4 * (A * B) + 3 * K * (r ^ a' * s ^ b) : ℕ) : ℤ) = ((K * (r ^ a' * s ^ b) * r : ℕ) : ℤ) := by
    rw [hW]
  push_cast at h
  linear_combination h

/-- `ω(m) = 2`, every prime of `m` above `4K`, written with explicit `m = r^a s^b`. -/
theorem main_core (M r s a b p q : ℕ) (hr : r.Prime) (hs : s.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 2 ≤ a ∨ 2 ≤ b) (hamod : a % 4 = 0 ∨ a % 4 = 1) (hbmod : b % 4 = 0 ∨ b % 4 = 1)
    (hM : M = r ^ a * s ^ b)
    (hbigM : ∀ ρ : ℕ, ρ.Prime → ρ ∣ M → 4 * (4 * ((a + 1) * (b + 1)) + 1) < ρ)
    (hρrs : ∀ ρ : ℕ, ρ.Prime → ρ ∣ M → ρ = r ∨ ρ = s)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hτp : 2 * ((a + 1) * (b + 1)) < p) (hτq : 2 * ((a + 1) * (b + 1)) < q)
    (hsol : (∑ j ∈ Finset.range (a + 1), (j + 1) * r ^ j) *
      (∑ j ∈ Finset.range (b + 1), (j + 1) * s ^ j) *
      (2 * p + 1) * (2 * q + 1) = (4 * ((a + 1) * (b + 1)) + 1) * M * p * q) : False := by
  obtain ⟨lA, uA⟩ := fac_bounds r a hr.two_le ha
  obtain ⟨lB, uB⟩ := fac_bounds s b hs.two_le hb
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j ∈ Finset.range (a + 1), (j + 1) * r ^ j := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j ∈ Finset.range (b + 1), (j + 1) * s ^ j := ⟨_, rfl⟩
  rw [← hA] at lA uA hsol
  rw [← hB] at lB uB hsol
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (a + 1) * (b + 1) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * τ + 1 := ⟨_, rfl⟩
  rw [← hτ] at hbigM hτp hτq hsol
  rw [← hK] at hbigM hsol
  have hrM : r ∣ M := hM ▸ Dvd.dvd.mul_right (dvd_pow_self r (by omega)) _
  have hsM : s ∣ M := hM ▸ Dvd.dvd.mul_left (dvd_pow_self s (by omega)) _
  have hrK := hbigM r hr hrM
  have hsK := hbigM s hs hsM
  have hlow : τ * M < A * B := by
    have h := mul_lt_mul'' lA lB (Nat.zero_le _) (Nat.zero_le _)
    calc τ * M = (a + 1) * r ^ a * ((b + 1) * s ^ b) := by rw [hτ, hM]; ring
      _ < A * B := h
  have hup : 8 * (A * B) + M < 2 * K * M := by
    have uAZ : ((r : ℤ) - 1) * A < ((a : ℤ) + 1) * r * (r : ℤ) ^ a := by
      have h : (((r - 1) * A : ℕ) : ℤ) < (((a + 1) * r * r ^ a : ℕ) : ℤ) := by exact_mod_cast uA
      push_cast [Nat.cast_sub hr.one_lt.le] at h
      exact h
    have uBZ : ((s : ℤ) - 1) * B < ((b : ℤ) + 1) * s * (s : ℤ) ^ b := by
      have h : (((s - 1) * B : ℕ) : ℤ) < (((b + 1) * s * s ^ b : ℕ) : ℤ) := by exact_mod_cast uB
      push_cast [Nat.cast_sub hs.one_lt.le] at h
      exact h
    have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast hr.two_le
    have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast hs.two_le
    have hX := mul_lt_mul'' uAZ uBZ (mul_nonneg (by linarith) (by positivity))
      (mul_nonneg (by linarith) (by positivity))
    have hrKZ : 16 * (((a : ℤ) + 1) * ((b : ℤ) + 1)) + 4 < r := by
      have h : ((4 * K : ℕ) : ℤ) < r := by exact_mod_cast hrK
      rw [hK, hτ] at h
      push_cast at h
      linarith
    have hsKZ : 16 * (((a : ℤ) + 1) * ((b : ℤ) + 1)) + 4 < s := by
      have h : ((4 * K : ℕ) : ℤ) < s := by exact_mod_cast hsK
      rw [hK, hτ] at h
      push_cast at h
      linarith
    have huv : (0 : ℤ) ≤ (r : ℤ) ^ a * (s : ℤ) ^ b := by positivity
    have hX' : ((r : ℤ) - 1) * ((s : ℤ) - 1) * ((A : ℤ) * B) <
        (((a : ℤ) + 1) * ((b : ℤ) + 1)) * r * s * ((r : ℤ) ^ a * (s : ℤ) ^ b) :=
      calc ((r : ℤ) - 1) * ((s : ℤ) - 1) * ((A : ℤ) * B) = (((r : ℤ) - 1) * A) * (((s : ℤ) - 1) * B) := by ring
        _ < (((a : ℤ) + 1) * r * (r : ℤ) ^ a) * (((b : ℤ) + 1) * s * (s : ℤ) ^ b) := hX
        _ = (((a : ℤ) + 1) * ((b : ℤ) + 1)) * r * s * ((r : ℤ) ^ a * (s : ℤ) ^ b) := by ring
    have h5 := up_core r s (((a : ℤ) + 1) * ((b : ℤ) + 1)) ((A : ℤ) * B) ((r : ℤ) ^ a * (s : ℤ) ^ b)
      (by positivity) hrKZ hsKZ huv hX'
    have h : ((8 * (A * B) + M : ℕ) : ℤ) < ((2 * K * M : ℕ) : ℤ) := by
      rw [hK, hτ, hM]
      push_cast
      linarith
    exact_mod_cast h
  have hsol' : A * B * (2 * p + 1) * (2 * q + 1) = K * M * p * q := hsol
  have key : ∃ ρ : ℕ, ρ.Prime ∧ ρ ∣ M ∧ ρ < 6 * K ∧ 4 * (A * B) * ρ + 3 * K * M = K * M * ρ := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact step M (A * B) K τ p q hK hp hq h hτp hbigM hlow hup hsol'
    · refine step M (A * B) K τ q p hK hq hp h hτq hbigM hlow hup ?_
      calc A * B * (2 * q + 1) * (2 * p + 1) = A * B * (2 * p + 1) * (2 * q + 1) := by ring
        _ = K * M * p * q := hsol'
        _ = K * M * q * p := by ring
  obtain ⟨ρ, hρ, hρM, hρ6, heqρ⟩ := key
  rcases hρrs ρ hρ hρM with h | h
  · rw [h] at hρ6 heqρ
    exact finish r s a b A B K M hr hs ha hb hab hamod hbmod hA hB (by rw [hK, hτ]) hrK hsK hρ6 hM heqρ
  · rw [h] at hρ6 heqρ
    exact finish s r b a B A K M hs hr hb ha hab.symm hbmod hamod hB hA (by rw [hK, hτ]; ring) hsK hrK hρ6
      (by rw [hM]; ring) (by rw [mul_comm B A]; exact heqρ)

/-- The leaf: `ω(m) = 2`, every prime of `m` above `4K` (any `gcd(m, F m)`). -/
theorem no_solution2 (m p q : ℕ) (hsq : ¬ Squarefree m) (hcard : m.primeFactors.card = 2)
    (hrm : ∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
      (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1))
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hτp : 2 * m.divisors.card < p) (hτq : 2 * m.divisors.card < q)
    (hbig : ∀ r ∈ m.primeFactors, 4 * (4 * m.divisors.card + 1) < r) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  intro hsol
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
  obtain ⟨r, s, hrs, hpf⟩ := Finset.card_eq_two.mp hcard
  have hrmem : r ∈ m.primeFactors := by rw [hpf]; simp
  have hsmem : s ∈ m.primeFactors := by rw [hpf]; simp
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have hs := Nat.prime_of_mem_primeFactors hsmem
  have hτ : m.divisors.card = (m.factorization r + 1) * (m.factorization s + 1) := by
    rw [Nat.card_divisors hm0.ne', hpf, Finset.prod_pair hrs]
  have hmrs : m = r ^ m.factorization r * s ^ m.factorization s := by
    have h := Nat.prod_factorization_pow_eq_self hm0.ne'
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hrs] at h
    exact h.symm
  have hFm : (∑ d ∈ m.divisors, d * d.divisors.card) =
      (∑ j ∈ Finset.range (m.factorization r + 1), (j + 1) * r ^ j) *
        (∑ j ∈ Finset.range (m.factorization s + 1), (j + 1) * s ^ j) := by
    have hc : (r ^ m.factorization r).Coprime (s ^ m.factorization s) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hs).mpr hrs)
    have h := full_mul hc
    rw [← hmrs, full_prime_pow hr, full_prime_pow hs] at h
    exact h
  have ha : 0 < m.factorization r :=
    hr.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hrmem)
  have hb : 0 < m.factorization s :=
    hs.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hsmem)
  have hab : 2 ≤ m.factorization r ∨ 2 ≤ m.factorization s := by
    by_contra h
    push Not at h
    apply hsq
    have e : m = r * s := by
      rw [hmrs, show m.factorization r = 1 by omega, show m.factorization s = 1 by omega, pow_one, pow_one]
    rw [e]
    exact Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hr hs).mpr hrs, hr.prime.squarefree,
      hs.prime.squarefree⟩
  have hamod := (hrm r hrmem).2
  have hbmod := (hrm s hsmem).2
  have hbigM : ∀ ρ : ℕ, ρ.Prime → ρ ∣ m →
      4 * (4 * ((m.factorization r + 1) * (m.factorization s + 1)) + 1) < ρ := by
    intro ρ hρ hρm
    have h := hbig ρ (Nat.mem_primeFactors.mpr ⟨hρ, hρm, hm0.ne'⟩)
    rw [hτ] at h
    exact h
  have hρrs : ∀ ρ : ℕ, ρ.Prime → ρ ∣ m → ρ = r ∨ ρ = s := by
    intro ρ hρ hρm
    have hmem : ρ ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hρ, hρm, hm0.ne'⟩
    rw [hpf] at hmem
    simpa using hmem
  rw [hFm, hτ] at hsol
  rw [hτ] at hτp hτq
  exact main_core m r s (m.factorization r) (m.factorization s) p q hr hs ha hb hab hamod hbmod hmrs
    hbigM hρrs hp hq hpq hτp hτq hsol

end A245211OmegaTwoAll

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro m p q K F _ _ _ _ hsq hcard hrm hp hq _ _ hpq hτp hτq _ _ _ hbig _ _
  exact A245211OmegaTwoAll.no_solution2 m p q hsq hcard hrm hp hq hpq hτp hτq hbig
