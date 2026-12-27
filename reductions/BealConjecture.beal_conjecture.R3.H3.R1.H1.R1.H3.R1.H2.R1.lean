import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1

-- Credit: @Cylonyx

/-!
For the unramified branch with smaller output exponent, the first-order term
of the cofactor gives constraints modulo the full linear factor. Comparing
powers of the summands gives stronger product bounds for outputs 3 and 5.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H2_R1

private theorem first_order (x d : ℤ) (n : ℕ) :
    ∃ R : ℤ, (x + d) ^ (n + 1) = x ^ (n + 1) + (n + 1 : ℕ) * x ^ n * d + d ^ 2 * R := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨(n + 1 : ℕ) * x ^ n + (x + d) * R, ?_⟩
      rw [pow_succ (x + d) (n + 1), hR, pow_succ x (n + 1), pow_succ x n]
      push_cast
      ring

private theorem sum_dvd_pow_add_pow {u v p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hz : ((u + v : ℕ) : ℤ) ∣ (u : ℤ) ^ p - (-(v : ℤ)) ^ p := by
    simpa [Int.natCast_add, sub_neg_eq_add] using
      sub_dvd_pow_sub_pow (u : ℤ) (-(v : ℤ)) p
  rw [hp.neg_pow, sub_neg_eq_add] at hz
  exact_mod_cast hz

private theorem base_product_bound {u v C p r : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (hr : 6 ≤ r) (hrp : r ≤ p)
    (he : u ^ p + v ^ p = C ^ r) : (u * v * C) ^ 2 < C ^ r := by
  have hle : C ^ r ≤ C ^ p := Nat.pow_le_pow_right hC hrp
  have huPow : u ^ p < C ^ r := by
    have := pow_pos hv p
    omega
  have hvPow : v ^ p < C ^ r := by
    have := pow_pos hu p
    omega
  have hp0 : p ≠ 0 := by omega
  have huC := (Nat.pow_lt_pow_iff_left hp0).mp (huPow.trans_le hle)
  have hvC := (Nat.pow_lt_pow_iff_left hp0).mp (hvPow.trans_le hle)
  have hprod : u * v * C < C ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt huC hvC) hC
  calc
    (u * v * C) ^ 2 < (C ^ 3) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ 6 := by rw [← pow_mul]
    _ ≤ C ^ r := Nat.pow_le_pow_right hC hr

private theorem cofactor_mod_sum {u v p Q : ℕ} (hp : Odd p) (hd : 0 < u + v)
    (he : (u ^ p + v ^ p) / (u + v) = Q) : Q ≡ p * v ^ (p - 1) [MOD u + v] := by
  have hdvd := sum_dvd_pow_add_pow (u := u) (v := v) hp
  have hm : (u + v) * Q = u ^ p + v ^ p := by
    simpa only [he] using (Nat.mul_div_cancel' hdvd)
  let d : ℤ := (u : ℤ) + v
  have hd0 : d ≠ 0 := by dsimp [d]; exact_mod_cast hd.ne'
  have hprod : d * (Q : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
    dsimp [d]
    exact_mod_cast hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.pos.ne'
  have hnEven : Even n := by
    obtain ⟨k, hk⟩ := hp
    exact ⟨k, by omega⟩
  obtain ⟨R, hR⟩ := first_order (-(v : ℤ)) d n
  have hu : -(v : ℤ) + d = u := by dsimp [d]; ring
  rw [hu, hp.neg_pow, hnEven.neg_pow] at hR
  change (u : ℤ) ^ (n + 1) = -(v : ℤ) ^ (n + 1) +
    (n + 1 : ℕ) * (v : ℤ) ^ n * d + d ^ 2 * R at hR
  change d * (Q : ℤ) = (u : ℤ) ^ (n + 1) + (v : ℤ) ^ (n + 1) at hprod
  have hcoef : (Q : ℤ) = (n + 1 : ℕ) * (v : ℤ) ^ n + d * R := by
    apply mul_left_cancel₀ hd0
    linear_combination hprod + hR
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨-R, ?_⟩
  push_cast
  change (n + 1 : ℕ) * (v : ℤ) ^ n - (Q : ℤ) = d * -R
  linear_combination -hcoef

private theorem square_from_cofactor {m v p r t : ℕ} (hp : Odd p) (hr : Odd r)
    (ht : t.Coprime m) (hmod : t ^ r ≡ p * v ^ (p - 1) [MOD m]) :
    ∃ z : ZMod m, z ^ 2 = (p : ZMod m) * (t : ZMod m) := by
  let V : ZMod m := v
  let P : ZMod m := p
  let T : ZMod m := t
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hr
  have hi' : p - 1 = i * 2 := by omega
  have hj' : r = j * 2 + 1 := by omega
  have hcast : T ^ r = P * V ^ (p - 1) := by
    simpa only [V, P, T, Nat.cast_mul, Nat.cast_pow] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  let D := T ^ j
  have hD : IsUnit D := ((ZMod.isUnit_iff_coprime t m).mpr ht).pow _
  have hrel : P * (V ^ i) ^ 2 = T * D ^ 2 := by
    rw [← pow_mul V i 2, ← hi', ← hcast, hj', pow_succ, pow_mul T j 2, mul_comm]
  refine ⟨P * V ^ i * D⁻¹, ?_⟩
  calc
    (P * V ^ i * D⁻¹) ^ 2 = P * (P * (V ^ i) ^ 2) * (D⁻¹) ^ 2 := by ring
    _ = P * T * (D * D⁻¹) ^ 2 := by rw [hrel, mul_pow]; ring
    _ = P * T := by rw [ZMod.mul_inv_of_unit D hD, one_pow, mul_one]

private theorem two_base_square_bound {a b C k r m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hk : k ≠ 0)
    (hexp : 4 * r ≤ m * k) (hsum : a ^ k + b ^ k = C ^ r) :
    (a * b) ^ 2 < C ^ m := by
  have ha' : a ^ k < C ^ r := by have := pow_pos hb k; omega
  have hb' : b ^ k < C ^ r := by have := pow_pos ha k; omega
  have hprod : (a * b) ^ k < C ^ r * C ^ r := by
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt ha' hb'
  apply (Nat.pow_lt_pow_iff_left hk).mp
  calc
    ((a * b) ^ 2) ^ k = ((a * b) ^ k) ^ 2 := pow_right_comm _ _ _
    _ < (C ^ r * C ^ r) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ (4 * r) := by rw [← pow_add, ← pow_mul]; congr 1; omega
    _ ≤ C ^ (m * k) := Nat.pow_le_pow_right hC hexp
    _ = (C ^ m) ^ k := pow_mul _ _ _

private theorem prime_power_residue {m b k r t : ℕ} (hb : b.Coprime m)
    (hc : t ^ r ≡ k * b ^ (k - 1) [MOD m]) (hd : r ∣ k - 1) :
    ∃ z : ZMod m, z ^ r = (k : ZMod m) := by
  obtain ⟨j, hj⟩ := hd
  let B : ZMod m := (b : ZMod m) ^ j
  have hB : IsUnit B := ((ZMod.isUnit_iff_coprime b m).mpr hb).pow j
  have hcast : (t : ZMod m) ^ r = (k : ZMod m) * B ^ r := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
    simpa only [Nat.cast_mul, Nat.cast_pow, hj, Nat.mul_comm r j, pow_mul, B] using h
  refine ⟨(t : ZMod m) * B⁻¹, ?_⟩
  calc
    ((t : ZMod m) * B⁻¹) ^ r = (k : ZMod m) * (B * B⁻¹) ^ r := by
      rw [mul_pow (t : ZMod m), hcast, mul_pow, mul_assoc]
    _ = (k : ZMod m) := by rw [ZMod.mul_inv_of_unit B hB, one_pow, mul_one]

private theorem odd_square_mod_eight :
    ∀ z : ZMod 8, z.val % 2 = 1 → z ^ 2 = 1 := by decide

private theorem cofactor_mod_eight {p r v t : ℕ} (hp : Odd p) (hr : Odd r)
    (hv : v % 2 = 1) (ht : t % 2 = 1) (hc : t ^ r ≡ p * v ^ (p - 1) [MOD 8]) :
    t % 8 = p % 8 := by
  have odd_cast {a : ℕ} (ha : a % 2 = 1) : (a : ZMod 8).val % 2 = 1 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using ha
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hr
  have hcast : (t : ZMod 8) ^ r = (p : ZMod 8) * (v : ZMod 8) ^ (p - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  have hvPow : (v : ZMod 8) ^ (p - 1) = 1 := by
    rw [show p - 1 = 2 * i by omega, pow_mul, odd_square_mod_eight _ (odd_cast hv), one_pow]
  have htPow : (t : ZMod 8) ^ r = (t : ZMod 8) := by
    rw [show r = 2 * j + 1 by omega, pow_succ, pow_mul, odd_square_mod_eight _ (odd_cast ht),
      one_pow, one_mul]
  rw [hvPow, htPow, mul_one] at hcast
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

/-- Cubic output with a strict bound on the two-base product. -/
def H1 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 5 ≤ k → k ≠ 7 →
    r.Prime → Odd r → r < k → ¬ k ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ r ≤ 2 ^ (k - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    r = 3 → (a * b) ^ 2 < (s * t) ^ 3 →
    t ^ r ≡ k * b ^ (k - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (k : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    (r ∣ k - 1 → ∃ z : ZMod (s ^ r), z ^ r = (k : ZMod (s ^ r))) →
    (2 ∣ s → t % 8 = k % 8) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

/-- Quintic output forces the repeated prime to be at least eleven. -/
def H2 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 5 ≤ k → k ≠ 7 →
    r.Prime → Odd r → r < k → ¬ k ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ r ≤ 2 ^ (k - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    r = 5 → 11 ≤ k → (a * b) ^ 2 < (s * t) ^ 2 →
    t ^ r ≡ k * b ^ (k - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (k : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    (r ∣ k - 1 → ∃ z : ZMod (s ^ r), z ^ r = (k : ZMod (s ^ r))) →
    (2 ∣ s → t % 8 = k % 8) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

/-- Larger output primes satisfy the square bound on the three-base product. -/
def H3 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 5 ≤ k → k ≠ 7 →
    r.Prime → Odd r → r < k → ¬ k ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ r ≤ 2 ^ (k - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    7 ≤ r → (a * b * (s * t)) ^ 2 < (s * t) ^ r →
    t ^ r ≡ k * b ^ (k - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (k : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    (r ∣ k - 1 → ∃ z : ZMod (s ^ r), z ^ r = (k : ZMod (s ^ r))) →
    (2 ∣ s → t % 8 = k % 8) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 a b k r s t ha hb hab hk hk5 hk7 hr hrOdd hrk hkL hs hsl htl htmod
    htOdd has hbs hst hts hlt hle hpar hQ
  have hkOdd := hk.odd_of_ne_two (by omega)
  have hc : t ^ r ≡ k * b ^ (k - 1) [MOD s ^ r] :=
    hs ▸ cofactor_mod_sum hkOdd (by omega) hQ
  have hsq := square_from_cofactor hkOdd hrOdd (hst.symm.pow_right _) hc
  have hres := prime_power_residue (hbs.pow_right _) hc
  have hmod8 (hsEven : 2 ∣ s) : t % 8 = k % 8 := by
    have hr2 := hr.two_le
    have hrParity := Nat.odd_iff.mp hrOdd
    rcases hpar with ⟨_, hbOdd, _, hpow⟩ | ⟨_, hsOdd⟩
    · have h8 : 8 ∣ a + b := (pow_dvd_pow 2 (by omega : 3 ≤ r)).trans hpow
      rw [hs] at h8
      exact cofactor_mod_eight hkOdd hrOdd hbOdd htOdd (hc.of_dvd h8)
    · omega
  have hC : 0 < s * t := Nat.mul_pos (by omega) (by omega)
  have hsum : a ^ k + b ^ k = (s * t) ^ r := by
    calc
      a ^ k + b ^ k = (a + b) * t ^ r := by
        rw [← hQ]
        exact (Nat.mul_div_cancel' (sum_dvd_pow_add_pow hkOdd)).symm
      _ = (s * t) ^ r := by rw [hs, mul_pow]
  by_cases hr3 : r = 3
  · have hbound := two_base_square_bound ha hb hC hk.ne_zero (m := 3) (by omega) hsum
    exact h1 a b k r s t ha hb hab hk hk5 hk7 hr hrOdd hrk hkL hs hsl htl htmod htOdd
      has hbs hst hts hlt hle hpar hr3 hbound hc hsq hres hmod8 hQ
  by_cases hr5 : r = 5
  · have hk11 : 11 ≤ k := by
      have hk6 : 6 ≤ k := by omega
      by_contra! hh
      interval_cases k <;> first | contradiction | exact (by decide : ¬ Nat.Prime _) hk
    have hbound := two_base_square_bound ha hb hC hk.ne_zero (m := 2) (by omega) hsum
    exact h2 a b k r s t ha hb hab hk hk5 hk7 hr hrOdd hrk hkL hs hsl htl htmod htOdd
      has hbs hst hts hlt hle hpar hr5 hk11 hbound hc hsq hres hmod8 hQ
  · have hr7 : 7 ≤ r := by
      have := hr.two_le
      obtain ⟨n, hn⟩ := hrOdd
      omega
    have hbound := base_product_bound ha hb hC (by omega) hrk.le hsum
    exact h3 a b k r s t ha hb hab hk hk5 hk7 hr hrOdd hrk hkL hs hsl htl htmod htOdd
      has hbs hst hts hlt hle hpar hr7 hbound hc hsq hres hmod8 hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H2_R1
