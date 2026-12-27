import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1

-- Credit: @Cylonyx

/-!
The second-order term is divisible by the repeated prime, so cancelling
that prime from the cofactor preserves the congruence modulo the full
linear factor. It follows that the cofactor base is a square in that ring.
Comparing powers of the three bases gives a square bound on their product
in the prime order where the output exponent is larger.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H2_R1

private theorem sum_dvd_pow_add_pow {u v p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hz : ((u + v : ℕ) : ℤ) ∣ (u : ℤ) ^ p - (-(v : ℤ)) ^ p := by
    simpa [Int.natCast_add, sub_neg_eq_add] using
      sub_dvd_pow_sub_pow (u : ℤ) (-(v : ℤ)) p
  rw [hp.neg_pow, sub_neg_eq_add] at hz
  exact_mod_cast hz

private theorem base_product_bound {u v C p r : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (hp : 7 ≤ p) (hr : 7 ≤ r)
    (he : u ^ p + v ^ p = C ^ r) : (u * v * C) ^ 2 < C ^ r := by
  have huPow : u ^ p < C ^ r := by
    have := pow_pos hv p
    omega
  have hvPow : v ^ p < C ^ r := by
    have := pow_pos hu p
    omega
  have hprod : (u * v * C) ^ p < C ^ (r + r + p) := by
    rw [mul_pow (u * v), mul_pow u, pow_add C (r + r) p, pow_add C r r]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt huPow hvPow) (pow_pos hC p)
  have hExp : (r + r + p) * 2 ≤ r * p := by
    have hA : 7 * (p - 4) ≤ r * (p - 4) := Nat.mul_le_mul_right _ hr
    have hFactor : r * p = r * (p - 4) + r * 4 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 4 ≤ p)]
    omega
  apply (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp
  calc
    ((u * v * C) ^ 2) ^ p = ((u * v * C) ^ p) ^ 2 := pow_right_comm _ _ _
    _ < (C ^ (r + r + p)) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ ((r + r + p) * 2) := (pow_mul _ _ _).symm
    _ ≤ C ^ (r * p) := Nat.pow_le_pow_right hC hExp
    _ = (C ^ r) ^ p := pow_mul _ _ _

private theorem second_order (x d : ℤ) (n : ℕ) :
    ∃ R : ℤ, (x + d) ^ (n + 2) = x ^ (n + 2) + (n + 2 : ℕ) * x ^ (n + 1) * d +
      ((n + 2).choose 2 : ℤ) * x ^ n * d ^ 2 + d ^ 3 * R := by
  induction n with
  | zero => exact ⟨0, by norm_num; ring⟩
  | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      have hchoose : (n.succ + 2).choose 2 = (n + 2) + (n + 2).choose 2 := by
        change ((n + 2) + 1).choose (1 + 1) = _
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
      refine ⟨((n + 2).choose 2 : ℤ) * x ^ n + (x + d) * R, ?_⟩
      change (x + d) ^ ((n + 2) + 1) = x ^ ((n + 2) + 1) +
        (n.succ + 2 : ℕ) * x ^ ((n + 1) + 1) * d +
        ((n.succ + 2).choose 2 : ℤ) * x ^ (n + 1) * d ^ 2 + d ^ 3 * _
      rw [pow_succ (x + d) (n + 2), hR, pow_succ x (n + 2), hchoose]
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ x (n + 1), pow_succ x n]
      ring

private theorem cofactor_mod_sum {u v p r t : ℕ} (hp : Odd p) (hp2 : 2 ≤ p)
    (hd : 0 < u + v) (hpd : p ∣ u + v)
    (he : (u ^ p + v ^ p) / (u + v) = p * t ^ r) :
    (t ^ r ≡ v ^ (p - 1) [MOD u + v]) ∧
    (t ^ r + ((p - 1) / 2) * v ^ (p - 2) * (u + v) ≡
      v ^ (p - 1) [MOD (u + v) * ((u + v) / p)]) := by
  let d : ℤ := (u : ℤ) + v
  have hd0 : d ≠ 0 := by dsimp [d]; exact_mod_cast hd.ne'
  have hprod : d * ((p : ℤ) * (t : ℤ) ^ r) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
    dsimp [d]
    exact_mod_cast (show (u + v) * (p * t ^ r) = u ^ p + v ^ p by
      rw [← he]
      exact Nat.mul_div_cancel' (sum_dvd_pow_add_pow hp))
  obtain ⟨j, hj⟩ := hpd
  have hjZ : d = (p : ℤ) * (j : ℤ) := by dsimp [d]; exact_mod_cast hj
  obtain ⟨k, hk⟩ := hp
  have hpOdd : Odd p := ⟨k, hk⟩
  have hchoose : p.choose 2 = p * k := by
    rw [Nat.choose_two_right, show p - 1 = 2 * k by omega]
    rw [show p * (2 * k) = p * k * 2 by ring]
    simp
  have hn : p = (p - 2) + 2 := by omega
  have hpred : p - 1 = (p - 2) + 1 := by omega
  have hEven : Even (p - 1) := ⟨k, by omega⟩
  obtain ⟨R, hR⟩ := second_order (-(v : ℤ)) d (p - 2)
  have hu : -(v : ℤ) + d = u := by dsimp [d]; ring
  rw [hu, ← hn, ← hpred, hpOdd.neg_pow, hEven.neg_pow, hchoose] at hR
  push_cast at hR
  have hcoef : (p : ℤ) * (t : ℤ) ^ r = (p : ℤ) * (v : ℤ) ^ (p - 1) +
      (p : ℤ) * (d * ((k : ℤ) * (-(v : ℤ)) ^ (p - 2) + (j : ℤ) * R)) := by
    apply mul_left_cancel₀ hd0
    linear_combination hprod + hR + d ^ 2 * R * hjZ
  have hcancel : (t : ℤ) ^ r = (v : ℤ) ^ (p - 1) +
      d * ((k : ℤ) * (-(v : ℤ)) ^ (p - 2) + (j : ℤ) * R) := by
    apply mul_left_cancel₀ (a := (p : ℤ)) (by exact_mod_cast hpOdd.pos.ne')
    linear_combination hcoef
  constructor
  · apply Nat.modEq_iff_dvd.mpr
    refine ⟨-((k : ℤ) * (-(v : ℤ)) ^ (p - 2) + (j : ℤ) * R), ?_⟩
    push_cast
    change (v : ℤ) ^ (p - 1) - (t : ℤ) ^ r =
      d * -((k : ℤ) * (-(v : ℤ)) ^ (p - 2) + (j : ℤ) * R)
    linear_combination -hcancel
  · have hOddPred : Odd (p - 2) := ⟨k - 1, by omega⟩
    have hkDiv : (p - 1) / 2 = k := by omega
    have hjDiv : (u + v) / p = j := by rw [hj, Nat.mul_div_cancel_left _ hpOdd.pos]
    rw [hkDiv, hjDiv]
    rw [hOddPred.neg_pow] at hcancel
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-R, ?_⟩
    push_cast
    change (v : ℤ) ^ (p - 1) - ((t : ℤ) ^ r + (k : ℤ) * (v : ℤ) ^ (p - 2) * d) =
      d * (j : ℤ) * -R
    linear_combination -hcancel

private theorem square_from_cofactor {m v p r t : ℕ} (hp : Odd p) (hr : Odd r)
    (ht : t.Coprime m) (hmod : t ^ r ≡ v ^ (p - 1) [MOD m]) :
    ∃ z : ZMod m, z ^ 2 = (t : ZMod m) := by
  let V : ZMod m := v
  let T : ZMod m := t
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hr
  have hi' : p - 1 = i * 2 := by omega
  have hj' : r = j * 2 + 1 := by omega
  have hcast : T ^ r = V ^ (p - 1) := by
    simpa only [V, T, Nat.cast_pow] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  let D := T ^ j
  have hD : IsUnit D := ((ZMod.isUnit_iff_coprime t m).mpr ht).pow _
  have hrel : (V ^ i) ^ 2 = T * D ^ 2 := by
    rw [← pow_mul V i 2, ← hi', ← hcast, hj', pow_succ, pow_mul T j 2, mul_comm]
  refine ⟨V ^ i * D⁻¹, ?_⟩
  calc
    (V ^ i * D⁻¹) ^ 2 = (V ^ i) ^ 2 * (D⁻¹) ^ 2 := mul_pow _ _ _
    _ = T * (D * D⁻¹) ^ 2 := by rw [hrel, mul_pow]; ring
    _ = T := by rw [ZMod.mul_inv_of_unit D hD, one_pow, mul_one]

private theorem odd_square_mod_eight :
    ∀ z : ZMod 8, z.val % 2 = 1 → z ^ 2 = 1 := by decide

private theorem cofactor_mod_eight {p r v t : ℕ} (hp : Odd p) (hr : Odd r)
    (hv : v % 2 = 1) (ht : t % 2 = 1) (hc : t ^ r ≡ v ^ (p - 1) [MOD 8]) :
    t % 8 = 1 := by
  have odd_cast {a : ℕ} (ha : a % 2 = 1) : (a : ZMod 8).val % 2 = 1 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using ha
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hr
  have hcast : (t : ZMod 8) ^ r = (v : ZMod 8) ^ (p - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  have hvPow : (v : ZMod 8) ^ (p - 1) = 1 := by
    rw [show p - 1 = 2 * i by omega, pow_mul, odd_square_mod_eight _ (odd_cast hv), one_pow]
  have htPow : (t : ZMod 8) ^ r = (t : ZMod 8) := by
    rw [show r = 2 * j + 1 by omega, pow_succ, pow_mul, odd_square_mod_eight _ (odd_cast ht),
      one_pow, one_mul]
  rw [hvPow, htPow] at hcast
  change t % 8 = 1 % 8
  exact (ZMod.natCast_eq_natCast_iff t 1 8).mp (by simpa using hcast)

/-- Both summands are odd, so the cofactor base is one modulo eight. -/
def H1 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 7 ≤ p →
    r.Prime → p < r →
    p ∣ u + v → p ∣ s → p ^ (r - 1) ∣ u + v → (u + v) * p = s ^ r →
    p ≤ s → ¬ p ∣ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p ^ p * t ^ r < (s ^ (p - 1)) ^ r → t < s ^ (p - 1) →
    (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * p ^ p * t ^ r →
    (u * v * (s * t)) ^ 2 < (s * t) ^ r →
    t ^ r ≡ v ^ (p - 1) [MOD u + v] →
    t ^ r + ((p - 1) / 2) * v ^ (p - 2) * (u + v) ≡
      v ^ (p - 1) [MOD (u + v) * ((u + v) / p)] →
    (∃ z : ZMod (u + v), z ^ 2 = (t : ZMod (u + v))) →
    u % 2 = 1 → v % 2 = 1 → 2 ∣ s → 2 ^ r ∣ u + v → 32 ∣ u + v → t % 8 = 1 →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

/-- The bases have opposite parity and the same full-modulus constraints. -/
def H2 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 7 ≤ p →
    r.Prime → p < r →
    p ∣ u + v → p ∣ s → p ^ (r - 1) ∣ u + v → (u + v) * p = s ^ r →
    p ≤ s → ¬ p ∣ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p ^ p * t ^ r < (s ^ (p - 1)) ^ r → t < s ^ (p - 1) →
    (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * p ^ p * t ^ r →
    (u * v * (s * t)) ^ 2 < (s * t) ^ r →
    t ^ r ≡ v ^ (p - 1) [MOD u + v] →
    t ^ r + ((p - 1) / 2) * v ^ (p - 2) * (u + v) ≡
      v ^ (p - 1) [MOD (u + v) * ((u + v) / p)] →
    (∃ z : ZMod (u + v), z ^ 2 = (t : ZMod (u + v))) →
    u % 2 ≠ v % 2 → s % 2 = 1 →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1.H2 := by
  intro h1 h2 u v p r s t hu hv huv hp hp7 hr hpr hpL hps hpd heq hs hpt ht htmod htOdd
    hus hvs hst hts hlower hlt hle hpar hQ
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hrOdd := hr.odd_of_ne_two (by omega)
  obtain ⟨hc, hc2⟩ := cofactor_mod_sum hpOdd (by omega) (by omega) hpL hQ
  have hdvd : u + v ∣ s ^ r := ⟨p, heq.symm⟩
  have htUnit := (hst.symm.pow_right r).coprime_dvd_right hdvd
  have hsquare := square_from_cofactor hpOdd hrOdd htUnit hc
  have hsum : u ^ p + v ^ p = (s * t) ^ r := by
    calc
      u ^ p + v ^ p = (u + v) * (p * t ^ r) := by
        rw [← hQ]
        exact (Nat.mul_div_cancel' (sum_dvd_pow_add_pow hpOdd)).symm
      _ = (s * t) ^ r := by rw [← mul_assoc, heq, mul_pow]
  have hbound := base_product_bound hu hv (Nat.mul_pos (by omega) (by omega))
    hp7 (by omega) hsum
  rcases hpar with ⟨huOdd, hvOdd, hs2, h2r, h32⟩ | ⟨huv2, hsOdd⟩
  · have h8 : 8 ∣ u + v := (by decide : 8 ∣ 32).trans h32
    have hmod8 := cofactor_mod_eight hpOdd hrOdd hvOdd htOdd (hc.of_dvd h8)
    exact h1 u v p r s t hu hv huv hp hp7 hr hpr hpL hps hpd heq hs hpt ht htmod htOdd
      hus hvs hst hts hlower hlt hle hbound hc hc2 hsquare huOdd hvOdd hs2 h2r h32 hmod8 hQ
  · exact h2 u v p r s t hu hv huv hp hp7 hr hpr hpL hps hpd heq hs hpt ht htmod htOdd
      hus hvs hst hts hlower hlt hle hbound hc hc2 hsquare huv2 hsOdd hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H2_R1
