import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1

-- Credit: @Cylonyx

/-!
# Radical bounds for a quartic output and fixed even base 2

The lower bound on the odd summand base forces `2^p < c`. Together with
`b^p < c^4`, this controls the extra factor 2 in the radical estimate.
The common unit parameter retains the first nonzero binary digit of the gap.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H2_R1

open UniqueFactorizationMonoid

private theorem common_root {G : Type*} [CommGroup G] {p r : ℕ}
    (hc : p.Coprime r) {b c : G} (he : b ^ p = c ^ r) :
    ∃ w : G, w ^ r = b ∧ w ^ p = c := by
  let u := Nat.gcdA p r
  let v := Nat.gcdB p r
  have hbez : (p : ℤ) * u + (r : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab p r
    rw [hc.gcd_eq_one] at h
    exact h.symm
  refine ⟨b ^ v * c ^ u, ?_, ?_⟩
  · calc
      (b ^ v * c ^ u) ^ r = b ^ ((r : ℤ) * v) * (c ^ r) ^ u := by
        simp only [← zpow_natCast, mul_zpow, ← zpow_mul]
        rw [mul_comm v, mul_comm u]
      _ = b := by rw [← he, ← zpow_natCast, ← zpow_mul, ← zpow_add, add_comm, hbez, zpow_one]
  · calc
      (b ^ v * c ^ u) ^ p = (b ^ p) ^ v * c ^ ((p : ℤ) * u) := by
        simp only [← zpow_natCast, mul_zpow, ← zpow_mul]
        rw [mul_comm v, mul_comm u]
      _ = c := by rw [he, ← zpow_natCast, ← zpow_mul, ← zpow_add, add_comm, hbez, zpow_one]

private theorem quartic_gap_root {b c p k : ℕ}
    (hk : 0 < k) (hb : Odd b) (hc : Odd c) (hp : Odd p) (hcop : p.Coprime 4)
    (he : 2 ^ k + b ^ p = c ^ 4) :
    ∃ w : (ZMod (2 ^ (k + 1)))ˣ,
      (w : ZMod (2 ^ (k + 1))) ^ 4 + (2 : ZMod (2 ^ (k + 1))) ^ k = b ∧
      (w : ZMod (2 ^ (k + 1))) ^ p = c := by
  let M := 2 ^ (k + 1)
  let s : ZMod M := 2 ^ k
  let y : ZMod M := b
  let z : ZMod M := c
  have hM : (2 : ZMod M) ^ (k + 1) = 0 := by
    simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self M
  have h2 : 2 * s = 0 := by
    change 2 * (2 : ZMod M) ^ k = 0
    rwa [← pow_succ']
  have hs : s ^ 2 = 0 := by
    change ((2 : ZMod M) ^ k) ^ 2 = 0
    rw [← pow_mul, show k * 2 = k + 1 + (k - 1) by omega, pow_add, hM, zero_mul]
  have hsign : (1 + s) ^ 2 = 1 := by
    linear_combination hs + h2
  have hodd (a : ℕ) (ha : Odd a) : (a : ZMod M) * s = s := by
    obtain ⟨j, hj⟩ := ha
    rw [hj]
    push_cast
    linear_combination (j : ZMod M) * h2
  have hy : y * s = s := hodd b hb
  have hyp : y ^ p * s = s := by
    simpa only [Nat.cast_pow, y] using hodd (b ^ p) hb.pow
  have hpar : (1 + s) ^ p = 1 + s := by
    obtain ⟨j, hj⟩ := hp
    rw [hj, pow_succ, pow_mul, hsign, one_pow, one_mul]
  have he' : s + y ^ p = z ^ 4 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, s, y, z] using
      congrArg (fun a : ℕ => (a : ZMod M)) he
  have hshift : y * (1 + s) = y + s := by linear_combination hy
  have hpow : (y + s) ^ p = z ^ 4 := by
    rw [← hshift, mul_pow, hpar]
    linear_combination he' + hyp
  have unit (a : ℕ) (ha : Odd a) : IsUnit (a : ZMod M) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_right.mpr ha).pow_right _
  have hb' : Odd (b + 2 ^ k) := hb.add_even ((by decide : Even (2 : ℕ)).pow_of_ne_zero hk.ne')
  obtain ⟨Y, hY⟩ := unit (b + 2 ^ k) hb'
  obtain ⟨Z, hZ⟩ := unit c hc
  have hY' : (Y : ZMod M) = y + s := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, y, s] using hY
  have hG : Y ^ p = Z ^ 4 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hY', hZ, z] using hpow
  obtain ⟨w, hw₁, hw₂⟩ := common_root hcop hG
  refine ⟨w, ?_, ?_⟩
  · have hw := congrArg (fun a : (ZMod M)ˣ => (a : ZMod M)) hw₁
    simp only [Units.val_pow_eq_pow_val, hY'] at hw
    change (w : ZMod M) ^ 4 + s = y
    linear_combination hw + h2
  · simpa only [Units.val_pow_eq_pow_val, hZ] using congrArg (fun a : (ZMod M)ˣ => (a : ZMod M)) hw₂

private theorem quartic_radical_bound {b c p k : ℕ} (hb : 17 ≤ b) (hp : 0 < p)
    (heq : 2 ^ k + b ^ p = c ^ 4) :
    2 ^ p < c ∧ radical (2 * b * c) ^ p < c ^ (p + 5) := by
  have hbp : b ^ p < c ^ 4 := by
    have := pow_pos (by decide : 0 < (2 : ℕ)) k
    omega
  have hc : 2 ^ p < c := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      ((2 : ℕ) ^ p) ^ 4 = ((2 : ℕ) ^ 4) ^ p := pow_right_comm _ _ _
      _ ≤ b ^ p := Nat.pow_le_pow_left (by omega : (2 : ℕ) ^ 4 ≤ b) p
      _ < c ^ 4 := hbp
  have hcpos : 0 < c := (pow_pos (by decide : 0 < (2 : ℕ)) p).trans hc
  refine ⟨hc, ?_⟩
  calc
    radical (2 * b * c) ^ p ≤ (2 * b * c) ^ p :=
      Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) (radical_dvd_self)) p
    _ = 2 ^ p * b ^ p * c ^ p := by rw [mul_pow, mul_pow]
    _ < c * c ^ 4 * c ^ p :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hc hbp) (pow_pos hcpos p)
    _ = c ^ (p + 5) := by rw [← pow_succ', ← pow_add, Nat.add_comm]

private theorem compare_radical_power {R c p m : ℕ} (hp : 0 < p) (hc : 0 < c)
    (hm : 0 < m) (hcoeff : (p + 5) * m ≤ 4 * p) (hR : R ^ p < c ^ (p + 5)) :
    R ^ m < c ^ 4 := by
  apply (Nat.pow_lt_pow_iff_left hp.ne').mp
  calc
    (R ^ m) ^ p = (R ^ p) ^ m := pow_right_comm _ _ _
    _ < (c ^ (p + 5)) ^ m := Nat.pow_lt_pow_left hR hm.ne'
    _ = c ^ ((p + 5) * m) := (pow_mul _ _ _).symm
    _ ≤ c ^ (4 * p) := Nat.pow_le_pow_right hc hcoeff
    _ = (c ^ 4) ^ p := pow_mul _ _ _

/-- Prime exponents from five through thirteen with the square-radical bound. -/
def H1 : Prop :=
  ∀ b c p k : ℕ, b % 2 = 1 → c % 2 = 1 → b.Coprime c →
    p.Prime → 5 ≤ p → p ≤ 13 → ¬ IsSquare b → Odd k → 3 ≤ k →
    b % 8 = 1 → 17 ≤ b → 3 ≤ c → ¬ 3 ∣ b →
    ((b % 3 = 1 ∧ 3 ∣ c) ∨ (b % 3 = 2 ∧ ¬ 3 ∣ c)) →
    ((k = 3 ∧ b % 16 = 9 ∧ b ^ p % 16 = 9) ∨ (5 ≤ k ∧ b % 16 = 1 ∧ b ^ p % 16 = 1)) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ 4 ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ 4 ≠ d ^ 3) →
    2 ^ p < c → radical (2 * b * c) ^ 2 < c ^ 4 →
    (∃ w : (ZMod (2 ^ (k + 1)))ˣ,
      (w : ZMod (2 ^ (k + 1))) ^ 4 + (2 : ZMod (2 ^ (k + 1))) ^ k = b ∧
      (w : ZMod (2 ^ (k + 1))) ^ p = c) →
    2 ^ k + b ^ p ≠ c ^ 4

/-- Larger prime exponents with the stronger cube-radical bound. -/
def H2 : Prop :=
  ∀ b c p k : ℕ, b % 2 = 1 → c % 2 = 1 → b.Coprime c →
    p.Prime → 17 ≤ p → ¬ IsSquare b → Odd k → 3 ≤ k →
    b % 8 = 1 → 17 ≤ b → 3 ≤ c → ¬ 3 ∣ b →
    ((b % 3 = 1 ∧ 3 ∣ c) ∨ (b % 3 = 2 ∧ ¬ 3 ∣ c)) →
    ((k = 3 ∧ b % 16 = 9 ∧ b ^ p % 16 = 9) ∨ (5 ≤ k ∧ b % 16 = 1 ∧ b ^ p % 16 = 1)) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ 4 ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ 4 ≠ d ^ 3) →
    2 ^ p < c → radical (2 * b * c) ^ 3 < c ^ 4 →
    (∃ w : (ZMod (2 ^ (k + 1)))ˣ,
      (w : ZMod (2 ^ (k + 1))) ^ 4 + (2 : ZMod (2 ^ (k + 1))) ^ k = b ∧
      (w : ZMod (2 ^ (k + 1))) ^ p = c) →
    2 ^ k + b ^ p ≠ c ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 b c p k hbo hco hbc hp hp5 hsq hko hk h8 hb hc h3b h3 h16 hcube hsquare heq
  obtain ⟨hgt, hR⟩ := quartic_radical_bound hb hp.pos heq
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hcop : p.Coprime 4 := by
    simpa using (Nat.coprime_two_right.mpr hpOdd).pow_right 2
  have hw := quartic_gap_root (by omega) (Nat.odd_iff.mpr hbo) (Nat.odd_iff.mpr hco) hpOdd hcop heq
  by_cases hp13 : p ≤ 13
  · exact h1 b c p k hbo hco hbc hp hp5 hp13 hsq hko hk h8 hb hc h3b h3 h16 hcube hsquare
      hgt (compare_radical_power hp.pos (by omega) (by decide) (by omega) hR) hw heq
  have hp17 : 17 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at hp
  exact h2 b c p k hbo hco hbc hp hp17 hsq hko hk h8 hb hc h3b h3 h16 hcube hsquare
    hgt (compare_radical_power hp.pos (by omega) (by decide) (by omega) hR) hw heq

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1_H2_R1
