import OMAReductions.R_oeis_a075788_R1

-- Reduction oeis-a075788.R1.H4.R1 of step oeis-a075788.R1.H4
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a075788_R1_H4_R1

open OMA.S_oeis_a075788 OMA.R_oeis_a075788_R1

/- For the thirteen gaps in A075788, a common divisor of the bases
   contributes its cube to the gap if both exponents are odd, and
   its square otherwise. The square case at 50 fails modulo 125.
   At 90 the common factor 3 gives a normalized equation. Modulo 27
   it forces X to be 8 or 19, while modulo 25 it excludes 5 dividing Y.
   Together with the original congruence modulo 8 this forces Y ≥ 13.

   In the primitive cases both bases are units modulo the gap.
   Cancelling a square factor leaves a square class condition on
   x*y or y, respectively. H1, H2 and H3 remain open. -/

-- The gcd observation in desk note #1416460 by @loeforte.
private theorem common_pow {n x y p q d : ℕ} (hdp : d ≤ p) (hdq : d ≤ q)
    (he : x ^ p = y ^ q + n) : (Nat.gcd x y) ^ d ∣ n := by
  have h₁ := dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) d)
    (pow_dvd_pow x hdp)
  have h₂ := dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) d)
    (pow_dvd_pow y hdq)
  rw [he] at h₁
  exact (Nat.dvd_add_iff_right h₂).mpr h₁

private theorem common_cases {n g : ℕ} (hn : n ∈ zeroIndices) (hg : g ^ 2 ∣ n) :
    g = 1 ∨ (n = 50 ∧ g = 5) ∨ (n = 90 ∧ g = 3) := by
  obtain ⟨_, h₁, h₂⟩ := listed_facts n hn
  have hs := Nat.le_of_dvd (by omega : 0 < n) hg
  have hlt : g < 10 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have h : ∀ m ∈ zeroIndices, ∀ k < 10, k ^ 2 ∣ m →
      k = 1 ∨ (m = 50 ∧ k = 5) ∨ (m = 90 ∧ k = 3) := by decide
  exact h n hn g hlt hg

private theorem odd_mod {a p : ℕ} (ha : a % 2 = 1) (hp : Odd p) :
    a ^ p % 8 = a % 8 := by
  obtain ⟨k, hk⟩ := hp
  rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, odd_sq_mod_eight a ha,
    one_pow, Nat.mod_eq_of_lt (by decide : 1 < 8), one_mul, Nat.mod_mod]

private theorem exclude_fifty {x y q : ℕ} (hq : 3 ≤ q) (hy : 5 ∣ y)
    (he : x ^ 2 = y ^ q + 50) : False := by
  have hd : 125 ∣ y ^ q :=
    dvd_trans (pow_dvd_pow_of_dvd hy 3) (pow_dvd_pow y hq)
  have h : ∀ k < 125, k ^ 2 % 125 ≠ 50 := by decide
  apply h (x % 125) (Nat.mod_lt _ (by decide))
  rw [← Nat.pow_mod, he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]

private theorem odd_order {x y n p q : ℕ} (hn : n ∈ zeroIndices) (hy : 3 ≤ y)
    (hp : Odd p) (hq : Odd q) (hq3 : 3 ≤ q) (he : x ^ p = y ^ q + n) :
    (p < q → y < x) ∧ (q < p → x < y) := by
  obtain ⟨_, hn6, hn90⟩ := listed_facts n hn
  constructor
  · intro h
    by_contra! hx
    have := (Nat.pow_le_pow_left hx p).trans (Nat.pow_le_pow_right (by omega) h.le)
    omega
  · intro h
    by_contra! hx
    have hgap : q + 2 ≤ p := by
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hq
      omega
    have ht : 27 ≤ y ^ q :=
      (Nat.pow_le_pow_left hy 3).trans (Nat.pow_le_pow_right (by omega) hq3)
    have hl : y ^ q * 9 ≤ x ^ p := calc
      _ ≤ y ^ q * y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2)
      _ = y ^ (q + 2) := (pow_add _ _ _).symm
      _ ≤ y ^ p := Nat.pow_le_pow_right (by omega) hgap
      _ ≤ x ^ p := Nat.pow_le_pow_left hx p
    omega

private theorem normalize {X Y q : ℕ} (hq : 5 ≤ q)
    (he : (3 * X) ^ 2 = (3 * Y) ^ q + 90) :
    X ^ 2 = 3 ^ (q - 2) * Y ^ q + 10 := by
  have hpow : 3 ^ q = 9 * 3 ^ (q - 2) := by
    calc
      _ = 3 ^ (2 + (q - 2)) := by rw [Nat.add_sub_of_le (by omega : 2 ≤ q)]
      _ = _ := pow_add 3 2 _
  rw [mul_pow, mul_pow, hpow, mul_assoc] at he
  omega

private theorem normalized_mod {X Y q : ℕ} (hq : 5 ≤ q)
    (he : X ^ 2 = 3 ^ (q - 2) * Y ^ q + 10) :
    (X % 27 = 8 ∨ X % 27 = 19) ∧ ¬ 5 ∣ Y := by
  constructor
  · have hd : 27 ∣ 3 ^ (q - 2) * Y ^ q :=
      dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 3 ≤ q - 2)) _
    have h : ∀ k < 27, k ^ 2 % 27 = 10 → k = 8 ∨ k = 19 := by decide
    apply h _ (Nat.mod_lt _ (by decide))
    rw [← Nat.pow_mod, he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
  · intro hy
    have hd : 25 ∣ 3 ^ (q - 2) * Y ^ q := dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow_of_dvd hy 2) (pow_dvd_pow Y (by omega : 2 ≤ q))) _
    have h : ∀ k < 25, k ^ 2 % 25 ≠ 10 := by decide
    apply h (X % 25) (Nat.mod_lt _ (by decide))
    rw [← Nat.pow_mod, he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]

private theorem primitive_mod {x y n p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hc : Nat.Coprime x y) (he : x ^ p = y ^ q + n) :
    Nat.Coprime x n ∧ Nat.Coprime y n := by
  have h : Nat.Coprime (y ^ q) (x ^ p) := (hc.symm.pow_left q).pow_right p
  rw [he, Nat.coprime_add_iff_right (dvd_refl _)] at h
  have hh := (Nat.coprime_add_self_left.mpr h : Nat.Coprime (y ^ q + n) n)
  rw [← he] at hh
  exact ⟨hh.of_dvd_left (dvd_pow_self _ (by omega)), h.of_dvd_left (dvd_pow_self _ (by omega))⟩

-- Cancel a square factor which is a unit modulo n.
private theorem cancel_square {z w a n : ℕ} (hn : 0 < n)
    (hc : Nat.Coprime w n) (he : z ^ 2 ≡ a * w ^ 2 [MOD n]) :
    ∃ t : ℕ, t ^ 2 ≡ a [MOD n] := by
  let u := w ^ (n.totient - 1)
  have hu : w * u ≡ 1 [MOD n] := by
    dsimp [u]
    rw [← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.mpr hn)]
    exact Nat.ModEq.pow_totient hc
  refine ⟨z * u, ?_⟩
  calc
    _ = z ^ 2 * u ^ 2 := mul_pow _ _ _
    _ ≡ a * w ^ 2 * u ^ 2 [MOD n] := he.mul_right _
    _ = a * (w * u) ^ 2 := by rw [mul_assoc, mul_pow]
    _ ≡ a * 1 ^ 2 [MOD n] := Nat.ModEq.mul_left _ (hu.pow _)
    _ = a := by simp

private theorem residue {x y n p q : ℕ} (he : x ^ p = y ^ q + n) :
    x ^ p ≡ y ^ q [MOD n] := by
  rw [he]
  exact Nat.modEq_iff_dvd.mpr (by push_cast; ring_nf; simp)

private theorem odd_residue {x y n p q : ℕ} (hn : 0 < n)
    (hx : Nat.Coprime x n) (hy : Nat.Coprime y n) (hp : Odd p) (hq : Odd q)
    (he : x ^ p = y ^ q + n) : ∃ t : ℕ, t ^ 2 ≡ x * y [MOD n] := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  apply cancel_square hn ((hx.pow_left i).mul_left (hy.pow_left j))
    (z := x ^ (2 * i + 1))
  calc
    _ = x ^ (2 * i + 1) * x ^ (2 * i + 1) := sq _
    _ ≡ x ^ (2 * i + 1) * y ^ (2 * j + 1) [MOD n] := (residue he).mul_left _
    _ = _ := by rw [pow_succ, pow_succ y, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm i 2, mul_comm j 2]; ring

private theorem even_residue {x y n q : ℕ} (hn : 0 < n)
    (hy : Nat.Coprime y n) (hq : Odd q) (he : x ^ 2 = y ^ q + n) :
    ∃ t : ℕ, t ^ 2 ≡ y [MOD n] := by
  obtain ⟨j, rfl⟩ := hq
  apply cancel_square hn (hy.pow_left j) (z := x)
  rw [← pow_mul, mul_comm j 2, ← pow_succ']
  exact residue he

-- Odd prime exponents. The bases are ordered oppositely to the exponents.
def H1 : Prop :=
  ∀ n ∈ zeroIndices, ∀ x y p q : ℕ, p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → p ≠ q →
    x % 2 = 1 → y % 2 = 1 → 3 ≤ y → Nat.Coprime x y →
    Nat.Coprime x n → Nat.Coprime y n → (∃ t : ℕ, t ^ 2 ≡ x * y [MOD n]) →
    x % 8 = (y + n) % 8 → (p < q → y < x) → (q < p → x < y) →
    x ^ p ≠ y ^ q + n

-- The primitive square case requires y to be a square modulo the full gap.
def H2 : Prop :=
  ∀ n ∈ zeroIndices, ∀ x y q : ℕ, q.Prime → 5 ≤ q →
    x % 2 = 1 → y % 2 = 1 → 3 ≤ y → Nat.Coprime x y →
    Nat.Coprime x n → Nat.Coprime y n → (∃ t : ℕ, t ^ 2 ≡ y [MOD n]) →
    (y + n) % 8 = 1 → y ^ 2 < x → x ^ 2 ≠ y ^ q + n

-- The sole imprimitive case, after division by the square of the gcd.
def H3 : Prop :=
  ∀ X Y q : ℕ, q.Prime → 5 ≤ q → Nat.Coprime X Y → 13 ≤ Y → ¬ 5 ∣ Y →
    Y % 8 = 5 → (X % 27 = 8 ∨ X % 27 = 19) →
    X ^ 2 ≠ 3 ^ (q - 2) * Y ^ q + 10

theorem main : H1 → H2 → H3 → OMA.R_oeis_a075788_R1.H4 := by
  intro h₁ h₂ h₃ n hn x y p q hp hq hq2 hpq h23 hx hy hy3 he
  have hpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 6) (listed_facts n hn).2.1
  have hp2 := hp.two_le
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqo := hq.odd_of_ne_two hq2
  have hmod : x ^ p % 8 = (y + n) % 8 := by
    rw [he, Nat.add_mod, odd_mod hy hqo, ← Nat.add_mod]
  have hg := common_cases hn (common_pow hp2 (by omega : 2 ≤ q) he)
  by_cases h : p = 2
  · subst p
    have hq5 := hq.five_le_of_ne_two_of_ne_three hq2 (fun e => h23 ⟨rfl, e⟩)
    rw [odd_sq_mod_eight x hx] at hmod
    rcases hg with hc | ⟨rfl, hg5⟩ | ⟨rfl, hg3⟩
    · obtain ⟨hxn, hyn⟩ := primitive_mod (by decide) (by omega) hc he
      have hlt : y ^ 2 < x := by
        by_contra! hle
        have hl := Nat.pow_le_pow_left hle 2
        rw [← pow_mul] at hl
        have hr := Nat.pow_le_pow_right (by omega : 0 < y) (by omega : 2 * 2 ≤ q)
        omega
      exact h₂ n hn x y q hq hq5 hx hy hy3 hc hxn hyn
        (even_residue hpos hyn hqo he) hmod.symm hlt he
    · have hd := Nat.gcd_dvd_right x y
      rw [hg5] at hd
      exact exclude_fifty hq3 hd he
    · have hdx := Nat.gcd_dvd_left x y
      have hdy := Nat.gcd_dvd_right x y
      rw [hg3] at hdx hdy
      obtain ⟨X, rfl⟩ := hdx
      obtain ⟨Y, rfl⟩ := hdy
      rw [Nat.gcd_mul_left] at hg3
      have hc : Nat.Coprime X Y := by unfold Nat.Coprime; omega
      have hnrm := normalize hq5 he
      obtain ⟨hX, hY⟩ := normalized_mod hq5 hnrm
      have h8 : Y % 8 = 5 := by omega
      have h13 : 13 ≤ Y := by omega
      exact h₃ X Y q hq hq5 hc h13 hY h8 hX hnrm
  · have hp3 : 3 ≤ p := by omega
    have hpo := hp.odd_of_ne_two h
    have hc : Nat.Coprime x y := by
      have hd := common_pow hp3 hq3 he
      rcases hg with hc | ⟨rfl, h5⟩ | ⟨rfl, h3⟩
      · exact hc
      · rw [h5] at hd
        exact absurd hd (by decide)
      · rw [h3] at hd
        exact absurd hd (by decide)
    obtain ⟨hxn, hyn⟩ := primitive_mod (by omega) (by omega) hc he
    obtain ⟨hl, hr⟩ := odd_order hn hy3 hpo hqo hq3 he
    rw [odd_mod hx hpo] at hmod
    exact h₁ n hn x y p q hp hq hp3 hq3 hpq hx hy hy3 hc hxn hyn
      (odd_residue hpos hxn hyn hpo hqo he) hmod hl hr he

end OMA.R_oeis_a075788_R1_H4_R1
