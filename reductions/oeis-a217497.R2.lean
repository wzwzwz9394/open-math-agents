import OMAStatements.S_oeis_a217497

-- Reduction oeis-a217497.R2 of A217497: Primes of the form 2*n^2 + 54*n + 25.
-- Credit: @teamwong111

namespace OMA.R_oeis_a217497_R2

/-!
A217497. Write p = f n. We first remove n < 204 by certified arithmetic.
For the rest we use prime moduli q = k*p+1. If 2 has a kth root mod q,
Fermat gives a divisor of the Mersenne number. All k ≤ p yield proper
divisors if the test succeeds. For k = 6, just a cube root suffices
since q is 7 mod 8. The polynomial identity in cube_witness gives an
explicit family in this case.

Two tasks remain after these exclusions. When 6*p+1 is prime but 2
is a noncube, H1 asks for a power residue witness at a larger modulus.
When 6*p+1 is composite, H2 asks for nonvanishing of the Lucas-Lehmer
recurrence. Neither of these residual assertions is proved here.
-/
open OMA.S_oeis_a217497

def H1 : Prop :=
  ∀ n : ℕ, 204 ≤ n → (f n).Prime → f n % 36 = 25 →
    (6 * f n + 1).Prime → (¬ ∃ x : ZMod (6 * f n + 1), x ^ 3 = 2) →
    (∀ k : ℕ, 1 ≤ k → k ≠ 6 → k ≤ f n → (k * f n + 1).Prime →
      ¬ ∃ x : ZMod (k * f n + 1), x ^ k = 2) →
    ∃ k : ℕ, f n < k ∧ k * f n + 1 ≤ 2 ^ ((f n + 1) / 2) ∧
      (k * f n + 1).Prime ∧ ∃ x : ZMod (k * f n + 1), x ^ k = 2

def H2 : Prop :=
  ∀ n : ℕ, 204 ≤ n → (f n).Prime → f n % 36 = 25 →
    ¬ (6 * f n + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≠ 6 → k ≤ f n → (k * f n + 1).Prime →
      ¬ ∃ x : ZMod (k * f n + 1), x ^ k = 2) →
    LucasLehmer.sMod (f n) (f n - 2) ≠ 0

lemma shape (n : ℕ) (hp : (f n).Prime) : f n % 36 = 25 := by
  have aux : ∀ i : Fin 36, f i.val % 36 = 25 ∨ f i.val % 36 % 3 = 0 := by
    decide +kernel
  have hn : n ≡ n % 36 [MOD 36] := by
    show n % 36 = n % 36 % 36
    rw [Nat.mod_mod]
  have hf : f n % 36 = f (n % 36) % 36 :=
    ((Nat.ModEq.refl 2).mul (hn.pow 2) |>.add ((Nat.ModEq.refl 54).mul hn)).add
      (Nat.ModEq.refl 25)
  have ht : f (n % 36) % 36 = 25 ∨ f (n % 36) % 36 % 3 = 0 :=
    aux ⟨n % 36, Nat.mod_lt _ (by decide)⟩
  rw [← hf] at ht
  rcases ht with h | h
  · exact h
  · have hgt : 3 < f n := by unfold f; omega
    have hd : 3 ∣ f n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 3 hd with h3 | h3 <;> omega

/- Each entry is a proper divisor of the exponent or its Mersenne number.
The latter come from GIMPS PrimeNet https://www.mersenne.org/report_factors/ .
All residues and inequalities are verified by kernel computation. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma early (n : ℕ) (hn : n < 204) : ¬ (2 ^ f n - 1).Prime := by
  let witnesses : List ℕ :=
    [ 5, 3, 3, 5, 3, 3, 614002928307599, 3, 3, 581163767,
    3, 3, 31, 3, 3, 5, 3, 3, 5, 3,
    3, 13, 3, 3, 4268907439, 3, 3, 17, 3, 3,
    5, 3, 3, 5, 3, 3, 72977, 3, 3, 7,
    3, 3, 88805177, 3, 3, 5, 3, 3, 5, 3,
    3, 23, 3, 3, 31, 3, 3, 2285039, 3, 3,
    5, 3, 3, 5, 3, 3, 764605434991, 3, 3, 13,
    3, 3, 13938257, 3, 3, 5, 3, 3, 5, 3,
    3, 7, 3, 3, 71, 3, 3, 171440153, 3, 3,
    5, 3, 3, 5, 3, 3, 47, 3, 3, 13,
    3, 3, 7, 3, 3, 5, 3, 3, 5, 3,
    3, 490577, 3, 3, 514769, 3, 3, 1517477596346187160439, 3, 3,
    5, 3, 3, 5, 3, 3, 41, 3, 3, 17,
    3, 3, 97, 3, 3, 5, 3, 3, 5, 3,
    3, 107, 3, 3, 7, 3, 3, 13, 3, 3,
    5, 3, 3, 5, 3, 3, 239, 3, 3, 47,
    3, 3, 1837831, 3, 3, 5, 3, 3, 5, 3,
    3, 40644601, 3, 3, 167, 3, 3, 13, 3, 3,
    5, 3, 3, 5, 3, 3, 7, 3, 3, 23,
    3, 3, 504727, 3, 3, 5, 3, 3, 5, 3,
    3, 17, 3, 3 ]
  let valid (p d : ℕ) : Prop :=
    1 < d ∧ ((d < p ∧ p % d = 0) ∨ (d < 2 ^ p - 1 ∧ (2 ^ p - 1) % d = 0))
  have verified : ∀ i : Fin 204, valid (f i.val) (witnesses[i.val]?.getD 0) := by
    unfold valid witnesses
    decide +kernel
  have hd : valid (f n) (witnesses[n]?.getD 0) := verified ⟨n, hn⟩
  generalize witnesses[n]?.getD 0 = d at hd
  intro hm
  rcases hd with ⟨h, ⟨lt, r⟩ | ⟨lt, r⟩⟩
  · have hp : Nat.Prime (f n) := Nat.Prime.of_mersenne hm
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero r) with e | e <;> omega
  · rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero r) with e | e <;> omega

lemma proper (p : ℕ) (hp : 25 ≤ p) : 6 * p + 1 < 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih => rw [pow_succ]; omega

lemma nonzero_cast {q a : ℕ} (ha : 0 < a) (h : a < q) : (a : ZMod q) ≠ 0 :=
  fun e => (not_le_of_gt h) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp e))

lemma cubic_power {p q : ℕ} (hdef : q = 6 * p + 1) (h4 : p % 4 = 1)
    (hq : q.Prime) (hc : ∃ x : ZMod q, x ^ 3 = 2) :
    (2 : ZMod q) ^ p = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using nonzero_cast (q := q) (a := 2) (by decide) (by omega)
  obtain ⟨x, hx⟩ := hc
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).mpr (Or.inr (by omega))
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h2 (by simpa using hx.symm)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact h2 (by simpa using hy)
  have e₂ : (2 : ZMod q) ^ (2*p) = 1 := by
    rw [← hx, ← pow_mul, show 3 * (2 * p) = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have e₃ : (2 : ZMod q) ^ (3*p) = 1 := by
    rw [hy, ← sq, ← pow_mul, show 2 * (3 * p) = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hy0
  rwa [show 3*p = 2*p+p by omega, pow_add, e₂, one_mul] at e₃

lemma cube_witness {n s q : ℕ} (hdef : q = 6 * f n + 1) (hq : q.Prime)
    (hs : 6 * s ^ 3 = 3125 * n + 77778) :
    ∃ x : ZMod q, x ^ 3 = 2 := by
  let : Fact q.Prime := ⟨hq⟩
  have hi : 12 * (n + 19) ^ 3 = (n + 30) * q + 6 * s ^ 3 := by
    rw [hs, hdef]
    unfold f
    ring
  have hi' := congrArg (fun v : ℕ => (v : ZMod q)) hi
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow, ZMod.natCast_self,
    mul_zero, zero_add] at hi'
  unfold f at hdef
  have h6 : (6 : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using nonzero_cast (q := q) (a := 6) (by decide) (by omega)
  have hd : (n : ZMod q) + 19 ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      nonzero_cast (q := q) (a := n + 19) (by omega) (by omega)
  refine ⟨s / ((n : ZMod q) + 19), ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 3 hd)]
  apply mul_left_cancel₀ h6
  linear_combination -hi'

lemma proper_excludes {p q : ℕ} (hq : 1 < q) (hl : q < 2 ^ p - 1)
    (he : (2 : ZMod q) ^ p = 1) : ¬ (2 ^ p - 1).Prime := by
  have hdiv : q ∣ 2 ^ p - 1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow p 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using he.symm
  intro hm
  rcases hm.eq_one_or_self_of_dvd _ hdiv with h | h <;> omega

theorem parametric {n s : ℕ} (hs : 6 * s ^ 3 = 3125 * n + 77778)
    (hq : (6 * f n + 1).Prime) : ¬ (2 ^ f n - 1).Prime := by
  have h4 : f n % 4 = 1 := by
    have h : 2 ∣ n * (n + 27) := by
      rcases Nat.even_or_odd n with h | h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · obtain ⟨k, hk⟩ := h
        exact dvd_mul_of_dvd_right (by omega) _
    have he : f n = 2 * (n * (n + 27)) + 25 := by unfold f; ring
    omega
  have e := cubic_power rfl h4 hq (cube_witness rfl hq hs)
  have hlo : 25 ≤ f n := by unfold f; omega
  exact proper_excludes hq.one_lt (proper _ hlo) e

lemma quadratic_bound (p : ℕ) (hp : 25 ≤ p) : p * p + 1 < 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ]
    have h : 2 * p + 1 ≤ p * p := by nlinarith
    rw [add_mul, mul_add, one_mul, mul_one]
    omega

lemma half_bound (p : ℕ) (hp : 25 ≤ p) : 2 ^ ((p+1)/2) < 2 ^ p - 1 := by
  have h : 2 ^ ((p+1)/2) ≤ 2 ^ (p-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have l : 2 ^ 2 ≤ 2 ^ (p-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have e : 2 ^ p = 2 ^ (p-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

lemma power_excludes {p k : ℕ} (hp : 25 ≤ p) (hk : 1 ≤ k) (hq : (k*p+1).Prime)
    (hb : k*p+1 < 2 ^ p - 1) (hx : ∃ x : ZMod (k*p+1), x ^ k = 2) :
    ¬ (2 ^ p - 1).Prime := by
  let : Fact (k*p+1).Prime := ⟨hq⟩
  apply proper_excludes hq.one_lt hb
  have h2 : (2 : ZMod (k*p+1)) ≠ 0 := by
    have hl : 2 < k*p+1 := by nlinarith
    simpa only [Nat.cast_ofNat] using nonzero_cast (a := 2) (by decide) hl
  obtain ⟨x, hx⟩ := hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h2 (hx.symm.trans (zero_pow (by omega)))
  rw [← hx, ← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one hx0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217497.main := by
  intro h1 h2 n hp hm
  by_cases hn : n < 204
  · exact early n hn hm
  have hs := shape n hp
  have hlo : 25 ≤ f n := by unfold f; omega
  have sift : ∀ k : ℕ, 1 ≤ k → k ≠ 6 → k ≤ f n → (k * f n + 1).Prime →
      ¬ ∃ x : ZMod (k * f n + 1), x ^ k = 2 := by
    intro k hk _ hk' hq hx
    have hb := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right (f n) hk') 1)
      (quadratic_bound (f n) hlo)
    exact power_excludes hlo hk hq hb hx hm
  by_cases hq : (6 * f n + 1).Prime
  · have hnc : ¬ ∃ x : ZMod (6 * f n + 1), x ^ 3 = 2 := by
      intro hc
      exact proper_excludes hq.one_lt (proper _ hlo)
        (cubic_power rfl (by omega) hq hc) hm
    obtain ⟨k, hk, hb, hr, hx⟩ := h1 n (by omega) hp hs hq hnc sift
    exact power_excludes hlo (by omega) hr (lt_of_le_of_lt hb (half_bound _ hlo)) hx hm
  · apply h2 n (by omega) hp hs hq sift
    exact (LucasLehmer.residue_eq_zero_iff_sMod_eq_zero _ (by omega)).mp
      (lucas_lehmer_necessity _ (by omega) hm)

end OMA.R_oeis_a217497_R2
