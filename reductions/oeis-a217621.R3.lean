import OMAStatements.S_oeis_a217621

-- Reduction oeis-a217621.R3
-- Credit: @teamwong111

/-!
# A217621 via auxiliary primes and a reduced norm equation

The finite sieve leaves 21 prime candidates up to n = 300. We certify 16
with explicit proper divisors and one with the Lucas-Lehmer test. The
divisors come from the GIMPS exponent reports at
https://www.mersenne.org/report_exponent/ and are checked here by the kernel.

For the tail, if 2 is a (2k)-th power modulo an auxiliary prime q = 2kp + 1,
Fermat gives a divisor of M = 2^p - 1. We use this up to the cube root of M.
For example p = 2110543 (n = 1005) has the divisor q = 21105431 with k = 5.
Indeed, 4259733^10 is 2 modulo q.

The remaining problem is to find an interior point on x² - 2y² = M.
With a = 2^⌊p/2⌋, M = 2a² - 1, so
(2ay - x)(2ay + x) = M(2y² - 1). The bounds on y make both
factors strictly between zero and M. The unbounded hypothesis
no longer tests M for primality.
-/

namespace OMA.R_oeis_a217621_R3

open OMA.S_oeis_a217621

/-- Four specific nonzero Lucas-Lehmer residues. -/
def H1 : Prop :=
  ∀ p : ℕ, p = 37951 ∨ p = 58543 ∨ p = 149731 ∨ p = 173671 → ¬ LucasLehmerTest p

/-- A second, reduced representation by the norm form of ℤ[√2] gives a factor.
The strict upper bound excludes the automatic solution (2*a-1, a-1). -/
lemma norm_obstruction {m a x y : ℕ} (ha : m + 1 = 2 * a ^ 2)
    (hy : 0 < y) (hb : y + 1 < a) (hx : x ^ 2 = m + 2 * y ^ 2) :
    ¬ m.Prime := by
  intro hp
  have hx' : x + 1 < 2 * a := by
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self (show y + 2 ≤ a by omega),
      Nat.mul_self_le_mul_self h]
  have lo : x < 2 * a * y := by nlinarith
  have hi : 2 * a * y + x < m := by nlinarith
  have h : (2 * a * y - x) * (2 * a * y + x) = m * (2 * y ^ 2 - 1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one]
    have hsq := congrArg (fun z : ℕ => z * (2 * y ^ 2)) ha
    apply Nat.sub_eq_of_eq_add
    have hle : m ≤ m * (2 * y ^ 2) := Nat.le_mul_of_pos_right m (by positivity)
    have he := Nat.sub_add_cancel hle
    nlinarith
  rcases hp.dvd_mul.mp (show m ∣ (2 * a * y - x) * (2 * a * y + x) from
    ⟨2 * y ^ 2 - 1, h⟩) with hd | hd
  · have := Nat.le_of_dvd (by omega) hd
    omega
  · have := Nat.le_of_dvd (by omega) hd
    omega

lemma residue_factor (p k q : ℕ) (hq : q.Prime) (he : q = 2 * k * p + 1)
    (h : ∃ x : ZMod q, x ^ (2 * k) = 2) : q ∣ 2 ^ p - 1 := by
  have := Fact.mk hq
  have hq2 := hq.two_le
  have hk : k ≠ 0 := by rintro rfl; simp at he; omega
  have hq3 : 2 < q := by rw [show 2 * k * p = 2 * (k * p) by ring] at he; omega
  obtain ⟨x, hx⟩ := h
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : 2 * k ≠ 0)] at hx
    have hh : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hx.symm
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    omega
  have hpow := ZMod.pow_card_sub_one_eq_one hx0
  rw [show q - 1 = 2 * k * p by omega, pow_mul, hx] at hpow
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow, Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]

/-- Outside the initial segment and the auxiliary prime test, seek an interior
lattice point on the indicated hyperbola. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (f n).Prime →
    (∀ k q : ℕ, q.Prime → q = 2 * k * f n + 1 → q ^ 3 ≤ 2 ^ f n - 1 →
      ∀ z : ZMod q, z ^ (2 * k) ≠ 2) →
    ∃ x y : ℕ, 0 < y ∧ y + 1 < 2 ^ (f n / 2) ∧
      x ^ 2 = 2 ^ f n - 1 + 2 * y ^ 2

lemma tail (h : H2) (n : ℕ) (hn : 300 < n) (hp : (f n).Prime) :
    ¬ (2 ^ f n - 1).Prime := by
  intro hm
  have htest : ∀ k q : ℕ, q.Prime → q = 2 * k * f n + 1 → q ^ 3 ≤ 2 ^ f n - 1 →
      ∀ z : ZMod q, z ^ (2 * k) ≠ 2 := by
    intro k q hq he hsize z hz
    have hd := residue_factor (f n) k q hq he ⟨z, hz⟩
    have hlt : q < q ^ 3 := by
      simpa using pow_lt_pow_right₀ hq.one_lt (show 1 < (3:ℕ) by decide)
    exact hq.ne_one ((Nat.prime_def_lt.mp hm).2 q (hlt.trans_le hsize) hd)
  obtain ⟨x, y, hy, hb, hx⟩ := h n hn hp htest
  have hodd : f n = f n / 2 * 2 + 1 := by unfold f; omega
  have ha : 2 ^ f n - 1 + 1 = 2 * (2 ^ (f n / 2)) ^ 2 := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul, ← pow_succ', ← hodd]
  exact norm_obstruction ha hy hb hx hm

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 150000 in
theorem m33091 : ¬ (2 ^ f 108 - 1 : ℕ).Prime := by
  rw [show f 108 = 33091 by decide]
  intro hp
  have h : ¬ LucasLehmerTest 33091 :=
    LucasLehmer.norm_num_ext.testFalseHelper 33091 rfl (by decide +kernel)
  exact h (lucas_lehmer_necessity 33091 (by decide) hp)

lemma composite_of_factor (p d : ℕ) (hd : 1 < d) (hlt : d < 2 ^ p - 1)
    (hm : (2 ^ p - 1) % d = 0) : ¬ (2 ^ p - 1).Prime :=
  fun h => (ne_of_gt hd) ((Nat.prime_def_lt.mp h).2 d hlt (Nat.dvd_of_mod_eq_zero hm))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma small (h : H1) (n : ℕ) (hn : n ≤ 300) (hp : (f n).Prime) :
    ¬ (2 ^ f n - 1).Prime := by
  have sieve : ∀ i : Fin 301,
      (∃ d : Fin 308, 1 < d.val ∧ d.val < f i.val ∧ (f i.val) % d.val = 0) ∨
      i.val = 0 ∨ i.val = 3 ∨ i.val = 18 ∨ i.val = 27 ∨ i.val = 42 ∨
      i.val = 48 ∨ i.val = 75 ∨ i.val = 78 ∨ i.val = 87 ∨ i.val = 105 ∨
      i.val = 108 ∨ i.val = 117 ∨ i.val = 132 ∨ i.val = 138 ∨ i.val = 150 ∨
      i.val = 153 ∨ i.val = 180 ∨ i.val = 237 ∨ i.val = 252 ∨ i.val = 273 ∨
      i.val = 285 := by
    decide +kernel
  have hs := (sieve ⟨n, by omega⟩).resolve_left (by
    rintro ⟨d, hd, hlt, he⟩
    exact (ne_of_gt hd) ((Nat.prime_def_lt.mp hp).2 d.val hlt (Nat.dvd_of_mod_eq_zero he)))
  change n = 0 ∨ n = 3 ∨ n = 18 ∨ n = 27 ∨ n = 42 ∨
      n = 48 ∨ n = 75 ∨ n = 78 ∨ n = 87 ∨ n = 105 ∨
      n = 108 ∨ n = 117 ∨ n = 132 ∨ n = 138 ∨ n = 150 ∨
      n = 153 ∨ n = 180 ∨ n = 237 ∨ n = 252 ∨ n = 273 ∨
      n = 285 at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_factor (f 0) 431 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 3) 16937389168607 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 18) 77567729423209 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 27) 2618047 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 42) 68395426428631245237167716855062743466651615583157434009 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 48) 59568301217 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 75) 4330321 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 78) 874034145138805336001 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 87) 240890791567 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 105) 477687193 (by decide) (by decide +kernel) (by decide +kernel)
  · exact m33091
  · intro hm
    exact h (f 117) (by decide) (lucas_lehmer_necessity (f 117) (by decide) hm)
  · exact composite_of_factor (f 132) 15868558423 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 138) 195194958147990198019456211145724078969 (by decide) (by decide +kernel) (by decide +kernel)
  · intro hm
    exact h (f 150) (by decide) (lucas_lehmer_necessity (f 150) (by decide) hm)
  · exact composite_of_factor (f 153) 606311 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 180) 2755463 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_factor (f 237) 11766569 (by decide) (by decide +kernel) (by decide +kernel)
  · intro hm
    exact h (f 252) (by decide) (lucas_lehmer_necessity (f 252) (by decide) hm)
  · intro hm
    exact h (f 273) (by decide) (lucas_lehmer_necessity (f 273) (by decide) hm)
  · exact composite_of_factor (f 285) 70864969036530512033 (by decide) (by decide +kernel) (by decide +kernel)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217621.main := by
  intro h₁ h₂ n hp
  rcases le_or_gt n 300 with hn | hn
  · exact small h₁ n hn hp
  · exact tail h₂ n hn hp

end OMA.R_oeis_a217621_R3
