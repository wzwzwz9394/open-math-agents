import OMAReductions.R_oeis_a236375_R1

-- Credit: @ronak14p
-- OEIS A236375 lists the witness 108. The certificates below verify its primality condition.

namespace A236375Cert

def powResidue (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, a, e =>
    (a ^ (e % 2) * powResidue p k (a * a % p) (e / 2)) % p

lemma residue_cast (p k a e : ℕ) (h : e < 2 ^ k) :
    (powResidue p k a e : ZMod p) = (a : ZMod p) ^ e := by
  induction k generalizing a e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, powResidue]
  | succ k ih =>
    rw [pow_succ] at h
    rw [powResidue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
      ih _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul, ← pow_add,
      Nat.mod_add_div]

lemma lucas (p a k : ℕ) (hk : p - 1 < 2 ^ k)
    (h : powResidue p k a (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → powResidue p k a ((p - 1) / q) % p ≠ 1 % p) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← residue_cast p k a _ hk, h, Nat.cast_one]
  intro q hq hdiv he
  apply hd q hq hdiv
  rw [← ZMod.natCast_eq_natCast_iff', residue_cast p k a _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk),
    Nat.cast_one]
  exact he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma prime179209 : Nat.Prime 179209 := by
  apply lucas 179209 17 18 (by decide) (by decide +kernel)
  intro q hq hdiv
  rw [show 179209 - 1 = 2 * 2 * 2 * 3 * 3 * 19 * 131 by decide] at hdiv
  have prime2 : Nat.Prime 2 := by norm_num
  have prime3 : Nat.Prime 3 := by norm_num
  have prime19 : Nat.Prime 19 := by norm_num
  have prime131 : Nat.Prime 131 := by norm_num
  simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime19, Nat.prime_dvd_prime_iff_eq hq prime131] at hdiv
  rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma prime89405629 : Nat.Prime 89405629 := by
  apply lucas 89405629 7 27 (by decide) (by decide +kernel)
  intro q hq hdiv
  rw [show 89405629 - 1 = 2 * 2 * 3 * 13 * 277 * 2069 by decide] at hdiv
  have prime2 : Nat.Prime 2 := by norm_num
  have prime3 : Nat.Prime 3 := by norm_num
  have prime13 : Nat.Prime 13 := by norm_num
  have prime277 : Nat.Prime 277 := by norm_num
  have prime2069 : Nat.Prime 2069 := by norm_num
  simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime13, Nat.prime_dvd_prime_iff_eq hq prime277, Nat.prime_dvd_prime_iff_eq hq prime2069] at hdiv
  rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma prime28793 : Nat.Prime 28793 := by
  apply lucas 28793 3 15 (by decide) (by decide +kernel)
  intro q hq hdiv
  rw [show 28793 - 1 = 2 * 2 * 2 * 59 * 61 by decide] at hdiv
  have prime2 : Nat.Prime 2 := by norm_num
  have prime59 : Nat.Prime 59 := by norm_num
  have prime61 : Nat.Prime 61 := by norm_num
  simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime59, Nat.prime_dvd_prime_iff_eq hq prime61] at hdiv
  rcases hdiv with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma prime172759 : Nat.Prime 172759 := by
  apply lucas 172759 6 18 (by decide) (by decide +kernel)
  intro q hq hdiv
  rw [show 172759 - 1 = 2 * 3 * 28793 by decide] at hdiv
  have prime2 : Nat.Prime 2 := by norm_num
  have prime3 : Nat.Prime 3 := by norm_num
  simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime28793] at hdiv
  rcases hdiv with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma prime64654019197 : Nat.Prime 64654019197 := by
  apply lucas 64654019197 2 36 (by decide) (by decide +kernel)
  intro q hq hdiv
  rw [show 64654019197 - 1 = 2 * 2 * 3 * 13 * 2399 * 172759 by decide] at hdiv
  have prime2 : Nat.Prime 2 := by norm_num
  have prime3 : Nat.Prime 3 := by norm_num
  have prime13 : Nat.Prime 13 := by norm_num
  have prime2399 : Nat.Prime 2399 := by norm_num
  simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime13, Nat.prime_dvd_prime_iff_eq hq prime2399, Nat.prime_dvd_prime_iff_eq hq prime172759] at hdiv
  rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma prime5841333965851681082096808370372607 : Nat.Prime 5841333965851681082096808370372607 := by
  apply lucas 5841333965851681082096808370372607 5 113 (by decide) (by decide +kernel)
  intro q hq hdiv
  rw [show 5841333965851681082096808370372607 - 1 = 2 * 61 * 71 * 193 * 3373 * 179209 * 89405629 * 64654019197 by decide] at hdiv
  have prime2 : Nat.Prime 2 := by norm_num
  have prime61 : Nat.Prime 61 := by norm_num
  have prime71 : Nat.Prime 71 := by norm_num
  have prime193 : Nat.Prime 193 := by norm_num
  have prime3373 : Nat.Prime 3373 := by norm_num
  simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime61, Nat.prime_dvd_prime_iff_eq hq prime71, Nat.prime_dvd_prime_iff_eq hq prime193, Nat.prime_dvd_prime_iff_eq hq prime3373, Nat.prime_dvd_prime_iff_eq hq prime179209, Nat.prime_dvd_prime_iff_eq hq prime89405629, Nat.prime_dvd_prime_iff_eq hq prime64654019197] at hdiv
  rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end A236375Cert

theorem OMA.solution : OMA.R_oeis_a236375_R1.H1 := by
  intro M _ hM
  refine ⟨108, by omega, Nat.totient_even (by decide), ?_⟩
  have ht : Nat.totient 108 = 36 := by
    rw [show 108 = 2 ^ 2 * 3 ^ 3 by decide, Nat.totient_mul (by decide),
      Nat.totient_prime_pow Nat.prime_two (by decide),
      Nat.totient_prime_pow Nat.prime_three (by decide)]
    decide
  rw [ht]
  exact ⟨by decide, A236375Cert.prime5841333965851681082096808370372607⟩
