import OMAReductions.R_oeis_a187714_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

-- Step oeis-a187714.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a187714.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

namespace OMA.P_oeis_a187714_R1_H2_R1_H2_R1_H1

private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := modPow fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma modPow_eq (fuel a e m : ℕ) (hfuel : e < 2 ^ fuel) :
    modPow fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by omega
    subst he; simp [modPow]
  | succ fuel ih =>
    simp only [modPow]
    split_ifs with he hodd
    · subst he; simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ, mul_comm] using hfuel
      rw [ih (e / 2) hhalf]
      have : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [this, pow_add]
      simp [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ, mul_comm] using hfuel
      rw [ih (e / 2) hhalf]
      have : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [this, pow_succ, pow_add]
      simp [Nat.mul_mod]

private lemma zmod_pow_eq_one {p a e : ℕ} (hp : 1 < p) (he : e < 2 ^ 70)
    (h : modPow 70 a e p = 1) : ((a : ZMod p) ^ e) = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  rw [modPow_eq 70 a e p he] at h
  rw [h, Nat.mod_eq_of_lt hp]

private lemma zmod_pow_ne_one {p a e : ℕ} (hp : 1 < p) (he : e < 2 ^ 70)
    (h : modPow 70 a e p ≠ 1) : ((a : ZMod p) ^ e) ≠ 1 := by
  intro heq
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at heq
  rw [modPow_eq 70 a e p he] at h
  exact h (by rwa [Nat.mod_eq_of_lt hp] at heq)

private lemma prime_dvd_prime_eq {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r) : q = r :=
  (Nat.prime_dvd_prime_iff_eq hq hr).mp h

private lemma prime_3966696787 : Nat.Prime 3966696787 := by
  refine lucas_primality 3966696787 (2 : ZMod 3966696787)
    (zmod_pow_eq_one (by norm_num) (by norm_num) (by decide +kernel)) ?_
  intro q hq hdvd
  have hfac : (3966696787 - 1 : ℕ) = 2 * (3 * (13 * (191 * (449 * 593)))) := by norm_num
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h2]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h3 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h3]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h13 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h13]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h191 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h191]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h449 | h593
  · rw [prime_dvd_prime_eq hq (by norm_num) h449]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  · rw [prime_dvd_prime_eq hq (by norm_num) h593]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)

private lemma prime_8687065963531 : Nat.Prime 8687065963531 := by
  refine lucas_primality 8687065963531 (2 : ZMod 8687065963531)
    (zmod_pow_eq_one (by norm_num) (by norm_num) (by decide +kernel)) ?_
  intro q hq hdvd
  have hfac : (8687065963531 - 1 : ℕ) = 2 * (3 * (5 * (73 * 3966696787))) := by norm_num
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h2]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h3 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h3]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h5 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h5]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h73 | hbig
  · rw [prime_dvd_prime_eq hq (by norm_num) h73]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  · rw [prime_dvd_prime_eq hq prime_3966696787 hbig]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)

private lemma prime_1494175345727333 : Nat.Prime 1494175345727333 := by
  refine lucas_primality 1494175345727333 (2 : ZMod 1494175345727333)
    (zmod_pow_eq_one (by norm_num) (by norm_num) (by decide +kernel)) ?_
  intro q hq hdvd
  have hfac : (1494175345727333 - 1 : ℕ) = 2 * (2 * (43 * 8687065963531)) := by norm_num
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h2]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h2 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h2]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h43 | hbig
  · rw [prime_dvd_prime_eq hq (by norm_num) h43]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  · rw [prime_dvd_prime_eq hq prime_8687065963531 hbig]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)

private lemma prime_target : Nat.Prime 114379122715427341151 := by
  refine lucas_primality 114379122715427341151 (7 : ZMod 114379122715427341151)
    (zmod_pow_eq_one (by norm_num) (by norm_num) (by decide +kernel)) ?_
  intro q hq hdvd
  have hfac : (114379122715427341151 - 1 : ℕ) = 2 * (5 * (5 * (1531 * 1494175345727333))) := by
    norm_num
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h2]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h5 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h5]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h5 | hdvd
  · rw [prime_dvd_prime_eq hq (by norm_num) h5]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  rcases hq.dvd_mul.mp hdvd with h1531 | hbig
  · rw [prime_dvd_prime_eq hq (by norm_num) h1531]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)
  · rw [prime_dvd_prime_eq hq prime_1494175345727333 hbig]
    exact zmod_pow_ne_one (by norm_num) (by norm_num) (by decide +kernel)

end OMA.P_oeis_a187714_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a187714_R1_H2_R1_H2_R1.H1 := by
  intro m _ _ _ _ hm hR
  subst hm
  have h := (hR.2 5 (by norm_num)).2
  exact h OMA.P_oeis_a187714_R1_H2_R1_H2_R1_H1.prime_target
