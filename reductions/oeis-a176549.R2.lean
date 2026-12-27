import OMAStatements.S_oeis_a176549

-- Reduction oeis-a176549.R2 of A176549: Primes of the form 2*n^2+6*n+1.
-- Credit: @teamwong111
-- Remove the initial table and two algebraic families of Mersenne divisors.
-- For s = 2*n+3 the identities 6*p+1 = 3*s^2-20 and 22*p+1 = 11*s^2-76
-- turn polynomial preimages of s into third and eleventh roots of 2.
-- The idea of using power residues at polynomial substitutions is related to
-- https://github.com/Ranbaixin/quadratic-mersenne-divisors (a different quadratic).

namespace OMA.R_oeis_a176549_R2

private lemma proper {a : ℕ} (b : ℕ) (h : 1 < b ∧ b < a ∧ a % b = 0) : ¬ a.Prime := by
  intro hp
  have := hp.eq_one_or_self_of_dvd b (Nat.dvd_of_mod_eq_zero h.2.2)
  omega

-- The two equations for a nonzero kth power 2 modulo q make the order
-- of 2^p divide both 2 and k. Here k is odd.
private lemma factor {p k q : ℕ} (hp : 10 ≤ p) (hk : Odd k)
    (he : q = 2*k*p+1) (hlo : 2 < q) (hhi : q ≤ 22*p+1)
    (hq : q.Prime) (h8 : q % 8 = 7) (hc : ∃ v : ZMod q, v^k = 2) :
    ¬ (2^p-1).Prime := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    exact (not_le.mpr hlo) (Nat.le_of_dvd (by decide) hd)
  have hs := (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mpr (Or.inr h8)
  have ha := (ZMod.euler_criterion q h2).mp hs
  have hqk : q = 2 * (p*k) + 1 := by rw [he]; ring
  rw [show q / 2 = p*k by omega, pow_mul] at ha
  obtain ⟨v, hv⟩ := hc
  have hv0 : v ≠ 0 := by
    intro hv0
    have hk0 : k ≠ 0 := by rintro rfl; simp at he; omega
    rw [hv0, zero_pow hk0] at hv
    exact h2 hv.symm
  have hb : ((2 : ZMod q)^p)^2 = 1 := by
    rw [← hv, ← pow_mul, ← pow_mul, show k*(p*2) = q-1 by rw [he, Nat.add_sub_cancel]; ring]
    exact ZMod.pow_card_sub_one_eq_one hv0
  have hr : (2 : ZMod q)^p = 1 := by
    obtain ⟨j, hj⟩ := hk
    rwa [hj, pow_succ, pow_mul, hb, one_pow, one_mul] at ha
  have hd : q ∣ 2^p-1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, hr, sub_self]
  have hbound : 22*p+2 < 2^p := by
    clear he hhi hqk ha hb hr hd
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  exact proper q ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hd⟩

-- The identity used here holds over the integers. In particular taking
-- s = z*(5*z^2+4) over the integers only leaves primality of 6*p+1 to check.
private lemma cubic_root {q : ℕ} (hq : q.Prime) (hbig : 170 < q)
    (s z : ZMod q) (hs : 3*s^2 = 20) (hz : z*(5*z^2+4) = s) :
    ∃ v : ZMod q, v^3 = 2 := by
  let : Fact q.Prime := ⟨hq⟩
  have h : (40*z^2+22)^3 = 2*(5*z^2+24)^3 := by
    rw [← hz] at hs
    linear_combination 850 * hs
  have hd : 5*z^2+24 ≠ 0 := by
    intro hd
    rw [hd, zero_pow (by decide : 3 ≠ 0), mul_zero] at h
    have hn := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h
    have hb : (170 : ZMod q) = 0 := by linear_combination 8 * hd - hn
    have hdvd := (ZMod.natCast_eq_zero_iff 170 q).mp (by exact_mod_cast hb)
    exact (not_le.mpr hbig) (Nat.le_of_dvd (by decide) hdvd)
  refine ⟨(40*z^2+22)/(5*z^2+24), ?_⟩
  rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero 3 hd)]

-- Recover v from w = v + 2/v using the degree-11 Dickson polynomial.
set_option maxHeartbeats 1800000 in
private lemma eleven_root {q : ℕ} (hq : q.Prime) (hbig : 1022 < q) (w : ZMod q)
    (hw : w^11 + 176*w^7 + 880*w^3 = 1026 + 22*w^9 + 616*w^5 + 352*w) :
    ∃ v : ZMod q, v^11 = 2 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn (n : ℕ) (hn : 0 < n) (hnq : n < q) : (n : ZMod q) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_lt hnq) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n q).mp h))
  have h2 : (2 : ZMod q) ≠ 0 := by exact_mod_cast hn 2 (by decide) (by omega)
  have hc : (1022 : ZMod q) ≠ 0 := by exact_mod_cast hn 1022 (by decide) hbig
  let u := w^10 - 18*w^8 + 112*w^6 - 280*w^4 + 240*w^2 - 32
  have hd : (w^2 - 8) * u^2 = 1022^2 := by
    dsimp [u]
    linear_combination (w^11 - 22*w^9 + 176*w^7 - 616*w^5 + 880*w^3 - 352*w + 1026) * hw
  have hu : u ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at hd
    exact pow_ne_zero 2 hc hd.symm
  let v := (w - 1022 / u) / 2
  have hv : (2*v - w) * u = -1022 := by
    dsimp [v]
    field_simp
    ring
  have hr : v^2 - w*v + 2 = 0 := by
    apply mul_left_cancel₀ (show (4 : ZMod q) * u^2 ≠ 0 by
      rw [show (4 : ZMod q) = 2^2 by ring]
      exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 hu))
    linear_combination ((2*v - w)*u - 1022) * hv - hd
  refine ⟨v, ?_⟩
  apply mul_left_cancel₀ h2
  dsimp [u] at hv
  linear_combination hv + hw + 2 * (v^9 + w*v^8 + (w^2 - 2)*v^7 +
      (w^3 - 4*w)*v^6 + (w^4 - 6*w^2 + 4)*v^5 +
      (w^5 - 8*w^3 + 12*w)*v^4 + (w^6 - 10*w^4 + 24*w^2 - 8)*v^3 +
      (w^7 - 12*w^5 + 40*w^3 - 32*w)*v^2 +
      (w^8 - 14*w^6 + 60*w^4 - 80*w^2 + 16)*v +
      (w^9 - 16*w^7 + 84*w^5 - 160*w^3 + 80*w)) * hr

-- If 27*s = z*F(209*z^2) and 11*s^2 = 76, then w = 11*s*z/2
-- satisfies w*F(w^2) = 1026. Setting z = 81*t gives an integral family.
private lemma second_root {q : ℕ} (hq : q.Prime) (hbig : 1022 < q)
    (s z : ZMod q) (hs : 11*s^2 = 76)
    (hz : z*((209*z^2)^5 + 176*(209*z^2)^3 + 880*(209*z^2)) =
      27*s + z*(22*(209*z^2)^4 + 616*(209*z^2)^2 + 352)) :
    ∃ v : ZMod q, v^11 = 2 := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let a := 11*s/2
  have ha : a^2 = 209 := by
    dsimp [a]
    field_simp
    linear_combination 11 * hs
  have hb : a*(27*s) = 1026 := by
    dsimp [a]
    field_simp
    linear_combination 27 * hs
  apply eleven_root hq hbig (a*z)
  rw [← ha] at hz
  linear_combination a * hz + hb

-- Kernel evaluations of the Lucas-Lehmer recurrence for the five remaining
-- exponents in the OEIS table. The divisors used below can also be checked
-- against FactorDB (https://factordb.com). No primality of a divisor is needed.
set_option maxRecDepth 110000 in
set_option maxHeartbeats 10000000 in
private lemma ll12637 : ¬ LucasLehmerTest 12637 := by
  apply LucasLehmer.norm_num_ext.testFalseHelper _ (by decide)
  decide +kernel

set_option maxRecDepth 110000 in
set_option maxHeartbeats 10000000 in
private lemma ll25309 : ¬ LucasLehmerTest 25309 := by
  apply LucasLehmer.norm_num_ext.testFalseHelper _ (by decide)
  decide +kernel

set_option maxRecDepth 110000 in
set_option maxHeartbeats 10000000 in
private lemma ll34057 : ¬ LucasLehmerTest 34057 := by
  apply LucasLehmer.norm_num_ext.testFalseHelper _ (by decide)
  decide +kernel

set_option maxRecDepth 110000 in
set_option maxHeartbeats 10000000 in
private lemma ll47737 : ¬ LucasLehmerTest 47737 := by
  apply LucasLehmer.norm_num_ext.testFalseHelper _ (by decide)
  decide +kernel

set_option maxRecDepth 110000 in
set_option maxHeartbeats 10000000 in
private lemma ll84457 : ¬ LucasLehmerTest 84457 := by
  apply LucasLehmer.norm_num_ext.testFalseHelper _ (by decide)
  decide +kernel

private lemma via_test {p : ℕ} (hp : 3 ≤ p) (h : ¬ LucasLehmerTest p) :
    ¬ (2^p-1).Prime := fun hM => h (lucas_lehmer_necessity p hp hM)

-- In each case exhibit a divisor of the exponent or the Mersenne number,
-- or use one of the five Lucas-Lehmer computations above.
set_option maxHeartbeats 3000000 in
private lemma table (m : ℕ) (hm : 1 ≤ m) (hb : m ≤ 74)
    (hp : (18*m*(m+1)+1).Prime) : ¬ (2^(18*m*(m+1)+1)-1).Prime := by
  interval_cases m
  · exact proper 223 (by decide +kernel)  -- p = 37
  · exact proper 745988807 (by decide +kernel)  -- p = 109
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact (proper 19 (by decide +kernel) hp).elim
  · exact proper 4312790327 (by decide +kernel)  -- p = 541
  · exact proper 9815263 (by decide +kernel)  -- p = 757
  · exact proper 3454817 (by decide +kernel)  -- p = 1009
  · exact proper 12097392013313 (by decide +kernel)  -- p = 1297
  · exact proper 649412561933038085071 (by decide +kernel)  -- p = 1621
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact proper 227428848043888440045045261533777705948742974440394358593 (by decide +kernel)  -- p = 2377
  · exact (proper 53 (by decide +kernel) hp).elim
  · exact (proper 29 (by decide +kernel) hp).elim
  · exact (proper 19 (by decide +kernel) hp).elim
  · exact (proper 29 (by decide +kernel) hp).elim
  · exact (proper 59 (by decide +kernel) hp).elim
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact (proper 47 (by decide +kernel) hp).elim
  · exact proper 41047 (by decide +kernel)  -- p = 6841
  · exact proper 589759 (by decide +kernel)  -- p = 7561
  · exact proper 382583 (by decide +kernel)  -- p = 8317
  · exact proper 4955297 (by decide +kernel)  -- p = 9109
  · exact (proper 19 (by decide +kernel) hp).elim
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact proper 70207 (by decide +kernel)  -- p = 11701
  · exact via_test (p := 18*26*(26+1)+1) (by decide) ll12637
  · exact (proper 31 (by decide +kernel) hp).elim
  · exact (proper 47 (by decide +kernel) hp).elim
  · exact proper 93967 (by decide +kernel)  -- p = 15661
  · exact proper 100447 (by decide +kernel)  -- p = 16741
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact proper 165974080079 (by decide +kernel)  -- p = 19009
  · exact (proper 19 (by decide +kernel) hp).elim
  · exact (proper 31 (by decide +kernel) hp).elim
  · exact (proper 37 (by decide +kernel) hp).elim
  · exact proper 6298997671 (by decide +kernel)  -- p = 23977
  · exact via_test (p := 18*37*(37+1)+1) (by decide) ll25309
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact proper 156336979999 (by decide +kernel)  -- p = 28081
  · exact (proper 53 (by decide +kernel) hp).elim
  · exact (proper 139 (by decide +kernel) hp).elim
  · exact (proper 19 (by decide +kernel) hp).elim
  · exact via_test (p := 18*43*(43+1)+1) (by decide) ll34057
  · exact (proper 29 (by decide +kernel) hp).elim
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact proper 919691758879 (by decide +kernel)  -- p = 38917
  · exact proper 17218217 (by decide +kernel)  -- p = 40609
  · exact proper 86621503 (by decide +kernel)  -- p = 42337
  · exact proper 30341489 (by decide +kernel)  -- p = 44101
  · exact (proper 197 (by decide +kernel) hp).elim
  · exact via_test (p := 18*51*(51+1)+1) (by decide) ll47737
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact proper 15507341844191 (by decide +kernel)  -- p = 51517
  · exact (proper 193 (by decide +kernel) hp).elim
  · exact proper 2217641 (by decide +kernel)  -- p = 55441
  · exact proper 295881132576881 (by decide +kernel)  -- p = 57457
  · exact proper 133181143 (by decide +kernel)  -- p = 59509
  · exact (proper 31 (by decide +kernel) hp).elim
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact proper 213454441 (by decide +kernel)  -- p = 65881
  · exact (proper 19 (by decide +kernel) hp).elim
  · exact proper 8437081 (by decide +kernel)  -- p = 70309
  · exact proper 29466263 (by decide +kernel)  -- p = 72577
  · exact (proper 103 (by decide +kernel) hp).elim
  · exact (proper 31 (by decide +kernel) hp).elim
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact proper 1804199 (by decide +kernel)  -- p = 82009
  · exact via_test (p := 18*68*(68+1)+1) (by decide) ll84457
  · exact (proper 227 (by decide +kernel) hp).elim
  · exact (proper 137 (by decide +kernel) hp).elim
  · exact (proper 19 (by decide +kernel) hp).elim
  · exact (proper 37 (by decide +kernel) hp).elim
  · exact (proper 7 (by decide +kernel) hp).elim
  · exact proper 1746346706470031 (by decide +kernel)  -- p = 99901

-- A prime value forces n = 3*m, and p = 1 modulo 36.
private lemma parameter {n : ℕ} (hp : (OMA.S_oeis_a176549.f n).Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ OMA.S_oeis_a176549.f n = 18*m*(m+1)+1 := by
  unfold OMA.S_oeis_a176549.f at *
  have hn : 0 < n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    exact Nat.not_prime_one hp
  have hd : 3 ∣ n := by
    by_contra h
    have h3 : 3 ∣ 2*n^2+6*n+1 := by
      rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with hr | hr
      · rw [show n = 3*(n/3)+1 by omega]
        exact ⟨6*(n/3)^2+10*(n/3)+3, by ring⟩
      · rw [show n = 3*(n/3)+2 by omega]
        exact ⟨6*(n/3)^2+14*(n/3)+7, by ring⟩
    have := hp.eq_one_or_self_of_dvd 3 h3
    omega
  obtain ⟨m, rfl⟩ := hd
  exact ⟨m, by omega, by ring⟩

-- Neither candidate is prime.
def H1 : Prop :=
  ∀ p : ℕ, 100000 ≤ p → p.Prime → p % 36 = 1 → IsSquare (2*p+7) →
    ¬ (6*p+1).Prime → ¬ (22*p+1).Prime → ¬ LucasLehmerTest p

-- At least one candidate is prime, but none of the prime candidates
-- admits its corresponding polynomial preimage in the residue field.
def H2 : Prop :=
  ∀ p s : ℕ, 100000 ≤ p → p.Prime → p % 36 = 1 → s^2 = 2*p+7 →
    ((6*p+1).Prime ∨ (22*p+1).Prime) →
    ((6*p+1).Prime → ∀ z : ZMod (6*p+1), z*(5*z^2+4) ≠ s) →
    ((22*p+1).Prime → ∀ z : ZMod (22*p+1),
      z*((209*z^2)^5 + 176*(209*z^2)^3 + 880*(209*z^2)) ≠
      27*s + z*(22*(209*z^2)^4 + 616*(209*z^2)^2 + 352)) →
    ¬ LucasLehmerTest p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176549.main := by
  intro h1 h2 n hp
  have large {p s : ℕ} (hb : 100000 ≤ p) (hp : p.Prime)
      (hm : p % 36 = 1) (hs : s^2 = 2*p+7) : ¬ (2^p-1).Prime := by
    intro hM
    have ht := lucas_lehmer_necessity p (by omega) hM
    by_cases h : (6*p+1).Prime ∨ (22*p+1).Prime
    · refine h2 p s hb hp hm hs h ?_ ?_ ht
      · intro hq z hz
        have he : 3*(s : ZMod (6*p+1))^2 = 20 := by
          have hq0 : ((6*p+1 : ℕ) : ZMod (6*p+1)) = 0 := ZMod.natCast_self _
          have hs' : 3*s^2 = 6*p+1+20 := by omega
          exact_mod_cast (show ((3*s^2 : ℕ) : ZMod (6*p+1)) = 20 by
            rw [hs', Nat.cast_add, hq0, zero_add, Nat.cast_ofNat])
        exact factor (p := p) (k := 3) (by omega) (by decide) (by ring) (by omega)
          (by omega) hq (by omega) (cubic_root hq (by omega) s z he hz) hM
      · intro hq z hz
        have he : 11*(s : ZMod (22*p+1))^2 = 76 := by
          have hq0 : ((22*p+1 : ℕ) : ZMod (22*p+1)) = 0 := ZMod.natCast_self _
          have hs' : 11*s^2 = 22*p+1+76 := by omega
          exact_mod_cast (show ((11*s^2 : ℕ) : ZMod (22*p+1)) = 76 by
            rw [hs', Nat.cast_add, hq0, zero_add, Nat.cast_ofNat])
        exact factor (p := p) (k := 11) (by omega) (by decide) (by ring) (by omega)
          (by omega) hq (by omega) (second_root hq (by omega) s z he hz) hM
    · exact h1 p hb hp hm ⟨s, by rw [← hs, sq]⟩ (fun a => h (.inl a)) (fun b => h (.inr b)) ht

  obtain ⟨m, hm, he⟩ := parameter hp
  rw [he] at hp ⊢
  by_cases hb : m ≤ 74
  · exact table m hm hb hp
  · refine large (s := 2*n+3) ?_ hp ?_ ?_
    · have : 75 ≤ m := by omega
      nlinarith
    · obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self m).two_dvd
      rw [mul_assoc, ht]
      omega
    · rw [← he]
      unfold OMA.S_oeis_a176549.f
      ring

end OMA.R_oeis_a176549_R2
