import OMAStatements.S_oeis_a217494

-- Reduction oeis-a217494.R3 of A217494
-- Credit: @teamwong111

/-!
For p = f n prime, write M = 2^p - 1. The identity (2n+17)^2 = 2p+259
suggests using discriminant -259. In fact p is 19 modulo 36, so M is
1 modulo 7 and -3 modulo 37. Thus if M is prime, -259 is a square modulo M.

We prove that such a prime gives exactly one nonnegative representation
of 4M across the two diagonal forms below. Existence uses reduction of
positive binary quadratic forms, and uniqueness uses a determinant bound.
Lucas-Lehmer handles n below 62, including the double Mersenne case 8191.
The two open steps ask for a second representation, depending on which
form supplies the first one. For composite M the intended construction is
to change a square root of -259 at some, but not all, prime divisors of M.
The challenge is to find a second representation without assuming that M
is composite. Neither step assumes an assertion about primality of M.
-/

namespace OMA.R_oeis_a217494_R3

open OMA.S_oeis_a217494

/-- Starting from the form with coefficients 1 and 259. -/
def H1 : Prop :=
  ∀ n : ℕ, 62 ≤ n → (f n).Prime →
    let M := 2 ^ f n - 1
    ∀ x y : ℕ, x^2 + 259*y^2 = 4*M → M.Coprime y →
      ∃ u v : ℕ, (u^2 + 259*v^2 = 4*M ∧ v ≠ y) ∨ 7*u^2 + 37*v^2 = 4*M

/-- Starting from the form with coefficients 7 and 37. -/
def H2 : Prop :=
  ∀ n : ℕ, 62 ≤ n → (f n).Prime →
    let M := 2 ^ f n - 1
    ∀ x y : ℕ, 7*x^2 + 37*y^2 = 4*M → M.Coprime y →
      ∃ u v : ℕ, (7*u^2 + 37*v^2 = 4*M ∧ v ≠ y) ∨ u^2 + 259*v^2 = 4*M

lemma mersenne_residues (n : ℕ) (h : (f n).Prime) :
    (2 ^ f n - 1) % 7 = 1 ∧ (2 ^ f n - 1) % 37 = 34 := by
  have tab : ∀ i : Fin 36, 3 ∣ f i ∨ f i % 36 = 19 := by decide
  have hn := Nat.mod_modEq n 36
  have hf : f (n % 36) ≡ f n [MOD 36] :=
    (((hn.pow 2).mul_left 2).add (hn.mul_left 34)).add_right 15
  have hp : f n % 36 = 19 := by
    rcases tab ⟨n % 36, Nat.mod_lt _ (by decide)⟩ with hd | hr
    · have hd' : 3 ∣ f n :=
        Nat.modEq_zero_iff_dvd.mp ((hf.symm.of_dvd (by decide : 3 ∣ 36)).trans hd.modEq_zero_nat)
      have hh := h.eq_one_or_self_of_dvd 3 hd'
      unfold f at hh
      omega
    · exact Eq.trans hf.symm hr
  obtain ⟨k, hk⟩ : ∃ k, f n = 36 * k + 19 := ⟨f n / 36, by omega⟩
  have hm : 2 ^ f n ≡ 2 ^ 19 [MOD 7 * 37] := by
    rw [hk, pow_add, pow_mul]
    have ho : 2 ^ 36 ≡ 1 [MOD 7 * 37] := by decide
    simpa only [one_pow, one_mul] using (ho.pow k).mul_right (2 ^ 19)
  have hs := hm.sub_right (Nat.one_le_pow (f n) 2 (by decide)) (by decide)
  exact ⟨hs.of_dvd (by decide : 7 ∣ 7 * 37), hs.of_dvd (by decide : 37 ∣ 7 * 37)⟩

lemma root_neg259 (q : ℕ) (hq : q.Prime) (hbig : 259 < q) (h7 : q % 7 = 1)
    (h37 : q % 37 = 34) (h4 : q % 4 = 3) : IsSquare (-259 : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  have hmod : q ≡ 71 [MOD 4 * (7 * 37)] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 (7 * 37)),
      ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 37)]
    exact ⟨h4, h7, h37⟩
  have hj : jacobiSym (-259) q = 1 := by
    rw [jacobiSym.mod_right _ (hq.odd_of_ne_two (by omega))]
    change jacobiSym (-259) (q % (4 * (7 * 37))) = 1
    rw [show q % (4 * (7 * 37)) = 71 from hmod]
    norm_num
  simpa using ZMod.isSquare_of_jacobiSym_eq_one hj

/-- The discriminant excludes even coefficients and multiples of 3.
The residue of q modulo 7 excludes the remaining alternative 5. -/
lemma leadingCoeff {a b c q x y : ℤ}
    (ha : 0 < a) (hsmall : a ≤ 9) (hD : 4*a*c = b^2 + 259)
    (hQ : a*x^2 + b*x*y + c*y^2 = q) (h7 : q % 7 = 1) :
    a = 1 ∨ a = 7 := by
  have h2 : ¬ 2 ∣ a := by
    rintro ⟨t, ht⟩
    have he : 8 * (t*c) = b^2 + 259 := by rw [← hD, ht]; ring
    have hb : b^2 % 8 ≠ 5 := by
      rw [sq, Int.mul_emod]
      have lo : 0 ≤ b % 8 := by omega
      have hi : b % 8 < 8 := by omega
      interval_cases b % 8 <;> decide
    omega
  have h3 : ¬ 3 ∣ a := by
    rintro ⟨t, ht⟩
    have he : 3 * (4*t*c) = b^2 + 259 := by rw [← hD, ht]; ring
    have hb : b^2 % 3 ≠ 2 := by
      rw [sq, Int.mul_emod]
      have lo : 0 ≤ b % 3 := by omega
      have hi : b % 3 < 3 := by omega
      interval_cases b % 3 <;> decide
    omega
  have h5 : a ≠ 5 := by
    intro h
    let z := 2*a*x + b*y
    have he : z^2 + 259*y^2 = 20*q := by
      have hsq : (2*a*x + b*y)^2 + 259*y^2 = 4*a*q := by
        rw [← hQ]
        linear_combination -y^2 * hD
      dsimp [z]
      rw [hsq, h]
      ring
    have hz : z^2 % 7 ≠ 6 := by
      rw [sq, Int.mul_emod]
      have lo : 0 ≤ z % 7 := by omega
      have hi : z % 7 < 7 := by omega
      interval_cases z % 7 <;> decide
    omega
  omega

/-- Minimize the positive leading coefficient, then translate the middle
coefficient into the interval from -a to a to bound the minimum. -/
lemma reduce259 (q : ℕ) (h7 : q % 7 = 1)
    (hex : ∃ a : ℕ, 0 < a ∧ ∃ b c x y : ℤ,
      4*(a:ℤ)*c = b^2 + 259 ∧ (a:ℤ)*x^2 + b*x*y + c*y^2 = q) :
    ∃ x y : ℕ, x^2 + 259*y^2 = 4*q ∨ 7*x^2 + 37*y^2 = 4*q := by
  classical
  let a : ℤ := Nat.find hex
  obtain ⟨ha, b, c, x, y, hd, hq⟩ := Nat.find_spec hex
  change 4*a*c = b^2 + 259 at hd
  change a*x^2 + b*x*y + c*y^2 = q at hq
  have hap : 0 < a := by unfold a; exact_mod_cast ha
  let k := (b+a)/(2*a)
  let r := b-2*a*k
  let s := c - b*k + a*k^2
  have hr : -a ≤ r ∧ r ≤ a := by
    dsimp [r,k]
    have hm := Int.emod_add_mul_ediv (b+a) (2*a)
    have hn := Int.emod_nonneg (b+a) (show 2*a ≠ 0 by omega)
    have hl := Int.emod_lt_of_pos (b+a) (show 0 < 2*a by omega)
    omega
  have hd' : 4*a*s = r^2+259 := by
    dsimp [s,r]
    linear_combination hd
  have hq' : s*y^2 + r*y*(x+k*y) + a*(x+k*y)^2 = q := by
    dsimp [s,r]
    linear_combination hq
  have hs : 0 < s := by nlinarith [sq_nonneg r]
  have hmin : a ≤ s := by
    have hh := Nat.find_min' hex (m := s.toNat) (by
      refine ⟨by omega, r, a, y, x+k*y, ?_, ?_⟩
      · rw [Int.toNat_of_nonneg hs.le]; linear_combination hd'
      · rw [Int.toNat_of_nonneg hs.le]; exact hq')
    dsimp [a]
    omega
  have hsmall : a ≤ 9 := by
    have hrs : r^2 ≤ a^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ a-r) (by linarith : 0 ≤ a+r)]
    nlinarith [mul_le_mul_of_nonneg_left hmin hap.le]
  have h7' : (q:ℤ) % 7 = 1 := by omega
  have hsq : (2*a*x+b*y)^2 + 259*y^2 = 4*a*q := by
    rw [← hq]
    linear_combination -y^2 * hd
  rcases leadingCoeff hap hsmall hd hq h7' with h|h
  · refine ⟨(2*a*x+b*y).natAbs, y.natAbs, Or.inl ?_⟩
    have goal : ((2*a*x+b*y).natAbs : ℤ)^2 + 259*(y.natAbs : ℤ)^2 = 4*q := by
      rw [Int.natAbs_pow_two, Int.natAbs_pow_two, hsq, h]; ring
    exact_mod_cast goal
  · obtain ⟨t,ht⟩ : (7 : ℤ) ∣ b := by
      have hp : Prime (7 : ℤ) := by norm_num
      apply hp.dvd_of_dvd_pow (n := 2)
      rw [h] at hd
      exact ⟨4*c-37, by linarith⟩
    refine ⟨(2*x+t*y).natAbs, y.natAbs, Or.inr ?_⟩
    have goal : 7*((2*x+t*y).natAbs : ℤ)^2 + 37*(y.natAbs : ℤ)^2 = 4*q := by
      rw [Int.natAbs_pow_two, Int.natAbs_pow_two]
      rw [ht,h] at hsq
      linarith
    exact_mod_cast goal

lemma diagonal_cover (q : ℕ) (hq : q.Prime) (h7 : q % 7 = 1) (h4 : q % 4 = 3)
    (hsq : IsSquare (-259 : ZMod q)) :
    ∃ x y : ℕ, x^2 + 259*y^2 = 4*q ∨ 7*x^2 + 37*y^2 = 4*q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨s, hs⟩ := hsq
  obtain ⟨b,hb,hsb⟩ : ∃ b : ℕ, b % 2 = 1 ∧ (b : ZMod q) = s := by
    by_cases h : s.val % 2 = 1
    · exact ⟨s.val,h,ZMod.natCast_zmod_val s⟩
    · exact ⟨s.val+q,by omega,by simp⟩
  have hd : q ∣ b^2 + 259 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hsb,sq,← hs,neg_add_cancel]
  have hd4 : 4 ∣ b^2 + 259 := by
    obtain ⟨t,ht⟩ : ∃ t : ℕ, b = 2*t+1 := ⟨b/2,by omega⟩
    exact ⟨t^2+t+65,by rw [ht]; ring⟩
  have hc : Nat.Coprime 4 q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, h4]
    decide
  obtain ⟨c,he⟩ := hc.mul_dvd_of_dvd_of_dvd hd4 hd
  apply reduce259 q h7
  refine ⟨q, hq.pos, b, c, 1, 0, ?_, ?_⟩
  · exact_mod_cast he.symm
  · ring

/- Cauchy gives a strict bound on the sum of the cross products.
It turns congruence of their squares into equality over the naturals. -/
set_option maxHeartbeats 900000 in
lemma diagonalRigidity {q a d k x y u v : ℕ} (hq : q.Prime)
    (ha : a < q) (had : 16 < a * d)
    (h : a*x^2 + d*k*y^2 = 4*q) (g : a*k*u^2 + d*v^2 = 4*q) :
    x^2 = k*u^2 := by
  have hq0 := hq.pos
  have hsmall : x*v + k*u*y < q := by
    by_contra! hlarge
    have hlt : 16 * q^2 < a*d*(x*v + k*u*y)^2 := by
      calc
        16 * q^2 < a*d*q^2 := Nat.mul_lt_mul_of_pos_right had (by positivity)
        _ ≤ a*d*(x*v + k*u*y)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge 2)
    have ht := Nat.mul_le_mul_left k (two_mul_le_add_sq (a*x*u) (d*y*v))
    have he := congrArg₂ (· * ·) h g
    linarith only [hlt, ht, he]
  have : Fact q.Prime := ⟨hq⟩
  have hane : (a : ZMod q) ≠ 0 := by
    have hap : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at had)
    exact fun e => (Nat.not_le.mpr ha) (Nat.le_of_dvd hap ((ZMod.natCast_eq_zero_iff a q).mp e))
  have heq : ((↑(x*v) : ZMod q))^2 = (↑(k*u*y) : ZMod q)^2 := by
    apply mul_left_cancel₀ hane
    have h' := congrArg (Nat.cast : ℕ → ZMod q) h
    have g' := congrArg (Nat.cast : ℕ → ZMod q) g
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, mul_zero] at h' g' ⊢
    linear_combination (v : ZMod q)^2 * h' - (k : ZMod q) * (y : ZMod q)^2 * g'
  have hprop : x*v = k*u*y := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq with e | e
    · rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show x*v < q by omega),
        Nat.mod_eq_of_lt (show k*u*y < q by omega)] at e
    · have hd : q ∣ x*v + k*u*y := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, e, neg_add_cancel]
      have hz : x*v + k*u*y = 0 := by
        by_contra en
        exact (Nat.not_le.mpr hsmall) (Nat.le_of_dvd (Nat.pos_of_ne_zero en) hd)
      omega
  apply Nat.mul_left_cancel (show 0 < 4*q by positivity)
  calc
    4*q*x^2 = (a*k*u^2 + d*v^2)*x^2 := by rw [g]
    _ = a*k*u^2*x^2 + d*(x*v)^2 := by ring
    _ = (a*x^2 + d*k*y^2)*(k*u^2) := by rw [hprop]; ring
    _ = 4*q*(k*u^2) := by rw [h]

lemma sameForm {q a b x y u v : ℕ} (hq : q.Prime) (hbig : 259 < q)
    (hab : a * b = 259) (h : a*x^2 + b*y^2 = 4*q) (g : a*u^2 + b*v^2 = 4*q) :
    x = u ∧ y = v := by
  have ha : a ≤ 259 := Nat.le_of_dvd (by decide) ⟨b, hab.symm⟩
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab)
  have hxu : x^2 = 1*u^2 :=
    diagonalRigidity (k := 1) (y := y) (v := v) hq (ha.trans_lt hbig)
      (show 16 < a*b by omega) (by simpa using h) (by simpa using g)
  rw [one_mul] at hxu
  rw [hxu] at h
  exact ⟨Nat.pow_left_injective (by decide : 2 ≠ 0) hxu,
    Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_left_cancel hb
      (Nat.add_left_cancel (h.trans g.symm)))⟩

lemma crossForm {q x y u v : ℕ} (hq : q.Prime) (hbig : 259 < q)
    (h : x^2 + 259*y^2 = 4*q) (g : 7*u^2 + 37*v^2 = 4*q) : False := by
  have hxu : x^2 = 7*u^2 :=
    diagonalRigidity (a := 1) (d := 37) (k := 7) (y := y) (v := v)
      hq (by omega) (by decide) (by norm_num; exact h) (by norm_num; exact g)
  have hd : 7 ∣ 4*q := by
    rw [← h, hxu]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (by decide : 7 ∣ 259) _)
  have hp : Nat.Prime 7 := by norm_num
  have hg := (hp.dvd_mul.mp hd).resolve_left (by decide)
  have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hg
  omega

/- Eliminate composite exponents by a small sieve, then check the six
remaining cases using the necessity direction of Lucas-Lehmer. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma smallCases (n : ℕ) (hp : (f n).Prime) (hn : n < 62) :
    ¬ (2 ^ f n - 1).Prime := by
  have tab : ∀ k : Fin 62, f k = 631 ∨ f k = 883 ∨ f k = 1171 ∨ f k = 2251 ∨
      f k = 2683 ∨ f k = 8191 ∨ 3 ∣ f k ∨ 5 ∣ f k ∨ 7 ∣ f k ∨ 13 ∣ f k ∨
      23 ∣ f k ∨ 37 ∣ f k := by decide
  intro h
  have ht := lucas_lehmer_necessity (f n) (by unfold f; omega) h
  have hc : f n = 631 ∨ f n = 883 ∨ f n = 1171 ∨ f n = 2251 ∨
      f n = 2683 ∨ f n = 8191 ∨ 3 ∣ f n ∨ 5 ∣ f n ∨ 7 ∣ f n ∨ 13 ∣ f n ∨
      23 ∣ f n ∨ 37 ∣ f n := tab ⟨n, hn⟩
  have hsize : f n = 15 ∨ 49 ≤ f n := by
    cases n with
    | zero => left; rfl
    | succ m => right; unfold f; omega
  rcases hc with e|e|e|e|e|e|e|e|e|e|e|e
  all_goals first | (have := hp.eq_one_or_self_of_dvd _ e; omega) | (rw [e] at ht; norm_num at ht)

lemma coprimeCoordinate {q a b x y : ℕ} (hq : q.Prime) (hbig : 259 < q)
    (ha : 0 < a) (haq : a ≤ 259) (he : a*x^2 + b*y^2 = 4*q) : q.Coprime y := by
  rw [hq.coprime_iff_not_dvd]
  intro hy
  have hx : q ∣ x := by
    have hd : q ∣ a*x^2 := by
      have hh : q ∣ a*x^2 + b*y^2 := by rw [he]; exact dvd_mul_left q 4
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) b)).mpr hh
    exact hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hd).resolve_left
      (fun h => (Nat.not_le.mpr (haq.trans_lt hbig)) (Nat.le_of_dvd ha h)))
  have hd : q^2 ∣ 4*q := by
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx 2) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) _)
  have hl := Nat.le_of_dvd (by positivity) hd
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217494.main := by
  intro h1 h2 n hp hq
  by_cases hsmall : n < 62
  · exact smallCases n hp hsmall hq
  have hlarge : 62 ≤ n := Nat.le_of_not_gt hsmall
  let q := 2 ^ f n - 1
  change q.Prime at hq
  have hn : 15 ≤ f n := by unfold f; omega
  have hm : 2^15 ≤ 2^f n := Nat.pow_le_pow_right (by decide) hn
  have hbig : 259 < q := by unfold q; omega
  have h4 : q % 4 = 3 := by
    have hd : 4 ∣ 2^f n := pow_dvd_pow 2 (show 2 ≤ f n by omega)
    unfold q
    omega
  obtain ⟨h7,h37⟩ := mersenne_residues n hp
  have hs := root_neg259 q hq hbig h7 h37 h4
  obtain ⟨x,y,h|h⟩ := diagonal_cover q hq h7 h4 hs
  · have h' : 1*x^2 + 259*y^2 = 4*q := by simpa using h
    have hc := coprimeCoordinate hq hbig (by decide) (by decide) h'
    obtain ⟨u,v,⟨g,hne⟩|g⟩ := h1 n hlarge hp x y h hc
    · have g' : 1*u^2 + 259*v^2 = 4*q := by simpa using g
      exact hne (sameForm hq hbig (by decide) h' g').2.symm
    · exact crossForm hq hbig h g
  · have hc := coprimeCoordinate hq hbig (by decide) (by decide) h
    obtain ⟨u,v,⟨g,hne⟩|g⟩ := h2 n hlarge hp x y h hc
    · exact hne (sameForm hq hbig (by decide) h g).2.symm
    · exact crossForm hq hbig g h

end OMA.R_oeis_a217494_R3
