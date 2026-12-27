import OMAReductions.R_oeis_a376338_R2

-- Reduction oeis-a376338.R2.H1.R1 of step oeis-a376338.R2.H1
-- Credit: @kumagi
-- Source: https://oeis.org/A376338
/-!
# Cumulative order restrictions on prime-power solutions

For an odd prime power r^k dividing the exponent a, each successive
r-step contributes two new primes. At step j both primes are 1 modulo
r^j, since squarefreeness prevents them from dividing the preceding
block. Thus r^(k(k+1)) divides the totient. We also count the powers
of two contributed by the blocks, including the initial one, and
transfer this restriction to the base plus one. The base must also
be -1 modulo 3. If 3 divides the exponent, the full cumulative
power of 3 transfers to the base plus one as well.
These bounds and five quartic tests settle all bases up to 52222
without any remaining assumptions, for every exponent.

The elementary exclusions below are reused from the accepted reductions
oeis-a376338.R1.H2.R4 and its H1.R1.H2.R4 (base argument by @Air-crypto) and from @irreg’s proof of its
H1.R1.H1 (blob 1c95c4ebac4d5fdbc5d84f720401ec62dfb4ca44).
Credit for the squarefree and quotient arguments: @HelpfulEngineer,
@samuelmichelich and @theopavlove. The three-factor bound generalizes
the quartic argument of @HelpfulEngineer and @para1lel in H1.R1.H2.R3.
-/
namespace OMA.R_oeis_a376338_R2_H1_R1

open OMA.S_oeis_a376338 Finset

private theorem totient_mul_prime_le {q : ℕ} (hq : q.Prime) (r : ℕ) :
    (q * r).totient ≤ (q - 1) * r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hz : r = 0
    · simp [hz]
    by_cases hdiv : q ∣ r
    · obtain ⟨a, rfl⟩ := hdiv
      have ha : 0 < a := by
        by_contra! hn
        have : a = 0 := by omega
        simp [this] at hz
      have hlt : a < q * a := by nlinarith [hq.two_le]
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q a)]
      exact (Nat.mul_le_mul_left q (ih a hlt)).trans_eq (by ring)
    · rw [Nat.totient_mul (hq.coprime_iff_not_dvd.mpr hdiv), Nat.totient_prime hq]
      exact Nat.mul_le_mul_left _ (Nat.totient_le r)

private theorem square_case {p : ℕ} (hp : p.Prime) (hm4 : p % 4 = 3)
    (ht : IsTerm (p ^ 2)) : p ^ 2 = 49 := by
  have hpos := hp.two_le
  have hmod : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hm4]
  let m := (p ^ 2 + 1) / 2
  have hm : p ^ 2 + 1 = 2 * m := by dsimp [m]; omega
  have hmod' : Odd m := (Nat.odd_iff).mpr (by omega)
  have hposm : 1 < m := by nlinarith
  have htEq := ht.2
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2), show 2 - 1 = 1 by decide, pow_one,
    hm, Nat.totient_two_mul_of_odd hmod'] at htEq
  have htEq' : p * (p - 1) = 2 * m.totient + 2 := by
    have he : ((p * (p - 1) : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by linarith
    exact_mod_cast he
  have hmNotPrime : ¬ m.Prime := by
    intro hmp
    rw [Nat.totient_prime hmp] at htEq'
    have hh : p - 1 + 1 = p := by omega
    have hh' : m - 1 + 1 = m := by omega
    nlinarith [congrArg (fun a : ℕ => p * a) hh]
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨r, hr⟩ := Nat.minFac_dvd m
  change m = q * r at hr
  have hr0 : 0 < r := by
    by_contra! hn
    have : r = 0 := by omega
    simp [this] at hr
    omega
  have hr1 : 1 < r := by
    by_contra! hn
    have : r = 1 := by omega
    simp only [this, mul_one] at hr
    exact hmNotPrime (hr ▸ hq)
  have hqr : q ≤ r := Nat.minFac_le_of_dvd hr1 (hr ▸ dvd_mul_left r q)
  have hphile : m.totient ≤ (q - 1) * r := hr ▸ totient_mul_prime_le hq r
  have hrb : 2 * r ≤ p + 3 := by
    have hqeq : q - 1 + 1 = q := by have := hq.two_le; omega
    have hpeq : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun a : ℕ => a * r) hqeq,
      congrArg (fun a : ℕ => p * a) hpeq]
  have hp7 : p ≤ 7 := by
    by_contra! h
    have hsq : 2 * m ≤ 2 * r ^ 2 := by
      rw [hr, pow_two]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right r hqr)
    have hsq' : (2 * r) ^ 2 ≤ (p + 3) ^ 2 := Nat.pow_le_pow_left hrb 2
    nlinarith [Nat.mul_le_mul_left (p - 7) (by omega : 1 ≤ p + 1)]
  have hp37 : p = 3 ∨ p = 7 := by omega
  rcases hp37 with rfl | rfl
  · have hh := ht.2
    change ((9 : ℕ).totient : ℚ) / 2 - 1 = ((10 : ℕ).totient : ℚ) at hh
    rw [show Nat.totient 9 = 6 by decide, show Nat.totient 10 = 4 by decide] at hh
    norm_num at hh
  · decide

private theorem odd_exponent_prime_eq_three {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (ha : 3 ≤ a) (hao : Odd a) (ht : IsTerm (p ^ a)) : p = 3 := by
  have hp3 : 3 ≤ p := by omega
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  let n := p ^ a + 1
  let P := p ^ (a - 1)
  have hpa : p ^ a = p * P := by
    rw [show a = a - 1 + 1 by omega, pow_succ']
  have hn : n = p * P + 1 := by dsimp [n]; rw [hpa]
  have hP : p ^ 2 ≤ P := Nat.pow_le_pow_right hp.one_le (by omega)
  have pn : p + 1 ∣ n := by
    simpa [n] using (show p + 1 ∣ p ^ a + 1 ^ a from Odd.nat_add_dvd_pow_add_pow p 1 hao)
  have hnt : P * (p - 1) = 2 * n.totient + 2 := by
    have h := ht.2
    rw [Nat.totient_prime_pow hp (by omega : 0 < a)] at h
    have h' : ((P * (p - 1) : ℕ) : ℚ) = 2 * (n.totient : ℚ) + 2 := by
      dsimp [P, n]
      linarith
    exact_mod_cast h'
  have hnt' : 2 * n.totient + (P + 3) = n := by
    have hb : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun i : ℕ => P * i) hb]
  obtain ⟨e, m, hmOdd, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have he : 0 < e := by
    by_contra! hn0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at hnm
    obtain ⟨j, hj⟩ := dvd_trans (show 2 ∣ p + 1 by omega) pn
    obtain ⟨l, hl⟩ := hmOdd
    omega
  have hφ : 2 * n.totient = 2 ^ e * m.totient := by
    rw [hnm, Nat.totient_mul (hmOdd.coprime_two_left.pow_left e),
      Nat.totient_prime_pow Nat.prime_two he]
    have hpe : 2 ^ e = 2 * 2 ^ (e - 1) := by
      nth_rw 1 [show e = e - 1 + 1 by omega]
      rw [pow_succ']
    rw [hpe]
    norm_num
    ring
  have hnMinus : 2 ^ e * m.totient + (P + 3) = 2 ^ e * m := by
    rw [← hφ, ← hnm]
    exact hnt'
  obtain ⟨t, s, hsOdd, hp1⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p + 1 ≠ 0)
  by_cases hs1 : s = 1
  · have hpN : p + 1 ∣ 2 * n.totient := by
      rw [hφ, hp1, hs1, mul_one]
      have ht_le : t ≤ e := by
        by_contra! hh
        have hsucc : 2 ^ (e + 1) ∣ n :=
          dvd_trans (Nat.pow_dvd_pow 2 (by omega : e + 1 ≤ t))
            (by simpa [hp1, hs1] using pn)
        rw [hnm, pow_succ'] at hsucc
        have hd2 : 2 ∣ m := by
          rw [show 2 * 2 ^ e = 2 ^ e * 2 by ring] at hsucc
          exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < (2 : ℕ)) _) hsucc
        exact hmOdd.not_two_dvd_nat hd2
      exact dvd_trans (Nat.pow_dvd_pow 2 ht_le) (dvd_mul_right _ _)
    have hd : p + 1 ∣ P + 3 := (Nat.dvd_add_iff_right hpN).mpr (hnt'.symm ▸ pn)
    have hc : (p : ZMod (p + 1)) = -1 := by
      have hz : ((p + 1 : ℕ) : ZMod (p + 1)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hpEv : Even (a - 1) := by
      obtain ⟨i, hi⟩ := hao
      exact ⟨i, by omega⟩
    have hd0 : ((P + 3 : ℕ) : ZMod (p + 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    dsimp [P] at hd0
    push_cast at hd0
    rw [hc, hpEv.neg_one_pow] at hd0
    have h4 : p + 1 ∣ 4 := (ZMod.natCast_eq_zero_iff 4 (p + 1)).mp (by linear_combination hd0)
    have hle := Nat.le_of_dvd (by decide : 0 < 4) h4
    omega
  · obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd hs1
    have hqOdd : Odd q := by
      by_contra! h
      exact hsOdd.not_two_dvd_nat (dvd_trans (Nat.not_odd_iff_even.mp h).two_dvd hqs)
    have hqn : q ∣ n := dvd_trans (hp1 ▸ dvd_mul_of_dvd_right hqs (2 ^ t)) pn
    have hqm : q ∣ m :=
      (hqOdd.coprime_two_left.pow_left e).symm.dvd_of_dvd_mul_left (hnm ▸ hqn)
    obtain ⟨r, hr⟩ := hqm
    have hφm : m.totient ≤ (q - 1) * r := hr ▸ totient_mul_prime_le hq r
    have hd : 2 ^ e * r ≤ P + 3 := by
      have heq : q - 1 + 1 = q := by have := hq.two_le; omega
      have htemp := Nat.mul_le_mul_left (2 ^ e) hφm
      conv_rhs at hnMinus => rw [hr]
      have hx := congrArg (fun i : ℕ => 2 ^ e * (i * r)) heq
      nlinarith
    have hql : 2 * q ≤ p + 1 := by
      have h2 : 2 ∣ p + 1 := by omega
      have hqc := hqOdd.coprime_two_left
      have hb := hqc.mul_dvd_of_dvd_of_dvd h2 (hp1 ▸ dvd_mul_of_dvd_right hqs (2 ^ t))
      exact Nat.le_of_dvd (by omega : 0 < p + 1) hb
    have hbound : n ≤ q * (P + 3) := by
      rw [hnm, hr, mul_left_comm]
      exact Nat.mul_le_mul_left q hd
    rw [hn] at hbound
    have hqp : q + 1 ≤ p := by omega
    nlinarith [Nat.mul_le_mul_right P hqp, Nat.mul_le_mul_right 3 hqp,
      Nat.mul_le_mul_right p hp3]

private theorem order_dvd_totient {m : ℕ} [NeZero m] (z inv : ZMod m)
    (H : z * inv = 1) : orderOf z ∣ m.totient := by
  let unit := Units.mkOfMulEqOne z inv H
  have E : orderOf z = orderOf unit := orderOf_units (y := unit)
  rw [E, ← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card

private theorem third_roots {h : ℕ} (hh : 0 < h) :
    3 ∣ (3 * h^2 + 3*h + 1).totient := by
  let m := 3 * h^2 + 3*h + 1
  let z := 3*h + 1
  have hm : 1 < m := by dsimp [m]; nlinarith
  have hz : z < m := by dsimp [m, z]; nlinarith
  have : NeZero m := ⟨by omega⟩
  have hn : (z : ZMod m) ≠ 1 := by
    intro E
    have H := congrArg ZMod.val E
    rw [ZMod.val_natCast_of_lt hz, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm] at H
    dsimp [z] at H
    omega
  have hnumeq : z ^ 2 + z + 1 = 3*m := by dsimp [z,m]; ring
  have hring : (z : ZMod m)^2 + (z : ZMod m) + 1 = 0 := by
    have C := congrArg (fun n : ℕ => (n : ZMod m)) hnumeq
    simpa using C
  have hpow : (z : ZMod m)^3 = 1 := by
    linear_combination ((z : ZMod m) - 1) * hring
  have H := order_dvd_totient (z : ZMod m) ((z : ZMod m)^2) (by rwa [← pow_succ'])
  have E : orderOf (z : ZMod m) = 3 := orderOf_eq_prime hpow hn
  rwa [E] at H

theorem three_dvd_totient_three_odd {r : ℕ} (hr : 0 < r) :
    3 ∣ (3 ^ (2*r + 1) + 1).totient := by
  obtain ⟨h,hh⟩ : Odd (3^r) := Odd.pow (by decide : Odd (3 : ℕ))
  have hs : 1 < 3 ^ r := one_lt_pow₀ (by decide) (by omega)
  have he : 3 ^ (2*r+1) + 1 = 4 * (3*h^2+3*h+1) := by
    rw [pow_succ, Nat.mul_comm 2 r, pow_mul, hh]; ring
  rw [he]
  exact (third_roots (h := h) (by omega)).trans (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))

theorem four_dvd_totient_square_add_one {x : ℕ} (hx : 1 < x) :
    4 ∣ (x^2 + 1).totient := by
  let m := x^2 + 1
  have hm : 2 < m := by dsimp [m]; nlinarith
  have : Fact (2 < m) := ⟨hm⟩
  have : NeZero m := ⟨by omega⟩
  have hsq : (x : ZMod m)^2 = -1 := by
    have H : ((x^2+1 : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
    push_cast at H
    linear_combination H
  have hneg : (x : ZMod m)^2 ≠ 1 := by rw [hsq]; exact ZMod.neg_one_ne_one
  have hfour : (x : ZMod m)^4 = 1 := by
    calc
      _ = ((x : ZMod m)^2)^2 := by ring
      _ = 1 := by rw [hsq]; norm_num
  have ord : orderOf (x : ZMod m) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using hneg) (by simpa using hfour)
  have D := order_dvd_totient (x : ZMod m) ((x : ZMod m)^3) (by rwa [← pow_succ'])
  rwa [ord] at D

theorem exclude_three_odd {r : ℕ} (hr : 0 < r)
    (E : (3 ^ (2*r+1)).totient = 2 * (3 ^ (2*r+1) + 1).totient + 2) : False := by
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)] at E
  obtain ⟨s,hs⟩ := three_dvd_totient_three_odd hr
  have H : 3 ∣ 3^(2*r) := dvd_pow_self 3 (by omega)
  omega

theorem exclude_three_mod_eight {p r : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (E : (p ^ (2*r+2)).totient = 2 * (p ^ (2*r+2) + 1).totient + 2) : False := by
  have hx : 1 < p^(r+1) := one_lt_pow₀ hp.one_lt (by omega)
  have he : p ^ (2*r+2)+1 = (p^(r+1))^2+1 := by rw [←pow_mul]; congr 2; omega
  have Hfour := four_dvd_totient_square_add_one hx
  rw [← he] at Hfour
  have Ep : p ^ (2*r+1) ≡ 3 [MOD 8] := by
    have H2 : p ^ 2 ≡ 1 [MOD 8] := by
      change p ^ 2 % 8 = 1
      rw [Nat.pow_mod, hp8]
    calc
      _ = (p ^ 2) ^ r * p := by ring
      _ ≡ 1 ^ r * 3 [MOD 8] := (H2.pow r).mul (show p ≡ 3 [MOD 8] by simpa [Nat.ModEq] using hp8)
      _ = _ := by simp
  have Et : p - 1 ≡ 2 [MOD 8] := by change (p-1)%8=2; omega
  have prod := Ep.mul Et
  change (p ^ (2*r+1) * (p-1)) % 8 = 6 at prod
  rw [show 2*r+2 = (2*r+1)+1 by omega, Nat.totient_prime_pow_succ hp] at E
  change p^(2*r+1)*(p-1) = 2*(p^(2*r+2)+1).totient+2 at E
  omega

private theorem term_eq {k : ℕ} (ht : OMA.S_oeis_a376338.IsTerm k) :
    k.totient = 2 * (k+1).totient + 2 := by
  have E := ht.2
  have F : (k.totient : ℚ) = 2 * ((k + 1).totient : ℚ) + 2 := by linarith
  exact_mod_cast F

private theorem small_cases :
    (∀ a : ℕ, 3 ≤ a → Odd a → ¬ IsTerm (3^a)) ∧
    (∀ p a : ℕ, p.Prime → p%8=3 → 3 ≤ a → Even a → ¬ IsTerm (p^a)) := by
  constructor
  · intro a ha hodd ht
    obtain ⟨r, hr⟩ := hodd
    have hh : a = 2*r+1 := by omega
    rw [hh] at ht
    exact exclude_three_odd (r := r) (by omega) (term_eq ht)
  · intro p a hp hp8 ha heven ht
    obtain ⟨t, h⟩ := heven
    cases t with
    | zero => omega
    | succ r =>
      have hh : a = 2*r+2 := by omega
      rw [hh] at ht
      exact exclude_three_mod_eight hp hp8 (term_eq ht)

theorem no_square_block {p P m q : ℕ} (hp : 7 ≤ p) (hodd : Odd p)
    (hq : 2 * q = p ^ 2 + 1) (hqm : q ∣ m) (hP : p + 1 ∣ P + 1)
    (ht : P * (p - 1) = 2 * m.totient + 2)
    (hlarge : ∀ r : ℕ, r.Prime → r ∣ m → p < r) : False := by
  have hp_sq : 49 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have hq_pos : 0 < q := by omega
  have hq_prime : q.Prime := by
    by_contra hn
    have hr := Nat.minFac_prime (show q ≠ 1 by omega)
    have hrp := hlarge q.minFac hr ((Nat.minFac_dvd q).trans hqm)
    have hrq := Nat.minFac_sq_le_self hq_pos hn
    have hple : p ^ 2 ≤ q.minFac ^ 2 := Nat.pow_le_pow_left hrp.le 2
    omega
  obtain ⟨u, hu⟩ := hodd
  have hsub : q - 1 + 1 = q := by omega
  have hpd : p + 1 ∣ q - 1 := by
    refine ⟨u, ?_⟩
    nlinarith only [hq, hu, hsub, congrArg ((p + 1) * ·) hu]
  have hφ : q - 1 ∣ m.totient := by
    rw [← Nat.totient_prime hq_prime]
    exact Nat.totient_dvd_of_dvd hqm
  have hdouble : 2 * (p + 1) ∣ 2 * m.totient :=
    Nat.mul_dvd_mul (dvd_refl 2) (hpd.trans hφ)
  have htwo : 2 ∣ p - 1 := ⟨u, by omega⟩
  have hproduct : 2 * (p + 1) ∣ (P + 1) * (p - 1) := by
    rw [Nat.mul_comm (P + 1)]
    exact Nat.mul_dvd_mul htwo hP
  have heq : (P + 1) * (p - 1) = 2 * m.totient + (p + 1) := by
    rw [Nat.add_mul, Nat.one_mul, ht]
    omega
  have hbad : 2 * (p + 1) ∣ p + 1 := (Nat.dvd_add_iff_right hdouble).2 (heq ▸ hproduct)
  have := Nat.le_of_dvd (Nat.succ_pos p) hbad
  omega


theorem large_factor {p P m q : ℕ} (hp : 7 ≤ p) (hb : p^2 ≤ P)
    (hm : 2*m = p*P+1) (ht : P*(p-1) = 2*m.totient+2)
    (hq : q.Prime) (hd : q ∣ m) : p < q := by
  obtain ⟨r,rfl⟩ := hd
  have le := totient_mul_prime_le hq r
  have hq1 : q-1+1 = q := by have := hq.two_le; omega
  have hp1 : p-1+1 = p := by omega
  have hr : 2*r ≤ P+3 := by
    nlinarith only [le,hm,ht,congrArg (fun x => x*r) hq1,congrArg (fun x => P*x) hp1]
  have hge : p ≤ q := by
    by_contra! h
    nlinarith only [hm,hb,Nat.mul_le_mul_left q hr, Nat.mul_le_mul_right (P+3) (show q+1 ≤ p from h), Nat.mul_le_mul_left p hp]
  by_contra! h
  have he : p = q := by omega
  subst q
  have div : p ∣ p*P+1 := hm ▸ (dvd_mul_of_dvd_right (dvd_mul_right p r) 2)
  have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right (dvd_mul_right p P)).mp div)
  omega

theorem square_free {p P m : ℕ} (hp : p%8 = 7) (hb : p^2 ≤ P)
    (hm : 2*m = p*P+1) (ht : P*(p-1) = 2*m.totient+2) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q pr hd
  have hq := pr
  have div : q ∣ m := (dvd_mul_right q q).trans hd
  have big := large_factor (by omega : 7 ≤ p) hb hm ht hq div
  have hφ : q ∣ m.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_mul_of_prime_of_dvd hq dvd_rfl]
    exact dvd_mul_right _ _
  have hsub : p-1+1 = p := by omega
  have ident : 2*m*(p-1) = 2*m.totient*p + (3*p-1) := by
    nlinarith only [congrArg (fun x => x*(p-1)) hm,congrArg (fun x => x*p) ht,
      hsub,show 3*p-1+1=3*p by omega]
  have dq : q ∣ 3*p-1 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hφ 2) p)).mp
    rw [← ident]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div 2) _
  have co : Nat.Coprime 4 q := (hq.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 4) h; omega)).symm
  have := Nat.le_of_dvd (by omega : 0 < 3*p-1)
    (co.mul_dvd_of_dvd_of_dvd (by omega) dq)
  omega

theorem odd_step {p a m b d e : ℕ} (hp : p%8=7) (ha : 3 ≤ a)
    (hm : 2*m=p^a+1) (ht : p^(a-1)*(p-1)=2*m.totient+2)
    (hs : Squarefree m) (hb : 0 < b) (hd : 1 < d) (od : Odd d)
    (oe : Odd e) (he : a=b*d*e) :
    2 ≤ ((p^(b*d)+1)/(p^b+1)).primeFactors.card := by
  let Q := (p^(b*d)+1)/(p^b+1)
  have step : p^b+1 ∣ p^(b*d)+1 := by
    rw [pow_mul]
    simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (p^b) 1
  have mul : (p^b+1)*Q = p^(b*d)+1 := Nat.mul_div_cancel' step
  have next : p^(b*d)+1 ∣ p^a+1 := by
    rw [he, pow_mul p (b*d)]
    simpa only [one_pow] using oe.nat_add_dvd_pow_add_pow (p^(b*d)) 1
  have two : 2 ∣ p^b+1 := by
    have h := Nat.odd_iff.mp (show Odd (p^b) from (Nat.odd_iff.mpr (by omega : p%2=1)).pow)
    omega
  have qd : Q ∣ m := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hm]
    apply dvd_trans _ next
    rw [← mul]
    exact Nat.mul_dvd_mul two (dvd_refl Q)
  have qbig : 2 ≤ Q := by
    have hpow := Nat.pow_lt_pow_right (by omega : 1 < p) (show b < b*d by nlinarith)
    by_contra! h
    have := Nat.mul_le_mul_left (p^b+1) (show Q ≤ 1 by omega)
    rw [mul, mul_one] at this
    omega
  apply Finset.one_lt_card_iff_nontrivial.mpr
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le qbig).mp
  intro hpp
  have pr := (Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨hs.squarefree_of_dvd qd,hpp⟩)
  have hmod : p ∣ Q-1 := by
    have h1 : p ∣ p^b*Q := dvd_mul_of_dvd_left (dvd_pow_self _ hb.ne') _
    have h2 : p ∣ p^(b*d) := dvd_pow_self _ (by positivity)
    have h3 : p^b*Q+(Q-1) = p^(b*d) := by rw [add_mul,one_mul] at mul; omega
    exact (Nat.dvd_add_right h1).mp (h3.symm ▸ h2)
  have hφ := Nat.totient_dvd_of_dvd qd
  rw [Nat.totient_prime pr] at hφ
  have h1 : p ∣ 2*m.totient := dvd_mul_of_dvd_right (hmod.trans hφ) _
  have h2 : p ∣ p^(a-1)*(p-1) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  rw [ht] at h2
  have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right h1).mp h2)
  omega

theorem structural :
  ∀ p a m : ℕ, p % 8 = 7 → 3 ≤ a → Even a → 2*m = p^a+1 →
    p^(a-1)*(p-1) = 2*m.totient+2 →
    4 ∣ a ∧ Squarefree m ∧
    ∀ b d e : ℕ, 0 < b → 1 < d → Odd d → Odd e → a = b*d*e →
      2 ≤ ((p^(b*d)+1)/(p^b+1)).primeFactors.card := by
  intro p a m hp ha hev hm ht
  have hp7 : 7 ≤ p := by omega
  have he := Nat.even_iff.mp hev
  have hb : p^2 ≤ p^(a-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm' : 2*m = p*p^(a-1)+1 := by rw [← pow_succ', Nat.sub_add_cancel (by omega),hm]
  have hs := square_free hp hb hm' ht
  refine ⟨?_,hs,fun b d e => odd_step hp ha hm ht hs⟩
  by_contra h4
  have hak : a = 2 * (a/2) := by omega
  have hk : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have hmod : p^2 % 4 = 1 := by rw [Nat.pow_mod,show p%4=3 by omega]
  let q := (p^2+1)/2
  have hq : 2*q=p^2+1 := by unfold q; omega
  have hqm : q ∣ m := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hq,hm]
    conv_rhs => rw [hak,pow_mul]
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (p^2) 1
  have hplus : p+1 ∣ p^(a-1)+1 := by
    have hoa : Odd (a-1) := Nat.odd_iff.mpr (by omega)
    simpa only [one_pow] using hoa.nat_add_dvd_pow_add_pow p 1
  exact no_square_block hp7 (Nat.odd_iff.mpr (by omega)) hq hqm hplus ht
    (fun r pr dv => large_factor hp7 hb hm' ht pr dv)



/-- An order with an r-part that first appears at level j+1. -/
lemma jumps {q r j : ℕ} (hq : q.Prime) (hr : r.Prime) (x : ZMod q)
    (h : x^(r^j) ≠ 1) (h' : x^(r^(j+1)) = 1) : r^(j+1) ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have nz : x ≠ 0 := by
    intro z
    rw [z, zero_pow (by have := hr.pos; positivity)] at h'
    exact zero_ne_one h'
  rw [← orderOf_eq_prime_pow h h']
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

lemma negpow {q p b : ℕ} (hd : q ∣ p^b+1) : (p : ZMod q)^b = -1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

lemma neg_ne {q : ℕ} (hq : 2 < q) : (-1 : ZMod q) ≠ 1 := by
  intro h
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination -h)
  exact hq.not_ge (Nat.le_of_dvd (by decide) hd)

lemma dyadic {p a q t : ℕ} (hq : q.Prime) (hbig : 2 < q)
    (hd : q ∣ p^a+1) (ht : 2^t ∣ a) : 2^(t+1) ∣ q-1 := by
  obtain ⟨u,hu⟩ := ht
  have h : ((p : ZMod q)^u)^(2^t) = -1 := by
    rw [← pow_mul, mul_comm u, ← hu]
    exact negpow hd
  apply jumps hq Nat.prime_two ((p : ZMod q)^u) (by rw [h]; exact neg_ne hbig)
  rw [pow_succ, pow_mul, h]
  ring

lemma layer_order {p b q r k : ℕ} (hq : q.Prime) (hbig : 2 < q) (hr : r.Prime)
    (hd : q ∣ p^(b*r)+1) (old : ¬q ∣ p^b+1) (hk : r^k ∣ b) :
    r^(k+1) ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u,hu⟩ := hk
  have h : ((p : ZMod q)^(2*u))^(r^k) = ((p : ZMod q)^b)^2 := by
    rw [← pow_mul, ← pow_mul, hu, show 2*u*r^k = r^k*u*2 by ring]
  apply jumps hq hr ((p : ZMod q)^(2*u))
  · rw [h]
    intro he
    rcases sq_eq_one_iff.mp he with he | he
    · have hn := negpow hd
      rw [pow_mul, he, one_pow] at hn
      exact neg_ne hbig hn.symm
    · exact old ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [he]; ring))
  · rw [pow_succ, pow_mul, h, ← pow_mul, mul_comm 2, pow_mul, ← pow_mul (p : ZMod q) b r,
      negpow hd]
    ring

lemma contribution {n D j : ℕ} (hs : Squarefree n) (hc : j ≤ n.primeFactors.card)
    (h : ∀ q ∈ n.primeFactors, D ∣ q-1) : D^j ∣ n.totient := by
  have hn := hs.ne_zero
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hn),one_mul]
  apply (pow_dvd_pow D hc).trans
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ h

lemma initial_pair {p a b m n : ℕ} (hp : 7 ≤ p) (hb : 0 < b)
    (hn : 2*n=p^b+1) (hd : n ∣ m) (hs : Squarefree m)
    (ht : p^(a-1)*(p-1) = 2*m.totient+2) :
    2 ≤ n.primeFactors.card := by
  have hn' : 2 ≤ n := by have := Nat.le_self_pow hb.ne' p; omega
  apply one_lt_card_iff_nontrivial.mpr
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn').mp
  intro pp
  have prime := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs.squarefree_of_dvd hd,pp⟩
  have dv := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime prime] at dv
  have d₁ : p-1 ∣ 2*m.totient := by
    apply dvd_trans _ (Nat.mul_dvd_mul_left 2 dv)
    rw [show 2*(n-1)=p^b-1 by omega]
    exact Nat.sub_dvd_pow_sub_pow p 1 b |>.trans (by simp)
  have d₂ : p-1 ∣ 2*m.totient+2 := ht ▸ dvd_mul_left _ _
  have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right d₁).mp d₂)
  omega

/-- A chain of k successive r-steps. The two divisibilities are
kept separate so no information on the odd part of q-1 is required. -/
lemma tower {p a m t r : ℕ} (hp : p%8=7) (ha : 3 ≤ a)
    (hm : 2*m=p^a+1) (ht : p^(a-1)*(p-1)=2*m.totient+2)
    (hs : Squarefree m) (hr : r.Prime) (hr' : Odd r) (hdy : 2^t ∣ a)
    (k b e n : ℕ) (hb : 0 < b) (he : Odd e) (hab : a=b*e)
    (hn : 2*n=p^b+1) (hdiv : r^k ∣ b) :
    (2^(t+1))^(2*(k+1)) ∣ n.totient ∧ r^(k*(k+1)) ∣ n.totient := by
  have big : ∀ q : ℕ, q.Prime → q ∣ m → 2 < q := by
    intro q hq hd
    have hh : 2*m = p*p^(a-1)+1 := by rw [← pow_succ', Nat.sub_add_cancel (by omega),hm]
    have hl := large_factor (p:=p) (by omega) (Nat.pow_le_pow_right (by omega : 0 < p)
      (by omega : 2 ≤ a-1)) hh ht hq hd
    omega
  have dy (v : ℕ) (hv : v ∣ m) (q : ℕ) (hq : q ∈ v.primeFactors) : 2^(t+1) ∣ q-1 := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have d := dv.trans hv
    exact dyadic pr (big q pr d) (hm ▸ d.trans (dvd_mul_left m 2)) hdy
  induction k generalizing b e n with
  | zero =>
    have nd : n ∣ m := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [hn,hm,hab,pow_mul]
      simpa only [one_pow] using he.nat_add_dvd_pow_add_pow (p^b) 1
    refine ⟨contribution (hs.squarefree_of_dvd nd)
      (initial_pair (by omega) hb hn nd hs ht) (dy n nd),by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := hdiv
    let c := r^k*u
    have bc : b=c*r := by rw [hu,pow_succ]; unfold c; ring
    have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at bc; omega)
    have eq : a=c*r*e := by rw [← bc,hab]
    let v := (p^c+1)/2
    have hv : 2*v=p^c+1 := by
      have h := Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega : p%2=1)).pow (n:=c))
      unfold v
      omega
    let Q := (p^(c*r)+1)/(p^c+1)
    have hQ : (p^c+1)*Q = p^(c*r)+1 := by
      apply Nat.mul_div_cancel'
      rw [pow_mul p c r]
      simpa only [one_pow] using hr'.nat_add_dvd_pow_add_pow (p^c) 1
    have vn : v*Q=n := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [← mul_assoc,hv,hQ,hn,bc]
    have nd : n ∣ m := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [hn,hm,hab,pow_mul]
      simpa only [one_pow] using he.nat_add_dvd_pow_add_pow (p^b) 1
    have sf : Squarefree (v*Q) := vn.symm ▸ hs.squarefree_of_dvd nd
    have cop := Nat.coprime_of_squarefree_mul sf
    have qm : Q ∣ m := dvd_trans (show Q ∣ n from vn ▸ dvd_mul_left Q v) nd
    have many : 2 ≤ Q.primeFactors.card := odd_step hp ha hm ht hs hc hr.one_lt hr' he eq
    have oddpart (q : ℕ) (hq : q ∈ Q.primeFactors) : r^(k+1) ∣ q-1 := by
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
      have gt := big q pr (dv.trans qm)
      apply layer_order pr gt hr (hQ ▸ dvd_mul_of_dvd_right dv (p^c+1)) _ (dvd_mul_right _ u)
      rw [← hv]
      intro hz
      have qv := (pr.dvd_mul.mp hz).resolve_left (fun dd => gt.not_ge (Nat.le_of_dvd (by decide) dd))
      exact (pr.coprime_iff_not_dvd.mp (cop.of_dvd_left qv)) dv
    obtain ⟨i,j⟩ := ih c (r*e) v hc (hr'.mul he) (by rw [← mul_assoc,← eq]) hv
      (dvd_mul_right _ u)
    have hsf := hs.squarefree_of_dvd qm
    rw [← vn,Nat.totient_mul cop]
    constructor
    · rw [show 2*(k+1+1)=2*(k+1)+2 by omega,pow_add]
      exact Nat.mul_dvd_mul i (contribution hsf many (dy Q qm))
    · rw [show (k+1)*(k+1+1)=k*(k+1)+(k+1)*2 by ring,pow_add,pow_mul r (k+1) 2]
      exact Nat.mul_dvd_mul j (contribution hsf many oddpart)

lemma three_factors (p P m : ℕ) (hp : 7 ≤ p) (hb : p^3 ≤ P) (hm : 2*m=p*P+1)
    (hs : Squarefree m) (ht : P*(p-1)=2*m.totient+2)
    (large : ∀ q ∈ m.primeFactors, p < q) : 3 ≤ m.primeFactors.card := by
  have prod := Nat.prod_primeFactors_of_squarefree hs
  have ph := Nat.totient_eq_div_primeFactors_mul m
  rw [prod, Nat.div_self (by omega : 0 < m), one_mul] at ph
  have rel : 2*m = 2*m.totient+P+3 := by
    nlinarith only [ht,hm,congrArg (fun v : ℕ => P*v) (show p-1+1=p by omega)]
  have cube : 7*p^2 ≤ P := by nlinarith only [hb,Nat.mul_le_mul_right (p^2) hp]
  have sq : 49 ≤ p^2 := Nat.pow_le_pow_left hp 2
  have bp : 343 ≤ P := by omega
  by_contra ne
  rcases (show m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 by omega) with h|h|h
  · rw [Finset.card_eq_zero.mp h,prod_empty] at prod
    omega
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
    rw [hx,prod_singleton] at prod ph
    omega
  · obtain ⟨x,y,ne,hxy⟩ := Finset.card_eq_two.mp h
    have hx := large x (by simp [hxy])
    have hy := large y (by simp [hxy])
    rw [hxy, prod_insert (by simp [ne]),prod_singleton] at prod ph
    have sum : P+5 = 2*(x+y) := by
      nlinarith only [rel,prod,ph,congrArg (fun v : ℕ => v*(y-1)) (show x-1+1=x by omega),
        congrArg (fun v : ℕ => x*v) (show y-1+1=y by omega),show y-1+1=y by omega]
    have low : (p+1)*(x+y) ≤ x*y+(p+1)^2 := by
      have h := Nat.mul_le_mul_right (y-(p+1)) (show p+1 ≤ x by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at h
      have h1 := Nat.mul_le_mul_left (p+1) (show p+1 ≤ y by omega)
      have h2 := Nat.mul_le_mul_left x (show p+1 ≤ y by omega)
      rw [Nat.mul_add, pow_two, mul_comm (p+1) x]
      omega
    nlinarith only [prod,hm,sum,cube,sq,hp,low,congrArg (fun v : ℕ => p*v) sum]


lemma lift_two {p a m j : ℕ} (hp : p%8=7) (ha : 3 ≤ a) (he : Even a)
    (ht : p^(a-1)*(p-1)=2*m.totient+2) (hd : 2^j ∣ m.totient) :
    2^(j+1) ∣ p+1 := by
  have odd : Odd (a-1) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp he; omega)
  have dv : p+1 ∣ p^(a-1)+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow p 1
  obtain ⟨u,hu⟩ := dv
  have hh : 2*m.totient + (p+1) = (p+1)*(u*(p-1)) := by
    rw [← mul_assoc,← hu,add_mul,ht,one_mul]
    omega
  have pos : 1 ≤ u*(p-1) := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hh; omega)
  have eq : 2*m.totient = (p+1)*(u*(p-1)-1) := by
    rw [Nat.mul_sub, mul_one, ← hh, Nat.add_sub_cancel]
  have hodd : Odd (u*(p-1)-1) := by
    have ev : Even (u*(p-1)) := Even.mul_left (Nat.even_iff.mpr (by omega)) u
    rw [Nat.odd_iff]
    have := Nat.even_iff.mp ev
    omega
  apply (hodd.coprime_two_left.pow_left (j+1)).dvd_of_dvd_mul_right
  rw [← eq,pow_succ']
  exact Nat.mul_dvd_mul_left 2 hd

lemma mod_three {p a m : ℕ} (hp : p.Prime) (hl : 7 ≤ p)
    (hm : 2*m=p^a+1) (hs : Squarefree m)
    (ht : p^(a-1)*(p-1)=2*m.totient+2) : 3 ∣ p+1 := by
  have np : ¬3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h|h <;> omega
  by_contra hn
  have pa : p ≡ 1 [MOD 3] := by change p%3=1; omega
  have pa1 : 3 ∣ p-1 := by omega
  have phi : 3 ∣ 2*m.totient+2 := ht ▸ dvd_mul_of_dvd_right pa1 _
  have ms : ¬3 ∣ m := by
    have h : p^a%3=1 := by simpa [Nat.ModEq] using pa.pow a
    omega
  have ph : m.totient ≡ 1 [MOD 3] := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),one_mul]
    suffices ∀ s : Finset ℕ, s ⊆ m.primeFactors → (∏ q ∈ s, (q-1)) ≡ 1 [MOD 3] from
      this _ (Subset.refl _)
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert q s h ih =>
      intro sub
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (sub (mem_insert_self q s))
      have no : ¬3 ∣ q := fun h => ms (h.trans dv)
      have no' : ¬3 ∣ q-1 := by
        have := Nat.totient_dvd_of_dvd dv
        rw [Nat.totient_prime pr] at this
        intro dd
        have h3 := dd.trans this
        omega
      have u : q-1 ≡ 1 [MOD 3] := by change (q-1)%3=1; omega
      rw [prod_insert h]
      simpa using u.mul (ih ((subset_insert q s).trans sub))
  change m.totient%3=1 at ph
  omega

lemma lift_three {p a m j : ℕ} (hp : 7 ≤ p) (ha : 3 ≤ a) (h6 : 6 ∣ a)
    (h3 : 3 ∣ p+1) (ht : p^(a-1)*(p-1)=2*m.totient+2)
    (hd : 3^j ∣ m.totient) : 3^j ∣ p+1 := by
  obtain ⟨b,hb⟩ := h6
  let x := p^(2*b)
  have e : p^a = x^3 := by unfold x; rw [← pow_mul, hb, show 2*b*3=6*b by ring]
  have d : p+1 ∣ x-1 := by
    have z : p^2 ≡ 1 [MOD p+1] := by
      symm
      apply (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ p^2)).mpr
      refine ⟨p-1, Nat.sub_eq_of_eq_add ?_⟩
      have h := Nat.sub_add_cancel (by omega : 1 ≤ p)
      nlinarith [congrArg (fun u : ℕ => p*u) h]
    have h : 1 ≤ x := Nat.one_le_pow _ p (by omega)
    apply (Nat.modEq_iff_dvd' h).mp
    unfold x
    rw [pow_mul]
    simpa using (z.pow b).symm
  have hx : 0 < x := by unfold x; positivity
  have hx3 := h3.trans d
  have dx : 3 ∣ x^2+x+1 := by
    have xx : x ≡ 1 [MOD 3] := by change x%3=1; omega
    have zz : x^2%3=1 := by simpa [Nat.ModEq] using xx.pow 2
    omega
  have dv : 3*(p+1) ∣ p^a-1 := by
    rw [e,show x^3-1 = (x^2+x+1)*(x-1) by
      apply Nat.sub_eq_of_eq_add
      have hh : x-1+1=x := by omega
      have hz := congrArg (fun u : ℕ => (x^2+x+1)*u) hh
      nlinarith]
    exact Nat.mul_dvd_mul dx d
  have rel : (p^a-1)*(p-1) = 2*p*m.totient+(p+1) := by
    have h1 : p^a=p*p^(a-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [Nat.sub_mul,one_mul,h1,mul_assoc,ht]
    apply Nat.sub_eq_of_eq_add
    have hh : p-1+1=p := by omega
    nlinarith
  obtain ⟨u,hu⟩ := (rel ▸ dvd_mul_of_dvd_left dv (p-1) :
    3*(p+1) ∣ 2*p*m.totient+(p+1))
  have pos : 0 < 3*u := by
    by_contra! le
    have : u=0 := by omega
    rw [this,mul_zero] at hu
    omega
  have mul : (p+1)*(3*u-1)=2*p*m.totient := by
    rw [Nat.mul_sub,mul_one,show (p+1)*(3*u)=3*(p+1)*u by ring,← hu,Nat.add_sub_cancel]
  have cop := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ 3*u-1 by omega)
  exact (cop.pow_left j).dvd_of_dvd_mul_right (mul.symm ▸ dvd_mul_of_dvd_right hd (2*p))


theorem reduce_at (p : ℕ)
    (pure : ∀ t : ℕ, p.Prime → 2 ≤ t → 3 ∣ p+1 → 2^(3*(t+1)+1) ∣ p+1 →
    Squarefree ((p^(2^t)+1)/2) →
    p^(2^t-1)*(p-1) ≠ 2*((p^(2^t)+1)/2).totient+2)
    (mixed : ∀ t d : ℕ, p.Prime → 2 ≤ t → Odd d → 1 < d → 3 ∣ p+1 →
    let a := 2^t*d
    let m := (p^a+1)/2
    Squarefree m →
    (∀ r k : ℕ, r.Prime → 0 < k → r^k ∣ d →
      2^(2*(k+1)*(t+1)+1) ∣ p+1 ∧ r^(k*(k+1)) ∣ m.totient ∧
      (r=3 → 3^(k*(k+1)) ∣ p+1)) →
    p^(a-1)*(p-1) ≠ 2*m.totient+2)
    (a : ℕ) (hp : p.Prime) (hp4 : p%4=3) (ha : 2 ≤ a)
    (h : (p^a+1).totient + 1 = p^(a-1)*((p-1)/2)) : p^a = 49 := by
  have eq : p^(a-1)*(p-1)=2*(p^a+1).totient+2 := by
    have hh : p-1=2*((p-1)/2) := by omega
    conv_lhs => rw [hh,mul_left_comm]
    omega
  have term : IsTerm (p^a) := by
    refine ⟨Nat.one_le_pow _ p hp.pos, ?_⟩
    rw [Nat.totient_prime_pow hp (by omega),eq]
    push_cast
    ring
  by_cases h2 : a=2
  · subst a
    exact square_case hp hp4 term
  have h3 : 3 ≤ a := by omega
  exfalso
  have hev : Even a := by
    by_contra hn
    have odd := Nat.not_even_iff_odd.mp hn
    have := odd_exponent_prime_eq_three hp hp4 h3 odd term
    subst p
    exact small_cases.1 a h3 odd term
  have h7 : p%8=7 := by
    by_contra hn
    exact small_cases.2 p a hp (by omega) h3 hev term
  let m := (p^a+1)/2
  have mod4 : p^a ≡ 1 [MOD 4] := by
    obtain ⟨v,hv⟩ := hev
    have sq : p^2 ≡ 1 [MOD 4] := by change p^2%4=1; rw [Nat.pow_mod,hp4]
    rw [show a=2*v by omega,pow_mul]
    simpa using sq.pow v
  change p^a%4=1 at mod4
  have hm : 2*m=p^a+1 := by unfold m; omega
  have hmO : Odd m := Nat.odd_iff.mpr (by omega)
  have ht : p^(a-1)*(p-1)=2*m.totient+2 := by
    rw [eq, ← hm,Nat.totient_two_mul_of_odd hmO]
  obtain ⟨h4,hs,_⟩ := structural p a m h7 h3 hev hm ht
  have plus := mod_three hp (by omega) hm hs ht
  obtain ⟨t,d,od,ad⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a ≠ 0)
  have t2 : 2 ≤ t := by
    by_contra! hlt
    have := Nat.odd_iff.mp od
    interval_cases t <;> norm_num at ad <;> omega
  have td : 2^t ∣ a := ⟨d,ad⟩
  by_cases d1 : d=1
  · have ap : a=2^t := by simpa [d1] using ad
    have hp7 : 7 ≤ p := by omega
    have hm' : 2*m=p*p^(a-1)+1 := by rw [← pow_succ', Nat.sub_add_cancel (by omega),hm]
    have large (q : ℕ) (hq : q ∈ m.primeFactors) : p < q :=
      large_factor hp7 (Nat.pow_le_pow_right hp.pos (by omega)) hm' ht
        (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
    have count := three_factors p _ m hp7 (Nat.pow_le_pow_right hp.pos
      (show 3 ≤ a-1 by omega)) hm' hs ht large
    have dh : 2^(3*(t+1)+1) ∣ p+1 := by
      apply lift_two h7 h3 hev ht
      rw [mul_comm 3, pow_mul]
      apply contribution hs count
      intro q hq
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
      exact dyadic pr (lt_trans (by omega : 2 < p) (large q hq))
        (hm ▸ dv.trans (dvd_mul_left m 2)) td
    apply pure t hp t2 plus dh
    · rw [← ap]
      exact hs
    · rw [← ap]
      exact ht
  · have dgt : 1 < d := by have := Nat.odd_iff.mp od; omega
    have req (r k : ℕ) (hr : r.Prime) (hk : 0 < k) (hkd : r^k ∣ d) :
        2^(2*(k+1)*(t+1)+1) ∣ p+1 ∧ r^(k*(k+1)) ∣ m.totient ∧
        (r=3 → 3^(k*(k+1)) ∣ p+1) := by
      have kz := hk.ne'
      have ro : Odd r := hr.odd_of_ne_two (by
        intro he
        subst r
        exact od.not_two_dvd_nat ((dvd_pow_self _ kz).trans hkd))
      obtain ⟨dy,odd⟩ := tower h7 h3 hm ht hs hr ro td k a 1 m (by omega) (by decide)
        (by simp) hm (ad ▸ dvd_mul_of_dvd_right hkd _)
      refine ⟨lift_two h7 h3 hev ht ?_,odd,?_⟩
      · rw [mul_comm (2*(k+1)),pow_mul]
        exact dy
      · intro r3
        subst r
        have d3 : 3 ∣ d := (dvd_pow_self _ kz).trans hkd
        have a3 : 3 ∣ a := ad ▸ dvd_mul_of_dvd_right d3 _
        exact lift_three (by omega) h3 (by omega) plus ht odd
    have result := mixed t d hp t2 od dgt plus
    rw [← ad] at result
    exact result hs req ht

lemma no_high {p : ℕ} (hp : p.Prime) (hb : p ≤ 52222)
    (h3 : 3 ∣ p+1) (hd : 8192 ∣ p+1) : False := by
  have : p=24575 ∨ p=49151 := by omega
  rcases this with rfl|rfl <;> norm_num at hp

lemma quartic_witness {p : ℕ} (hp : p.Prime) (hp8 : p%8=7)
    (ht : p^3*(p-1)=2*((p^4+1)/2).totient+2)
    (q : ℕ) (pr : q.Prime) (dv : q ∣ (p^4+1)/2)
    (bad : q ≤ p ∨ ¬q-1 ∣ p^3*(p-1)-2) : False := by
  have h4 : p^4%4=1 := by rw [Nat.pow_mod,show p%4=3 by omega]
  rcases bad with h | h
  · exact h.not_gt (large_factor (by omega : 7 ≤ p)
      (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3))
      (by rw [← pow_succ',show 3+1=4 by rfl]; omega) ht pr dv)
  · have d := Nat.totient_dvd_of_dvd dv
    rw [Nat.totient_prime pr] at d
    rw [ht,Nat.add_sub_cancel] at h
    exact h (dvd_mul_of_dvd_right d _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma no_quartic {p : ℕ} (hp : p.Prime) (hb : p ≤ 52222)
    (h3 : 3 ∣ p+1) (hd : 1024 ∣ p+1) :
    p^3*(p-1) ≠ 2*((p^4+1)/2).totient+2 := by
  intro ht
  have rule := quartic_witness hp (by omega) ht
  have cases : p=6143 ∨ p=15359 ∨ p=21503 ∨ p=27647 ∨ p=33791 := by
    obtain ⟨j,hj⟩ : 3072 ∣ p+1 := by omega
    have lo : 1 ≤ j := by omega
    have hi : j ≤ 16 := by omega
    interval_cases j <;> have eq : p = _ := Nat.eq_sub_of_add_eq hj <;>
      rw [eq] at hp ⊢ <;> norm_num at hp
    all_goals norm_num
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · apply rule 996601 <;> norm_num
  · apply rule 17 <;> norm_num
  · apply rule 17 <;> norm_num
  · apply rule 437473 <;> norm_num
  · apply rule 1049 <;> norm_num

/-- No exponent cutoff in this finite-base result. -/
theorem small_base (p a : ℕ) (hp : p.Prime) (hp4 : p%4=3) (ha : 2 ≤ a)
    (h : (p^a+1).totient + 1 = p^(a-1)*((p-1)/2)) (hb : p ≤ 52222) :
    p^a = 49 := by
  refine reduce_at p ?_ ?_ a hp hp4 ha h
  · intro t _ ht h3 hd _ eq
    by_cases h2 : t=2
    · subst t
      exact no_quartic hp hb h3 hd eq
    exact no_high hp hb h3 ((Nat.pow_dvd_pow 2
      (show 13 ≤ 3*(t+1)+1 by omega)).trans hd)
  · intro t d _ ht _ hgt h3 a' m _ restrict _
    obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hd := (restrict r 1 hr (by decide) (by simpa using rd)).1
    exact no_high hp hb h3 ((Nat.pow_dvd_pow 2
      (show 13 ≤ 2*(1+1)*(t+1)+1 by omega)).trans hd)

def H1 : Prop :=
  ∀ p t : ℕ, p.Prime → 52222 < p → 2 ≤ t → 3 ∣ p+1 → 2^(3*(t+1)+1) ∣ p+1 →
    Squarefree ((p^(2^t)+1)/2) →
    p^(2^t-1)*(p-1) ≠ 2*((p^(2^t)+1)/2).totient+2

def H2 : Prop :=
  ∀ p t d : ℕ, p.Prime → 52222 < p → 2 ≤ t → Odd d → 1 < d → 3 ∣ p+1 →
    let a := 2^t*d
    let m := (p^a+1)/2
    Squarefree m →
    (∀ r k : ℕ, r.Prime → 0 < k → r^k ∣ d →
      2^(2*(k+1)*(t+1)+1) ∣ p+1 ∧ r^(k*(k+1)) ∣ m.totient ∧
      (r=3 → 3^(k*(k+1)) ∣ p+1)) →
    p^(a-1)*(p-1) ≠ 2*m.totient+2

theorem main : H1 → H2 → OMA.R_oeis_a376338_R2.H1 := by
  intro pure mixed p a hp hp4 ha h
  rcases le_or_gt p 52222 with low | high
  · exact small_base p a hp hp4 ha h low
  exact reduce_at p (fun t pr => pure p t pr high)
    (fun t d pr => mixed p t d pr high) a hp hp4 ha h

end OMA.R_oeis_a376338_R2_H1_R1
