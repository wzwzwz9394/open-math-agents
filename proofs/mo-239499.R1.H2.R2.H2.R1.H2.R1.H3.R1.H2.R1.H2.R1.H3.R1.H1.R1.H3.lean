import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Factors from FactorDB and the Cunningham Project. Lean checks each certificate.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_add, pow_add, pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem coprime_powList_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (powListProd L) t := by
  induction L with
  | nil => simp [powListProd]
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    exact ((hx.1.coprime_iff_not_dvd.mpr hx.2).pow_left x.2).mul_left hxs

private theorem zmod_cast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hdiv : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [hdiv]
  push_cast
  rw [hN0, zero_mul, zero_add]

private theorem pocklington_prime (fuel N a R : ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hfuel : N - 1 < 2 ^ fuel)
    (hF : powListProd L * R = N - 1)
    (hsq : N < powListProd L ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powModFuel fuel a (N - 1) N = 1)
    (hgcd : L.all (fun x => Nat.gcd (powModFuel fuel a ((N - 1) / x.1) N - 1) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by
    rw [← powModFuel_eq fuel a (N - 1) N hfuel]; exact hferm
  have haN : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 := zmod_cast_mod_of_dvd (x := a ^ (N - 1)) hpN
    rw [hferm'] at h1
    push_cast at h1
    exact h1.symm
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at haN
    exact zero_ne_one haN
  let d := orderOf (a : ZMod p)
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one haN
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    intro hxt
    obtain ⟨t', ht'⟩ := hxt
    have hxpos : 0 < x.1 := (hL x hx).pos
    have hdiv_eq : (N - 1) / x.1 = d * t' := by
      have : N - 1 = x.1 * (d * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hxpos]
    have hpow1 : (a : ZMod p) ^ ((N - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqlt : (N - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [List.all_eq_true] at hgcd
    have hgcdx : Nat.gcd (a ^ ((N - 1) / x.1) % N - 1) N = 1 := by
      have h1 := beq_iff_eq.mp (hgcd x hx)
      rwa [powModFuel_eq fuel a ((N - 1) / x.1) N hqlt] at h1
    set v := a ^ ((N - 1) / x.1) % N
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      have h0 : ((v : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpN]
        simpa using hpow1
      rw [hvz] at h0
      simp at h0
    have hvp : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, zmod_cast_mod_of_dvd hpN]
      push_cast
      rw [hpow1, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hvp hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    have hF_dt : F ∣ d * t := ⟨R, by rw [← ht, ← hF]⟩
    exact hcop.dvd_of_dvd_mul_right hF_dt
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hFle : F ≤ p - 1 := Nat.le_of_dvd hp_pos hFp
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hFlt : F < p := by omega
  have hFsq : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

private def checkPair (m p q : ℕ) : Bool :=
  !(p < q && p % 8 != q % 8 && (p - 1) % (4 * m) == 0 && (q - 1) % (4 * m) == 0) ||
  (p * q - 4).sqrt ^ 2 != p * q - 4

private theorem elim_branch {m B : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = B)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : ∀ x ∈ L, L.all (fun y => checkPair m x.1 y.1) = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p * q ∣ B → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpqdiv heq
  have hpdiv : p ∣ B := (dvd_mul_right p q).trans hpqdiv
  have hqdiv : q ∣ B := (dvd_mul_left q p).trans hpqdiv
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  have hchk' := hchk x hx
  rw [List.all_eq_true] at hchk'
  have hpair := hchk' y hy
  unfold checkPair at hpair
  have hltb : decide (x.1 < y.1) = true := decide_eq_true hlt
  have hmod8b : (x.1 % 8 != y.1 % 8) = true := bne_iff_ne.mpr hmod8
  have h4pb : ((x.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4p)
  have h4qb : ((y.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4q)
  simp only [hltb, hmod8b, h4pb, h4qb, Bool.and_true, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at hpair
  have hsub : x.1 * y.1 - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hpair
  exact hpair rfl


private def quadMul (N D : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * x.2 * y.2) % N, (x.1 * y.2 + x.2 * y.1) % N)

private def quadPow (N D : ℕ) (z : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | fuel + 1, e =>
    if e == 0 then (1, 0)
    else
      let w := quadPow N D z fuel (e / 2)
      let s := quadMul N D w w
      if e % 2 == 1 then quadMul N D s z else s

private def castPair (p D : ℕ) (z : ℕ × ℕ) : QuadraticAlgebra (ZMod p) (D : ZMod p) 0 :=
  ⟨(z.1 : ZMod p), (z.2 : ZMod p)⟩

private theorem castPair_mul {p N D : ℕ} (hpN : p ∣ N) (x y : ℕ × ℕ) :
    castPair p D (quadMul N D x y) = castPair p D x * castPair p D y := by
  ext <;> simp [quadMul, castPair, zmod_cast_mod_of_dvd hpN]

private theorem castPair_pow {p N D : ℕ} (hpN : p ∣ N) (x : ℕ × ℕ) (fuel e : ℕ)
    (he : e < 2 ^ fuel) : castPair p D (quadPow N D x fuel e) = castPair p D x ^ e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst e
    ext <;> simp [quadPow, castPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ fuel ih =>
    unfold quadPow
    by_cases he0 : e = 0
    · subst e
      ext <;> simp [castPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : e % 2 = 1
      · simp only [beq_iff_eq.mpr hodd, ↓reduceIte, castPair_mul hpN, ih _ hlt]
        conv_rhs => rw [show e = e / 2 + e / 2 + 1 by omega, pow_succ, pow_add]
      · have hpar : e % 2 ≠ 1 := hodd
        simp only [beq_false_of_ne hpar, Bool.false_eq_true, ↓reduceIte, castPair_mul hpN, ih _ hlt]
        conv_rhs => rw [show e = e / 2 + e / 2 by omega, pow_add]

private theorem quad_pow_prime {p : ℕ} [Fact p.Prime] {D : ZMod p} (hD : D ≠ 0)
    (hp : p ≠ 2) (z : QuadraticAlgebra (ZMod p) D 0) :
    z ^ p = z ∨ z ^ p = star z := by
  let S := QuadraticAlgebra (ZMod p) D 0
  let C := algebraMap (ZMod p) S
  let root : S := ⟨0, 1⟩
  let _ : CharP S p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  have hpodd := Nat.odd_iff.mp ((Fact.out : Nat.Prime p).odd_of_ne_two hp)
  have hr : root ^ 2 = C D := by
    ext <;> simp [root, C, S, pow_two]
  have hroot : root ^ p = C (D ^ (p / 2)) * root := by
    calc
      root ^ p = root ^ (2 * (p / 2) + 1) :=
        congrArg (fun e : ℕ => root ^ e) (by omega)
      _ = C (D ^ (p / 2)) * root := by rw [pow_succ, pow_mul, hr, ← map_pow]
  have hz : z = C z.re + C z.im * root := by
    ext <;> simp [root, C, S]
  have hfrob : z ^ p = C z.re + C z.im * root ^ p := by
    conv_lhs => rw [hz, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  rw [hfrob, hroot]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hD with h | h
  · left
    simpa [h, C] using hz.symm
  · right
    rw [h]
    ext <;> simp [root, C, S]

private theorem quad_order_bound {p : ℕ} [Fact p.Prime] {D : ZMod p} (hD : D ≠ 0)
    (hp : p ≠ 2) (z : QuadraticAlgebra (ZMod p) D 0) (hnorm : z.norm = 1) :
    orderOf z ∣ p - 1 ∨ orderOf z ∣ p + 1 := by
  have hconj : z * star z = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_one]
  rcases quad_pow_prime hD hp z with h | h
  · left
    apply orderOf_dvd_of_pow_eq_one
    have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
    have hz : z ^ (p - 1) * z = z := by
      rw [← pow_succ, Nat.sub_add_cancel hp0, h]
    calc
      z ^ (p - 1) = (z ^ (p - 1) * z) * star z := by rw [mul_assoc, hconj, mul_one]
      _ = 1 := by rw [hz, hconj]
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, h, mul_comm, hconj]

private theorem pocklington_plus (fuel N D R : ℕ) (z : ℕ × ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hodd : N % 2 = 1)
    (hfuel : N + 1 < 2 ^ fuel)
    (hF : powListProd L * R = N + 1)
    (hsq : N < (powListProd L - 1) ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hD : Nat.gcd D N = 1)
    (hnorm : (z.1 * z.1) % N = (1 + D * z.2 * z.2) % N)
    (hpow : quadPow N D z fuel (N + 1) = (1, 0))
    (hgcd : L.all (fun x =>
      let w := quadPow N D z fuel ((N + 1) / x.1)
      Nat.gcd (Nat.gcd (w.1 + N - 1) w.2) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpN
    have := Nat.mod_eq_zero_of_dvd hpN
    omega
  have hD0 : (D : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff D p).mp h
    have : p ∣ 1 := hD ▸ Nat.dvd_gcd hdvd hpN
    exact hp.not_dvd_one this
  let Z := castPair p D z
  let d := orderOf Z
  have hZnorm : Z.norm = 1 := by
    have hc := congrArg (fun s : ℕ => (s : ZMod p)) hnorm
    rw [zmod_cast_mod_of_dvd hpN, zmod_cast_mod_of_dvd hpN] at hc
    push_cast at hc
    simp [Z, castPair, QuadraticAlgebra.norm_def]
    linear_combination hc
  have hdN : d ∣ N + 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← castPair_pow hpN z fuel (N + 1) hfuel, hpow]
    ext <;> simp [castPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    rintro ⟨u, hu⟩
    have hdiv : (N + 1) / x.1 = d * u := by
      have he : N + 1 = x.1 * (d * u) := by rw [ht, hu]; ring
      rw [he, Nat.mul_div_cancel_left _ (hL x hx).pos]
    have hlt : (N + 1) / x.1 < 2 ^ fuel := (Nat.div_le_self _ _).trans_lt hfuel
    let w := quadPow N D z fuel ((N + 1) / x.1)
    have hw : castPair p D w = 1 := by
      change castPair p D (quadPow N D z fuel ((N + 1) / x.1)) = 1
      rw [castPair_pow hpN _ _ _ hlt, hdiv, pow_mul]
      change (Z ^ orderOf Z) ^ u = 1
      rw [pow_orderOf_eq_one, one_pow]
    have hre : (w.1 : ZMod p) = 1 := congrArg QuadraticAlgebra.re hw
    have him : (w.2 : ZMod p) = 0 := congrArg QuadraticAlgebra.im hw
    have hN0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
    have hp1 : p ∣ w.1 + N - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega : 1 ≤ w.1 + N)]
      push_cast
      rw [hre, hN0]
      simp
    have hp0 : p ∣ w.2 := (ZMod.natCast_eq_zero_iff _ _).mp him
    rw [List.all_eq_true] at hgcd
    have hgc : Nat.gcd (Nat.gcd (w.1 + N - 1) w.2) N = 1 := beq_iff_eq.mp (hgcd x hx)
    exact hp.not_dvd_one (hgc ▸ Nat.dvd_gcd (Nat.dvd_gcd hp1 hp0) hpN)
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    exact hcop.dvd_of_dvd_mul_right ⟨R, by rw [← ht, ← hF]⟩
  have hFle : F ≤ p + 1 := by
    rcases quad_order_bound hD0 hp2 Z hZnorm with h | h
    · have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      exact (Nat.le_of_dvd hp1 (hFd.trans h)).trans (by omega)
    · exact Nat.le_of_dvd (by omega) (hFd.trans h)
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hF_sq : (F - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace ECPP

/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1

def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]

open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  let : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  let : Fact p.Prime := ⟨prime⟩
  let : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'

open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm

/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)

/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end ECPP

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_3 : Nat.Prime 3 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_7 : Nat.Prime 7 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_13 : Nat.Prime 13 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
  norm_num

private theorem prime_37 : Nat.Prime 37 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_59 : Nat.Prime 59 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_83 : Nat.Prime 83 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_107 : Nat.Prime 107 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_127 : Nat.Prime 127 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_179 : Nat.Prime 179 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_199 : Nat.Prime 199 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_233 : Nat.Prime 233 := by
  norm_num

private theorem prime_241 : Nat.Prime 241 := by
  norm_num

private theorem prime_277 : Nat.Prime 277 := by
  norm_num

private theorem prime_293 : Nat.Prime 293 := by
  norm_num

private theorem prime_313 : Nat.Prime 313 := by
  norm_num

private theorem prime_337 : Nat.Prime 337 := by
  norm_num

private theorem prime_383 : Nat.Prime 383 := by
  norm_num

private theorem prime_409 : Nat.Prime 409 := by
  norm_num

private theorem prime_499 : Nat.Prime 499 := by
  norm_num

private theorem prime_523 : Nat.Prime 523 := by
  norm_num

private theorem prime_541 : Nat.Prime 541 := by
  norm_num

private theorem prime_563 : Nat.Prime 563 := by
  norm_num

private theorem prime_647 : Nat.Prime 647 := by
  norm_num

private theorem prime_653 : Nat.Prime 653 := by
  norm_num

private theorem prime_677 : Nat.Prime 677 := by
  norm_num

private theorem prime_743 : Nat.Prime 743 := by
  norm_num

private theorem prime_761 : Nat.Prime 761 := by
  norm_num

private theorem prime_809 : Nat.Prime 809 := by
  norm_num

private theorem prime_821 : Nat.Prime 821 := by
  norm_num

private theorem prime_887 : Nat.Prime 887 := by
  norm_num

private theorem prime_997 : Nat.Prime 997 := by
  norm_num

private theorem prime_1009 : Nat.Prime 1009 := by
  norm_num

private theorem prime_1039 : Nat.Prime 1039 := by
  norm_num

private theorem prime_1049 : Nat.Prime 1049 := by
  norm_num

private theorem prime_1097 : Nat.Prime 1097 := by
  norm_num

private theorem prime_1109 : Nat.Prime 1109 := by
  norm_num

private theorem prime_1249 : Nat.Prime 1249 := by
  norm_num

private theorem prime_1361 : Nat.Prime 1361 := by
  norm_num

private theorem prime_1373 : Nat.Prime 1373 := by
  norm_num

private theorem prime_1601 : Nat.Prime 1601 := by
  norm_num

private theorem prime_1613 : Nat.Prime 1613 := by
  norm_num

private theorem prime_1621 : Nat.Prime 1621 := by
  norm_num

private theorem prime_1627 : Nat.Prime 1627 := by
  norm_num

private theorem prime_1699 : Nat.Prime 1699 := by
  norm_num

private theorem prime_1913 : Nat.Prime 1913 := by
  norm_num

private theorem prime_1997 : Nat.Prime 1997 := by
  norm_num

private theorem prime_2029 : Nat.Prime 2029 := by
  norm_num

private theorem prime_2243 : Nat.Prime 2243 := by
  norm_num

private theorem prime_2579 : Nat.Prime 2579 := by
  norm_num

private theorem prime_2593 : Nat.Prime 2593 := by
  norm_num

private theorem prime_2621 : Nat.Prime 2621 := by
  norm_num

private theorem prime_2741 : Nat.Prime 2741 := by
  norm_num

private theorem prime_2861 : Nat.Prime 2861 := by
  norm_num

private theorem prime_2903 : Nat.Prime 2903 := by
  norm_num

private theorem prime_3019 : Nat.Prime 3019 := by
  norm_num

private theorem prime_3119 : Nat.Prime 3119 := by
  norm_num

private theorem prime_3121 : Nat.Prime 3121 := by
  norm_num

private theorem prime_3191 : Nat.Prime 3191 := by
  norm_num

private theorem prime_3491 : Nat.Prime 3491 := by
  norm_num

private theorem prime_3533 : Nat.Prime 3533 := by
  norm_num

private theorem prime_3617 : Nat.Prime 3617 := by
  norm_num

private theorem prime_4153 : Nat.Prime 4153 := by
  norm_num

private theorem prime_4159 : Nat.Prime 4159 := by
  norm_num

private theorem prime_4283 : Nat.Prime 4283 := by
  norm_num

private theorem prime_4447 : Nat.Prime 4447 := by
  norm_num

private theorem prime_4457 : Nat.Prime 4457 := by
  norm_num

private theorem prime_4517 : Nat.Prime 4517 := by
  norm_num

private theorem prime_4519 : Nat.Prime 4519 := by
  norm_num

private theorem prime_5273 : Nat.Prime 5273 := by
  norm_num

private theorem prime_6133 : Nat.Prime 6133 := by
  norm_num

private theorem prime_7489 : Nat.Prime 7489 := by
  norm_num

private theorem prime_8369 : Nat.Prime 8369 := by
  norm_num

private theorem prime_8539 : Nat.Prime 8539 := by
  norm_num

private theorem prime_9403 : Nat.Prime 9403 := by
  norm_num

private theorem prime_9679 : Nat.Prime 9679 := by
  norm_num

private theorem prime_9739 : Nat.Prime 9739 := by
  norm_num

private theorem prime_9929 : Nat.Prime 9929 := by
  norm_num

private theorem prime_10091 : Nat.Prime 10091 := by
  apply pocklington_prime 14 10091 2 10 [(1009, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1009
  · decide +kernel
  · decide +kernel

private theorem prime_10891 : Nat.Prime 10891 := by
  apply pocklington_prime 14 10891 2 90 [(11, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_11059 : Nat.Prime 11059 := by
  apply pocklington_prime 14 11059 2 6 [(19, 1), (97, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_11467 : Nat.Prime 11467 := by
  apply pocklington_prime 14 11467 3 18 [(7, 2), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_11491 : Nat.Prime 11491 := by
  apply pocklington_prime 14 11491 2 30 [(383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_383
  · decide +kernel
  · decide +kernel

private theorem prime_12889 : Nat.Prime 12889 := by
  apply pocklington_prime 14 12889 2 72 [(179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_179
  · decide +kernel
  · decide +kernel

private theorem prime_14983 : Nat.Prime 14983 := by
  apply pocklington_prime 14 14983 2 66 [(227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_227
  · decide +kernel
  · decide +kernel

private theorem prime_15377 : Nat.Prime 15377 := by
  apply pocklington_prime 14 15377 2 16 [(31, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_15727 : Nat.Prime 15727 := by
  apply pocklington_prime 14 15727 2 6 [(2621, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2621
  · decide +kernel
  · decide +kernel

private theorem prime_17789 : Nat.Prime 17789 := by
  apply pocklington_prime 15 17789 2 4 [(4447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4447
  · decide +kernel
  · decide +kernel

private theorem prime_18973 : Nat.Prime 18973 := by
  apply pocklington_prime 15 18973 2 36 [(17, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_21841 : Nat.Prime 21841 := by
  apply pocklington_prime 15 21841 11 105 [(2, 4), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_30187 : Nat.Prime 30187 := by
  apply pocklington_prime 15 30187 5 26 [(3, 3), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_30553 : Nat.Prime 30553 := by
  apply pocklington_prime 15 30553 2 24 [(19, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_31963 : Nat.Prime 31963 := by
  apply pocklington_prime 15 31963 2 42 [(761, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_761
  · decide +kernel
  · decide +kernel

private theorem prime_36137 : Nat.Prime 36137 := by
  apply pocklington_prime 16 36137 2 8 [(4517, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4517
  · decide +kernel
  · decide +kernel

private theorem prime_40129 : Nat.Prime 40129 := by
  apply pocklington_prime 16 40129 7 33 [(2, 6), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_43913 : Nat.Prime 43913 := by
  apply pocklington_prime 16 43913 2 88 [(499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_499
  · decide +kernel
  · decide +kernel

private theorem prime_45191 : Nat.Prime 45191 := by
  apply pocklington_prime 16 45191 2 10 [(4519, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4519
  · decide +kernel
  · decide +kernel

private theorem prime_45869 : Nat.Prime 45869 := by
  apply pocklington_prime 16 45869 2 4 [(11467, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11467
  · decide +kernel
  · decide +kernel

private theorem prime_51283 : Nat.Prime 51283 := by
  apply pocklington_prime 16 51283 2 126 [(11, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_52757 : Nat.Prime 52757 := by
  apply pocklington_prime 16 52757 2 4 [(11, 2), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_79873 : Nat.Prime 79873 := by
  apply pocklington_prime 17 79873 5 39 [(2, 11)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_109097 : Nat.Prime 109097 := by
  apply pocklington_prime 17 109097 2 104 [(1049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1049
  · decide +kernel
  · decide +kernel

private theorem prime_109201 : Nat.Prime 109201 := by
  apply pocklington_prime 17 109201 17 273 [(2, 4), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_113623 : Nat.Prime 113623 := by
  apply pocklington_prime 17 113623 2 174 [(653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_653
  · decide +kernel
  · decide +kernel

private theorem prime_114997 : Nat.Prime 114997 := by
  apply pocklington_prime 17 114997 2 84 [(37, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_136949 : Nat.Prime 136949 := by
  apply pocklington_prime 18 136949 3 28 [(67, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_67
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_139571 : Nat.Prime 139571 := by
  apply pocklington_prime 18 139571 2 170 [(821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_821
  · decide +kernel
  · decide +kernel

private theorem prime_181981 : Nat.Prime 181981 := by
  apply pocklington_prime 18 181981 2 20 [(3, 3), (337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_221239 : Nat.Prime 221239 := by
  apply pocklington_prime 18 221239 2 34 [(3, 3), (241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_241
  · decide +kernel
  · decide +kernel

private theorem prime_232003 : Nat.Prime 232003 := by
  apply pocklington_prime 18 232003 2 18 [(12889, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12889
  · decide +kernel
  · decide +kernel

private theorem prime_238801 : Nat.Prime 238801 := by
  apply pocklington_prime 18 238801 2 48 [(5, 2), (199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_249541 : Nat.Prime 249541 := by
  apply pocklington_prime 18 249541 2 60 [(4159, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4159
  · decide +kernel
  · decide +kernel

private theorem prime_258101 : Nat.Prime 258101 := by
  apply pocklington_prime 18 258101 2 100 [(29, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_271841 : Nat.Prime 271841 := by
  apply pocklington_prime 19 271841 2 160 [(1699, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1699
  · decide +kernel
  · decide +kernel

private theorem prime_315949 : Nat.Prime 315949 := by
  apply pocklington_prime 19 315949 2 12 [(113, 1), (233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_113
    · exact prime_233
  · decide +kernel
  · decide +kernel

private theorem prime_329627 : Nat.Prime 329627 := by
  apply pocklington_prime 19 329627 2 22 [(14983, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_14983
  · decide +kernel
  · decide +kernel

private theorem prime_350981 : Nat.Prime 350981 := by
  apply pocklington_prime 19 350981 2 140 [(23, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_23
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_351457 : Nat.Prime 351457 := by
  apply pocklington_prime 19 351457 5 21 [(2, 5), (523, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_523
  · decide +kernel
  · decide +kernel

private theorem prime_367027 : Nat.Prime 367027 := by
  apply pocklington_prime 19 367027 2 66 [(67, 1), (83, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_67
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_481549 : Nat.Prime 481549 := by
  apply pocklington_prime 19 481549 2 12 [(40129, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_40129
  · decide +kernel
  · decide +kernel

private theorem prime_624119 : Nat.Prime 624119 := by
  apply pocklington_prime 20 624119 2 242 [(2579, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2579
  · decide +kernel
  · decide +kernel

private theorem prime_651017 : Nat.Prime 651017 := by
  apply pocklington_prime 20 651017 2 152 [(4283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4283
  · decide +kernel
  · decide +kernel

private theorem prime_701963 : Nat.Prime 701963 := by
  apply pocklington_prime 20 701963 2 2 [(350981, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_350981
  · decide +kernel
  · decide +kernel

private theorem prime_724639 : Nat.Prime 724639 := by
  apply pocklington_prime 20 724639 3 138 [(59, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_59
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_879199 : Nat.Prime 879199 := by
  apply pocklington_prime 20 879199 2 6 [(23, 2), (277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_23
    · exact prime_277
  · decide +kernel
  · decide +kernel

private theorem prime_1038803 : Nat.Prime 1038803 := by
  apply pocklington_prime 20 1038803 2 34 [(30553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_30553
  · decide +kernel
  · decide +kernel

private theorem prime_1112131 : Nat.Prime 1112131 := by
  apply pocklington_prime 21 1112131 2 810 [(1373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1373
  · decide +kernel
  · decide +kernel

private theorem prime_1116569 : Nat.Prime 1116569 := by
  apply pocklington_prime 21 1116569 2 8 [(139571, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_139571
  · decide +kernel
  · decide +kernel

private theorem prime_1179637 : Nat.Prime 1179637 := by
  apply pocklington_prime 21 1179637 3 12 [(197, 1), (499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_197
    · exact prime_499
  · decide +kernel
  · decide +kernel

private theorem prime_1248239 : Nat.Prime 1248239 := by
  apply pocklington_prime 21 1248239 2 2 [(624119, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_624119
  · decide +kernel
  · decide +kernel

private theorem prime_1258643 : Nat.Prime 1258643 := by
  apply pocklington_prime 21 1258643 2 14 [(11, 2), (743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_743
  · decide +kernel
  · decide +kernel

private theorem prime_1281089 : Nat.Prime 1281089 := by
  apply pocklington_prime 21 1281089 3 37 [(2, 6), (541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_541
  · decide +kernel
  · decide +kernel

private theorem prime_1431007 : Nat.Prime 1431007 := by
  apply pocklington_prime 21 1431007 2 474 [(3019, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3019
  · decide +kernel
  · decide +kernel

private theorem prime_2072617 : Nat.Prime 2072617 := by
  apply pocklington_prime 21 2072617 2 168 [(13, 2), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_2212391 : Nat.Prime 2212391 := by
  apply pocklington_prime 22 2212391 2 10 [(221239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_221239
  · decide +kernel
  · decide +kernel

private theorem prime_2684893 : Nat.Prime 2684893 := by
  apply pocklington_prime 22 2684893 2 84 [(31963, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_31963
  · decide +kernel
  · decide +kernel

private theorem prime_3388849 : Nat.Prime 3388849 := by
  apply pocklington_prime 22 3388849 2 816 [(4153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4153
  · decide +kernel
  · decide +kernel

private theorem prime_4298419 : Nat.Prime 4298419 := by
  apply pocklington_prime 23 4298419 2 18 [(238801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_238801
  · decide +kernel
  · decide +kernel

private theorem prime_5270773 : Nat.Prime 5270773 := by
  apply pocklington_prime 23 5270773 3 276 [(13, 2), (113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_113
  · decide +kernel
  · decide +kernel

private theorem prime_5411033 : Nat.Prime 5411033 := by
  apply pocklington_prime 23 5411033 2 1496 [(3617, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3617
  · decide +kernel
  · decide +kernel

private theorem prime_7279241 : Nat.Prime 7279241 := by
  apply pocklington_prime 23 7279241 2 40 [(181981, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_181981
  · decide +kernel
  · decide +kernel

private theorem prime_8810959 : Nat.Prime 8810959 := by
  apply pocklington_prime 24 8810959 2 2886 [(43, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_10393693 : Nat.Prime 10393693 := by
  apply pocklington_prime 24 10393693 3 12 [(541, 1), (1601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_541
    · exact prime_1601
  · decide +kernel
  · decide +kernel

private theorem prime_10822067 : Nat.Prime 10822067 := by
  apply pocklington_prime 24 10822067 2 2 [(5411033, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5411033
  · decide +kernel
  · decide +kernel

private theorem prime_11653373 : Nat.Prime 11653373 := by
  apply pocklington_prime 24 11653373 2 148 [(71, 1), (1109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_1109
  · decide +kernel
  · decide +kernel

private theorem prime_12249407 : Nat.Prime 12249407 := by
  apply pocklington_prime 24 12249407 2 1066 [(11491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11491
  · decide +kernel
  · decide +kernel

private theorem prime_14558483 : Nat.Prime 14558483 := by
  apply pocklington_prime 24 14558483 2 2 [(7279241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7279241
  · decide +kernel
  · decide +kernel

private theorem prime_14977169 : Nat.Prime 14977169 := by
  apply pocklington_prime 24 14977169 2 16 [(19, 2), (2593, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_2593
  · decide +kernel
  · decide +kernel

private theorem prime_36477751 : Nat.Prime 36477751 := by
  apply pocklington_prime 26 36477751 3 102 [(5, 3), (2861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_2861
  · decide +kernel
  · decide +kernel

private theorem prime_38001949 : Nat.Prime 38001949 := by
  apply pocklington_prime 26 38001949 2 348 [(109201, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_109201
  · decide +kernel
  · decide +kernel

private theorem prime_38780813 : Nat.Prime 38780813 := by
  apply pocklington_prime 26 38780813 3 2044 [(18973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18973
  · decide +kernel
  · decide +kernel

private theorem prime_40318669 : Nat.Prime 40318669 := by
  apply pocklington_prime 26 40318669 3 108 [(13, 2), (47, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_55229381 : Nat.Prime 55229381 := by
  apply pocklington_prime 26 55229381 2 20 [(1361, 1), (2029, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1361
    · exact prime_2029
  · decide +kernel
  · decide +kernel

private theorem prime_58154923 : Nat.Prime 58154923 := by
  apply pocklington_prime 26 58154923 2 1134 [(51283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_51283
  · decide +kernel
  · decide +kernel

private theorem prime_58775221 : Nat.Prime 58775221 := by
  apply pocklington_prime 26 58775221 5 140 [(3, 4), (71, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_3
    · exact prime_71
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_60301777 : Nat.Prime 60301777 := by
  apply pocklington_prime 26 60301777 2 2832 [(107, 1), (199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_107
    · exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_63862699 : Nat.Prime 63862699 := by
  apply pocklington_prime 26 63862699 2 174 [(367027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_367027
  · decide +kernel
  · decide +kernel

private theorem prime_76354657 : Nat.Prime 76354657 := by
  apply pocklington_prime 27 76354657 2 672 [(113623, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_113623
  · decide +kernel
  · decide +kernel

private theorem prime_111133949 : Nat.Prime 111133949 := by
  apply pocklington_prime 27 111133949 2 244 [(563, 1), (809, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_563
    · exact prime_809
  · decide +kernel
  · decide +kernel

private theorem prime_153640013 : Nat.Prime 153640013 := by
  apply pocklington_prime 28 153640013 2 236 [(651017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_651017
  · decide +kernel
  · decide +kernel

private theorem prime_180201997 : Nat.Prime 180201997 := by
  apply pocklington_prime 28 180201997 7 676 [(3, 5), (1097, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_1097
  · decide +kernel
  · decide +kernel

private theorem prime_214381249 : Nat.Prime 214381249 := by
  apply pocklington_prime 28 214381249 2 192 [(1116569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1116569
  · decide +kernel
  · decide +kernel

private theorem prime_262302769 : Nat.Prime 262302769 := by
  apply pocklington_prime 28 262302769 3 13104 [(37, 1), (541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_541
  · decide +kernel
  · decide +kernel

private theorem prime_286709629 : Nat.Prime 286709629 := by
  apply pocklington_prime 29 286709629 2 276 [(1038803, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1038803
  · decide +kernel
  · decide +kernel

private theorem prime_349601191 : Nat.Prime 349601191 := by
  apply pocklington_prime 29 349601191 2 30 [(11653373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11653373
  · decide +kernel
  · decide +kernel

private theorem prime_427470137 : Nat.Prime 427470137 := by
  apply pocklington_prime 29 427470137 2 856 [(563, 1), (887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_563
    · exact prime_887
  · decide +kernel
  · decide +kernel

private theorem prime_642284603 : Nat.Prime 642284603 := by
  apply pocklington_prime 30 642284603 2 142 [(409, 1), (11059, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_409
    · exact prime_11059
  · decide +kernel
  · decide +kernel

private theorem prime_713120489 : Nat.Prime 713120489 := by
  apply pocklington_prime 30 713120489 2 136 [(1913, 1), (2741, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1913
    · exact prime_2741
  · decide +kernel
  · decide +kernel

private theorem prime_966136987 : Nat.Prime 966136987 := by
  apply pocklington_prime 30 966136987 2 774 [(1248239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1248239
  · decide +kernel
  · decide +kernel

private theorem prime_1236281131 : Nat.Prime 1236281131 := by
  apply pocklington_prime 31 1236281131 2 5670 [(337, 1), (647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_337
    · exact prime_647
  · decide +kernel
  · decide +kernel

private theorem prime_1930398251 : Nat.Prime 1930398251 := by
  apply pocklington_prime 31 1930398251 2 2750 [(701963, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_701963
  · decide +kernel
  · decide +kernel

private theorem prime_1981150469 : Nat.Prime 1981150469 := by
  apply pocklington_prime 31 1981150469 2 44 [(5273, 1), (8539, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5273
    · exact prime_8539
  · decide +kernel
  · decide +kernel

private theorem prime_2143812491 : Nat.Prime 2143812491 := by
  apply pocklington_prime 31 2143812491 2 10 [(214381249, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_214381249
  · decide +kernel
  · decide +kernel

private theorem prime_2187950803 : Nat.Prime 2187950803 := by
  apply pocklington_prime 32 2187950803 2 6 [(10091, 1), (36137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10091
    · exact prime_36137
  · decide +kernel
  · decide +kernel

private theorem prime_4105833913 : Nat.Prime 4105833913 := by
  apply pocklington_prime 32 4105833913 2 12456 [(329627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_329627
  · decide +kernel
  · decide +kernel

private theorem prime_4730091959 : Nat.Prime 4730091959 := by
  apply pocklington_prime 33 4730091959 2 2138 [(2212391, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2212391
  · decide +kernel
  · decide +kernel

private theorem prime_5306556377 : Nat.Prime 5306556377 := by
  apply pocklington_prime 33 5306556377 2 88 [(60301777, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_60301777
  · decide +kernel
  · decide +kernel

private theorem prime_5307967367 : Nat.Prime 5307967367 := by
  apply pocklington_prime 33 5307967367 2 19526 [(271841, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_271841
  · decide +kernel
  · decide +kernel

private theorem prime_5704307911 : Nat.Prime 5704307911 := by
  apply pocklington_prime 33 5704307911 2 630 [(2903, 1), (3119, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2903
    · exact prime_3119
  · decide +kernel
  · decide +kernel

private theorem prime_7177337759 : Nat.Prime 7177337759 := by
  apply pocklington_prime 33 7177337759 2 94 [(76354657, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_76354657
  · decide +kernel
  · decide +kernel

private theorem prime_8352693761 : Nat.Prime 8352693761 := by
  apply pocklington_prime 33 8352693761 3 30155 [(2, 9), (541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_541
  · decide +kernel
  · decide +kernel

private theorem prime_17588277283 : Nat.Prime 17588277283 := by
  apply pocklington_prime 35 17588277283 2 13974 [(1258643, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1258643
  · decide +kernel
  · decide +kernel

private theorem prime_26306324281 : Nat.Prime 26306324281 := by
  apply pocklington_prime 35 26306324281 2 6120 [(4298419, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4298419
  · decide +kernel
  · decide +kernel

private theorem prime_50327967229 : Nat.Prime 50327967229 := by
  apply pocklington_prime 36 50327967229 2 6468 [(1039, 1), (7489, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1039
    · exact prime_7489
  · decide +kernel
  · decide +kernel

private theorem prime_71908654063 : Nat.Prime 71908654063 := by
  apply pocklington_prime 37 71908654063 2 1302 [(55229381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_55229381
  · decide +kernel
  · decide +kernel

private theorem prime_76743839141 : Nat.Prime 76743839141 := by
  apply pocklington_prime 37 76743839141 2 20 [(15377, 1), (249541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_15377
    · exact prime_249541
  · decide +kernel
  · decide +kernel

private theorem prime_106656128783 : Nat.Prime 106656128783 := by
  apply pocklington_prime 37 106656128783 2 1834 [(58154923, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_58154923
  · decide +kernel
  · decide +kernel

private theorem prime_119654309587 : Nat.Prime 119654309587 := by
  apply pocklington_prime 37 119654309587 2 2982 [(127, 1), (315949, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_315949
  · decide +kernel
  · decide +kernel

private theorem prime_360941780957 : Nat.Prime 360941780957 := by
  apply pocklington_prime 39 360941780957 2 68 [(5307967367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5307967367
  · decide +kernel
  · decide +kernel

private theorem prime_376279773971 : Nat.Prime 376279773971 := by
  apply pocklington_prime 39 376279773971 2 108110 [(3491, 1), (997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3491
    · exact prime_997
  · decide +kernel
  · decide +kernel

private theorem prime_391960891339 : Nat.Prime 391960891339 := by
  apply pocklington_prime 39 391960891339 2 189114 [(2072617, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2072617
  · decide +kernel
  · decide +kernel

private theorem prime_547912280753 : Nat.Prime 547912280753 := by
  apply pocklington_prime 39 547912280753 3 296528 [(523, 1), (3533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_523
    · exact prime_3533
  · decide +kernel
  · decide +kernel

private theorem prime_1253161372513 : Nat.Prime 1253161372513 := by
  apply pocklington_prime 41 1253161372513 3 343392 [(1627, 1), (2243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1627
    · exact prime_2243
  · decide +kernel
  · decide +kernel

private theorem prime_1259036730797 : Nat.Prime 1259036730797 := by
  apply pocklington_prime 41 1259036730797 3 29068 [(821, 1), (52757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_821
    · exact prime_52757
  · decide +kernel
  · decide +kernel

private theorem prime_1279254209963 : Nat.Prime 1279254209963 := by
  apply pocklington_prime 41 1279254209963 2 2966 [(9403, 1), (45869, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9403
    · exact prime_45869
  · decide +kernel
  · decide +kernel

private theorem prime_2021992410589 : Nat.Prime 2021992410589 := by
  apply pocklington_prime 41 2021992410589 2 516 [(4457, 1), (879199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4457
    · exact prime_879199
  · decide +kernel
  · decide +kernel

private theorem prime_2028060820549 : Nat.Prime 2028060820549 := by
  apply pocklington_prime 41 2028060820549 3 165564 [(12249407, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12249407
  · decide +kernel
  · decide +kernel

private theorem prime_2321986099021 : Nat.Prime 2321986099021 := by
  apply pocklington_prime 42 2321986099021 2 75180 [(3191, 1), (9679, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3191
    · exact prime_9679
  · decide +kernel
  · decide +kernel

private theorem prime_5351063951773 : Nat.Prime 5351063951773 := by
  apply pocklington_prime 43 5351063951773 2 2772 [(1930398251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1930398251
  · decide +kernel
  · decide +kernel

private theorem prime_10517093353577 : Nat.Prime 10517093353577 := by
  apply pocklington_prime 44 10517093353577 3 4184 [(9739, 1), (258101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9739
    · exact prime_258101
  · decide +kernel
  · decide +kernel

private theorem prime_11217750033829 : Nat.Prime 11217750033829 := by
  apply pocklington_prime 44 11217750033829 2 156 [(71908654063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_71908654063
  · decide +kernel
  · decide +kernel

private theorem prime_19614556795003 : Nat.Prime 19614556795003 := by
  apply pocklington_prime 45 19614556795003 2 1347294 [(14558483, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_14558483
  · decide +kernel
  · decide +kernel

private theorem prime_22061306071789 : Nat.Prime 22061306071789 := by
  apply pocklington_prime 45 22061306071789 3 604788 [(36477751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36477751
  · decide +kernel
  · decide +kernel

private theorem prime_23219860990211 : Nat.Prime 23219860990211 := by
  apply pocklington_prime 45 23219860990211 2 10 [(2321986099021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2321986099021
  · decide +kernel
  · decide +kernel

private theorem prime_110758371371929 : Nat.Prime 110758371371929 := by
  apply pocklington_prime 47 110758371371929 3 2263464 [(1621, 1), (30187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1621
    · exact prime_30187
  · decide +kernel
  · decide +kernel

private theorem prime_118492804002553 : Nat.Prime 118492804002553 := by
  apply pocklington_prime 47 118492804002553 2 55272 [(2143812491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2143812491
  · decide +kernel
  · decide +kernel

private theorem prime_200468804374073 : Nat.Prime 200468804374073 := by
  apply pocklington_prime 48 200468804374073 2 91624 [(2187950803, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2187950803
  · decide +kernel
  · decide +kernel

private theorem prime_615946323850313 : Nat.Prime 615946323850313 := by
  apply pocklington_prime 50 615946323850313 3 2148328 [(286709629, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_286709629
  · decide +kernel
  · decide +kernel

private theorem prime_649301712182209 : Nat.Prime 649301712182209 := by
  apply pocklington_prime 50 649301712182209 3 378432 [(15727, 1), (109097, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_15727
    · exact prime_109097
  · decide +kernel
  · decide +kernel

private theorem prime_1011966624554773 : Nat.Prime 1011966624554773 := by
  apply pocklington_prime 50 1011966624554773 2 9105828 [(111133949, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_111133949
  · decide +kernel
  · decide +kernel

private theorem prime_8237279052304889 : Nat.Prime 8237279052304889 := by
  apply pocklington_prime 53 8237279052304889 3 163672 [(50327967229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_50327967229
  · decide +kernel
  · decide +kernel

private theorem prime_11010437461930831 : Nat.Prime 11010437461930831 := by
  apply pocklington_prime 54 11010437461930831 2 626010 [(17588277283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_17588277283
  · decide +kernel
  · decide +kernel

private theorem prime_15686529800391221 : Nat.Prime 15686529800391221 := by
  apply pocklington_prime 54 15686529800391221 2 43460 [(360941780957, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_360941780957
  · decide +kernel
  · decide +kernel

private theorem prime_47154974969150767 : Nat.Prime 47154974969150767 := by
  apply pocklington_prime 56 47154974969150767 2 23801814 [(1981150469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1981150469
  · decide +kernel
  · decide +kernel

private theorem prime_65908223878652851 : Nat.Prime 65908223878652851 := by
  apply pocklington_prime 56 65908223878652851 2 168150 [(391960891339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_391960891339
  · decide +kernel
  · decide +kernel

private theorem prime_81450272433310603 : Nat.Prime 81450272433310603 := by
  apply pocklington_prime 57 81450272433310603 2 216462 [(376279773971, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_376279773971
  · decide +kernel
  · decide +kernel

private theorem prime_190635058729632311 : Nat.Prime 190635058729632311 := by
  apply pocklington_prime 58 190635058729632311 2 8210 [(23219860990211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_23219860990211
  · decide +kernel
  · decide +kernel

private theorem prime_395449343271917107 : Nat.Prime 395449343271917107 := by
  apply pocklington_prime 59 395449343271917107 2 6 [(65908223878652851, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_65908223878652851
  · decide +kernel
  · decide +kernel

private theorem prime_1624326345912437411 : Nat.Prime 1624326345912437411 := by
  apply pocklington_prime 61 1624326345912437411 2 61746610 [(26306324281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_26306324281
  · decide +kernel
  · decide +kernel

private theorem prime_1659020904838638433 : Nat.Prime 1659020904838638433 := by
  apply pocklington_prime 61 1659020904838638433 3 210214368 [(10891, 1), (724639, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10891
    · exact prime_724639
  · decide +kernel
  · decide +kernel

private theorem prime_2113743073320225713 : Nat.Prime 2113743073320225713 := by
  apply pocklington_prime 61 2113743073320225713 2 10544 [(200468804374073, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_200468804374073
  · decide +kernel
  · decide +kernel

private theorem prime_2497601646984463237 : Nat.Prime 2497601646984463237 := by
  apply pocklington_prime 62 2497601646984463237 2 608305572 [(4105833913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4105833913
  · decide +kernel
  · decide +kernel

private theorem prime_3450989768791187911 : Nat.Prime 3450989768791187911 := by
  apply pocklington_prime 62 3450989768791187911 2 2009490 [(45191, 1), (38001949, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_45191
    · exact prime_38001949
  · decide +kernel
  · decide +kernel

private theorem prime_3971030046883817033 : Nat.Prime 3971030046883817033 := by
  apply pocklington_prime 62 3971030046883817033 2 632 [(8810959, 1), (713120489, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_8810959
    · exact prime_713120489
  · decide +kernel
  · decide +kernel

private theorem prime_7173631228267151597 : Nat.Prime 7173631228267151597 := by
  apply pocklington_prime 63 7173631228267151597 3 150196748 [(17789, 1), (2684893, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17789
    · exact prime_2684893
  · decide +kernel
  · decide +kernel

private theorem prime_30679391590990129829 : Nat.Prime 30679391590990129829 := by
  apply pocklington_prime 65 30679391590990129829 2 15172852 [(2021992410589, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2021992410589
  · decide +kernel
  · decide +kernel

private theorem prime_61358783181980259659 : Nat.Prime 61358783181980259659 := by
  apply pocklington_prime 66 61358783181980259659 2 2 [(30679391590990129829, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_30679391590990129829
  · decide +kernel
  · decide +kernel

private theorem prime_122266088853210297733 : Nat.Prime 122266088853210297733 := by
  apply pocklington_prime 67 122266088853210297733 2 1031844 [(118492804002553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_118492804002553
  · decide +kernel
  · decide +kernel

private theorem prime_163527092840338404083 : Nat.Prime 163527092840338404083 := by
  apply pocklington_prime 68 163527092840338404083 2 82 [(349601191, 1), (5704307911, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_349601191
    · exact prime_5704307911
  · decide +kernel
  · decide +kernel

private theorem prime_719212410327043387693 : Nat.Prime 719212410327043387693 := by
  apply pocklington_prime 70 719212410327043387693 3 9371598012 [(76743839141, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_76743839141
  · decide +kernel
  · decide +kernel

private theorem prime_1456871308207424042909 : Nat.Prime 1456871308207424042909 := by
  apply pocklington_prime 71 1456871308207424042909 2 67975076 [(1431007, 1), (14977169, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1431007
    · exact prime_14977169
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3326805393887422768327 : Nat.Prime 3326805393887422768327 :=
  ECPP.compact_sound 3326805393887422768327 0 682035539296516409982 3275473932933973835565 2497601646984463237 prime_2497601646984463237 (by decide +kernel)

private theorem prime_9444732965601851473921 : Nat.Prime 9444732965601851473921 := by
  apply pocklington_prime 73 9444732965601851473921 11 68719476735 [(2, 37)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_47381211089787423458719 : Nat.Prime 47381211089787423458719 := by
  apply pocklington_prime 76 47381211089787423458719 2 37038151386 [(1279254209963, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1279254209963
  · decide +kernel
  · decide +kernel

private theorem prime_47643611200860147977473 : Nat.Prime 47643611200860147977473 := by
  apply pocklington_prime 76 47643611200860147977473 3 401664 [(1112131, 1), (106656128783, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1112131
    · exact prime_106656128783
  · decide +kernel
  · decide +kernel

private theorem prime_80054765051966899141081 : Nat.Prime 80054765051966899141081 := by
  apply pocklington_prime 77 80054765051966899141081 2 202440 [(395449343271917107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_395449343271917107
  · decide +kernel
  · decide +kernel

private theorem prime_2696104933016212609416461 : Nat.Prime 2696104933016212609416461 := by
  apply pocklington_prime 82 2696104933016212609416461 2 43940 [(61358783181980259659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_61358783181980259659
  · decide +kernel
  · decide +kernel

private theorem prime_52480749905249804022357191 : Nat.Prime 52480749905249804022357191 := by
  apply pocklington_prime 86 52480749905249804022357191 2 320930 [(163527092840338404083, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_163527092840338404083
  · decide +kernel
  · decide +kernel

private theorem prime_408946876729703992293841657 : Nat.Prime 408946876729703992293841657 := by
  apply pocklington_prime 89 408946876729703992293841657 3 2145181896 [(190635058729632311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_190635058729632311
  · decide +kernel
  · decide +kernel

private theorem prime_3906847042550239932867833269 : Nat.Prime 3906847042550239932867833269 := by
  apply pocklington_prime 92 3906847042550239932867833269 3 844520915292 [(10822067, 1), (427470137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10822067
    · exact prime_427470137
  · decide +kernel
  · decide +kernel

private theorem prime_5263904815072580808597005203 : Nat.Prime 5263904815072580808597005203 := by
  apply pocklington_prime 93 5263904815072580808597005203 2 216417524622 [(3388849, 1), (7177337759, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3388849
    · exact prime_7177337759
  · decide +kernel
  · decide +kernel

private theorem prime_10650725298842814530613074297 : Nat.Prime 10650725298842814530613074297 := by
  apply pocklington_plus 94 10650725298842814530613074297 3 10524779217426 (10650725298842814530613074295, 10650725298842814530613074296) [(1011966624554773, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1011966624554773
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_50289699923254872650576271773 : Nat.Prime 50289699923254872650576271773 := by
  apply pocklington_prime 96 50289699923254872650576271773 2 30960342452 [(1624326345912437411, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1624326345912437411
  · decide +kernel
  · decide +kernel

private theorem prime_215656329382891550920192462661 : Nat.Prime 215656329382891550920192462661 := by
  apply pocklington_prime 98 215656329382891550920192462661 3 2693860 [(80054765051966899141081, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_80054765051966899141081
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3348097104768155128158220389847 : Nat.Prime 3348097104768155128158220389847 :=
  ECPP.compact_sound 3348097104768155128158220389847 0 3347000130385571403045340884203 1708182093763224757820125674424 3326805393887422768327 prime_3326805393887422768327 (by decide +kernel)

private theorem prime_3880264097802216794709399090707 : Nat.Prime 3880264097802216794709399090707 := by
  apply pocklington_prime 102 3880264097802216794709399090707 2 81894574 [(47381211089787423458719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_47381211089787423458719
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_477592210575089859694965587112037 : Nat.Prime 477592210575089859694965587112037 :=
  ECPP.compact_sound 477592210575089859694965587112037 0 33446068511124947298298385829042 123409618780497472100496568180589 81450272433310603 prime_81450272433310603 (by decide +kernel)

private theorem prime_1435650136455441838884326269873529 : Nat.Prime 1435650136455441838884326269873529 := by
  apply pocklington_prime 111 1435650136455441838884326269873529 2 314152357981016 [(966136987, 1), (4730091959, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_966136987
    · exact prime_4730091959
  · decide +kernel
  · decide +kernel

private theorem prime_1723053037396192849133521933620067 : Nat.Prime 1723053037396192849133521933620067 := by
  apply pocklington_prime 111 1723053037396192849133521933620067 2 161778 [(10650725298842814530613074297, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_10650725298842814530613074297
  · decide +kernel
  · decide +kernel

private theorem prime_4703562030726257921424807731395517 : Nat.Prime 4703562030726257921424807731395517 := by
  apply pocklington_prime 112 4703562030726257921424807731395517 3 345545356 [(1236281131, 1), (11010437461930831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1236281131
    · exact prime_11010437461930831
  · decide +kernel
  · decide +kernel

private theorem prime_85313814198633756970175832902213497 : Nat.Prime 85313814198633756970175832902213497 := by
  apply pocklington_prime 117 85313814198633756970175832902213497 3 11164614822751992 [(63862699, 1), (119654309587, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_63862699
    · exact prime_119654309587
  · decide +kernel
  · decide +kernel

private theorem prime_234792229428292356442949209158283361 : Nat.Prime 234792229428292356442949209158283361 := by
  apply pocklington_prime 118 234792229428292356442949209158283361 3 23303938720 [(642284603, 1), (15686529800391221, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_642284603
    · exact prime_15686529800391221
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_392092303842293880128647940300485897 : Nat.Prime 392092303842293880128647940300485897 :=
  ECPP.compact_sound 392092303842293880128647940300485897 0 315263854998300218142346300330601332 63756511322256663027295772560722328 3348097104768155128158220389847 prime_3348097104768155128158220389847 (by decide +kernel)

private theorem prime_77133802234387546993180090263183819257 : Nat.Prime 77133802234387546993180090263183819257 := by
  apply pocklington_prime 126 77133802234387546993180090263183819257 2 1533789272 [(50289699923254872650576271773, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_50289699923254872650576271773
  · decide +kernel
  · decide +kernel

private theorem prime_85889205063583263453093703421453745953 : Nat.Prime 85889205063583263453093703421453745953 := by
  apply pocklington_plus 127 85889205063583263453093703421453745953 3 59826 (85889205063583263453093703421453745951, 85889205063583263453093703421453745952) [(1435650136455441838884326269873529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1435650136455441838884326269873529
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_127532599042261144978125484544688931081 : Nat.Prime 127532599042261144978125484544688931081 := by
  apply pocklington_prime 127 127532599042261144978125484544688931081 3 47302535402280 [(2696104933016212609416461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2696104933016212609416461
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_133786950763978772239762990694073676249 : Nat.Prime 133786950763978772239762990694073676249 :=
  ECPP.compact_sound 133786950763978772239762990694073676249 0 99814227288159073812873082688121752276 69765344770258849963931812694997088333 477592210575089859694965587112037 prime_477592210575089859694965587112037 (by decide +kernel)

private theorem prime_244948243626060258547737184618811274337 : Nat.Prime 244948243626060258547737184618811274337 := by
  apply pocklington_prime 128 244948243626060258547737184618811274337 2 10787140261672992 [(481549, 1), (47154974969150767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_481549
    · exact prime_47154974969150767
  · decide +kernel
  · decide +kernel

private theorem prime_795557710108345785144834946059455614837 : Nat.Prime 795557710108345785144834946059455614837 := by
  apply pocklington_plus 130 795557710108345785144834946059455614837 2 461714 (795557710108345785144834946059455614834, 795557710108345785144834946059455614835) [(1723053037396192849133521933620067, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1723053037396192849133521933620067
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_4947627587012800218325088528188115939387 : Nat.Prime 4947627587012800218325088528188115939387 := by
  apply pocklington_prime 132 4947627587012800218325088528188115939387 2 15111673403777054 [(79873, 1), (114997, 1), (232003, 1), (153640013, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_79873
    · exact prime_114997
    · exact prime_232003
    · exact prime_153640013
  · decide +kernel
  · decide +kernel

private theorem prime_6928498785519640940142433265609126086259 : Nat.Prime 6928498785519640940142433265609126086259 := by
  apply pocklington_prime 133 6928498785519640940142433265609126086259 2 116391322867468826 [(5306556377, 1), (11217750033829, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5306556377
    · exact prime_11217750033829
  · decide +kernel
  · decide +kernel

private theorem prime_29673421931954761522736935889142708934673077 : Nat.Prime 29673421931954761522736935889142708934673077 := by
  apply pocklington_plus 145 29673421931954761522736935889142708934673077 2 5637150171672626 (29673421931954761522736935889142708934673074, 29673421931954761522736935889142708934673075) [(5263904815072580808597005203, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5263904815072580808597005203
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_64499229793774492801237575554014469633828591 : Nat.Prime 64499229793774492801237575554014469633828591 := by
  apply pocklington_plus 146 64499229793774492801237575554014469633828591 19 16622381407056 (35832905440985829334020875307785816463238105, 35832905440985829334020875307785816463238106) [(3880264097802216794709399090707, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3880264097802216794709399090707
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4309708507919610681812258082558734628936399559 : Nat.Prime 4309708507919610681812258082558734628936399559 :=
  ECPP.compact_sound 4309708507919610681812258082558734628936399559 4309708507919610681812258082558734628884731684 2646465432024549101722776633870815308376917533 445288496946306076068409631718162012479154243 392092303842293880128647940300485897 prime_392092303842293880128647940300485897 (by decide +kernel)

private theorem prime_11416184725626362709089766954205950795990328567 : Nat.Prime 11416184725626362709089766954205950795990328567 := by
  apply pocklington_prime 153 11416184725626362709089766954205950795990328567 2 46606518 [(244948243626060258547737184618811274337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_244948243626060258547737184618811274337
  · decide +kernel
  · decide +kernel

private theorem prime_2871247713499665321539891913362508130219513556957 : Nat.Prime 2871247713499665321539891913362508130219513556957 := by
  apply pocklington_prime 161 2871247713499665321539891913362508130219513556957 2 44516 [(64499229793774492801237575554014469633828591, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_64499229793774492801237575554014469633828591
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_275308488834993014235029656920187659689180226777241 : Nat.Prime 275308488834993014235029656920187659689180226777241 :=
  ECPP.compact_sound 275308488834993014235029656920187659689180226777241 0 146910385689945511544922615289498258542707791905857 41444644997382665352455281427885424997479457600171 133786950763978772239762990694073676249 prime_133786950763978772239762990694073676249 (by decide +kernel)

private theorem prime_403875924830102666591657532936430302473103394672309 : Nat.Prime 403875924830102666591657532936430302473103394672309 := by
  apply pocklington_prime 169 403875924830102666591657532936430302473103394672309 3 4702289706036 [(85889205063583263453093703421453745953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_85889205063583263453093703421453745953
  · decide +kernel
  · decide +kernel

private theorem prime_3439738850795765771516570480852546399856871128095479423 : Nat.Prime 3439738850795765771516570480852546399856871128095479423 := by
  apply pocklington_plus 182 3439738850795765771516570480852546399856871128095479423 3 695229944109952 (3439738850795765771516570480852546399856871128095479421, 3439738850795765771516570480852546399856871128095479422) [(4947627587012800218325088528188115939387, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4947627587012800218325088528188115939387
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3488613926203863569038885999589244965793745759282178173 : Nat.Prime 3488613926203863569038885999589244965793745759282178173 :=
  ECPP.compact_sound 3488613926203863569038885999589244965793745759282178173 0 2514533849001652917341123097493603716209366465572541695 1265943796782749304115741450168090175518421071085053269 4309708507919610681812258082558734628936399559 prime_4309708507919610681812258082558734628936399559 (by decide +kernel)

private theorem prime_53998160321399444864854478827138796226087104782101617897 : Nat.Prime 53998160321399444864854478827138796226087104782101617897 := by
  apply pocklington_plus 186 53998160321399444864854478827138796226087104782101617897 3 18806514 (53998160321399444864854478827138796226087104782101617895, 53998160321399444864854478827138796226087104782101617896) [(2871247713499665321539891913362508130219513556957, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2871247713499665321539891913362508130219513556957
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_244183123385470659918325963191097361968865674703683301171 : Nat.Prime 244183123385470659918325963191097361968865674703683301171 := by
  apply pocklington_prime 188 244183123385470659918325963191097361968865674703683301171 2 944838164513938730 [(2113743073320225713, 1), (122266088853210297733, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2113743073320225713
    · exact prime_122266088853210297733
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3981005899146167924692863384021898711905312639609112214261 : Nat.Prime 3981005899146167924692863384021898711905312639609112214261 :=
  ECPP.compact_sound 3981005899146167924692863384021898711905312639609112214261 1 1173417947043644069556226001659160182580983874805967721423 270037516904589756610920774932229297135429560760430263024 275308488834993014235029656920187659689180226777241 prime_275308488834993014235029656920187659689180226777241 (by decide +kernel)

private theorem prime_3059661223654430842732230922240494974904950356054091133804913 : Nat.Prime 3059661223654430842732230922240494974904950356054091133804913 := by
  apply pocklington_prime 201 3059661223654430842732230922240494974904950356054091133804913 3 39666931164069886642416 [(77133802234387546993180090263183819257, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_77133802234387546993180090263183819257
  · decide +kernel
  · decide +kernel

private theorem prime_23299139900642135368682920483464340090358513723577291781278961 : Nat.Prime 23299139900642135368682920483464340090358513723577291781278961 := by
  apply pocklington_prime 204 23299139900642135368682920483464340090358513723577291781278961 3 6773520 [(3439738850795765771516570480852546399856871128095479423, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3439738850795765771516570480852546399856871128095479423
  · decide +kernel
  · decide +kernel

private theorem prime_250725910414554898705232362551606870630472122336467342388374089 : Nat.Prime 250725910414554898705232362551606870630472122336467342388374089 := by
  apply pocklington_prime 208 250725910414554898705232362551606870630472122336467342388374089 3 36187624213569134318232 [(6928498785519640940142433265609126086259, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6928498785519640940142433265609126086259
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2978378895886178510910163356770314445176694545243002316674908047 : Nat.Prime 2978378895886178510910163356770314445176694545243002316674908047 :=
  ECPP.compact_sound 2978378895886178510910163356770314445176694545243002316674908047 0 691826163927952693765494224676463490665148175731097076027640772 1043721376777425147192116201427715812284837599823104501268518297 3488613926203863569038885999589244965793745759282178173 prime_3488613926203863569038885999589244965793745759282178173 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_396083345615101754161800759860557654746070140522627657541820601083343864889 : Nat.Prime 396083345615101754161800759860557654746070140522627657541820601083343864889 :=
  ECPP.compact_sound 396083345615101754161800759860557654746070140522627657541820601083343864889 382472167749876208639426595069535972307266787152669035760082283920661649680 11260515637108243703431012322850082252545243820916304737070917140871836902 361754558987936164610008857100330156440658756135032734331168875073187516372 3981005899146167924692863384021898711905312639609112214261 prime_3981005899146167924692863384021898711905312639609112214261 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_448380343920905931270188052485049497443178221048344352971375452816263221031 : Nat.Prime 448380343920905931270188052485049497443178221048344352971375452816263221031 :=
  ECPP.compact_sound 448380343920905931270188052485049497443178221048344352971375452816263221031 0 101471808240166040509448432578812739730842122588730639301033196106815188310 221607392791692704527974809380169443729814246074317870312288430687649321649 2978378895886178510910163356770314445176694545243002316674908047 prime_2978378895886178510910163356770314445176694545243002316674908047 (by decide +kernel)

private theorem prime_130138014841723323547721509050234094231881889655525213304694656073866531677933 : Nat.Prime 130138014841723323547721509050234094231881889655525213304694656073866531677933 := by
  apply pocklington_prime 257 130138014841723323547721509050234094231881889655525213304694656073866531677933 2 11399431418589203391003378356596 [(11416184725626362709089766954205950795990328567, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11416184725626362709089766954205950795990328567
  · decide +kernel
  · decide +kernel

private theorem prime_252034617015131423595449410423536569489098076053355833574552632139920437893909 : Nat.Prime 252034617015131423595449410423536569489098076053355833574552632139920437893909 := by
  apply pocklington_prime 258 252034617015131423595449410423536569489098076053355833574552632139920437893909 3 604697790045482359594767324147404 [(5351063951773, 1), (19614556795003, 1), (3971030046883817033, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5351063951773
    · exact prime_19614556795003
    · exact prime_3971030046883817033
  · decide +kernel
  · decide +kernel

private theorem prime_1428559293393735256965188900052265967749952304190739987723074460314784496073673981569 : Nat.Prime 1428559293393735256965188900052265967749952304190739987723074460314784496073673981569 := by
  apply pocklington_prime 280 1428559293393735256965188900052265967749952304190739987723074460314784496073673981569 3 5850360473678571734936078208 [(244183123385470659918325963191097361968865674703683301171, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_244183123385470659918325963191097361968865674703683301171
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2762271149085260652882404479736769467412551899410187998210982724058258261174707335393 : Nat.Prime 2762271149085260652882404479736769467412551899410187998210982724058258261174707335393 :=
  ECPP.compact_sound 2762271149085260652882404479736769467412551899410187998210982724058258261174707335393 0 2186784575285752200979783678026401550326929875687289496164959873352578402063253075650 405231460898190674432916865341315646194619780189597953655795308503354228160038276165 448380343920905931270188052485049497443178221048344352971375452816263221031 prime_448380343920905931270188052485049497443178221048344352971375452816263221031 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_347582968984967361518333770204702282138640508107569248345634918877050211439808501118363 : Nat.Prime 347582968984967361518333770204702282138640508107569248345634918877050211439808501118363 :=
  ECPP.compact_sound 347582968984967361518333770204702282138640508107569248345634918877050211439808501118363 347582968984967361518333770204702282138640508107569248345634918812048499457751405950363 295176376241022529134592588774059671941126001925038104702980167512070696271035049125988 152932141962953638468851900864975079467974982106695070512436069238975288030592931595239 396083345615101754161800759860557654746070140522627657541820601083343864889 prime_396083345615101754161800759860557654746070140522627657541820601083343864889 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29379515941670832304057254046480280055399902339662124380169456548400970205429065284184547 : Nat.Prime 29379515941670832304057254046480280055399902339662124380169456548400970205429065284184547 :=
  ECPP.compact_sound 29379515941670832304057254046480280055399902339662124380169456548400970205429065284184547 10984113111573792903404270307896217782109096150391733212839566767063695541350273175167328 12953570187135149747604714802709811585358346509709537926124032936003785775232474397112115 9898058148849734421950894617598823851004604785679637854663587631897583625174462980616676 2762271149085260652882404479736769467412551899410187998210982724058258261174707335393 prime_2762271149085260652882404479736769467412551899410187998210982724058258261174707335393 (by decide +kernel)

private theorem prime_4225138482725157825742026333221418246391395329817731277634892391765103250127013340575793441 : Nat.Prime 4225138482725157825742026333221418246391395329817731277634892391765103250127013340575793441 := by
  apply pocklington_prime 302 4225138482725157825742026333221418246391395329817731277634892391765103250127013340575793441 3 32466597003680 [(130138014841723323547721509050234094231881889655525213304694656073866531677933, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_130138014841723323547721509050234094231881889655525213304694656073866531677933
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_51384420827790985649808488640245452053533764392958430982058567267475561461567507956510146568793 : Nat.Prime 51384420827790985649808488640245452053533764392958430982058567267475561461567507956510146568793 :=
  ECPP.compact_sound 51384420827790985649808488640245452053533764392958430982058567267475561461567507956510146568793 0 9377947020063811211695745471309961837936748816115056963635868053490768294150032626953937080724 11355708004563088705404414840911537184236094193462750083587638206521133130049402003016685688088 29379515941670832304057254046480280055399902339662124380169456548400970205429065284184547 prime_29379515941670832304057254046480280055399902339662124380169456548400970205429065284184547 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_462459787450118870848276397762209068481803879535280914366014771193499718180182501470014767202127 : Nat.Prime 462459787450118870848276397762209068481803879535280914366014771193499718180182501470014767202127 :=
  ECPP.compact_sound 462459787450118870848276397762209068481803879535280914366014771193499718180182501470014767202127 0 72186161935613338878082774715185112779418875283854778194523185588658867962717367511846612249633 161901724713946743978938112895791940395176251394148897920615714376580675972786861761726853688960 51384420827790985649808488640245452053533764392958430982058567267475561461567507956510146568793 prime_51384420827790985649808488640245452053533764392958430982058567267475561461567507956510146568793 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005996493721 : Nat.Prime 813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005996493721 :=
  ECPP.compact_sound 813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005996493721 813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005845965721 67419196434756252240613297645795170930065636936621830691404454880845855304161420537250475297316171451 536474139567028748089767001699020036609349055697413804168469537800098496765194517820417251042458680128 347582968984967361518333770204702282138640508107569248345634918877050211439808501118363 prime_347582968984967361518333770204702282138640508107569248345634918877050211439808501118363 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1259845901845662431293258314522947286212047619138641465565026349150370101861043849875528315062332677623 : Nat.Prime 1259845901845662431293258314522947286212047619138641465565026349150370101861043849875528315062332677623 :=
  ECPP.compact_sound 1259845901845662431293258314522947286212047619138641465565026349150370101861043849875528315062332677623 0 859618496643173636845713994572228741496825528713461078849423824422272819017416889210841485950634679075 12978822358537452888134407085382905690695382721041448671000349174756654373187055496707600630774576157 462459787450118870848276397762209068481803879535280914366014771193499718180182501470014767202127 prime_462459787450118870848276397762209068481803879535280914366014771193499718180182501470014767202127 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31496147546141560782331457863073682155301190478466040478891138652603833359877024351755687431553660021501 : Nat.Prime 31496147546141560782331457863073682155301190478466040478891138652603833359877024351755687431553660021501 :=
  ECPP.compact_sound 31496147546141560782331457863073682155301190478466040478891138652603833359877024351755687431553660021501 0 44003833595979842665555906277197544600457412220017040707274567880549521283260597824359489523049524265 2278826004364402148675858357095174775827265863195102466420519298048067630037282499305603468156116367538 1259845901845662431293258314522947286212047619138641465565026349150370101861043849875528315062332677623 prime_1259845901845662431293258314522947286212047619138641465565026349150370101861043849875528315062332677623 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20472495904992014508515447610997893400945773811002926132283954877060969676643057167627787250194690360071249 : Nat.Prime 20472495904992014508515447610997893400945773811002926132283954877060969676643057167627787250194690360071249 :=
  ECPP.compact_sound 20472495904992014508515447610997893400945773811002926132283954877060969676643057167627787250194690360071249 8854547455360432393090781261073469179574858522879551543752261777416602318603500577228062289169481771921912 3810974098071561202295065658450138729033835418155243981534702033462438770078459182522607076083964652044764 9093254346795642090923785462224959328044534344871763092499979124643115114656557790473558735026220261391576 31496147546141560782331457863073682155301190478466040478891138652603833359877024351755687431553660021501 prime_31496147546141560782331457863073682155301190478466040478891138652603833359877024351755687431553660021501 (by decide +kernel)

private theorem prime_71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878661380071322218753933 : Nat.Prime 71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878661380071322218753933 := by
  apply pocklington_plus 375 71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878661380071322218753933 2 271076182951053874152961136309917268754132710726 (71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878661380071322218753930, 71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878661380071322218753931) [(3450989768791187911, 1), (1456871308207424042909, 1), (52480749905249804022357191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_3450989768791187911
    · exact prime_1456871308207424042909
    · exact prime_52480749905249804022357191
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem case_499_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 499 ∣ p - 1 → 4 * 499 ∣ q - 1 →
      p * q ∣ 2 ^ 499 - 2 ^ ((499 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (43913, 1), (1179637, 1), (8237279052304889, 1), (3059661223654430842732230922240494974904950356054091133804913, 1), (250725910414554898705232362551606870630472122336467342388374089, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_43913
    · exact prime_1179637
    · exact prime_8237279052304889
    · exact prime_3059661223654430842732230922240494974904950356054091133804913
    · exact prime_250725910414554898705232362551606870630472122336467342388374089
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_499_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 499 ∣ p - 1 → 4 * 499 ∣ q - 1 →
      p * q ∣ 2 ^ 499 + 2 ^ ((499 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(1997, 1), (22061306071789, 1), (110758371371929, 1), (234792229428292356442949209158283361, 1), (1428559293393735256965188900052265967749952304190739987723074460314784496073673981569, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_1997
    · exact prime_22061306071789
    · exact prime_110758371371929
    · exact prime_234792229428292356442949209158283361
    · exact prime_1428559293393735256965188900052265967749952304190739987723074460314784496073673981569
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_507_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 507 ∣ p - 1 → 4 * 507 ∣ q - 1 →
      p * q ∣ 2 ^ 507 - 2 ^ ((507 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1613, 1), (3121, 1), (21841, 1), (5270773, 1), (40318669, 1), (180201997, 1), (1259036730797, 1), (1659020904838638433, 1), (408946876729703992293841657, 1), (23299139900642135368682920483464340090358513723577291781278961, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1613
    · exact prime_3121
    · exact prime_21841
    · exact prime_5270773
    · exact prime_40318669
    · exact prime_180201997
    · exact prime_1259036730797
    · exact prime_1659020904838638433
    · exact prime_408946876729703992293841657
    · exact prime_23299139900642135368682920483464340090358513723577291781278961
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_507_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 507 ∣ p - 1 → 4 * 507 ∣ q - 1 →
      p * q ∣ 2 ^ 507 + 2 ^ ((507 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 3), (53, 1), (157, 1), (313, 1), (677, 1), (1249, 1), (2029, 1), (615946323850313, 1), (215656329382891550920192462661, 1), (795557710108345785144834946059455614837, 1), (403875924830102666591657532936430302473103394672309, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_53
    · exact prime_157
    · exact prime_313
    · exact prime_677
    · exact prime_1249
    · exact prime_2029
    · exact prime_615946323850313
    · exact prime_215656329382891550920192462661
    · exact prime_795557710108345785144834946059455614837
    · exact prime_403875924830102666591657532936430302473103394672309
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_511_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 511 ∣ p - 1 → 4 * 511 ∣ q - 1 →
      p * q ∣ 2 ^ 511 - 2 ^ ((511 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (6133, 1), (136949, 1), (9444732965601851473921, 1), (29673421931954761522736935889142708934673077, 1), (252034617015131423595449410423536569489098076053355833574552632139920437893909, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_6133
    · exact prime_136949
    · exact prime_9444732965601851473921
    · exact prime_29673421931954761522736935889142708934673077
    · exact prime_252034617015131423595449410423536569489098076053355833574552632139920437893909
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_511_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 511 ∣ p - 1 → 4 * 511 ∣ q - 1 →
      p * q ∣ 2 ^ 511 + 2 ^ ((511 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (293, 1), (9929, 1), (38780813, 1), (58775221, 1), (1253161372513, 1), (2028060820549, 1), (649301712182209, 1), (4225138482725157825742026333221418246391395329817731277634892391765103250127013340575793441, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_293
    · exact prime_9929
    · exact prime_38780813
    · exact prime_58775221
    · exact prime_1253161372513
    · exact prime_2028060820549
    · exact prime_649301712182209
    · exact prime_4225138482725157825742026333221418246391395329817731277634892391765103250127013340575793441
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_523_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 523 ∣ p - 1 → 4 * 523 ∣ q - 1 →
      p * q ∣ 2 ^ 523 - 2 ^ ((523 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (8369, 1), (351457, 1), (547912280753, 1), (47643611200860147977473, 1), (71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878661380071322218753933, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_8369
    · exact prime_351457
    · exact prime_547912280753
    · exact prime_47643611200860147977473
    · exact prime_71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878661380071322218753933
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_523_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 523 ∣ p - 1 → 4 * 523 ∣ q - 1 →
      p * q ∣ 2 ^ 523 + 2 ^ ((523 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(10517093353577, 1), (127532599042261144978125484544688931081, 1), (20472495904992014508515447610997893400945773811002926132283954877060969676643057167627787250194690360071249, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_10517093353577
    · exact prime_127532599042261144978125484544688931081
    · exact prime_20472495904992014508515447610997893400945773811002926132283954877060969676643057167627787250194690360071249
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_541_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 541 ∣ p - 1 → 4 * 541 ∣ q - 1 →
      p * q ∣ 2 ^ 541 - 2 ^ ((541 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1281089, 1), (10393693, 1), (8352693761, 1), (719212410327043387693, 1), (3906847042550239932867833269, 1), (85313814198633756970175832902213497, 1), (53998160321399444864854478827138796226087104782101617897, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1281089
    · exact prime_10393693
    · exact prime_8352693761
    · exact prime_719212410327043387693
    · exact prime_3906847042550239932867833269
    · exact prime_85313814198633756970175832902213497
    · exact prime_53998160321399444864854478827138796226087104782101617897
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_541_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 541 ∣ p - 1 → 4 * 541 ∣ q - 1 →
      p * q ∣ 2 ^ 541 + 2 ^ ((541 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(262302769, 1), (7173631228267151597, 1), (4703562030726257921424807731395517, 1), (813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005996493721, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_262302769
    · exact prime_7173631228267151597
    · exact prime_4703562030726257921424807731395517
    · exact prime_813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005996493721
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def badPrimes : List ℕ := [5, 11, 17, 23, 41, 71, 167, 173, 179, 503, 509, 521]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_block_496 : ∀ k : Fin 46,
    let m := k.val + 496
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [499, 507, 511, 523, 541] := by
  decide +kernel

private theorem valid_m_mem (m : ℕ) (hlo : 495 < m)
    (hhi : m ≤ 541) (hodd : m % 2 = 1) (h9 : ¬ 9 ∣ m)
    (hbad : ∀ r ∈ badPrimes, ¬ r ∣ m) :
    m ∈ [499, 507, 511, 523, 541] := by
  have hmEq : m - 496 + 496 = m := by omega
  have hmem := valid_block_496 ⟨m - 496, by omega⟩
  change (m - 496 + 496) % 2 = 1 → ¬ 9 ∣ m - 496 + 496 →
    (∀ r ∈ badPrimes, ¬ r ∣ m - 496 + 496) →
    m - 496 + 496 ∈ [499, 507, 511, 523, 541] at hmem
  rw [hmEq] at hmem
  specialize hmem hodd h9 hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro m p q n hm_odd hm9 hmr3 hm495 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := valid_m_mem m hm495 hm_le hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact case_499_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_499_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_507_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_507_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_511_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_511_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_523_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_523_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_541_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_541_M p q n hp hq hlt hmod8 h4p h4q hM

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3.window
