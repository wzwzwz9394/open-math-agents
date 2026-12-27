import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Factors from FactorDB and the Cunningham Project. Lean checks each certificate.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3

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

namespace Part1

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_757 : Nat.Prime 757 := by
  norm_num

private theorem prime_2287 : Nat.Prime 2287 := by
  norm_num

private theorem prime_3533 : Nat.Prime 3533 := by
  norm_num

private theorem prime_5581 : Nat.Prime 5581 := by
  norm_num

private theorem prime_7213 : Nat.Prime 7213 := by
  norm_num

private theorem prime_13627 : Nat.Prime 13627 := by
  apply pocklington_prime 14 13627 2 18 [(757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_757
  · decide +kernel
  · decide +kernel

private theorem prime_13723 : Nat.Prime 13723 := by
  apply pocklington_prime 14 13723 2 6 [(2287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2287
  · decide +kernel
  · decide +kernel

private theorem prime_66973 : Nat.Prime 66973 := by
  apply pocklington_prime 17 66973 2 12 [(5581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5581
  · decide +kernel
  · decide +kernel

private theorem prime_86287 : Nat.Prime 86287 := by
  apply pocklington_prime 17 86287 2 6 [(197, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_197
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_155453 : Nat.Prime 155453 := by
  apply pocklington_prime 18 155453 2 44 [(3533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3533
  · decide +kernel
  · decide +kernel

private theorem prime_267893 : Nat.Prime 267893 := by
  apply pocklington_prime 19 267893 2 4 [(66973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_66973
  · decide +kernel
  · decide +kernel

private theorem prime_1701653 : Nat.Prime 1701653 := by
  apply pocklington_prime 21 1701653 2 124 [(13723, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13723
  · decide +kernel
  · decide +kernel

private theorem prime_13394651 : Nat.Prime 13394651 := by
  apply pocklington_prime 24 13394651 2 50 [(267893, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_267893
  · decide +kernel
  · decide +kernel

private theorem prime_26789303 : Nat.Prime 26789303 := by
  apply pocklington_prime 25 26789303 2 2 [(13394651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13394651
  · decide +kernel
  · decide +kernel

private theorem prime_321471637 : Nat.Prime 321471637 := by
  apply pocklington_prime 29 321471637 2 12 [(26789303, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_26789303
  · decide +kernel
  · decide +kernel

private theorem prime_80481438067 : Nat.Prime 80481438067 := by
  apply pocklington_prime 37 80481438067 2 6 [(155453, 1), (86287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_155453
    · exact prime_86287
  · decide +kernel
  · decide +kernel

private theorem prime_24203632222821298133 : Nat.Prime 24203632222821298133 := by
  apply pocklington_prime 65 24203632222821298133 2 5525068 [(321471637, 1), (13627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_321471637
    · exact prime_13627
  · decide +kernel
  · decide +kernel

private theorem prime_997088960470190546479366721 : Nat.Prime 997088960470190546479366721 := by
  apply pocklington_prime 90 997088960470190546479366721 2 41195840 [(24203632222821298133, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_24203632222821298133
  · decide +kernel
  · decide +kernel

private theorem prime_2783424098364629950297622161 : Nat.Prime 2783424098364629950297622161 := by
  apply pocklington_prime 92 2783424098364629950297622161 2 20324162160 [(80481438067, 1), (1701653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_80481438067
    · exact prime_1701653
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10901033623501432835926148323491405449 : Nat.Prime 10901033623501432835926148323491405449 :=
  ECPP.compact_sound 10901033623501432835926148323491405449 2449436236569921506549394521701663476 8841234075169986696426446053067191719 85671174830062048754281217889582471 997088960470190546479366721 prime_997088960470190546479366721 (by decide +kernel)

private theorem prime_1049134299209783739393125345696125438684291 : Nat.Prime 1049134299209783739393125345696125438684291 :=
  ECPP.compact_sound 1049134299209783739393125345696125438684291 0 1038307936423802669081578121719770383245389 786692763218961145912697758948847902968397 2783424098364629950297622161 prime_2783424098364629950297622161 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2482946578645904486924520421264369845498408053 : Nat.Prime 2482946578645904486924520421264369845498408053 :=
  ECPP.compact_sound 2482946578645904486924520421264369845498408053 2352859840512 152938705136685493211252864518325716688512344 277927484276880902783873530446664510499656585 10901033623501432835926148323491405449 prime_10901033623501432835926148323491405449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_984026490369472990831004323496163062339612668014301 : Nat.Prime 984026490369472990831004323496163062339612668014301 :=
  ECPP.compact_sound 984026490369472990831004323496163062339612668014301 337980322523548182022768971012398696139034531285844 907652408142651324307935725532117373985768741615770 616777146018986303790041490953567898133777510598790 2482946578645904486924520421264369845498408053 prime_2482946578645904486924520421264369845498408053 (by decide +kernel)

private theorem prime_220688964065880117877271107861759879687268017459499119 : Nat.Prime 220688964065880117877271107861759879687268017459499119 :=
  ECPP.compact_sound 220688964065880117877271107861759879687268017459499119 0 176891228809233768810823927461557075364623731173588124 50060504984110476880189038643994592510247544133190287 1049134299209783739393125345696125438684291 prime_1049134299209783739393125345696125438684291 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_456588291531435467745586007360527496670478646337025681 : Nat.Prime 456588291531435467745586007360527496670478646337025681 :=
  ECPP.compact_sound 456588291531435467745586007360527496670478646337025681 1 127823055978707717280513571038403190882725733102487340 304732897447034135958415887537641787397672974091660414 984026490369472990831004323496163062339612668014301 prime_984026490369472990831004323496163062339612668014301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_312306391407501859937980829034905089843452250528164556813 : Nat.Prime 312306391407501859937980829034905089843452250528164556813 :=
  ECPP.compact_sound 312306391407501859937980829034905089843452250528164556813 0 75230939210767473395892654486016386002116752442251339507 236017438342122516172479745649340303880031845978546792650 456588291531435467745586007360527496670478646337025681 prime_456588291531435467745586007360527496670478646337025681 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1088658659736986621488578375106513073243667700413117549859 : Nat.Prime 1088658659736986621488578375106513073243667700413117549859 :=
  ECPP.compact_sound 1088658659736986621488578375106513073243667700413117549859 0 148685162616444243673196990159983577029511205443530213324 93012490109017299173014329479165876424154111078798384610 220688964065880117877271107861759879687268017459499119 prime_220688964065880117877271107861759879687268017459499119 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_322224456084932511188053893199164772207086649337676601206164779 : Nat.Prime 322224456084932511188053893199164772207086649337676601206164779 :=
  ECPP.compact_sound 322224456084932511188053893199164772207086649337676601206164779 0 89232688662594997433778902911030790635805252246792813054122506 227292060931720034323315184201732279416228122965384951156032099 1088658659736986621488578375106513073243667700413117549859 prime_1088658659736986621488578375106513073243667700413117549859 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_107634331342157106525618329492849713020909205173002853712912340572733 : Nat.Prime 107634331342157106525618329492849713020909205173002853712912340572733 :=
  ECPP.compact_sound 107634331342157106525618329492849713020909205173002853712912340572733 107634331342157106525618329492849713020909205173002853712912340572732 70846925276878643957036150277562507912071274853982472292906698223876 81568388294298429620254458693643156071327057863106927042370718243163 312306391407501859937980829034905089843452250528164556813 prime_312306391407501859937980829034905089843452250528164556813 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19063409619928021172710438120808151195513393897180776864163991347191637257161 : Nat.Prime 19063409619928021172710438120808151195513393897180776864163991347191637257161 :=
  ECPP.compact_sound 19063409619928021172710438120808151195513393897180776864163991347191637257161 10989603838653065245654512986578000680680922886573167721572013319774926247400 16846999795342310176156951845571768403800012259772905541638663670575312520331 6884875105911514576994091929521814159679162217449155758427139612917907695692 107634331342157106525618329492849713020909205173002853712912340572733 prime_107634331342157106525618329492849713020909205173002853712912340572733 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23520366482233853853643321383299238336864325951130953393809683397518044471541 : Nat.Prime 23520366482233853853643321383299238336864325951130953393809683397518044471541 :=
  ECPP.compact_sound 23520366482233853853643321383299238336864325951130953393809683397518044471541 23520366482233853853643321383299238336864325951130953393807335119562485047541 22242730256069386036370931407359396059283350278300076118778905911449911191371 865772277527885402430148387715554088190458562327628852917017047339947022584 322224456084932511188053893199164772207086649337676601206164779 prime_322224456084932511188053893199164772207086649337676601206164779 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_343386967064837913805555914748857092931091818185141942345345111551068975845534524111 : Nat.Prime 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 :=
  ECPP.compact_sound 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 0 53648891355330193182544104261419702873964587722108437960537469076156768463868190482 269769022642988636902408267107753835756361709009365295458738232202070392466332188482 19063409619928021172710438120808151195513393897180776864163991347191637257161 prime_19063409619928021172710438120808151195513393897180776864163991347191637257161 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 : Nat.Prime 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 :=
  ECPP.compact_sound 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 232579491403001046388153786983333822740696783696737646389007601232315304990929150816700 296632484845344342997142288448869453226667356241014492580050198849859658834469350961785 114713359124710359374368724530557685393464943209645864350577256315315104785433790359416 23520366482233853853643321383299238336864325951130953393809683397518044471541 prime_23520366482233853853643321383299238336864325951130953393809683397518044471541 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 : Nat.Prime 3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 :=
  ECPP.compact_sound 3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 3571063752373727959434120513220011301363863161567383982128636656862221714627065489892396353 986984700608416291267872164681430528104912505362473102307480611677099581853248209091701256 3038417159265115641433396876517653796187390834202207417385225076848010745026534248869527715 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 prime_343386967064837913805555914748857092931091818185141942345345111551068975845534524111 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem case_601_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 601 ∣ p - 1 → 4 * 601 ∣ q - 1 →
      p * q ∣ 2 ^ 601 - 2 ^ ((601 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(7213, 1), (322191336498946329196503049475322564558677154558189688098324958943433876457693205092709, 1), (3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_7213
    · exact prime_322191336498946329196503049475322564558677154558189688098324958943433876457693205092709
    · exact prime_3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

end Part1

namespace Part2

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_3 : Nat.Prime 3 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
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

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_137 : Nat.Prime 137 := by
  norm_num

private theorem prime_173 : Nat.Prime 173 := by
  norm_num

private theorem prime_199 : Nat.Prime 199 := by
  norm_num

private theorem prime_211 : Nat.Prime 211 := by
  norm_num

private theorem prime_239 : Nat.Prime 239 := by
  norm_num

private theorem prime_277 : Nat.Prime 277 := by
  norm_num

private theorem prime_487 : Nat.Prime 487 := by
  norm_num

private theorem prime_491 : Nat.Prime 491 := by
  norm_num

private theorem prime_601 : Nat.Prime 601 := by
  norm_num

private theorem prime_797 : Nat.Prime 797 := by
  norm_num

private theorem prime_1583 : Nat.Prime 1583 := by
  norm_num

private theorem prime_1979 : Nat.Prime 1979 := by
  norm_num

private theorem prime_2389 : Nat.Prime 2389 := by
  norm_num

private theorem prime_2677 : Nat.Prime 2677 := by
  norm_num

private theorem prime_3307 : Nat.Prime 3307 := by
  norm_num

private theorem prime_7817 : Nat.Prime 7817 := by
  norm_num

private theorem prime_8429 : Nat.Prime 8429 := by
  norm_num

private theorem prime_8609 : Nat.Prime 8609 := by
  norm_num

private theorem prime_8707 : Nat.Prime 8707 := by
  norm_num

private theorem prime_11941 : Nat.Prime 11941 := by
  apply pocklington_prime 14 11941 2 60 [(199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_18461 : Nat.Prime 18461 := by
  apply pocklington_prime 15 18461 2 20 [(71, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_36923 : Nat.Prime 36923 := by
  apply pocklington_prime 16 36923 2 2 [(18461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18461
  · decide +kernel
  · decide +kernel

private theorem prime_67943 : Nat.Prime 67943 := by
  apply pocklington_prime 17 67943 2 14 [(211, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_211
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_79333 : Nat.Prime 79333 := by
  apply pocklington_prime 17 79333 2 132 [(601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_601
  · decide +kernel
  · decide +kernel

private theorem prime_87071 : Nat.Prime 87071 := by
  apply pocklington_prime 17 87071 2 10 [(8707, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8707
  · decide +kernel
  · decide +kernel

private theorem prime_121789 : Nat.Prime 121789 := by
  apply pocklington_prime 17 121789 3 36 [(199, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_199
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_174143 : Nat.Prime 174143 := by
  apply pocklington_prime 18 174143 2 2 [(87071, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_87071
  · decide +kernel
  · decide +kernel

private theorem prime_443077 : Nat.Prime 443077 := by
  apply pocklington_prime 19 443077 2 12 [(36923, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36923
  · decide +kernel
  · decide +kernel

private theorem prime_530713 : Nat.Prime 530713 := by
  apply pocklington_prime 20 530713 2 728 [(3, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_534301 : Nat.Prime 534301 := by
  apply pocklington_prime 20 534301 2 156 [(137, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_137
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_685141 : Nat.Prime 685141 := by
  apply pocklington_prime 20 685141 3 60 [(601, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_601
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_1162957 : Nat.Prime 1162957 := by
  apply pocklington_prime 21 1162957 3 12 [(487, 1), (199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_487
    · exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_1360159 : Nat.Prime 1360159 := by
  apply pocklington_prime 21 1360159 2 174 [(7817, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7817
  · decide +kernel
  · decide +kernel

private theorem prime_2008309 : Nat.Prime 2008309 := by
  apply pocklington_prime 21 2008309 3 12 [(29, 2), (199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29
    · exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_2507473 : Nat.Prime 2507473 := by
  apply pocklington_prime 22 2507473 5 99 [(1583, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1583
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_13189243 : Nat.Prime 13189243 := by
  apply pocklington_prime 24 13189243 2 222 [(491, 1), (11, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_491
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_13860373 : Nat.Prime 13860373 := by
  apply pocklington_prime 24 13860373 2 204 [(67943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_67943
  · decide +kernel
  · decide +kernel

private theorem prime_36973561 : Nat.Prime 36973561 := by
  apply pocklington_prime 26 36973561 2 1560 [(173, 1), (137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_173
    · exact prime_137
  · decide +kernel
  · decide +kernel

private theorem prime_53430101 : Nat.Prime 53430101 := by
  apply pocklington_prime 26 53430101 2 100 [(534301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_534301
  · decide +kernel
  · decide +kernel

private theorem prime_120424453 : Nat.Prime 120424453 := by
  apply pocklington_prime 27 120424453 3 2388 [(239, 1), (211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_239
    · exact prime_211
  · decide +kernel
  · decide +kernel

private theorem prime_743638477 : Nat.Prime 743638477 := by
  apply pocklington_prime 30 743638477 2 84 [(3307, 1), (2677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3307
    · exact prime_2677
  · decide +kernel
  · decide +kernel

private theorem prime_1068602021 : Nat.Prime 1068602021 := by
  apply pocklington_prime 30 1068602021 2 20 [(53430101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_53430101
  · decide +kernel
  · decide +kernel

private theorem prime_2857835593 : Nat.Prime 2857835593 := by
  apply pocklington_prime 32 2857835593 2 1224 [(8429, 1), (277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_8429
    · exact prime_277
  · decide +kernel
  · decide +kernel

private theorem prime_35252080313 : Nat.Prime 35252080313 := by
  apply pocklington_prime 36 35252080313 2 66424 [(530713, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_530713
  · decide +kernel
  · decide +kernel

private theorem prime_70504160627 : Nat.Prime 70504160627 := by
  apply pocklington_prime 37 70504160627 2 2 [(35252080313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_35252080313
  · decide +kernel
  · decide +kernel

private theorem prime_88958387767 : Nat.Prime 88958387767 := by
  apply pocklington_prime 37 88958387767 2 2406 [(36973561, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36973561
  · decide +kernel
  · decide +kernel

private theorem prime_131460437279 : Nat.Prime 131460437279 := by
  apply pocklington_prime 37 131460437279 2 46 [(2857835593, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2857835593
  · decide +kernel
  · decide +kernel

private theorem prime_244109159209 : Nat.Prime 244109159209 := by
  apply pocklington_prime 38 244109159209 3 14328 [(8609, 1), (1979, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_8609
    · exact prime_1979
  · decide +kernel
  · decide +kernel

private theorem prime_76554648784441 : Nat.Prime 76554648784441 := by
  apply pocklington_prime 47 76554648784441 3 71640 [(1068602021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1068602021
  · decide +kernel
  · decide +kernel

private theorem prime_108291399918473 : Nat.Prime 108291399918473 := by
  apply pocklington_prime 47 108291399918473 2 248 [(2507473, 1), (174143, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2507473
    · exact prime_174143
  · decide +kernel
  · decide +kernel

private theorem prime_212254713212063 : Nat.Prime 212254713212063 := by
  apply pocklington_prime 48 212254713212063 2 2386 [(88958387767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_88958387767
  · decide +kernel
  · decide +kernel

private theorem prime_2751263194499009 : Nat.Prime 2751263194499009 := by
  apply pocklington_prime 52 2751263194499009 2 448 [(13860373, 1), (443077, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13860373
    · exact prime_443077
  · decide +kernel
  · decide +kernel

private theorem prime_1621122256779540811 : Nat.Prime 1621122256779540811 := by
  apply pocklington_prime 61 1621122256779540811 2 14970 [(108291399918473, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_108291399918473
  · decide +kernel
  · decide +kernel

private theorem prime_29983100788336019381 : Nat.Prime 29983100788336019381 := by
  apply pocklington_prime 65 29983100788336019381 2 141260 [(212254713212063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_212254713212063
  · decide +kernel
  · decide +kernel

private theorem prime_17301770188172462876071 : Nat.Prime 17301770188172462876071 := by
  apply pocklington_prime 74 17301770188172462876071 2 330 [(70504160627, 1), (743638477, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_70504160627
    · exact prime_743638477
  · decide +kernel
  · decide +kernel

private theorem prime_197505820870756983635259679 : Nat.Prime 197505820870756983635259679 := by
  apply pocklington_prime 88 197505820870756983635259679 2 6587238 [(29983100788336019381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_29983100788336019381
  · decide +kernel
  · decide +kernel

private theorem prime_66202865490371479012841910787 : Nat.Prime 66202865490371479012841910787 := by
  apply pocklington_prime 96 66202865490371479012841910787 2 370247415426 [(131460437279, 1), (1360159, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131460437279
    · exact prime_1360159
  · decide +kernel
  · decide +kernel

private theorem prime_3387313230643507469385836187821 : Nat.Prime 3387313230643507469385836187821 := by
  apply pocklington_prime 102 3387313230643507469385836187821 2 195778420 [(17301770188172462876071, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_17301770188172462876071
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7574157073652391099109894699693 : Nat.Prime 7574157073652391099109894699693 :=
  ECPP.compact_sound 7574157073652391099109894699693 0 7117887855869276105449277684071 2084796366977390841854437967737 1621122256779540811 prime_1621122256779540811 (by decide +kernel)

private theorem prime_138835332973557172613129200435519 : Nat.Prime 138835332973557172613129200435519 := by
  apply pocklington_prime 107 138835332973557172613129200435519 2 3826026714 [(2751263194499009, 1), (13189243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2751263194499009
    · exact prime_13189243
  · decide +kernel
  · decide +kernel

private theorem prime_428994568377607184003215581899761 : Nat.Prime 428994568377607184003215581899761 := by
  apply pocklington_prime 109 428994568377607184003215581899761 2 6480 [(66202865490371479012841910787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_66202865490371479012841910787
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_89230870222542294213582707177731081 : Nat.Prime 89230870222542294213582707177731081 :=
  ECPP.compact_sound 89230870222542294213582707177731081 0 59859884807500957857931162786223260 73016484143301591688202283054585590 428994568377607184003215581899761 prime_428994568377607184003215581899761 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_438264192173626167837426325072905937 : Nat.Prime 438264192173626167837426325072905937 :=
  ECPP.compact_sound 438264192173626167837426325072905937 0 166746131048639558599139026466788368 84570713980542226471130054507089101 197505820870756983635259679 prime_197505820870756983635259679 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_84037051575981126024664575450886587249871 : Nat.Prime 84037051575981126024664575450886587249871 :=
  ECPP.compact_sound 84037051575981126024664575450886587249871 0 42786368939653594914179851866218116494330 22775858007398550560990612538692063429716 7574157073652391099109894699693 prime_7574157073652391099109894699693 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_629484364693761349956774007412927491707629747 : Nat.Prime 629484364693761349956774007412927491707629747 :=
  ECPP.compact_sound 629484364693761349956774007412927491707629747 629484364693761349956774007412927491557101747 571509171720116611600464650591066362334997427 564180976057945010289348752457018980997610995 438264192173626167837426325072905937 prime_438264192173626167837426325072905937 (by decide +kernel)

private theorem prime_2099073106303095025303885460879717918033130293 : Nat.Prime 2099073106303095025303885460879717918033130293 := by
  apply pocklington_prime 151 2099073106303095025303885460879717918033130293 3 619686743851652 [(3387313230643507469385836187821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3387313230643507469385836187821
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8140753223216867659135459608105119471007967513 : Nat.Prime 8140753223216867659135459608105119471007967513 :=
  ECPP.compact_sound 8140753223216867659135459608105119471007967513 0 7160727130054807762789650841652900848873816093 5851973670912591860963289575190117036745017239 84037051575981126024664575450886587249871 prime_84037051575981126024664575450886587249871 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31262110024411166354436204246501691656746002051 : Nat.Prime 31262110024411166354436204246501691656746002051 :=
  ECPP.compact_sound 31262110024411166354436204246501691656746002051 0 18554062489867112546652944974622769333332294328 17643356056277128633867489019686096781519206420 138835332973557172613129200435519 prime_138835332973557172613129200435519 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_214795232709842761707378825460047854022075011369 : Nat.Prime 214795232709842761707378825460047854022075011369 :=
  ECPP.compact_sound 214795232709842761707378825460047854022075011369 1 103157109937436375218950835224211610031045676702 174158085818282348477223712479784624102974780862 89230870222542294213582707177731081 prime_89230870222542294213582707177731081 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_578048575312161961837237293386505243994668822670631203 : Nat.Prime 578048575312161961837237293386505243994668822670631203 :=
  ECPP.compact_sound 578048575312161961837237293386505243994668822670631203 344361960541807543347405796495063685409434530623727858 215844987930393167861110106685037243886100735396471384 450137661805194410856627050560386070074476378587385398 31262110024411166354436204246501691656746002051 prime_31262110024411166354436204246501691656746002051 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1860337644185759381977897277106694038603328432189264979 : Nat.Prime 1860337644185759381977897277106694038603328432189264979 :=
  ECPP.compact_sound 1860337644185759381977897277106694038603328432189264979 1860337644185759381977897277106694038603328432038736979 13695571328880131364135858535817693506180531706843613 1475955879848603236544425443768406930228706775894623027 214795232709842761707378825460047854022075011369 prime_214795232709842761707378825460047854022075011369 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1008116715344410461444141839610180239223178503751442552629 : Nat.Prime 1008116715344410461444141839610180239223178503751442552629 :=
  ECPP.compact_sound 1008116715344410461444141839610180239223178503751442552629 0 288762842392807854699805054015266229935891159268962153168 759872782535143380881559791205475124837900963229657111812 578048575312161961837237293386505243994668822670631203 prime_578048575312161961837237293386505243994668822670631203 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_485656024715845972740385907367713366418869551007427164734897 : Nat.Prime 485656024715845972740385907367713366418869551007427164734897 :=
  ECPP.compact_sound 485656024715845972740385907367713366418869551007427164734897 408989484345964935061020974016327236393642855832727931534501 442282385537494886867369600645613626970587140985206493335887 67788899240035870955533015332477317537103313176641649984036 1860337644185759381977897277106694038603328432189264979 prime_1860337644185759381977897277106694038603328432189264979 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1751899085983011753730252036012675549249688942897133455434177 : Nat.Prime 1751899085983011753730252036012675549249688942897133455434177 :=
  ECPP.compact_sound 1751899085983011753730252036012675549249688942897133455434177 1546068530388267036380978845360916134487332392697024122955350 742726184743542549567056158975490664609721890261258178276653 1661617696466193194332622418624315120888504607586740588504900 629484364693761349956774007412927491707629747 prime_629484364693761349956774007412927491707629747 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_163856294918044728853836783742188206115829137510546429945621604603 : Nat.Prime 163856294918044728853836783742188206115829137510546429945621604603 :=
  ECPP.compact_sound 163856294918044728853836783742188206115829137510546429945621604603 163856294918044728853836783742188206115829137508198151990062180603 117863263592440581570498420677037310252315507102653522424270688700 97957466388266627605821959976283443115922026619001427698707289615 8140753223216867659135459608105119471007967513 prime_8140753223216867659135459608105119471007967513 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_491568884754134186561510351226566019506586505010755003223040169141 : Nat.Prime 491568884754134186561510351226566019506586505010755003223040169141 :=
  ECPP.compact_sound 491568884754134186561510351226566019506586505010755003223040169141 0 190444380463940621278568954486397674342519144095866215881332432258 461252515045370765208456029183213706096531915256332125231433038613 163856294918044728853836783742188206115829137510546429945621604603 prime_163856294918044728853836783742188206115829137510546429945621604603 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_382967990530443566467607378931242711756131459714077721093775889006338347 : Nat.Prime 382967990530443566467607378931242711756131459714077721093775889006338347 :=
  ECPP.compact_sound 382967990530443566467607378931242711756131459714077721093775889006338347 0 74921538770254035823206140572122647631871678713577480213651650119103093 64894036735523267129245814623143442831491303794916013874698468529181618 1751899085983011753730252036012675549249688942897133455434177 prime_1751899085983011753730252036012675549249688942897133455434177 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5445074157447400521494114285779863278103174995678924493650090688782101651 : Nat.Prime 5445074157447400521494114285779863278103174995678924493650090688782101651 :=
  ECPP.compact_sound 5445074157447400521494114285779863278103174995678924493650090688782101651 0 148885642699874256993628503433809461364772034119044329355459501826197143 4160441963196561270886288646678661033108732812664278439443239557107812135 485656024715845972740385907367713366418869551007427164734897 prime_485656024715845972740385907367713366418869551007427164734897 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1587019352758158139441764978291069797502529075160137833261014269888103848171 : Nat.Prime 1587019352758158139441764978291069797502529075160137833261014269888103848171 :=
  ECPP.compact_sound 1587019352758158139441764978291069797502529075160137833261014269888103848171 1587019352758158139441764978291069797502529075160137833261014269888052180296 272150163633096890115808205715673084165499941186500189787603027961993132886 787532588330519541843508856585789272721576555234188740212553627737795017002 382967990530443566467607378931242711756131459714077721093775889006338347 prime_382967990530443566467607378931242711756131459714077721093775889006338347 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6860162211303557528476174274049963537172357980679119969279329252715309561523 : Nat.Prime 6860162211303557528476174274049963537172357980679119969279329252715309561523 :=
  ECPP.compact_sound 6860162211303557528476174274049963537172357980679119969279329252715309561523 299719568048302662084538302891219485360483504921855451932281454870494182747 3612199439340927117202015213307561528301522803140965873565757061090689120113 2838638974861325907106317115423683743209046205495158321871439820824276916262 491568884754134186561510351226566019506586505010755003223040169141 prime_491568884754134186561510351226566019506586505010755003223040169141 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_89182108746946247870190265562649525983506799086175048133840501622893960005123 : Nat.Prime 89182108746946247870190265562649525983506799086175048133840501622893960005123 :=
  ECPP.compact_sound 89182108746946247870190265562649525983506799086175048133840501622893960005123 83266625965356618124272262893303170504635983861321452874243533112853328513826 27013147966702346860600576675283776054835799316086202474657212834230717140678 75950900958812543790581383883237864220215490681103730476593397027479204106678 6860162211303557528476174274049963537172357980679119969279329252715309561523 prime_6860162211303557528476174274049963537172357980679119969279329252715309561523 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_199894117394051520544570429545264560802568954296516175407410271399239785449691 : Nat.Prime 199894117394051520544570429545264560802568954296516175407410271399239785449691 :=
  ECPP.compact_sound 199894117394051520544570429545264560802568954296516175407410271399239785449691 8433302265042324368682139889926461406500019856511237180728196640161553348598 136343405286371253585245141241134753924759276883483436922739303505677652288566 157641727355983472440495049803576479665362332993831090245060476759221651386190 5445074157447400521494114285779863278103174995678924493650090688782101651 prime_5445074157447400521494114285779863278103174995678924493650090688782101651 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_93940436547813654747976394359983294523551349513381206416663218216281193335300577 : Nat.Prime 93940436547813654747976394359983294523551349513381206416663218216281193335300577 :=
  ECPP.compact_sound 93940436547813654747976394359983294523551349513381206416663218216281193335300577 0 29727607518453811451587702385275581692178923706739159386833884203657547278272856 65972873659565513984833184451739841282917117537745998065676790858826813214402675 1587019352758158139441764978291069797502529075160137833261014269888103848171 prime_1587019352758158139441764978291069797502529075160137833261014269888103848171 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43588362558185535803061046983032248658927588068216072854743858852481172137544456051 : Nat.Prime 43588362558185535803061046983032248658927588068216072854743858852481172137544456051 :=
  ECPP.compact_sound 43588362558185535803061046983032248658927588068216072854743858852481172137544456051 43588362558185535803061046983032248658927588068216072854743858852481172137492788176 37988454259541727385080542028101875183802555029455083973058637194545531791837307568 1465250427383197968866106563572184476478372326421646733436036177221163013936277097 93940436547813654747976394359983294523551349513381206416663218216281193335300577 prime_93940436547813654747976394359983294523551349513381206416663218216281193335300577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_60570516193923733394771919567799250362468754686910132063656919221349712663458406709 : Nat.Prime 60570516193923733394771919567799250362468754686910132063656919221349712663458406709 :=
  ECPP.compact_sound 60570516193923733394771919567799250362468754686910132063656919221349712663458406709 0 22887667713433045640024944913836312043604702560047828832783192233082286229276183457 45829742539105564769038543280230337800129793250020749966386411994190025429154779180 199894117394051520544570429545264560802568954296516175407410271399239785449691 prime_199894117394051520544570429545264560802568954296516175407410271399239785449691 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 : Nat.Prime 4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 :=
  ECPP.compact_sound 4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 1564147079285424413626181761513034013630344880682307220894860009751400359826924250148060 3610447398139480674779215140334849984898860250736039672997585012748293980777168344395666 2317984717447251816344525780729171515864889428848616533734421259644244799063960658091069 89182108746946247870190265562649525983506799086175048133840501622893960005123 prime_89182108746946247870190265562649525983506799086175048133840501622893960005123 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 : Nat.Prime 130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 :=
  ECPP.compact_sound 130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 0 38146562610928714341138605242943058166359625286715270739986017885148499582698073268508395770 121153732939882993815595604265584150142850971774789659873230522124622706675796072595491525302 43588362558185535803061046983032248658927588068216072854743858852481172137544456051 prime_43588362558185535803061046983032248658927588068216072854743858852481172137544456051 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 : Nat.Prime 436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 :=
  ECPP.compact_sound 436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 32895865116322661218529399712398866245109412714366193742414708589997477459505501683083170053424 154325411699069037159263921293542095368112694937603794015532815704103338490639162996845383463667 20602846725121643305470286211887584005373702781561663777781513226931758305225581697894124259802 4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 prime_4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 : Nat.Prime 26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 :=
  ECPP.compact_sound 26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 0 22341520678670970608160232657091267410308830982200216147613134264729033776682616938191821008312838 12406199213514788022776500146676251372074765974666090099776918124705656814084478731242589565205711 436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 prime_436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 : Nat.Prime 37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 :=
  ECPP.compact_sound 37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 33976648978998058208659274447752355642555632659435214715263165634940218632898445813746484696240722 15794252640841417165169151709063328773173713657130064424451403416413758795073832440016441651163233 16235395411419835640824942610074082187616053080523533595620737612732796977909638951064799779240979 130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 prime_130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 : Nat.Prime 2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 :=
  ECPP.compact_sound 2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 1677323843175571561882441268866145348463148032024293764786532022772911266097758035083609651853056398847 351920886912166806021083735329674173018370547804201202694444923929884294099508879338470721295226629046 2104647163164772255932147857866683374639526753566165998129737152391849465440088088679771518744188836690 37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 prime_37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 : Nat.Prime 179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 :=
  ECPP.compact_sound 179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 0 110661611869939028587810273053899392284071389461409250296495214589962686499465423111690258603950227938479257 179786244947991099571711334311157014122790056267178109258114903801098810205867063155937729074545842741923800 26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 prime_26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 : Nat.Prime 2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 :=
  ECPP.compact_sound 2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 0 1489508819689364188140421683380385572107858764795941550380357613250938690091455310241071588789831288257198388312 928931073745211175440747154743247158532310243262505189603804358341890600373670865436301321736915945472439070515 2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 prime_2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 : Nat.Prime 2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 :=
  ECPP.compact_sound 2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 0 2087566815380067746897650766189240779682022601086475026194048424076843337869875153832693824640950914741679960941335 1941824710447921040137797214437886154322295063634030856649272630490758828903809399828322715365036531636389094309541 179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 prime_179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 : Nat.Prime 133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 :=
  ECPP.compact_sound 133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 0 69396486822964680424854653388304123530883463076601333548355412854328394028658290572091652853036176916110670615225417 7716745416020416979134685100201006990501280278487637918407927932054324828840379550816311937698068851157208075289454 2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 prime_2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 : Nat.Prime 12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 :=
  ECPP.compact_sound 12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 3391094784 10766177788745475108731353619845059239770034203721027473889543096863607620597242557675265032296230164610104325019370378 11546512022900927612628798961586205129560434308753250351545073455050299459221696588694758889476043899470564840394194176 133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 prime_133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 : Nat.Prime 73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 :=
  ECPP.compact_sound 73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 30874563241169154012880352441502156938614113869727841981678071602133450220432884832658299046008958250899135229280075590609397152 65852170436258692676725277819903118276183971421960661454399117907726313858437699376575603584382048908911867933601882844375875044 68718875084871329156222148354273895792752525184809005811951123321900066765258588401963284193456727701452633440452397984384478789 12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 prime_12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 : Nat.Prime 1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 :=
  ECPP.compact_sound 1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 633202598860594185493330004625686097447945581652432833938723430554920418510984033999282017454254924080164823563935944624960354089647159067 1205322753264764698556002908082409461234162822276161419550832197425322802682787904733113663502590637576312940488913285489522474813249589601 33013897752963753446759515312032496811800712032450980873663516396198584385267665049724482163274759201294057068666728766028835769268404486 73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 prime_73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 : Nat.Prime 734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 :=
  ECPP.compact_sound 734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 11328789988106438726003415761169711125983590800461180865636167741146686078774420411897825701201901941977967816913270003893188731512667930413077 528249405779876794331393591944511497005086699746117857562024143482323767909554139896737270328947753333069745889979437648517489120036842255203115 31072464104008890320611713145676931684674014973111819551652770706671880677933120860580377157733900339895403450654949994295734865520415608500015 1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 prime_1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 : Nat.Prime 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 :=
  ECPP.compact_sound 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261824173681005 30044418310937506982233388785771408257741509192587914857555157701186608793831262208096852094983001197232730008249240523004392134519024299209793238 82137447798693424613860493951443960368776185413954493862306156756427548361315184930366911464780495251848899549397653410911685484156693494413998532 734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 prime_734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 : Nat.Prime 100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 :=
  ECPP.compact_sound 100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 59336894444437581513814108056253111710131792410807972772201043660664372948022093793481872275977621094452323089191518221308525353117913543574633535096 16919180208499220654786753588551481807050978894814830414176086766299571785216879502514367965141522738783055700456387167162031061420886189303693374609 68676535605385679681665277051278466658178432041401850496575868429901485622534729634517565489141249083700034790254752104466688533060962413023630022839 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 prime_99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 : Nat.Prime 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 :=
  ECPP.compact_sound 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328007637410836264904767 3072809004210282775309615367158222458136113149832782912758239407905093259850016481329272458468709038307499364808230092137934474463827693670509838602065291 2220184789107213473993970290562124336102049857128642037834706912307319491740043059607833389296601945854449395915928953596397440434697454778537728309993299 100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 prime_100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 : Nat.Prime 30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 :=
  ECPP.compact_sound 30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 19439255059926511818034763544070154743715307403768012174599176343367734757188404136108618222748011498099744875866562980039247189853029175645024146186883388629519845143 24995953986689363997784892730413329896518265714347047073264986958431280332033104764453790510764770841234106457041154907891900781063634697375693533774685249776273900638 4664429155070216591779863290239691431488650677023731466829558827619444071253249446965148283738418989159416874748223846763646303188612451090239532147778563061254155659 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 prime_13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 : Nat.Prime 30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 :=
  ECPP.compact_sound 30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 0 4018426885594940039921144420063552797224222368660320903123105932695160287836216206148607449337641043862151818385450124616240125092645174409872381281470191218842542694329 26749808812730014598017487154241005929726265043197878683948523583341870858025332002930698493635290066937336360891360687945019479033069621012287736618508879599744353892336 30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 prime_30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 (by decide +kernel)

private theorem case_597_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 597 ∣ p - 1 → 4 * 597 ∣ q - 1 →
      p * q ∣ 2 ^ 597 - 2 ^ ((597 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (2389, 1), (121789, 1), (76554648784441, 1), (2099073106303095025303885460879717918033130293, 1), (2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_2389
    · exact prime_121789
    · exact prime_76554648784441
    · exact prime_2099073106303095025303885460879717918033130293
    · exact prime_2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_597_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 597 ∣ p - 1 → 4 * 597 ∣ q - 1 →
      p * q ∣ 2 ^ 597 + 2 ^ ((597 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (797, 1), (11941, 1), (1162957, 1), (2008309, 1), (120424453, 1), (244109159209, 1), (1008116715344410461444141839610180239223178503751442552629, 1), (60570516193923733394771919567799250362468754686910132063656919221349712663458406709, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_797
    · exact prime_11941
    · exact prime_1162957
    · exact prime_2008309
    · exact prime_120424453
    · exact prime_244109159209
    · exact prime_1008116715344410461444141839610180239223178503751442552629
    · exact prime_60570516193923733394771919567799250362468754686910132063656919221349712663458406709
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_601_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 601 ∣ p - 1 → 4 * 601 ∣ q - 1 →
      p * q ∣ 2 ^ 601 + 2 ^ ((601 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (79333, 1), (685141, 1), (30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_79333
    · exact prime_685141
    · exact prime_30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

end Part2

namespace Part3

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_191 : Nat.Prime 191 := by
  norm_num

private theorem prime_311 : Nat.Prime 311 := by
  norm_num

private theorem prime_547 : Nat.Prime 547 := by
  norm_num

private theorem prime_647 : Nat.Prime 647 := by
  norm_num

private theorem prime_677 : Nat.Prime 677 := by
  norm_num

private theorem prime_829 : Nat.Prime 829 := by
  norm_num

private theorem prime_1069 : Nat.Prime 1069 := by
  norm_num

private theorem prime_23293 : Nat.Prime 23293 := by
  apply pocklington_prime 15 23293 2 36 [(647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_647
  · decide +kernel
  · decide +kernel

private theorem prime_29789 : Nat.Prime 29789 := by
  apply pocklington_prime 15 29789 2 44 [(677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_677
  · decide +kernel
  · decide +kernel

private theorem prime_320953 : Nat.Prime 320953 := by
  apply pocklington_prime 19 320953 2 24 [(311, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_311
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_541531 : Nat.Prime 541531 := by
  apply pocklington_prime 20 541531 5 90 [(547, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_547
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_1925719 : Nat.Prime 1925719 := by
  apply pocklington_prime 21 1925719 2 6 [(320953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_320953
  · decide +kernel
  · decide +kernel

private theorem prime_3773467 : Nat.Prime 3773467 := by
  apply pocklington_prime 22 3773467 2 162 [(23293, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_23293
  · decide +kernel
  · decide +kernel

private theorem prime_7889023609 : Nat.Prime 7889023609 := by
  apply pocklington_prime 33 7889023609 3 14568 [(541531, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_541531
  · decide +kernel
  · decide +kernel

private theorem prime_311716922453 : Nat.Prime 311716922453 := by
  apply pocklington_prime 39 311716922453 2 6812 [(829, 1), (17, 2), (191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_829
    · exact prime_17
    · exact prime_191
  · decide +kernel
  · decide +kernel

private theorem prime_695864724733 : Nat.Prime 695864724733 := by
  apply pocklington_prime 40 695864724733 3 21852 [(29789, 1), (1069, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29789
    · exact prime_1069
  · decide +kernel
  · decide +kernel

private theorem prime_72666370977731 : Nat.Prime 72666370977731 := by
  apply pocklington_prime 47 72666370977731 2 10 [(3773467, 1), (1925719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3773467
    · exact prime_1925719
  · decide +kernel
  · decide +kernel

private theorem prime_25939904011852133132156668469027 : Nat.Prime 25939904011852133132156668469027 := by
  apply pocklington_prime 105 25939904011852133132156668469027 2 1145182 [(72666370977731, 1), (311716922453, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_72666370977731
    · exact prime_311716922453
  · decide +kernel
  · decide +kernel

private theorem prime_1378777993455114591597328233467850588004842343 : Nat.Prime 1378777993455114591597328233467850588004842343 := by
  apply pocklington_prime 150 1378777993455114591597328233467850588004842343 2 53152779317346 [(25939904011852133132156668469027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_25939904011852133132156668469027
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1118102089678510261566162587031170840629004181997141 : Nat.Prime 1118102089678510261566162587031170840629004181997141 :=
  ECPP.compact_sound 1118102089678510261566162587031170840629004181997141 0 470037171061809410915800982566856921878248677557279 820367706091437352700151686964481731119599473192207 1378777993455114591597328233467850588004842343 prime_1378777993455114591597328233467850588004842343 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_743860651629747816453019498977918290228357322798265155228813457 : Nat.Prime 743860651629747816453019498977918290228357322798265155228813457 :=
  ECPP.compact_sound 743860651629747816453019498977918290228357322798265155228813457 1 650067478798842245349192327831557777073817843791404585789520987 269294597226487774007980689959268592595208330124821702391767636 1118102089678510261566162587031170840629004181997141 prime_1118102089678510261566162587031170840629004181997141 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24682040281726662297727639995586302538976976020354956410687011168107 : Nat.Prime 24682040281726662297727639995586302538976976020354956410687011168107 :=
  ECPP.compact_sound 24682040281726662297727639995586302538976976020354956410687011168107 0 14681124820872266281181698370701072156644414974258682524078486560954 9806621531048406781872793141651957211547187222781560288327030115613 743860651629747816453019498977918290228357322798265155228813457 prime_743860651629747816453019498977918290228357322798265155228813457 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2404487242457227724144530905999464231522889773799449690186494121940830389777 : Nat.Prime 2404487242457227724144530905999464231522889773799449690186494121940830389777 :=
  ECPP.compact_sound 2404487242457227724144530905999464231522889773799449690186494121940830389777 0 1071130516016802916724514150813873798964910172800264846526329147051918265216 409935016255307862993308601085565534364162101815002354058605778150607927176 24682040281726662297727639995586302538976976020354956410687011168107 prime_24682040281726662297727639995586302538976976020354956410687011168107 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 : Nat.Prime 417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 :=
  ECPP.compact_sound 417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 417848113340064258817447946192894577805949277041800313761083313790421737923490496061468 179528692601767704195079191212896475794702118900373433082323708641869821902158139854598 197837368750640756477590674081108882733572737747856959734886376343010069295588805380336 2404487242457227724144530905999464231522889773799449690186494121940830389777 prime_2404487242457227724144530905999464231522889773799449690186494121940830389777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 : Nat.Prime 111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 :=
  ECPP.compact_sound 111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 101167838933612872860489496986822565063757385269812138908080931093443214340878247624618611414 44643348336709745585061317710482113009631707080797152216338209752569365495382841044506571819 51802730395701058210007594208012477396918931096618160434373031324672800804305992484322134901 417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 prime_417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 : Nat.Prime 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 :=
  ECPP.compact_sound 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579992851583169 3055320848872461630113841211719768913039755396065945465688604909330767136104387580031454931872858704 1578507338017120339703508035809220480202347407551196216248089830903641004378836062059077858507686226 111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 prime_111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 : Nat.Prime 27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 :=
  ECPP.compact_sound 27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 23094162444365048488989545257136335138215794980152685825705357055920991053830277224224406192377492078310083 17793578928552188907806096602565269547928227448726792790324412319985033907220970610783374631310817548643638 17415758425020854731474367227583110333970582054490254624789228180252046090508905826480221151039337248704252 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 prime_3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 : Nat.Prime 301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 :=
  ECPP.compact_sound 301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 23248331787048366457810196146596221639640744611140268518180331262744636502895629375733382551528684839974721 53417075468582164994619387595533591693923105706057456186216475180290636525659284559275432505556819966379687 246363810933283996074396366725125867008850841516030584406072450401842106539523210509110775806918357993648707 27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 prime_27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 : Nat.Prime 490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 :=
  ECPP.compact_sound 490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 0 166187565271433921051869401411487573424384251196341923042667030062554553930741709977630009435698194708720691139758 394940840362233126786372224352593757246745565325377913917506021750251003720861919850175118025208046300021703086724 301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 prime_301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 : Nat.Prime 153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 :=
  ECPP.compact_sound 153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 115493776490535759572000990249666244920653755303025229957792123323489347917273145197080716012566656193295122314140463085 71621677246156348939182397665515207788773968945633830884191265772171267649637730861684427091857029783898750908362486291 15310158143801947701499260315680495347724951531985880919148469356888768416454174274063476648349146618493502660159173403 490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 prime_490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 : Nat.Prime 13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 :=
  ECPP.compact_sound 13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 9118952939398178436168181300295684541547072447631609512900892309380502697708743181645599503006086440734324411690034953986943 10109278641003628946558515110786695014149920049263605255660201492136706742408322392789166644607799495394169547457422484475326 6123976064363879553962373347858760922027999477291497687466917403067333508894138336947092298158376264612039677554412875488456 153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 prime_153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 : Nat.Prime 524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 :=
  ECPP.compact_sound 524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 0 205918122735374399910858242510433186769783897437559810216897335582400166164817768445461313970331584440535511225337479127184632193 484811789430904683549487754770275277163450998347518785035909028300150152154720265423967216114038806634142771323437843341427058365 13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 prime_13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 : Nat.Prime 5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 :=
  ECPP.compact_sound 5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718572022734317288521917 4110825340608793928108948276528168526582256330042027349707410691062216551905082618390199653099089626464593151855569885927060637508367633 3445148710027118218161749462325067860045366907314014638567865420053955589610937409576230157503260681929937520579176266964236648464637628 524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 prime_524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 : Nat.Prime 52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 :=
  ECPP.compact_sound 52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 1 13293472449654343157619273512738831049641410552353967159393032025947097290594857668503232798897409015129483084685880811033490001205616206544423711637 32104556590304977982799180200801455478087096025831779321358463578872282033151458100253621972978803034028762645251267784793179059320345911671912940235 5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 prime_5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 : Nat.Prime 104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 :=
  ECPP.compact_sound 104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 41716803942039771535388441710465254703732576291212571517373058237530678707704233745202784556972691516150291174757691346146389644515807186822977600318 54861132951485790697260316225420745230451051484714109680548692815734571755707108926634252452004788094242509486942221438698355996595685679399242998930 99380383505564768709117853104676280948799086216781601743400442024035889002033847660254276336515624764760898019287972036389499663405587688071624884712 52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 prime_52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857 : Nat.Prime 19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857 :=
  ECPP.compact_sound 19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857 6739417143145792836545166784920062996059949157788023606753602482292475628416619106258457262562768223913873104618386100322304000 79178242003727641733106413403240781912824199731696777880461877080055048975575481465901017582067490618626687436099099503303686302220314777860204243274533533441 2488949800427083002271776125715055703903290207381801868720918804318732197805194256388199523524249742265462590260318737291027853593745334513870660101869969651291 104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 prime_104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 (by decide +kernel)

private theorem case_607_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 607 ∣ p - 1 → 4 * 607 ∣ q - 1 →
      p * q ∣ 2 ^ 607 + 2 ^ ((607 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (7889023609, 1), (695864724733, 1), (19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_7889023609
    · exact prime_695864724733
    · exact prime_19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

end Part3

namespace Part4

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_251 : Nat.Prime 251 := by
  norm_num

private theorem prime_367 : Nat.Prime 367 := by
  norm_num

private theorem prime_607 : Nat.Prime 607 := by
  norm_num

private theorem prime_661 : Nat.Prime 661 := by
  norm_num

private theorem prime_683 : Nat.Prime 683 := by
  norm_num

private theorem prime_953 : Nat.Prime 953 := by
  norm_num

private theorem prime_8941 : Nat.Prime 8941 := by
  norm_num

private theorem prime_31729 : Nat.Prime 31729 := by
  apply pocklington_prime 15 31729 2 48 [(661, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_661
  · decide +kernel
  · decide +kernel

private theorem prime_698039 : Nat.Prime 698039 := by
  apply pocklington_prime 20 698039 2 22 [(31729, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_31729
  · decide +kernel
  · decide +kernel

private theorem prime_49359683 : Nat.Prime 49359683 := by
  apply pocklington_prime 26 49359683 2 1102 [(953, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_953
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_326682253 : Nat.Prime 326682253 := by
  apply pocklington_prime 29 326682253 2 468 [(698039, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_698039
  · decide +kernel
  · decide +kernel

private theorem prime_1561956937 : Nat.Prime 1561956937 := by
  apply pocklington_prime 31 1561956937 2 696 [(8941, 1), (251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_8941
    · exact prime_251
  · decide +kernel
  · decide +kernel

private theorem prime_3553897177 : Nat.Prime 3553897177 := by
  apply pocklington_prime 32 3553897177 2 72 [(49359683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_49359683
  · decide +kernel
  · decide +kernel

private theorem prime_319850745931 : Nat.Prime 319850745931 := by
  apply pocklington_prime 39 319850745931 2 90 [(3553897177, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3553897177
  · decide +kernel
  · decide +kernel

private theorem prime_6391568743817 : Nat.Prime 6391568743817 := by
  apply pocklington_prime 43 6391568743817 3 42008 [(683, 1), (607, 1), (367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_683
    · exact prime_607
    · exact prime_367
  · decide +kernel
  · decide +kernel

private theorem prime_2366069394177173 : Nat.Prime 2366069394177173 := by
  apply pocklington_prime 52 2366069394177173 3 7242724 [(326682253, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_326682253
  · decide +kernel
  · decide +kernel

private theorem prime_2546217853022803 : Nat.Prime 2546217853022803 := by
  apply pocklington_prime 52 2546217853022803 2 1630146 [(1561956937, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1561956937
  · decide +kernel
  · decide +kernel

private theorem prime_61109228472547273 : Nat.Prime 61109228472547273 := by
  apply pocklington_prime 56 61109228472547273 2 24 [(2546217853022803, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2546217853022803
  · decide +kernel
  · decide +kernel

private theorem prime_228670732944271895567 : Nat.Prime 228670732944271895567 := by
  apply pocklington_prime 68 228670732944271895567 2 3742 [(61109228472547273, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_61109228472547273
  · decide +kernel
  · decide +kernel

private theorem prime_74972134207564643096321 : Nat.Prime 74972134207564643096321 := by
  apply pocklington_prime 76 74972134207564643096321 2 234397246720 [(319850745931, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_319850745931
  · decide +kernel
  · decide +kernel

private theorem prime_12261301833398564613112983301 : Nat.Prime 12261301833398564613112983301 := by
  apply pocklington_prime 94 12261301833398564613112983301 2 53619900 [(228670732944271895567, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_228670732944271895567
  · decide +kernel
  · decide +kernel

private theorem prime_125700223182136014015004060153767821 : Nat.Prime 125700223182136014015004060153767821 :=
  ECPP.compact_sound 125700223182136014015004060153767821 1 49975292500326811761918985250811015 122997113994213141469796934565202281 74972134207564643096321 prime_74972134207564643096321 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2280045643161707961300003580011036179865373 : Nat.Prime 2280045643161707961300003580011036179865373 :=
  ECPP.compact_sound 2280045643161707961300003580011036179865373 0 1038731938837397126723339637344340073915859 522416163059995987238529879309810900900424 12261301833398564613112983301 prime_12261301833398564613112983301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_676192011120191789829720548357749284707368349 : Nat.Prime 676192011120191789829720548357749284707368349 :=
  ECPP.compact_sound 676192011120191789829720548357749284707368349 672485281816437748343077835372792601409371602 362441103346172655617374042772070283136584403 261169003588372189577049430055013532664318374 125700223182136014015004060153767821 prime_125700223182136014015004060153767821 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3318664361596237890633278866044662502588513448137458402509 : Nat.Prime 3318664361596237890633278866044662502588513448137458402509 :=
  ECPP.compact_sound 3318664361596237890633278866044662502588513448137458402509 2545694849895330689544727481480442946616805165475881334260 3166738449212710647525860729635832636900636119557648211668 941898684631704497062049994082797094557636079081348262874 676192011120191789829720548357749284707368349 prime_676192011120191789829720548357749284707368349 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_907893227888614243878335664896711243531119585004299646853951295338001 : Nat.Prime 907893227888614243878335664896711243531119585004299646853951295338001 :=
  ECPP.compact_sound 907893227888614243878335664896711243531119585004299646853951295338001 907893227888614243878335664896711243531119585004299646853951243670126 301371538065092876198834457139285307306208186391428160130930162722155 817544964398134609076629290135714568112250099834433864170779242583321 3318664361596237890633278866044662502588513448137458402509 prime_3318664361596237890633278866044662502588513448137458402509 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_255374049568256702368313473998868749585207618860762420180955556932606007909974473377 : Nat.Prime 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 :=
  ECPP.compact_sound 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 1 75604503708339561269291323778678105559896718712020477756565073747787423449349424953 27712361970189500313481511033728307455426436565786956624426005626754756915447907787 907893227888614243878335664896711243531119585004299646853951295338001 prime_907893227888614243878335664896711243531119585004299646853951295338001 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 : Nat.Prime 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 :=
  ECPP.compact_sound 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 0 1584278748867392613738374290027779127350537535719110763593367249445210155919735578451 756068233476599025765926838006701564217086910107995992089492480202037339031684317890 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 prime_255374049568256702368313473998868749585207618860762420180955556932606007909974473377 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 : Nat.Prime 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 :=
  ECPP.compact_sound 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 0 25877141435541281966167401197909398592547431515984183507256627424938354452405592384601853 23839202312659919460545899370116325546386824385261014929705713902764094050717872365737719 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 prime_2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 : Nat.Prime 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 :=
  ECPP.compact_sound 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 0 1576050629112062041242256926168712768006426750852086185071558744671400097935561229404217608304034895423 13330129395249426462193106484746371899234768562137408811304280041686327465447446558076353901277681952640 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 prime_35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 : Nat.Prime 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 :=
  ECPP.compact_sound 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 0 443509321438130213882586286458345124746809210011444880831024831946471492482675824293206330474210179949524 1578354981531318386723752371744245139341835327345880681462633917259464495047889612156404612775136108217189 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 prime_17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 : Nat.Prime 592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 :=
  ECPP.compact_sound 592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 0 437612667757193700520671392381895916240470004491505136105113177063295720880124746237164241832544052121642663034 527408339538442696009416892480866112575692457066020619550378869174668826878244087061332022881599222696311500360 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 prime_1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441 : Nat.Prime 15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441 :=
  ECPP.compact_sound 15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441 2314275136724662963715625881214609405986593075965930537529958737931039451588180993912853766932184711634865317704 33844809746076340299157528835591891730647277813498329689006938909584218571140754287228332157954350192956704152 12537720464704501011861126296321937077068417501386801906270231869691866988119392478612868490746103208972926689171 592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 prime_592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem case_607_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 607 ∣ p - 1 → 4 * 607 ∣ q - 1 →
      p * q ∣ 2 ^ 607 - 2 ^ ((607 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(6391568743817, 1), (2366069394177173, 1), (2280045643161707961300003580011036179865373, 1), (15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_6391568743817
    · exact prime_2366069394177173
    · exact prime_2280045643161707961300003580011036179865373
    · exact prime_15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

end Part4

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part2.case_597_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part2.case_597_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part1.case_601_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part2.case_601_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part4.case_607_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part3.case_607_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3.window
