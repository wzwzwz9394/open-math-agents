import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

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

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_3 : Nat.Prime 3 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_7 : Nat.Prime 7 := by
  norm_num

private theorem prime_13 : Nat.Prime 13 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_37 : Nat.Prime 37 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_59 : Nat.Prime 59 := by
  norm_num

private theorem prime_61 : Nat.Prime 61 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_83 : Nat.Prime 83 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_127 : Nat.Prime 127 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_151 : Nat.Prime 151 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_269 : Nat.Prime 269 := by
  norm_num

private theorem prime_373 : Nat.Prime 373 := by
  norm_num

private theorem prime_439 : Nat.Prime 439 := by
  norm_num

private theorem prime_449 : Nat.Prime 449 := by
  norm_num

private theorem prime_457 : Nat.Prime 457 := by
  norm_num

private theorem prime_601 : Nat.Prime 601 := by
  norm_num

private theorem prime_643 : Nat.Prime 643 := by
  norm_num

private theorem prime_733 : Nat.Prime 733 := by
  norm_num

private theorem prime_739 : Nat.Prime 739 := by
  norm_num

private theorem prime_787 : Nat.Prime 787 := by
  norm_num

private theorem prime_1039 : Nat.Prime 1039 := by
  norm_num

private theorem prime_1049 : Nat.Prime 1049 := by
  norm_num

private theorem prime_1091 : Nat.Prime 1091 := by
  norm_num

private theorem prime_1181 : Nat.Prime 1181 := by
  norm_num

private theorem prime_1217 : Nat.Prime 1217 := by
  norm_num

private theorem prime_1427 : Nat.Prime 1427 := by
  norm_num

private theorem prime_1613 : Nat.Prime 1613 := by
  norm_num

private theorem prime_1709 : Nat.Prime 1709 := by
  norm_num

private theorem prime_1723 : Nat.Prime 1723 := by
  norm_num

private theorem prime_1979 : Nat.Prime 1979 := by
  norm_num

private theorem prime_2243 : Nat.Prime 2243 := by
  norm_num

private theorem prime_2503 : Nat.Prime 2503 := by
  norm_num

private theorem prime_2833 : Nat.Prime 2833 := by
  norm_num

private theorem prime_3109 : Nat.Prime 3109 := by
  norm_num

private theorem prime_3187 : Nat.Prime 3187 := by
  norm_num

private theorem prime_3461 : Nat.Prime 3461 := by
  norm_num

private theorem prime_3469 : Nat.Prime 3469 := by
  norm_num

private theorem prime_4241 : Nat.Prime 4241 := by
  norm_num

private theorem prime_5407 : Nat.Prime 5407 := by
  norm_num

private theorem prime_8443 : Nat.Prime 8443 := by
  norm_num

private theorem prime_12517 : Nat.Prime 12517 := by
  apply pocklington_prime 14 12517 2 84 [(149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_12973 : Nat.Prime 12973 := by
  apply pocklington_prime 14 12973 2 12 [(47, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_47
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_14449 : Nat.Prime 14449 := by
  apply pocklington_prime 14 14449 11 21 [(43, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_16829 : Nat.Prime 16829 := by
  apply pocklington_prime 15 16829 2 28 [(601, 1)]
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

private theorem prime_21757 : Nat.Prime 21757 := by
  apply pocklington_prime 15 21757 3 12 [(7, 2), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_21821 : Nat.Prime 21821 := by
  apply pocklington_prime 15 21821 2 20 [(1091, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1091
  · decide +kernel
  · decide +kernel

private theorem prime_22937 : Nat.Prime 22937 := by
  apply pocklington_prime 15 22937 2 8 [(61, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_61
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_25447 : Nat.Prime 25447 := by
  apply pocklington_prime 15 25447 2 6 [(4241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4241
  · decide +kernel
  · decide +kernel

private theorem prime_28097 : Nat.Prime 28097 := by
  apply pocklington_prime 15 28097 2 64 [(439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_439
  · decide +kernel
  · decide +kernel

private theorem prime_28349 : Nat.Prime 28349 := by
  apply pocklington_prime 15 28349 2 76 [(373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_373
  · decide +kernel
  · decide +kernel

private theorem prime_31153 : Nat.Prime 31153 := by
  apply pocklington_prime 15 31153 5 33 [(59, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_59
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_31643 : Nat.Prime 31643 := by
  apply pocklington_prime 15 31643 2 26 [(1217, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1217
  · decide +kernel
  · decide +kernel

private theorem prime_38767 : Nat.Prime 38767 := by
  apply pocklington_prime 16 38767 2 42 [(71, 1), (13, 1)]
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

private theorem prime_39313 : Nat.Prime 39313 := by
  apply pocklington_prime 16 39313 10 91 [(3, 3), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_39367 : Nat.Prime 39367 := by
  apply pocklington_prime 16 39367 3 2 [(3, 9)]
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

private theorem prime_39443 : Nat.Prime 39443 := by
  apply pocklington_prime 16 39443 2 26 [(41, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_41
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_47221 : Nat.Prime 47221 := by
  apply pocklington_prime 16 47221 2 60 [(787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_787
  · decide +kernel
  · decide +kernel

private theorem prime_47297 : Nat.Prime 47297 := by
  apply pocklington_prime 16 47297 2 64 [(739, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_739
  · decide +kernel
  · decide +kernel

private theorem prime_51817 : Nat.Prime 51817 := by
  apply pocklington_prime 16 51817 2 24 [(127, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_83257 : Nat.Prime 83257 := by
  apply pocklington_prime 17 83257 2 24 [(3469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3469
  · decide +kernel
  · decide +kernel

private theorem prime_189859 : Nat.Prime 189859 := by
  apply pocklington_prime 18 189859 2 6 [(31643, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_31643
  · decide +kernel
  · decide +kernel

private theorem prime_194653 : Nat.Prime 194653 := by
  apply pocklington_prime 18 194653 2 36 [(5407, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5407
  · decide +kernel
  · decide +kernel

private theorem prime_225307 : Nat.Prime 225307 := by
  apply pocklington_prime 18 225307 2 18 [(12517, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12517
  · decide +kernel
  · decide +kernel

private theorem prime_238883 : Nat.Prime 238883 := by
  apply pocklington_prime 18 238883 2 14 [(151, 1), (113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_151
    · exact prime_113
  · decide +kernel
  · decide +kernel

private theorem prime_333029 : Nat.Prime 333029 := by
  apply pocklington_prime 19 333029 2 4 [(83257, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_83257
  · decide +kernel
  · decide +kernel

private theorem prime_406093 : Nat.Prime 406093 := by
  apply pocklington_prime 19 406093 2 516 [(787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_787
  · decide +kernel
  · decide +kernel

private theorem prime_481849 : Nat.Prime 481849 := by
  apply pocklington_prime 19 481849 2 408 [(1181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1181
  · decide +kernel
  · decide +kernel

private theorem prime_567947 : Nat.Prime 567947 := by
  apply pocklington_prime 20 567947 2 398 [(1427, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1427
  · decide +kernel
  · decide +kernel

private theorem prime_1014131 : Nat.Prime 1014131 := by
  apply pocklington_prime 20 1014131 2 130 [(269, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_269
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_1167919 : Nat.Prime 1167919 := by
  apply pocklington_prime 21 1167919 2 6 [(194653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_194653
  · decide +kernel
  · decide +kernel

private theorem prime_1574681 : Nat.Prime 1574681 := by
  apply pocklington_prime 21 1574681 2 40 [(39367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_39367
  · decide +kernel
  · decide +kernel

private theorem prime_2028263 : Nat.Prime 2028263 := by
  apply pocklington_prime 21 2028263 2 2 [(1014131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1014131
  · decide +kernel
  · decide +kernel

private theorem prime_3225227 : Nat.Prime 3225227 := by
  apply pocklington_prime 22 3225227 2 382 [(8443, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8443
  · decide +kernel
  · decide +kernel

private theorem prime_3456749 : Nat.Prime 3456749 := by
  apply pocklington_prime 22 3456749 3 124 [(457, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_457
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_4056527 : Nat.Prime 4056527 := by
  apply pocklington_prime 22 4056527 2 2 [(2028263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2028263
  · decide +kernel
  · decide +kernel

private theorem prime_5661779 : Nat.Prime 5661779 := by
  apply pocklington_prime 23 5661779 2 62 [(1723, 1), (53, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1723
    · exact prime_53
  · decide +kernel
  · decide +kernel

private theorem prime_14121929 : Nat.Prime 14121929 := by
  apply pocklington_prime 24 14121929 3 8 [(2243, 1), (787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2243
    · exact prime_787
  · decide +kernel
  · decide +kernel

private theorem prime_24828803 : Nat.Prime 24828803 := by
  apply pocklington_prime 25 24828803 2 86 [(643, 1), (449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_643
    · exact prime_449
  · decide +kernel
  · decide +kernel

private theorem prime_66605801 : Nat.Prime 66605801 := by
  apply pocklington_prime 26 66605801 2 200 [(333029, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_333029
  · decide +kernel
  · decide +kernel

private theorem prime_149701199 : Nat.Prime 149701199 := by
  apply pocklington_prime 28 149701199 2 122 [(1181, 1), (1039, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1181
    · exact prime_1039
  · decide +kernel
  · decide +kernel

private theorem prime_169596283 : Nat.Prime 169596283 := by
  apply pocklington_prime 28 169596283 2 4314 [(39313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_39313
  · decide +kernel
  · decide +kernel

private theorem prime_179846057 : Nat.Prime 179846057 := by
  apply pocklington_prime 28 179846057 3 6344 [(28349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_28349
  · decide +kernel
  · decide +kernel

private theorem prime_184481113 : Nat.Prime 184481113 := by
  apply pocklington_prime 28 184481113 3 888 [(2503, 1), (83, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2503
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_354774971 : Nat.Prime 354774971 := by
  apply pocklington_prime 29 354774971 2 110 [(3225227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3225227
  · decide +kernel
  · decide +kernel

private theorem prime_736753891 : Nat.Prime 736753891 := by
  apply pocklington_prime 30 736753891 2 3270 [(225307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_225307
  · decide +kernel
  · decide +kernel

private theorem prime_934106281 : Nat.Prime 934106281 := by
  apply pocklington_prime 30 934106281 2 4920 [(189859, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_189859
  · decide +kernel
  · decide +kernel

private theorem prime_1398316729 : Nat.Prime 1398316729 := by
  apply pocklington_prime 31 1398316729 3 888 [(1574681, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1574681
  · decide +kernel
  · decide +kernel

private theorem prime_3463307227 : Nat.Prime 3463307227 := by
  apply pocklington_prime 32 3463307227 2 1998 [(16829, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_16829
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_4345052821 : Nat.Prime 4345052821 := by
  apply pocklington_prime 33 4345052821 3 51060 [(1979, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1979
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_26206240483 : Nat.Prime 26206240483 := by
  apply pocklington_prime 35 26206240483 2 18 [(51817, 1), (28097, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_51817
    · exact prime_28097
  · decide +kernel
  · decide +kernel

private theorem prime_27020646473 : Nat.Prime 27020646473 := by
  apply pocklington_prime 35 27020646473 2 47576 [(567947, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_567947
  · decide +kernel
  · decide +kernel

private theorem prime_28189415209 : Nat.Prime 28189415209 := by
  apply pocklington_prime 35 28189415209 2 456 [(21821, 1), (2833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_21821
    · exact prime_2833
  · decide +kernel
  · decide +kernel

private theorem prime_47708294713 : Nat.Prime 47708294713 := by
  apply pocklington_prime 36 47708294713 3 16536 [(47297, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_47297
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_54041292947 : Nat.Prime 54041292947 := by
  apply pocklington_prime 36 54041292947 2 2 [(27020646473, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_27020646473
  · decide +kernel
  · decide +kernel

private theorem prime_70212861163 : Nat.Prime 70212861163 := by
  apply pocklington_prime 37 70212861163 2 414 [(169596283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_169596283
  · decide +kernel
  · decide +kernel

private theorem prime_104619052523 : Nat.Prime 104619052523 := by
  apply pocklington_prime 37 104619052523 2 142 [(736753891, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_736753891
  · decide +kernel
  · decide +kernel

private theorem prime_209238105047 : Nat.Prime 209238105047 := by
  apply pocklington_prime 38 209238105047 2 2 [(104619052523, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_104619052523
  · decide +kernel
  · decide +kernel

private theorem prime_368140581013 : Nat.Prime 368140581013 := by
  apply pocklington_prime 39 368140581013 3 732 [(38767, 1), (12973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_38767
    · exact prime_12973
  · decide +kernel
  · decide +kernel

private theorem prime_582049312001 : Nat.Prime 582049312001 := by
  apply pocklington_prime 40 582049312001 3 99125 [(22937, 1), (2, 8)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_22937
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_588296418607 : Nat.Prime 588296418607 := by
  apply pocklington_prime 40 588296418607 2 7254 [(25447, 1), (3187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_25447
    · exact prime_3187
  · decide +kernel
  · decide +kernel

private theorem prime_667055378149 : Nat.Prime 667055378149 := by
  apply pocklington_prime 40 667055378149 3 183732 [(3461, 1), (1049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3461
    · exact prime_1049
  · decide +kernel
  · decide +kernel

private theorem prime_1850606222039 : Nat.Prime 1850606222039 := by
  apply pocklington_prime 41 1850606222039 2 12362 [(149701199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_149701199
  · decide +kernel
  · decide +kernel

private theorem prime_2527663001869 : Nat.Prime 2527663001869 := by
  apply pocklington_prime 42 2527663001869 2 36 [(70212861163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_70212861163
  · decide +kernel
  · decide +kernel

private theorem prime_3457636867367 : Nat.Prime 3457636867367 := by
  apply pocklington_prime 42 3457636867367 2 9746 [(354774971, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_354774971
  · decide +kernel
  · decide +kernel

private theorem prime_3661534852957 : Nat.Prime 3661534852957 := by
  apply pocklington_prime 42 3661534852957 2 902628 [(4056527, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4056527
  · decide +kernel
  · decide +kernel

private theorem prime_9004169635697 : Nat.Prime 9004169635697 := by
  apply pocklington_prime 44 9004169635697 2 16 [(1167919, 1), (481849, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1167919
    · exact prime_481849
  · decide +kernel
  · decide +kernel

private theorem prime_44969908668829 : Nat.Prime 44969908668829 := by
  apply pocklington_prime 46 44969908668829 2 1716 [(26206240483, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_26206240483
  · decide +kernel
  · decide +kernel

private theorem prime_74234776600507 : Nat.Prime 74234776600507 := by
  apply pocklington_prime 47 74234776600507 2 60414 [(39443, 1), (31153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_39443
    · exact prime_31153
  · decide +kernel
  · decide +kernel

private theorem prime_78178958558557 : Nat.Prime 78178958558557 := by
  apply pocklington_prime 47 78178958558557 2 1173756 [(66605801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_66605801
  · decide +kernel
  · decide +kernel

private theorem prime_102522975882797 : Nat.Prime 102522975882797 := by
  apply pocklington_prime 47 102522975882797 2 28 [(3661534852957, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3661534852957
  · decide +kernel
  · decide +kernel

private theorem prime_324383990983279 : Nat.Prime 324383990983279 := by
  apply pocklington_prime 49 324383990983279 2 13064826 [(24828803, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_24828803
  · decide +kernel
  · decide +kernel

private theorem prime_5024326656718927 : Nat.Prime 5024326656718927 := by
  apply pocklington_prime 53 5024326656718927 2 558 [(9004169635697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9004169635697
  · decide +kernel
  · decide +kernel

private theorem prime_36753039569694541 : Nat.Prime 36753039569694541 := by
  apply pocklington_prime 56 36753039569694541 2 19860 [(1850606222039, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1850606222039
  · decide +kernel
  · decide +kernel

private theorem prime_69720197970688609 : Nat.Prime 69720197970688609 := by
  apply pocklington_prime 56 69720197970688609 2 20131104 [(3463307227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3463307227
  · decide +kernel
  · decide +kernel

private theorem prime_70962515879412163 : Nat.Prime 70962515879412163 := by
  apply pocklington_prime 56 70962515879412163 2 1578 [(44969908668829, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_44969908668829
  · decide +kernel
  · decide +kernel

private theorem prime_72223154705855521 : Nat.Prime 72223154705855521 := by
  apply pocklington_prime 57 72223154705855521 2 77317920 [(934106281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_934106281
  · decide +kernel
  · decide +kernel

private theorem prime_2035259884744589189 : Nat.Prime 2035259884744589189 := by
  apply pocklington_prime 61 2035259884744589189 3 9727004 [(209238105047, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_209238105047
  · decide +kernel
  · decide +kernel

private theorem prime_5488347970873477441 : Nat.Prime 5488347970873477441 := by
  apply pocklington_prime 63 5488347970873477441 2 4057920 [(5661779, 1), (238883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5661779
    · exact prime_238883
  · decide +kernel
  · decide +kernel

private theorem prime_7824641507860777351 : Nat.Prime 7824641507860777351 := by
  apply pocklington_prime 63 7824641507860777351 2 144790050 [(54041292947, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_54041292947
  · decide +kernel
  · decide +kernel

private theorem prime_26969455685328761021 : Nat.Prime 26969455685328761021 := by
  apply pocklington_prime 65 26969455685328761021 3 956722780 [(28189415209, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_28189415209
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1764571771066138286467 : Nat.Prime 1764571771066138286467 :=
  ECPP.compact_sound 1764571771066138286467 0 952141763884835103795 180162642939854270252 2527663001869 prime_2527663001869 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_41970931733539745406893 : Nat.Prime 41970931733539745406893 :=
  ECPP.compact_sound 41970931733539745406893 1 4780823579254311949109 10260117802600463488237 102522975882797 prime_102522975882797 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_53849402440125176806303 : Nat.Prime 53849402440125176806303 :=
  ECPP.compact_sound 53849402440125176806303 0 12676095439868273022920 9988330006254519084376 588296418607 prime_588296418607 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_120729474561844723249189 : Nat.Prime 120729474561844723249189 :=
  ECPP.compact_sound 120729474561844723249189 0 88777808803274564116693 94619442610311641254522 74234776600507 prime_74234776600507 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_126193846763508984583381 : Nat.Prime 126193846763508984583381 :=
  ECPP.compact_sound 126193846763508984583381 0 51094403646305725010194 115655274459922130526367 78178958558557 prime_78178958558557 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1279657491936748623858667 : Nat.Prime 1279657491936748623858667 :=
  ECPP.compact_sound 1279657491936748623858667 0 744066804257835023845785 505189542386813710066600 324383990983279 prime_324383990983279 (by decide +kernel)

private theorem prime_26940527389021586346998869 : Nat.Prime 26940527389021586346998869 := by
  apply pocklington_prime 85 26940527389021586346998869 3 733014948 [(36753039569694541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36753039569694541
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_80618421992008472445778621 : Nat.Prime 80618421992008472445778621 :=
  ECPP.compact_sound 80618421992008472445778621 0 74971048448873815931619717 58971166783751418621558393 1279657491936748623858667 prime_1279657491936748623858667 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_210465369199099100911636183 : Nat.Prime 210465369199099100911636183 :=
  ECPP.compact_sound 210465369199099100911636183 0 83373563669621742968659838 102731036511123970191218878 5024326656718927 prime_5024326656718927 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_267973349548336655819377261 : Nat.Prime 267973349548336655819377261 :=
  ECPP.compact_sound 267973349548336655819377261 0 30511739137318060635787651 211801826683561370788827071 72223154705855521 prime_72223154705855521 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_684167032420422429218600941 : Nat.Prime 684167032420422429218600941 :=
  ECPP.compact_sound 684167032420422429218600941 0 631315854560907430136639327 167590768940899516693209304 70962515879412163 prime_70962515879412163 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_333056280744287022782154130753 : Nat.Prime 333056280744287022782154130753 :=
  ECPP.compact_sound 333056280744287022782154130753 0 291624764379574496454154530093 247147135453536961117986224588 120729474561844723249189 prime_120729474561844723249189 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_502340346136939736695391222101 : Nat.Prime 502340346136939736695391222101 :=
  ECPP.compact_sound 502340346136939736695391222101 0 174066508750116050746123087471 241904489181581812654638839618 7824641507860777351 prime_7824641507860777351 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1830758155489586347782416397421 : Nat.Prime 1830758155489586347782416397421 :=
  ECPP.compact_sound 1830758155489586347782416397421 0 590817457675128924883565285755 1494313050214993849887472644896 5488347970873477441 prime_5488347970873477441 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3385836026574025144947910893473 : Nat.Prime 3385836026574025144947910893473 :=
  ECPP.compact_sound 3385836026574025144947910893473 1 2479925047860317886427823571647 695228650802493155702889169128 41970931733539745406893 prime_41970931733539745406893 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15147997503268367863387974771833 : Nat.Prime 15147997503268367863387974771833 :=
  ECPP.compact_sound 15147997503268367863387974771833 1 11760700006795764545862681907369 4061264560334236944181169649756 267973349548336655819377261 prime_267973349548336655819377261 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1217028250901031564167556435700801 : Nat.Prime 1217028250901031564167556435700801 :=
  ECPP.compact_sound 1217028250901031564167556435700801 0 941331048427702072852275115656215 1047612537730599664638644515882476 1764571771066138286467 prime_1764571771066138286467 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3220704426830720603443193041212913 : Nat.Prime 3220704426830720603443193041212913 :=
  ECPP.compact_sound 3220704426830720603443193041212913 0 925975206214777818113442675817061 935107160965844550786066106242843 80618421992008472445778621 prime_80618421992008472445778621 (by decide +kernel)

private theorem prime_9488884249178670005281872019163087 : Nat.Prime 9488884249178670005281872019163087 := by
  apply pocklington_prime 113 9488884249178670005281872019163087 2 39362 [(69720197970688609, 1), (3457636867367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_69720197970688609
    · exact prime_3457636867367
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_86195090704478938112718597413158129 : Nat.Prime 86195090704478938112718597413158129 :=
  ECPP.compact_sound 86195090704478938112718597413158129 0 70827772628799332273530090958616722 41790181481346242905160532709941872 53849402440125176806303 prime_53849402440125176806303 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1861383721930460299372199903187085981 : Nat.Prime 1861383721930460299372199903187085981 :=
  ECPP.compact_sound 1861383721930460299372199903187085981 0 1197511779932561941986185354707495270 109574750848397904933213224181011837 684167032420422429218600941 prime_684167032420422429218600941 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2179286549903060763817498752721888777 : Nat.Prime 2179286549903060763817498752721888777 :=
  ECPP.compact_sound 2179286549903060763817498752721888777 0 474837031160275651721233231636004395 1162684430559961903493727836948176555 210465369199099100911636183 prime_210465369199099100911636183 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_80556259123889983718805348094096941437 : Nat.Prime 80556259123889983718805348094096941437 :=
  ECPP.compact_sound 80556259123889983718805348094096941437 1 287125394471527007387121523400792376 25865558654995172928152823145512415386 3220704426830720603443193041212913 prime_3220704426830720603443193041212913 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_145527161670989856147140531803563550519 : Nat.Prime 145527161670989856147140531803563550519 :=
  ECPP.compact_sound 145527161670989856147140531803563550519 0 113060879816967525696771600153045258505 116456835696250888448723958470268276642 1830758155489586347782416397421 prime_1830758155489586347782416397421 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_625424930568634660637316207288526157209 : Nat.Prime 625424930568634660637316207288526157209 :=
  ECPP.compact_sound 625424930568634660637316207288526157209 0 70672893980944938201604275776136018649 285448335167260461648195317595547718114 1861383721930460299372199903187085981 prime_1861383721930460299372199903187085981 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11014823848924604514332507121457947815083 : Nat.Prime 11014823848924604514332507121457947815083 :=
  ECPP.compact_sound 11014823848924604514332507121457947815083 11014823848924604514332507121457896147208 6467396638786476898990634779081594646558 2521782600131810824110614789075228162152 15147997503268367863387974771833 prime_15147997503268367863387974771833 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_32644583930176545165869738079218059677523 : Nat.Prime 32644583930176545165869738079218059677523 :=
  ECPP.compact_sound 32644583930176545165869738079218059677523 0 1173387558683694543808591968852195935059 575895969716782068605331868568771583725 126193846763508984583381 prime_126193846763508984583381 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_858729722260667226441155622992575061831597 : Nat.Prime 858729722260667226441155622992575061831597 :=
  ECPP.compact_sound 858729722260667226441155622992575061831597 1 333551134744127465652576269164991385930171 731125041145110837191403437986761306174252 80556259123889983718805348094096941437 prime_80556259123889983718805348094096941437 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3819416319830655784408499222862862750393753 : Nat.Prime 3819416319830655784408499222862862750393753 :=
  ECPP.compact_sound 3819416319830655784408499222862862750393753 0 794645266482842117387487457144795327463713 2388052328086873883167363240757746722355720 32644583930176545165869738079218059677523 prime_32644583930176545165869738079218059677523 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_104953808448583719670886859293675314834193011 : Nat.Prime 104953808448583719670886859293675314834193011 :=
  ECPP.compact_sound 104953808448583719670886859293675314834193011 0 83604263212250300120940043188224775404786938 24871110427967720010271420513456210195949671 625424930568634660637316207288526157209 prime_625424930568634660637316207288526157209 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_196454996390018296692849355020410932594363699 : Nat.Prime 196454996390018296692849355020410932594363699 :=
  ECPP.compact_sound 196454996390018296692849355020410932594363699 0 192360888003522372343017466330709974671017504 160797597108859043496934717549034978973140617 333056280744287022782154130753 prime_333056280744287022782154130753 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_330014730866252544843359785230879626977300429 : Nat.Prime 330014730866252544843359785230879626977300429 :=
  ECPP.compact_sound 330014730866252544843359785230879626977300429 0 171588000024975370681985637307085213222955854 79499000881426838270174038349144685737696683 1217028250901031564167556435700801 prime_1217028250901031564167556435700801 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2220063566767168472632793468897983753547787613 : Nat.Prime 2220063566767168472632793468897983753547787613 :=
  ECPP.compact_sound 2220063566767168472632793468897983753547787613 0 607098872647146202809450358438387329019615398 2078133079246265455981994232267755542181816671 86195090704478938112718597413158129 prime_86195090704478938112718597413158129 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_114193878466223527772144221955949216864968539889 : Nat.Prime 114193878466223527772144221955949216864968539889 :=
  ECPP.compact_sound 114193878466223527772144221955949216864968539889 32548462355615361436804152859693677262236495770 46102155635254856791140297008263546875996203868 51227082809686918003153829476781965339182666832 858729722260667226441155622992575061831597 prime_858729722260667226441155622992575061831597 (by decide +kernel)

private theorem prime_242259342214471527229740078350274939255199757693 : Nat.Prime 242259342214471527229740078350274939255199757693 := by
  apply pocklington_prime 158 242259342214471527229740078350274939255199757693 2 25530856510916 [(9488884249178670005281872019163087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9488884249178670005281872019163087
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_271027021601354033238734611953745660107990530011 : Nat.Prime 271027021601354033238734611953745660107990530011 :=
  ECPP.compact_sound 271027021601354033238734611953745660107990530011 0 52100995232976717083675296395169245022033615947 23344706285150554979555872599682661498832510243 11014823848924604514332507121457947815083 prime_11014823848924604514332507121457947815083 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_417523314418607967728399777996908305139755768133 : Nat.Prime 417523314418607967728399777996908305139755768133 :=
  ECPP.compact_sound 417523314418607967728399777996908305139755768133 1 89483253758225483377966487786623254977190612630 262951601321414955946710515000809391490911637922 3819416319830655784408499222862862750393753 prime_3819416319830655784408499222862862750393753 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12878494857324639309967272843870056724893239097821 : Nat.Prime 12878494857324639309967272843870056724893239097821 :=
  ECPP.compact_sound 12878494857324639309967272843870056724893239097821 0 10239024758498740549859362712519457717664583906348 12355557570134120977803090300471604429726503615317 330014730866252544843359785230879626977300429 prime_330014730866252544843359785230879626977300429 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35166771277299207617218579414627984538123407806487 : Nat.Prime 35166771277299207617218579414627984538123407806487 :=
  ECPP.compact_sound 35166771277299207617218579414627984538123407806487 35166771277299207617218579414627984535770547965975 5509665394710868965636553403684844247250206414160 17155210364520228646393049050506553718340011483283 145527161670989856147140531803563550519 prime_145527161670989856147140531803563550519 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_36423646342917213083226241720247339695891928016577 : Nat.Prime 36423646342917213083226241720247339695891928016577 :=
  ECPP.compact_sound 36423646342917213083226241720247339695891928016577 0 17085847593433177411847687489214545417488183327267 7541774902495694703484026869137468614420808030995 2179286549903060763817498752721888777 prime_2179286549903060763817498752721888777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_629874289757625970797324183583947205009200709173541 : Nat.Prime 629874289757625970797324183583947205009200709173541 :=
  ECPP.compact_sound 629874289757625970797324183583947205009200709173541 629874289757625970797324183583947205009200709173540 166571752168610920255426219739725282970156115474649 381667056287116388464220225420134604384968133339404 242259342214471527229740078350274939255199757693 prime_242259342214471527229740078350274939255199757693 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14822721665251550043136812546776935336304380630046929 : Nat.Prime 14822721665251550043136812546776935336304380630046929 :=
  ECPP.compact_sound 14822721665251550043136812546776935336304380630046929 0 11364022707554007131041580162960023643785530179887922 6734468434530283010399532366623736907107092409950204 104953808448583719670886859293675314834193011 prime_104953808448583719670886859293675314834193011 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_127026673616840070525018561077369177754481757997723169 : Nat.Prime 127026673616840070525018561077369177754481757997723169 :=
  ECPP.compact_sound 127026673616840070525018561077369177754481757997723169 0 45198529951420215668121385153759030751938395529743898 107901506842266413602182294412989689875917431749767430 2220063566767168472632793468897983753547787613 prime_2220063566767168472632793468897983753547787613 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_587847748671333554529425772948758023185833776730588809 : Nat.Prime 587847748671333554529425772948758023185833776730588809 :=
  ECPP.compact_sound 587847748671333554529425772948758023185833776730588809 0 158761316934770143358783155917295206411999059862640449 76523968968477764080770588264381714119130181561393369 35166771277299207617218579414627984538123407806487 prime_35166771277299207617218579414627984538123407806487 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_50902080564527017360173061387390051814344996542268977221 : Nat.Prime 50902080564527017360173061387390051814344996542268977221 :=
  ECPP.compact_sound 50902080564527017360173061387390051814344996542268977221 50902080564527017360173061387390051814344994189409136709 2443776434898791415455069153822642754640051197655846480 46573422754618138041462389433037787378359204907585612732 417523314418607967728399777996908305139755768133 prime_417523314418607967728399777996908305139755768133 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_84650075808672031852237311286453425335159796725848703941 : Nat.Prime 84650075808672031852237311286453425335159796725848703941 :=
  ECPP.compact_sound 84650075808672031852237311286453425335159796725848703941 0 49696731577847848239627209375718645122584419449324771825 34990827677872280285379166780218757234596319780636801962 587847748671333554529425772948758023185833776730588809 prime_587847748671333554529425772948758023185833776730588809 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_93491631781994291906413660951010052976306161721305451541 : Nat.Prime 93491631781994291906413660951010052976306161721305451541 :=
  ECPP.compact_sound 93491631781994291906413660951010052976306161721305451541 93491631781994291906413660951010052976306161721253783666 39735203339263949133597017377258650118429700873278609321 73471552577669027751199462963965288429205764359863903203 127026673616840070525018561077369177754481757997723169 prime_127026673616840070525018561077369177754481757997723169 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_555850725582186499901229818130507239336978604310040496583 : Nat.Prime 555850725582186499901229818130507239336978604310040496583 :=
  ECPP.compact_sound 555850725582186499901229818130507239336978604310040496583 555850725582186499901229818130507239334630326354481072583 63611755559430352754519831606454274616124866131836875597 77858473486308374359038148202897081863640456349667179351 12878494857324639309967272843870056724893239097821 prime_12878494857324639309967272843870056724893239097821 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_637732776925782689055918223030575058125535835503239541769 : Nat.Prime 637732776925782689055918223030575058125535835503239541769 :=
  ECPP.compact_sound 637732776925782689055918223030575058125535835503239541769 1 3560387176256773418564497105250999999382458091395746589 446378706178002802196765441580113790907032908827098511393 14822721665251550043136812546776935336304380630046929 prime_14822721665251550043136812546776935336304380630046929 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1088634410462536239863964090198780101770401107678670414613 : Nat.Prime 1088634410462536239863964090198780101770401107678670414613 :=
  ECPP.compact_sound 1088634410462536239863964090198780101770401107678670414613 0 381917874648096651335262656189820027902686141735397839611 763055239152004235971487228353113774856634350421064725945 629874289757625970797324183583947205009200709173541 prime_629874289757625970797324183583947205009200709173541 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1121590136141443702019112355907674646933159232871376080693 : Nat.Prime 1121590136141443702019112355907674646933159232871376080693 :=
  ECPP.compact_sound 1121590136141443702019112355907674646933159232871376080693 0 539862288346776708203850993118493339662123520142111899801 508752812217609299903072068971831628895068529893813924192 271027021601354033238734611953745660107990530011 prime_271027021601354033238734611953745660107990530011 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2129914893284886636639380780663095341702464561687921775061 : Nat.Prime 2129914893284886636639380780663095341702464561687921775061 :=
  ECPP.compact_sound 2129914893284886636639380780663095341702464561687921775061 0 1798339358455739942792269734972744578166264428871537746438 755268317944554038417850766151612396034529507702893208215 196454996390018296692849355020410932594363699 prime_196454996390018296692849355020410932594363699 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22431802722828874040382247118378061303797749185796606077733 : Nat.Prime 22431802722828874040382247118378061303797749185796606077733 :=
  ECPP.compact_sound 22431802722828874040382247118378061303797749185796606077733 1 1952780135821104262528267306707721711367867916982448444418 2910035910666536269442071472310017474181714988036706904197 1121590136141443702019112355907674646933159232871376080693 prime_1121590136141443702019112355907674646933159232871376080693 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1312470596561293424590279552090794846127746699211379848676057429 : Nat.Prime 1312470596561293424590279552090794846127746699211379848676057429 :=
  ECPP.compact_sound 1312470596561293424590279552090794846127746699211379848676057429 1312470596561293424590279552090794846127681697499397791580889429 751309509242774700395218884326942812915768646855390298612230091 1265069957775303415368083815533375384806808842043124016915137779 2129914893284886636639380780663095341702464561687921775061 prime_2129914893284886636639380780663095341702464561687921775061 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1487318247734445664373504512936887814458579215635642055612718773 : Nat.Prime 1487318247734445664373504512936887814458579215635642055612718773 :=
  ECPP.compact_sound 1487318247734445664373504512936887814458579215635642055612718773 1487318247734445664373504512936887814458579215635642055561050898 153364533091381102070459895560921590417473340892181214018066865 475428794387456804640111556790539761906228112864371320749433508 22431802722828874040382247118378061303797749185796606077733 prime_22431802722828874040382247118378061303797749185796606077733 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4033770130256975794056113210716863683017711293025871395022341811 : Nat.Prime 4033770130256975794056113210716863683017711293025871395022341811 :=
  ECPP.compact_sound 4033770130256975794056113210716863683017711293025871395022341811 4033770130256975794056113210716863683017711293025869042162501299 3217569052775983370429773614310169875561504648651596582604411683 3707895686288145525313718349447621276796402342301447398501012136 84650075808672031852237311286453425335159796725848703941 prime_84650075808672031852237311286453425335159796725848703941 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29456027876381546503768878601231035511418776442212360302239478281 : Nat.Prime 29456027876381546503768878601231035511418776442212360302239478281 :=
  ECPP.compact_sound 29456027876381546503768878601231035511418776442212360302239478281 2063589876972460604667256565153265198664331380791554783227427653 23529445665253965116677176078698467618442035908249464738668216403 13709044173874947644878561692635112326005278231118526611682276063 36423646342917213083226241720247339695891928016577 prime_36423646342917213083226241720247339695891928016577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_146198956122089173371594877778923939980955865504608315393069907959 : Nat.Prime 146198956122089173371594877778923939980955865504608315393069907959 :=
  ECPP.compact_sound 146198956122089173371594877778923939980955865504608315393069907959 146198956122089173371594877778923939980955865502260037437510483959 99922922698009994780951713687884796137343648718516691076558460114 120545423152075733736331650568219771060661575135764582150843321759 1088634410462536239863964090198780101770401107678670414613 prime_1088634410462536239863964090198780101770401107678670414613 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1769374570973687468603317842924179123131277299661418265020736360061 : Nat.Prime 1769374570973687468603317842924179123131277299661418265020736360061 :=
  ECPP.compact_sound 1769374570973687468603317842924179123131277299661418265020736360061 1674477059168821763653991781951326589605882137731990301490337610296 597689013801964280443104341543473632735415684139246912436706846858 1359195279793866033630874005522037117351046978216127162217945882459 637732776925782689055918223030575058125535835503239541769 prime_637732776925782689055918223030575058125535835503239541769 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_507810501869448303489152220919239387939045486526852823982364254407747 : Nat.Prime 507810501869448303489152220919239387939045486526852823982364254407747 :=
  ECPP.compact_sound 507810501869448303489152220919239387939045486526852823982364254407747 419275668487094951484016479260689529360553870974949643006244600073929 319786994995773003925328805628682709639502001306607144588858432580776 388896623707502686811927933971888429432113779183203290168980845820768 1769374570973687468603317842924179123131277299661418265020736360061 prime_1769374570973687468603317842924179123131277299661418265020736360061 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_615100774114599454091701722950906510937760594592980904866755214402721 : Nat.Prime 615100774114599454091701722950906510937760594592980904866755214402721 :=
  ECPP.compact_sound 615100774114599454091701722950906510937760594592980904866755214402721 181351419091232820401657210940046301674720822931059653943849061759824 581286251065454336440732393287978836058991287210303053619140257850950 432430220965235980082743348293104549151531643540334616554731566349612 29456027876381546503768878601231035511418776442212360302239478281 prime_29456027876381546503768878601231035511418776442212360302239478281 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17779674352541568686056950230674537886466445338206904137426815691840987 : Nat.Prime 17779674352541568686056950230674537886466445338206904137426815691840987 :=
  ECPP.compact_sound 17779674352541568686056950230674537886466445338206904137426815691840987 17779674352541568686056950230674537886466445338206904137424462832000475 10211847075041081053568641867531827460697642874542134432238138869275675 3890010511026934264375400824440420485497115338283723583503530311741649 555850725582186499901229818130507239336978604310040496583 prime_555850725582186499901229818130507239336978604310040496583 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_179257107159915251131670733984491503109444372743393921037280736535457709 : Nat.Prime 179257107159915251131670733984491503109444372743393921037280736535457709 :=
  ECPP.compact_sound 179257107159915251131670733984491503109444372743393921037280736535457709 3391094784 12124963552056562697835377376979766754424452050027246351635753006700747 137029193822093257329608681634309428795231550704610853660248000899755179 507810501869448303489152220919239387939045486526852823982364254407747 prime_507810501869448303489152220919239387939045486526852823982364254407747 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5918377526193953345654158109965504073069441603477383699602208521751099769 : Nat.Prime 5918377526193953345654158109965504073069441603477383699602208521751099769 :=
  ECPP.compact_sound 5918377526193953345654158109965504073069441603477383699602208521751099769 4163683298536747065455530375202320291224965201141022478967464879024939224 2452107138673713867010709552339762356137743446789869560303343460689705278 2523194883730152648917718642653236170919617508455333308039691166098902504 4033770130256975794056113210716863683017711293025871395022341811 prime_4033770130256975794056113210716863683017711293025871395022341811 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4914619351116615841496314586506588422946938210970622232038777260696904877211 : Nat.Prime 4914619351116615841496314586506588422946938210970622232038777260696904877211 :=
  ECPP.compact_sound 4914619351116615841496314586506588422946938210970622232038777260696904877211 4914619351116615841496314586506588422946731433291513904010077066677691565211 99243807123026534910696069730728665828070880874264220447028895714438885678 4496223136740485116185562063712460556959186454668092954220956491098956015914 1312470596561293424590279552090794846127746699211379848676057429 prime_1312470596561293424590279552090794846127746699211379848676057429 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_25736702011632670900901882300993160910896698577984477948193282003104041916517 : Nat.Prime 25736702011632670900901882300993160910896698577984477948193282003104041916517 :=
  ECPP.compact_sound 25736702011632670900901882300993160910896698577984477948193282003104041916517 8571345423903899418048385916669131316013976786189523927795824402129725670857 8209279727056656144050469395738672217294701522606922399533512436274411220849 21118018023661758656058382755603449965798249215263541573382290608085739248806 1487318247734445664373504512936887814458579215635642055612718773 prime_1487318247734445664373504512936887814458579215635642055612718773 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_437523934197755405315331999116883735484824949923044504548993012417388232193787 : Nat.Prime 437523934197755405315331999116883735484824949923044504548993012417388232193787 :=
  ECPP.compact_sound 437523934197755405315331999116883735484824949923044504548993012417388232193787 437523934197755405315331999116883735484824949923044504548990664139432672769787 204965808962013782541604761606446481091483021550393454236821511927309765823976 161309786299971286744229389381510833644574351459419457008666929295096260057220 25736702011632670900901882300993160910896698577984477948193282003104041916517 prime_25736702011632670900901882300993160910896698577984477948193282003104041916517 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_354735594916938130597566159544297757141361529201600690097563895730240299228504149 : Nat.Prime 354735594916938130597566159544297757141361529201600690097563895730240299228504149 :=
  ECPP.compact_sound 354735594916938130597566159544297757141361529201600690097563895730240299228504149 0 305213241672182261946270460226222908727804263620518531407465916879814119258373304 100381584422683432643758169936851745119194941296861191749055732253428421560649339 146198956122089173371594877778923939980955865504608315393069907959 prime_146198956122089173371594877778923939980955865504608315393069907959 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8902037194689456994671894330761142047768438798040338099301489124709460121935621007 : Nat.Prime 8902037194689456994671894330761142047768438798040338099301489124709460121935621007 :=
  ECPP.compact_sound 8902037194689456994671894330761142047768438798040338099301489124709460121935621007 8902037194689456994671894330761142047768438798040338099301489124709457769075780495 1838625192564761634498026886091123478638935603818544745719925050177081922050019576 6497328898170704771857877136568116248431853676653676143612762130957075519815983720 17779674352541568686056950230674537886466445338206904137426815691840987 prime_17779674352541568686056950230674537886466445338206904137426815691840987 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_58176637566377853418000850165264832171182866054487257780588606224890843332966778249 : Nat.Prime 58176637566377853418000850165264832171182866054487257780588606224890843332966778249 :=
  ECPP.compact_sound 58176637566377853418000850165264832171182866054487257780588606224890843332966778249 55451913486144310682899212632483481967985971896302609348995105302296054036453250379 36392077226427200844138529811383442787000909144488946312218600500777047652603786538 32181319975554118810773880038915134591977247908028079948246474069695003330480909500 354735594916938130597566159544297757141361529201600690097563895730240299228504149 prime_354735594916938130597566159544297757141361529201600690097563895730240299228504149 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_38200682723673302359930000057505788954529607610502490704626395751147960169776600378891 : Nat.Prime 38200682723673302359930000057505788954529607610502490704626395751147960169776600378891 :=
  ECPP.compact_sound 38200682723673302359930000057505788954529607610502490704626395751147960169776600378891 38200682723673302359930000057505788954529607610502490704626395751147960169776548711016 28023336550277243145866860919866226385313074151739739972387043586045089923993359604076 19280819256278790372586962326908187831046253773812260445490364410986553389830900996581 179257107159915251131670733984491503109444372743393921037280736535457709 prime_179257107159915251131670733984491503109444372743393921037280736535457709 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_192996166380867427644486669090901559595619730409234801271872525379358938984476912847141 : Nat.Prime 192996166380867427644486669090901559595619730409234801271872525379358938984476912847141 :=
  ECPP.compact_sound 192996166380867427644486669090901559595619730409234801271872525379358938984476912847141 32466567381172660957762855895025121343512108406600626557938462902327017475885984602149 2786763355511657536167795897297535458016766825020655259798396582872593300575128960574 57907680666452488646847802439536444990172933474712186255602491892938150938799463033356 8902037194689456994671894330761142047768438798040338099301489124709460121935621007 prime_8902037194689456994671894330761142047768438798040338099301489124709460121935621007 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3664503784326306587788084956337054168773860783188468692013046195960796941301080193763243 : Nat.Prime 3664503784326306587788084956337054168773860783188468692013046195960796941301080193763243 :=
  ECPP.compact_sound 3664503784326306587788084956337054168773860783188468692013046195960796941301080193763243 0 190377743457343457161658577781146542860247296204822339880085334739293128396582315957165 3391656972283084121708565173230392277050372474730905879347606579687285212352859798259217 4914619351116615841496314586506588422946938210970622232038777260696904877211 prime_4914619351116615841496314586506588422946938210970622232038777260696904877211 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_223817800078001878526829870336926417484588970758617539927793540356716860886244734962727571 : Nat.Prime 223817800078001878526829870336926417484588970758617539927793540356716860886244734962727571 :=
  ECPP.compact_sound 223817800078001878526829870336926417484588970758617539927793540356716860886244734962727571 0 192958252950242039183685899537589130252066193444602611760575275382429197095208919073649947 184507129948169867138371457910795741668609951033554795944171811317789282887463891352762534 38200682723673302359930000057505788954529607610502490704626395751147960169776600378891 prime_38200682723673302359930000057505788954529607610502490704626395751147960169776600378891 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3075915053166466998855779243114335394905483731246364568469789458701675774530957569057513789 : Nat.Prime 3075915053166466998855779243114335394905483731246364568469789458701675774530957569057513789 :=
  ECPP.compact_sound 3075915053166466998855779243114335394905483731246364568469789458701675774530957569057513789 65001711982057095168000 23977297385511001088494370950835770789826312880309843281864811431507056956423732398539893 2067660252804910034401292409912600466480199549950180276163441767578251945971630569767557339 437523934197755405315331999116883735484824949923044504548993012417388232193787 prime_437523934197755405315331999116883735484824949923044504548993012417388232193787 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4974350606733591750258793868238189628594989875251207897624963313342000887086387195867804080461 : Nat.Prime 4974350606733591750258793868238189628594989875251207897624963313342000887086387195867804080461 :=
  ECPP.compact_sound 4974350606733591750258793868238189628594989875251207897624963313342000887086387195867804080461 0 2716308239060295033816624521536190207256570567838793667848779426961171845578973620607664997199 3436384575015660186196397376305463215990826766161362038505099250056200491336742917981568955947 223817800078001878526829870336926417484588970758617539927793540356716860886244734962727571 prime_223817800078001878526829870336926417484588970758617539927793540356716860886244734962727571 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_47768093069521704905430001023673175395980514933725185848641456218136090657731059411996780014979 : Nat.Prime 47768093069521704905430001023673175395980514933725185848641456218136090657731059411996780014979 :=
  ECPP.compact_sound 47768093069521704905430001023673175395980514933725185848641456218136090657731059411996780014979 0 40143443905821070331257421942544082383643256451268329766228368617510167274074312278730841110226 18427959772883963566056334352811097188259261637631642029820866992569630495327987571169626453620 3664503784326306587788084956337054168773860783188468692013046195960796941301080193763243 prime_3664503784326306587788084956337054168773860783188468692013046195960796941301080193763243 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_568853974803826513438284929894020227335985358492480869992915057046400078539473982666271229860855060252777 : Nat.Prime 568853974803826513438284929894020227335985358492480869992915057046400078539473982666271229860855060252777 :=
  ECPP.compact_sound 568853974803826513438284929894020227335985358492480869992915057046400078539473982666271229860855060252777 0 488859385159131581953737903948330651245737692215411027196928272939551189800512819276871026207859653718232 481536848684235303933851731876679915184706997704010580945259521768456840557443007291847394074668113579148 4974350606733591750258793868238189628594989875251207897624963313342000887086387195867804080461 prime_4974350606733591750258793868238189628594989875251207897624963313342000887086387195867804080461 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_25563809570396273961271153112556052968852569950393380920632641173716284493378497129141411798786113372788423 : Nat.Prime 25563809570396273961271153112556052968852569950393380920632641173716284493378497129141411798786113372788423 :=
  ECPP.compact_sound 25563809570396273961271153112556052968852569950393380920632641173716284493378497129141411798786113372788423 0 11475122095173328330427212365563240944665095227080700293682348088800433168696170418702321875172438418246021 3716997343301283787791086490828724521383069138299306601873878351820259082646062429770100129792481091326913 47768093069521704905430001023673175395980514933725185848641456218136090657731059411996780014979 prime_47768093069521704905430001023673175395980514933725185848641456218136090657731059411996780014979 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_397602409190659401476692240351736149572134721894030382760504883929234431386760697572919699597931695341308077 : Nat.Prime 397602409190659401476692240351736149572134721894030382760504883929234431386760697572919699597931695341308077 :=
  ECPP.compact_sound 397602409190659401476692240351736149572134721894030382760504883929234431386760697572919699597931695341308077 381758105433839461177419465278602264716504325989711755510830921164266213121779181869178255750686088110920928 208047713056632774419959013715695454410402204400696607913013860276141682678291829745834099266592759986042115 131264847112620162426000202893043630306941083806749050966720027315745135569195013181504899674941319545167356 3075915053166466998855779243114335394905483731246364568469789458701675774530957569057513789 prime_3075915053166466998855779243114335394905483731246364568469789458701675774530957569057513789 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5156903247202852437152698357362017859950587342965574064265015608594453459050343267734125994167409299235009380977 : Nat.Prime 5156903247202852437152698357362017859950587342965574064265015608594453459050343267734125994167409299235009380977 :=
  ECPP.compact_sound 5156903247202852437152698357362017859950587342965574064265015608594453459050343267734125994167409299235009380977 2391683193445751140052063597614336304074648575572402803564496010008481517210989366820704988699112435024191120904 4371727483642131584650014370266838129422152701491609686269427205982671827199415350380731088160183289388616069055 4214078814227280131214600060641451462764233613286892752429951449110719990668571627636067082456623754693182662580 397602409190659401476692240351736149572134721894030382760504883929234431386760697572919699597931695341308077 prime_397602409190659401476692240351736149572134721894030382760504883929234431386760697572919699597931695341308077 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_664495031428099460499314465208087217554318660621426180004103957111078047959813463377332145900668981990956870059673 : Nat.Prime 664495031428099460499314465208087217554318660621426180004103957111078047959813463377332145900668981990956870059673 :=
  ECPP.compact_sound 664495031428099460499314465208087217554318660621426180004103957111078047959813463377332145900668981990956870059673 0 154030559915140487806971767065089216292819710983887749853215487268218692373221380671370399627467621923728347146911 466137535030423289261459986896699109146240826818329520284300775777895431677290622616911580304625085964737695983167 25563809570396273961271153112556052968852569950393380920632641173716284493378497129141411798786113372788423 prime_25563809570396273961271153112556052968852569950393380920632641173716284493378497129141411798786113372788423 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6344605186179253903503336647082887814323179916295792214556339409713466237887733417490935447593055377134874554491099409 : Nat.Prime 6344605186179253903503336647082887814323179916295792214556339409713466237887733417490935447593055377134874554491099409 :=
  ECPP.compact_sound 6344605186179253903503336647082887814323179916295792214556339409713466237887733417490935447593055377134874554491099409 6229289468071418964659179474259558005044338508225819037489055352357020040685716035768048173514658274455560616688056435 4437564978310095792555508921207494834737796471940289818104570516848796199284068918221899439029080516710191586682864025 3922723512102716620816971265466658932750739901031911858162595738349305259564303786799991113189988338840084846428339161 568853974803826513438284929894020227335985358492480869992915057046400078539473982666271229860855060252777 prime_568853974803826513438284929894020227335985358492480869992915057046400078539473982666271229860855060252777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2580427064481336713601649054408375468739009150116494243166637952389381271483156688336117735695865845712335462734367632912573 : Nat.Prime 2580427064481336713601649054408375468739009150116494243166637952389381271483156688336117735695865845712335462734367632912573 :=
  ECPP.compact_sound 2580427064481336713601649054408375468739009150116494243166637952389381271483156688336117735695865845712335462734367632912573 2509911653733042914973245945790824468095364512204215664291553624611754973338977630789335713051784076447628333288524780016439 916526036181602310015573865211849450690962609117531097634339055002496355869350302915338377132083364948722863965231938513131 2159211431207344216639475952381052817010969529037935359783425117930887058233613877338628298610904134809393809606233744634039 6344605186179253903503336647082887814323179916295792214556339409713466237887733417490935447593055377134874554491099409 prime_6344605186179253903503336647082887814323179916295792214556339409713466237887733417490935447593055377134874554491099409 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_144503915610954855961692347046869026249384512406523677617331725527057582499303726753040820696185082997575648293627641559597093 : Nat.Prime 144503915610954855961692347046869026249384512406523677617331725527057582499303726753040820696185082997575648293627641559597093 :=
  ECPP.compact_sound 144503915610954855961692347046869026249384512406523677617331725527057582499303726753040820696185082997575648293627641559597093 122262703012000358177807268933003690972243154222553730797280007436913029826748917465569428379034165480089611782276029043614910 110390126126823052980566239547808776968944572365708544543262657554814545994767302031291576180911898643253460336520107116721944 7098366072234211346030825411102976838659206409527469541557672805292910423053094100194161237096875763506821467953549630379199 2580427064481336713601649054408375468739009150116494243166637952389381271483156688336117735695865845712335462734367632912573 prime_2580427064481336713601649054408375468739009150116494243166637952389381271483156688336117735695865845712335462734367632912573 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_424727374514934101350465302453334663721422445269603914658744701067623891755914149151246560791254602897032607187282289308063888554859645699 : Nat.Prime 424727374514934101350465302453334663721422445269603914658744701067623891755914149151246560791254602897032607187282289308063888554859645699 :=
  ECPP.compact_sound 424727374514934101350465302453334663721422445269603914658744701067623891755914149151246560791254602897032607187282289308063888554859645699 144084627607294182270098009331158943246322514650794548536554357082514185836571750919658791128313279987062815939809106221253990057584302899 353922729619675290689263038784541445821083626223974497826491967904737194709468094475292655397974004784607601892712620948368199579110008126 322064659860577454967545194517640220948337474237050238087763617090597585118463294953535204891143689592746262101774446358610302350065540225 664495031428099460499314465208087217554318660621426180004103957111078047959813463377332145900668981990956870059673 prime_664495031428099460499314465208087217554318660621426180004103957111078047959813463377332145900668981990956870059673 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_49693102818247289858004440387040155655406426096543658015073130024911981339880691220544399382341249054440829817727364540457725245117397417801 : Nat.Prime 49693102818247289858004440387040155655406426096543658015073130024911981339880691220544399382341249054440829817727364540457725245117397417801 :=
  ECPP.compact_sound 49693102818247289858004440387040155655406426096543658015073130024911981339880691220544399382341249054440829817727364540457725245117397417801 0 48729048287402548591979921980287645146926030285691195682129786792395452729219216008892683278918168762073022818279318113166128297901207772922 41405268510144233447445124926590042362043110606987816331895940874710570586617782231557341418616268664852129944579549106043382826698755991362 424727374514934101350465302453334663721422445269603914658744701067623891755914149151246560791254602897032607187282289308063888554859645699 prime_424727374514934101350465302453334663721422445269603914658744701067623891755914149151246560791254602897032607187282289308063888554859645699 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_53077004347758657308175110759636042094916982088013894951267549887088387614781652932559953216531569573230286297650375547349271901028310112963968113 : Nat.Prime 53077004347758657308175110759636042094916982088013894951267549887088387614781652932559953216531569573230286297650375547349271901028310112963968113 :=
  ECPP.compact_sound 53077004347758657308175110759636042094916982088013894951267549887088387614781652932559953216531569573230286297650375547349271901028310112963968113 0 41340785555985108244783560330345978856167836425249159316415395132972205737398754428905016822724176935752768437589529297821988110795386986517824162 29436384815114946479664317060639906758741509986773049687044696753549772455721068361688012049275402982856151008462343363800205502593010925791474042 49693102818247289858004440387040155655406426096543658015073130024911981339880691220544399382341249054440829817727364540457725245117397417801 prime_49693102818247289858004440387040155655406426096543658015073130024911981339880691220544399382341249054440829817727364540457725245117397417801 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_75813172528013959970189577907122835463164990009761903123451458356895501075302283644878291562871218007339478126715123399813833505388436290887027457408853087 : Nat.Prime 75813172528013959970189577907122835463164990009761903123451458356895501075302283644878291562871218007339478126715123399813833505388436290887027457408853087 :=
  ECPP.compact_sound 75813172528013959970189577907122835463164990009761903123451458356895501075302283644878291562871218007339478126715123399813833505388436290887027457408853087 0 42903351406040732996418853799254105677331376806451594880122905210544778242899822551458236365517591272328477151408779447325525836730265285600870945806626357 50734807702282511854167850671103122788908476163726675722687261966386491725728611771352826757366874558306696260289898602167638418061924560671715279335178537 53077004347758657308175110759636042094916982088013894951267549887088387614781652932559953216531569573230286297650375547349271901028310112963968113 prime_53077004347758657308175110759636042094916982088013894951267549887088387614781652932559953216531569573230286297650375547349271901028310112963968113 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4223324402018073668059350816472091795146532098473806337298110390687577678401864379199518988184521412300922579920479965591410846294598033609960111752808376581079 : Nat.Prime 4223324402018073668059350816472091795146532098473806337298110390687577678401864379199518988184521412300922579920479965591410846294598033609960111752808376581079 :=
  ECPP.compact_sound 4223324402018073668059350816472091795146532098473806337298110390687577678401864379199518988184521412300922579920479965591410846294598033609960111752808376581079 4223324402018073668059350816472091795146532098473806337298110390687577678401864379199518988184521412300922579920479965591410846294598033609960111752804985486295 143291039309658964134580709506609369885763080769068307468158732074676385334048181731198853928914142645695467786728114038139626194434733172350419365174325808106 3522984258612871656191385914029142689809515907614080568012978144943762639373768148556975003698255849005810593435548787920184713396297633946219476703178663409280 75813172528013959970189577907122835463164990009761903123451458356895501075302283644878291562871218007339478126715123399813833505388436290887027457408853087 prime_75813172528013959970189577907122835463164990009761903123451458356895501075302283644878291562871218007339478126715123399813833505388436290887027457408853087 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_237570444262320679975674602128188107660582723603348554085693305696957619565461675072567318093230152320276942948833453181300439067756278540697287668023342488392080511 : Nat.Prime 237570444262320679975674602128188107660582723603348554085693305696957619565461675072567318093230152320276942948833453181300439067756278540697287668023342488392080511 :=
  ECPP.compact_sound 237570444262320679975674602128188107660582723603348554085693305696957619565461675072567318093230152320276942948833453181300439067756278540697287668023342488392080511 142065869509051432216673060074589676349919342709279272510479601972420952611973996580150533750563993827322369594461762534789157171941270791393776625642658273407155475 116790927920245144214088274939678170430892769745006926330551332818962441739241232815557559988929000074528085162187269199777937611433705914947839134069710299962815664 41241859860239111300646179012281468112499417109595587283396813586221898229079516630440447203056721888559033332536791890319174668908685785956578958596274347862445868 4223324402018073668059350816472091795146532098473806337298110390687577678401864379199518988184521412300922579920479965591410846294598033609960111752808376581079 prime_4223324402018073668059350816472091795146532098473806337298110390687577678401864379199518988184521412300922579920479965591410846294598033609960111752808376581079 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1393169389349538637378510101760399443903172649315529914765823853920409660087704277042589417534768624526008841182731446406964671960045132230844414345994329874703205506183991 : Nat.Prime 1393169389349538637378510101760399443903172649315529914765823853920409660087704277042589417534768624526008841182731446406964671960045132230844414345994329874703205506183991 :=
  ECPP.compact_sound 1393169389349538637378510101760399443903172649315529914765823853920409660087704277042589417534768624526008841182731446406964671960045132230844414345994329874703205506183991 1393169389349538637378510101760399443903172649315529914765823853920409660087704277042589417534768624526008841182731446406964671960045132230844414345994329874700852646343479 1206245848846658305689946341883432006498080888963576854265311591024986354793866115087434519570551510948090424486737493864344944097642677880143832705736579760313687614183482 314774152695896052893319349248781636265824120716873377373512856189656434369379958652678274248663913029416407158704474676952776933181375815943848767771627174412668237488502 237570444262320679975674602128188107660582723603348554085693305696957619565461675072567318093230152320276942948833453181300439067756278540697287668023342488392080511 prime_237570444262320679975674602128188107660582723603348554085693305696957619565461675072567318093230152320276942948833453181300439067756278540697287668023342488392080511 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1367855284210632781809315142163837111385138753382533442991862131026154604980003716646858350022513534755985403992003012045231426373404041972672380529535142480853558480152133036881679 : Nat.Prime 1367855284210632781809315142163837111385138753382533442991862131026154604980003716646858350022513534755985403992003012045231426373404041972672380529535142480853558480152133036881679 :=
  ECPP.compact_sound 1367855284210632781809315142163837111385138753382533442991862131026154604980003716646858350022513534755985403992003012045231426373404041972672380529535142480853558480152133036881679 394880223777516482702553474798225339063166981969414575697275807675394349436669603933491269255999463548601943991768311685095234760502422771348742153887417378650030130340124227321803 1023800638070717373369578985419391399092613262857266314923463401857873256584586544862618102953711419148087889076290355037455037439776571410591068601976551385807644357777776125471124 1340325700065538441623454354955506412638035664608981469940006401179679548565752206739271964356884863832646206726523722563245412203265886671099330350529394268586845389050876501714933 1393169389349538637378510101760399443903172649315529914765823853920409660087704277042589417534768624526008841182731446406964671960045132230844414345994329874703205506183991 prime_1393169389349538637378510101760399443903172649315529914765823853920409660087704277042589417534768624526008841182731446406964671960045132230844414345994329874703205506183991 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_826662698684268719783832861894035979833667144482197162875017451223102151209776602805543551071185366978937900746454554790421918447760357036320061148437616026125880129367572772437987932232093319 : Nat.Prime 826662698684268719783832861894035979833667144482197162875017451223102151209776602805543551071185366978937900746454554790421918447760357036320061148437616026125880129367572772437987932232093319 :=
  ECPP.compact_sound 826662698684268719783832861894035979833667144482197162875017451223102151209776602805543551071185366978937900746454554790421918447760357036320061148437616026125880129367572772437987932232093319 826662698684268719783832861894035979833667144482197162875017451223102151209776602805543551071185366978937900746454554790421918447760357036320061148437616026125880129367572770089709976672669319 608958494181452185057109465850648693461194813487875303180748355938337969373675171097775928141427903623633960558142416017130736711680642464200429516479040624953728775026457989384841246042985504 570308509801533776765130842636715191519012418396611573392688835053806984085133636508581846001989071523412933023647728951485257022663041514757791054064303751174621687107269350160427376656207182 1367855284210632781809315142163837111385138753382533442991862131026154604980003716646858350022513534755985403992003012045231426373404041972672380529535142480853558480152133036881679 prime_1367855284210632781809315142163837111385138753382533442991862131026154604980003716646858350022513534755985403992003012045231426373404041972672380529535142480853558480152133036881679 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28360609842356541200750757469831802848890479843919884764548881455288698479715334173367175769016235575621148692431834950383508700814735401634112540103388815101763221544371576354962839544129247886638033 : Nat.Prime 28360609842356541200750757469831802848890479843919884764548881455288698479715334173367175769016235575621148692431834950383508700814735401634112540103388815101763221544371576354962839544129247886638033 :=
  ECPP.compact_sound 28360609842356541200750757469831802848890479843919884764548881455288698479715334173367175769016235575621148692431834950383508700814735401634112540103388815101763221544371576354962839544129247886638033 18684793950076936609801015757691625758743852390224417194030569649627203567939419016215374401374919954263563095780622954681000372449153860547499639680764642462380842356301951195594323628685960618016904 23492932268672773559136048849700068158726474797612771591857893490024508783538547688566212852740398776902558351643060103889733340511716283119999268023275579995750689317294719043663384323379107347362699 26414832396070988229459847666987841803673532210034543304874791523220285419403753088961970635040581667187465301156499374801058855027290893567449319116200556229735052696246827029420552499435658363753479 826662698684268719783832861894035979833667144482197162875017451223102151209776602805543551071185366978937900746454554790421918447760357036320061148437616026125880129367572772437987932232093319 prime_826662698684268719783832861894035979833667144482197162875017451223102151209776602805543551071185366978937900746454554790421918447760357036320061148437616026125880129367572772437987932232093319 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20985137750698394481227930865976905714642985658798520165569391654884378406121730597210367447159095166370437822644612850022683550546158327733781368039304672226022133771870003583007572851021221188908474128011494719777 : Nat.Prime 20985137750698394481227930865976905714642985658798520165569391654884378406121730597210367447159095166370437822644612850022683550546158327733781368039304672226022133771870003583007572851021221188908474128011494719777 :=
  ECPP.compact_sound 20985137750698394481227930865976905714642985658798520165569391654884378406121730597210367447159095166370437822644612850022683550546158327733781368039304672226022133771870003583007572851021221188908474128011494719777 1857669262465810406385514484894853395843832412440383370995983615354537483881124964556409606861391007592103539522734120938147448939478882128109100301412660930168623524955507788988832868961185902617764214519349610149 6111018468330227895512748449801350078076982217958245925339521438761763740157959461319849769030845061061913962802597529701750453386796343292904722081917743108354329857468550537868400850449245107252158189718024111806 10650382079958104082433693455696929309952579696580685365518075698258766840376098498224856387439633034916566793986398907194066892961100518888576372091425069910712683061668395500526605710447657980734233604876364986029 28360609842356541200750757469831802848890479843919884764548881455288698479715334173367175769016235575621148692431834950383508700814735401634112540103388815101763221544371576354962839544129247886638033 prime_28360609842356541200750757469831802848890479843919884764548881455288698479715334173367175769016235575621148692431834950383508700814735401634112540103388815101763221544371576354962839544129247886638033 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3005743250308032438335238993795604159319744121881029640354835105512399287865627716899635350191491518869570550314942889266755579145346465018192139474973776344763394042662104216814800466450154499753088208126160344602287049 : Nat.Prime 3005743250308032438335238993795604159319744121881029640354835105512399287865627716899635350191491518869570550314942889266755579145346465018192139474973776344763394042662104216814800466450154499753088208126160344602287049 :=
  ECPP.compact_sound 3005743250308032438335238993795604159319744121881029640354835105512399287865627716899635350191491518869570550314942889266755579145346465018192139474973776344763394042662104216814800466450154499753088208126160344602287049 875190085337798206770464086416084770023428960361700931714648139443931503478799188720867326458205452086699263744293980726169987946942485515782618924234146861827029375511354908393464062071630250711212900921810006483471567 537877669694412727829742308900569308081598335177847257844259537829524337310231179151600283987381727185667317404288911994514660971001616517934428775470946706806019802633450354153218177079352928893729487904039163491015692 710544988151963560481407998548218947559075769504941886086269887939349449516272100630775829825926611344202835561644611423316488092096982215181223985783827395486024839363877976171600705367687970424074255126619406608237855 20985137750698394481227930865976905714642985658798520165569391654884378406121730597210367447159095166370437822644612850022683550546158327733781368039304672226022133771870003583007572851021221188908474128011494719777 prime_20985137750698394481227930865976905714642985658798520165569391654884378406121730597210367447159095166370437822644612850022683550546158327733781368039304672226022133771870003583007572851021221188908474128011494719777 (by decide +kernel)

private theorem case_777_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 777 ∣ p - 1 → 4 * 777 ∣ q - 1 →
      p * q ∣ 2 ^ 777 + 2 ^ ((777 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (149, 1), (3109, 1), (14449, 1), (21757, 1), (184481113, 1), (1398316729, 1), (4345052821, 1), (2035259884744589189, 1), (114193878466223527772144221955949216864968539889, 1), (144503915610954855961692347046869026249384512406523677617331725527057582499303726753040820696185082997575648293627641559597093, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_149
    · exact prime_3109
    · exact prime_14449
    · exact prime_21757
    · exact prime_184481113
    · exact prime_1398316729
    · exact prime_4345052821
    · exact prime_2035259884744589189
    · exact prime_114193878466223527772144221955949216864968539889
    · exact prime_144503915610954855961692347046869026249384512406523677617331725527057582499303726753040820696185082997575648293627641559597093
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · decide +kernel

private theorem case_787_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 787 ∣ p - 1 → 4 * 787 ∣ q - 1 →
      p * q ∣ 2 ^ 787 - 2 ^ ((787 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (26940527389021586346998869, 1), (50902080564527017360173061387390051814344996542268977221, 1), (615100774114599454091701722950906510937760594592980904866755214402721, 1), (192996166380867427644486669090901559595619730409234801271872525379358938984476912847141, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_26940527389021586346998869
    · exact prime_50902080564527017360173061387390051814344996542268977221
    · exact prime_615100774114599454091701722950906510937760594592980904866755214402721
    · exact prime_192996166380867427644486669090901559595619730409234801271872525379358938984476912847141
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_787_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 787 ∣ p - 1 → 4 * 787 ∣ q - 1 →
      p * q ∣ 2 ^ 787 + 2 ^ ((787 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(47221, 1), (406093, 1), (14121929, 1), (3005743250308032438335238993795604159319744121881029640354835105512399287865627716899635350191491518869570550314942889266755579145346465018192139474973776344763394042662104216814800466450154499753088208126160344602287049, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_47221
    · exact prime_406093
    · exact prime_14121929
    · exact prime_3005743250308032438335238993795604159319744121881029640354835105512399287865627716899635350191491518869570550314942889266755579145346465018192139474973776344763394042662104216814800466450154499753088208126160344602287049
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_793_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 793 ∣ p - 1 → 4 * 793 ∣ q - 1 →
      p * q ∣ 2 ^ 793 - 2 ^ ((793 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(53, 1), (157, 1), (3456749, 1), (582049312001, 1), (667055378149, 1), (26969455685328761021, 1), (502340346136939736695391222101, 1), (5918377526193953345654158109965504073069441603477383699602208521751099769, 1), (58176637566377853418000850165264832171182866054487257780588606224890843332966778249, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_53
    · exact prime_157
    · exact prime_3456749
    · exact prime_582049312001
    · exact prime_667055378149
    · exact prime_26969455685328761021
    · exact prime_502340346136939736695391222101
    · exact prime_5918377526193953345654158109965504073069441603477383699602208521751099769
    · exact prime_58176637566377853418000850165264832171182866054487257780588606224890843332966778249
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

private theorem case_793_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 793 ∣ p - 1 → 4 * 793 ∣ q - 1 →
      p * q ∣ 2 ^ 793 + 2 ^ ((793 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (733, 1), (1613, 1), (1709, 1), (179846057, 1), (47708294713, 1), (368140581013, 1), (3385836026574025144947910893473, 1), (93491631781994291906413660951010052976306161721305451541, 1), (5156903247202852437152698357362017859950587342965574064265015608594453459050343267734125994167409299235009380977, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_733
    · exact prime_1613
    · exact prime_1709
    · exact prime_179846057
    · exact prime_47708294713
    · exact prime_368140581013
    · exact prime_3385836026574025144947910893473
    · exact prime_93491631781994291906413660951010052976306161721305451541
    · exact prime_5156903247202852437152698357362017859950587342965574064265015608594453459050343267734125994167409299235009380977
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

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_777_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_787_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_787_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_793_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_793_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2.window
