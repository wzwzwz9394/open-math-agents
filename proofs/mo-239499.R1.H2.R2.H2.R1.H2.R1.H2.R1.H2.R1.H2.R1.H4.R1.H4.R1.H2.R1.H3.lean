import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3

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

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_191 : Nat.Prime 191 := by
  norm_num

private theorem prime_293 : Nat.Prime 293 := by
  norm_num

private theorem prime_311 : Nat.Prime 311 := by
  norm_num

private theorem prime_353 : Nat.Prime 353 := by
  norm_num

private theorem prime_373 : Nat.Prime 373 := by
  norm_num

private theorem prime_421 : Nat.Prime 421 := by
  norm_num

private theorem prime_491 : Nat.Prime 491 := by
  norm_num

private theorem prime_547 : Nat.Prime 547 := by
  norm_num

private theorem prime_577 : Nat.Prime 577 := by
  norm_num

private theorem prime_619 : Nat.Prime 619 := by
  norm_num

private theorem prime_647 : Nat.Prime 647 := by
  norm_num

private theorem prime_677 : Nat.Prime 677 := by
  norm_num

private theorem prime_761 : Nat.Prime 761 := by
  norm_num

private theorem prime_829 : Nat.Prime 829 := by
  norm_num

private theorem prime_953 : Nat.Prime 953 := by
  norm_num

private theorem prime_1069 : Nat.Prime 1069 := by
  norm_num

private theorem prime_2099 : Nat.Prime 2099 := by
  norm_num

private theorem prime_2389 : Nat.Prime 2389 := by
  norm_num

private theorem prime_4283 : Nat.Prime 4283 := by
  norm_num

private theorem prime_8893 : Nat.Prime 8893 := by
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

private theorem prime_65633 : Nat.Prime 65633 := by
  apply pocklington_prime 17 65633 2 224 [(293, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_293
  · decide +kernel
  · decide +kernel

private theorem prime_131267 : Nat.Prime 131267 := by
  apply pocklington_prime 18 131267 2 2 [(65633, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_65633
  · decide +kernel
  · decide +kernel

private theorem prime_282913 : Nat.Prime 282913 := by
  apply pocklington_prime 19 282913 5 21 [(421, 1), (2, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_421
    · exact prime_2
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

private theorem prime_355721 : Nat.Prime 355721 := by
  apply pocklington_prime 19 355721 2 40 [(8893, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8893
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

private theorem prime_1074533 : Nat.Prime 1074533 := by
  apply pocklington_prime 21 1074533 2 4 [(761, 1), (353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_761
    · exact prime_353
  · decide +kernel
  · decide +kernel

private theorem prime_1131653 : Nat.Prime 1131653 := by
  apply pocklington_prime 21 1131653 2 4 [(282913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_282913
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

private theorem prime_2084441 : Nat.Prime 2084441 := by
  apply pocklington_prime 21 2084441 2 1240 [(41, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_41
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

private theorem prime_33593251 : Nat.Prime 33593251 := by
  apply pocklington_prime 26 33593251 2 282 [(953, 1), (5, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_953
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_114519953 : Nat.Prime 114519953 := by
  apply pocklington_prime 27 114519953 3 496 [(619, 1), (373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_619
    · exact prime_373
  · decide +kernel
  · decide +kernel

private theorem prime_4169564989 : Nat.Prime 4169564989 := by
  apply pocklington_prime 32 4169564989 2 31764 [(131267, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_131267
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

private theorem prime_21163748131 : Nat.Prime 21163748131 := by
  apply pocklington_prime 35 21163748131 2 630 [(33593251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_33593251
  · decide +kernel
  · decide +kernel

private theorem prime_32508921383 : Nat.Prime 32508921383 := by
  apply pocklington_prime 35 32508921383 2 30254 [(1074533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1074533
  · decide +kernel
  · decide +kernel

private theorem prime_139579003943 : Nat.Prime 139579003943 := by
  apply pocklington_prime 38 139579003943 2 15526 [(4283, 1), (2099, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4283
    · exact prime_2099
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

private theorem prime_10523982032237 : Nat.Prime 10523982032237 := by
  apply pocklington_prime 44 10523982032237 3 2524 [(4169564989, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4169564989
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

private theorem prime_76772918696776177 : Nat.Prime 76772918696776177 := by
  apply pocklington_prime 57 76772918696776177 2 550032 [(139579003943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_139579003943
  · decide +kernel
  · decide +kernel

private theorem prime_1219416313117078333 : Nat.Prime 1219416313117078333 := by
  apply pocklington_prime 61 1219416313117078333 3 2910636 [(2389, 1), (619, 1), (577, 1), (491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2389
    · exact prime_619
    · exact prime_577
    · exact prime_491
  · decide +kernel
  · decide +kernel

private theorem prime_1250101443789705833 : Nat.Prime 1250101443789705833 := by
  apply pocklington_prime 61 1250101443789705833 2 38454104 [(32508921383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_32508921383
  · decide +kernel
  · decide +kernel

private theorem prime_37362901291486596065839 : Nat.Prime 37362901291486596065839 := by
  apply pocklington_prime 75 37362901291486596065839 2 50389666158 [(2084441, 1), (355721, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2084441
    · exact prime_355721
  · decide +kernel
  · decide +kernel

private theorem prime_2241774077489195763950341 : Nat.Prime 2241774077489195763950341 := by
  apply pocklington_prime 81 2241774077489195763950341 2 60 [(37362901291486596065839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_37362901291486596065839
  · decide +kernel
  · decide +kernel

private theorem prime_106080710201335593382781928761 : Nat.Prime 106080710201335593382781928761 := by
  apply pocklington_prime 97 106080710201335593382781928761 2 4429253685320 [(21163748131, 1), (1131653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_21163748131
    · exact prime_1131653
  · decide +kernel
  · decide +kernel

private theorem prime_848645681610684747062255430089 : Nat.Prime 848645681610684747062255430089 := by
  apply pocklington_prime 100 848645681610684747062255430089 2 8 [(106080710201335593382781928761, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_106080710201335593382781928761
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

private theorem prime_26926847352003355728575297642999 : Nat.Prime 26926847352003355728575297642999 := by
  apply pocklington_prime 105 26926847352003355728575297642999 2 350733667666774 [(76772918696776177, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_76772918696776177
  · decide +kernel
  · decide +kernel

private theorem prime_1104442164969691538788531729361026807 : Nat.Prime 1104442164969691538788531729361026807 := by
  apply pocklington_prime 120 1104442164969691538788531729361026807 2 883482032963304582 [(1250101443789705833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1250101443789705833
  · decide +kernel
  · decide +kernel

private theorem prime_3405211164959231204021229407362434637 : Nat.Prime 3405211164959231204021229407362434637 := by
  apply pocklington_prime 122 3405211164959231204021229407362434637 2 4012524 [(848645681610684747062255430089, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_848645681610684747062255430089
  · decide +kernel
  · decide +kernel

private theorem prime_11531042119251496372074776920809740053 : Nat.Prime 11531042119251496372074776920809740053 := by
  apply pocklington_prime 124 11531042119251496372074776920809740053 2 5143712845572 [(2241774077489195763950341, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2241774077489195763950341
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19238754050636341976195864004284955112493 : Nat.Prime 19238754050636341976195864004284955112493 :=
  ECPP.compact_sound 19238754050636341976195864004284955112493 6006609693951293753695581713595898413924 6220075653217553174162844313153745332767 4042663579958801117473102870654961835096 26926847352003355728575297642999 prime_26926847352003355728575297642999 (by decide +kernel)

private theorem prime_5274290710871373701134033974310786660033657 : Nat.Prime 5274290710871373701134033974310786660033657 := by
  apply pocklington_prime 142 5274290710871373701134033974310786660033657 2 1548888 [(3405211164959231204021229407362434637, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3405211164959231204021229407362434637
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12856171770398661751629241474820825890130263 : Nat.Prime 12856171770398661751629241474820825890130263 :=
  ECPP.compact_sound 12856171770398661751629241474820825890130263 0 10212704645986705143472786038873424967091544 3493662725772067753746693085899265369542922 1104442164969691538788531729361026807 prime_1104442164969691538788531729361026807 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_937466007379407671816014488827669784665944879 : Nat.Prime 937466007379407671816014488827669784665944879 :=
  ECPP.compact_sound 937466007379407671816014488827669784665944879 545362677120247414432055125000002428635039167 801476960122822180750057316758877632053154623 100721672710781460892711236572323279828422388 19238754050636341976195864004284955112493 prime_19238754050636341976195864004284955112493 (by decide +kernel)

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
private theorem prime_17811854140208745764504519815473296483139342629 : Nat.Prime 17811854140208745764504519815473296483139342629 :=
  ECPP.compact_sound 17811854140208745764504519815473296483139342629 2352859840512 5773149216670358183258700827282939921252443115 6179925065382339649181203519287020868535337246 937466007379407671816014488827669784665944879 prime_937466007379407671816014488827669784665944879 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1118102089678510261566162587031170840629004181997141 : Nat.Prime 1118102089678510261566162587031170840629004181997141 :=
  ECPP.compact_sound 1118102089678510261566162587031170840629004181997141 0 470037171061809410915800982566856921878248677557279 820367706091437352700151686964481731119599473192207 1378777993455114591597328233467850588004842343 prime_1378777993455114591597328233467850588004842343 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3099783317448922449231191073328610730812233228867273 : Nat.Prime 3099783317448922449231191073328610730812233228867273 :=
  ECPP.compact_sound 3099783317448922449231191073328610730812233228867273 0 1661396027514652854171544063286935818958120555326395 2381455399108943957231147290093894694264544737574237 12856171770398661751629241474820825890130263 prime_12856171770398661751629241474820825890130263 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18055408562322246650550790127762810826492258158799521 : Nat.Prime 18055408562322246650550790127762810826492258158799521 :=
  ECPP.compact_sound 18055408562322246650550790127762810826492258158799521 1 11986778876237386287020118334399289526230760714904914 16830969396251741487238467851373121616754629091879267 11531042119251496372074776920809740053 prime_11531042119251496372074776920809740053 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_845312603339610656803278435881714547531155648087880061 : Nat.Prime 845312603339610656803278435881714547531155648087880061 :=
  ECPP.compact_sound 845312603339610656803278435881714547531155648087880061 845312603339610656803278435881714547531155648087880060 42078372080552125781350726112492980998538150423585424 272468014563334600221733939044751249997217445681391436 5274290710871373701134033974310786660033657 prime_5274290710871373701134033974310786660033657 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_974992062365401319129742667520944412088741956325106243 : Nat.Prime 974992062365401319129742667520944412088741956325106243 :=
  ECPP.compact_sound 974992062365401319129742667520944412088741956325106243 974992062365401319129742667520944412088741956174578243 354416305666339666824608145835545776248464340025501658 495627216242074273648921691354493709653166090437088980 18055408562322246650550790127762810826492258158799521 prime_18055408562322246650550790127762810826492258158799521 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7375802040946939868116189534204743957380118406586385971569 : Nat.Prime 7375802040946939868116189534204743957380118406586385971569 :=
  ECPP.compact_sound 7375802040946939868116189534204743957380118406586385971569 2770685010073154792722285845601565808285958208762203556568 3546171101869298898014806025054575454965717941281425497573 1655424522484149126341296720609874094010789633540569987434 17811854140208745764504519815473296483139342629 prime_17811854140208745764504519815473296483139342629 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20885304967929261657078217680783440116975020591539225257939 : Nat.Prime 20885304967929261657078217680783440116975020591539225257939 :=
  ECPP.compact_sound 20885304967929261657078217680783440116975020591539225257939 0 5168277200359191107442835834994376990938060034187724362471 5048877371722954370741635881166615638026189901080272371754 974992062365401319129742667520944412088741956325106243 prime_974992062365401319129742667520944412088741956325106243 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_255320754650506021612832628610018497830593052490577162112797 : Nat.Prime 255320754650506021612832628610018497830593052490577162112797 :=
  ECPP.compact_sound 255320754650506021612832628610018497830593052490577162112797 0 200070616039905007038773084029232348650329775100257003275121 219655242979655660501740756832817335214958053749436584735636 845312603339610656803278435881714547531155648087880061 prime_845312603339610656803278435881714547531155648087880061 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_743860651629747816453019498977918290228357322798265155228813457 : Nat.Prime 743860651629747816453019498977918290228357322798265155228813457 :=
  ECPP.compact_sound 743860651629747816453019498977918290228357322798265155228813457 1 650067478798842245349192327831557777073817843791404585789520987 269294597226487774007980689959268592595208330124821702391767636 1118102089678510261566162587031170840629004181997141 prime_1118102089678510261566162587031170840629004181997141 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_71977634094661428362161457266790010031437286158084601956666703981 : Nat.Prime 71977634094661428362161457266790010031437286158084601956666703981 :=
  ECPP.compact_sound 71977634094661428362161457266790010031437286158084601956666703981 69180124697233095414361398221420054991022386728203708185132289390 47205683326053369119593559051664369593861181131534290512864681136 2809190732490877373994737565531974387132821519598435254313801479 3099783317448922449231191073328610730812233228867273 prime_3099783317448922449231191073328610730812233228867273 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_260024113264276028461231271844877173274177109625718769269156797613 : Nat.Prime 260024113264276028461231271844877173274177109625718769269156797613 :=
  ECPP.compact_sound 260024113264276028461231271844877173274177109625718769269156797613 0 224581611161553222747590396188288368873061315503774082413391657051 108618525253836714875901790031438169325085160679288838310456839049 7375802040946939868116189534204743957380118406586385971569 prime_7375802040946939868116189534204743957380118406586385971569 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24682040281726662297727639995586302538976976020354956410687011168107 : Nat.Prime 24682040281726662297727639995586302538976976020354956410687011168107 :=
  ECPP.compact_sound 24682040281726662297727639995586302538976976020354956410687011168107 0 14681124820872266281181698370701072156644414974258682524078486560954 9806621531048406781872793141651957211547187222781560288327030115613 743860651629747816453019498977918290228357322798265155228813457 prime_743860651629747816453019498977918290228357322798265155228813457 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_182171623026573550126507585111997977321755353562410908929918127206991 : Nat.Prime 182171623026573550126507585111997977321755353562410908929918127206991 :=
  ECPP.compact_sound 182171623026573550126507585111997977321755353562410908929918127206991 144304588185528282470827044861659752545454497902839281876283223542641 63855663167223639248306718928395266842339454586941540616026923945755 173426932112477450063323670365597360927256817645966930554459884404892 20885304967929261657078217680783440116975020591539225257939 prime_20885304967929261657078217680783440116975020591539225257939 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3398821468769513009149820053450777920375320076485292879863194644227656481 : Nat.Prime 3398821468769513009149820053450777920375320076485292879863194644227656481 :=
  ECPP.compact_sound 3398821468769513009149820053450777920375320076485292879863194644227656481 2126736440174346844662045804538697826593098711723194068690567404062511987 2557663860137740993216269926140790140463954098072857135195482420625711533 1925384922169086878647138895580734582309183011682707353496945146149945525 260024113264276028461231271844877173274177109625718769269156797613 prime_260024113264276028461231271844877173274177109625718769269156797613 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_225981126334129134932525971509056538904365731920382801824300398348812360539 : Nat.Prime 225981126334129134932525971509056538904365731920382801824300398348812360539 :=
  ECPP.compact_sound 225981126334129134932525971509056538904365731920382801824300398348812360539 0 160523610219837105062832366507698382436312592994558739508193619970453769688 75729622474000739713806460055164354211964677927709590879948584437206523948 71977634094661428362161457266790010031437286158084601956666703981 prime_71977634094661428362161457266790010031437286158084601956666703981 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_903924505336516539730103886036226155670415801704261978263045838750191134923 : Nat.Prime 903924505336516539730103886036226155670415801704261978263045838750191134923 :=
  ECPP.compact_sound 903924505336516539730103886036226155670415801704261978263045838750191134923 0 587995052370661018045416047823397358279261552600155178977722714078476054694 436793272740933852274353040103190416711756880020665844071930367163613729356 225981126334129134932525971509056538904365731920382801824300398348812360539 prime_225981126334129134932525971509056538904365731920382801824300398348812360539 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2404487242457227724144530905999464231522889773799449690186494121940830389777 : Nat.Prime 2404487242457227724144530905999464231522889773799449690186494121940830389777 :=
  ECPP.compact_sound 2404487242457227724144530905999464231522889773799449690186494121940830389777 0 1071130516016802916724514150813873798964910172800264846526329147051918265216 409935016255307862993308601085565534364162101815002354058605778150607927176 24682040281726662297727639995586302538976976020354956410687011168107 prime_24682040281726662297727639995586302538976976020354956410687011168107 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8670932044169637209501457433126834925184350845565738567914013023370604892931 : Nat.Prime 8670932044169637209501457433126834925184350845565738567914013023370604892931 :=
  ECPP.compact_sound 8670932044169637209501457433126834925184350845565738567914013023370604892931 8670932044169637209501457433126834925184350845565738567914013023370553225056 7788774230660436313317818848479655726053459406496957413766553729208769994062 8598107215753094764329393645629410069222225352867185007473129164667270776418 182171623026573550126507585111997977321755353562410908929918127206991 prime_182171623026573550126507585111997977321755353562410908929918127206991 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_459559398340990772103577243955722251033414810295135142862239238005909821025087 : Nat.Prime 459559398340990772103577243955722251033414810295135142862239238005909821025087 :=
  ECPP.compact_sound 459559398340990772103577243955722251033414810295135142862239238005909821025087 404501857037900731440883249290706229062304023183809235931012571756320363617796 15890896603313955463394553463552144007826875323037272979842699558214141965066 76619836338046784864394487248594048401328781773699889586934737504202755926732 8670932044169637209501457433126834925184350845565738567914013023370604892931 prime_8670932044169637209501457433126834925184350845565738567914013023370604892931 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5514712780091889265242926927468667012405618372206231916148125110127187753805519 : Nat.Prime 5514712780091889265242926927468667012405618372206231916148125110127187753805519 :=
  ECPP.compact_sound 5514712780091889265242926927468667012405618372206231916148125110127187753805519 5514712780091889265242926927468667012405618372206231916148125110127184362710735 897800658506413752874109857203040717776827880589159233296850105022242439108735 488796794645845734447658534576697515652607300216934558480783992449692264504790 459559398340990772103577243955722251033414810295135142862239238005909821025087 prime_459559398340990772103577243955722251033414810295135142862239238005909821025087 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4836174176677914781314382620759359069389528439899764097918889415913783825243549489 : Nat.Prime 4836174176677914781314382620759359069389528439899764097918889415913783825243549489 :=
  ECPP.compact_sound 4836174176677914781314382620759359069389528439899764097918889415913783825243549489 0 3659393490652368629065800381763877609651316924465827791043913896304454255169226414 3660076671315409917052120953316531822804940587532451288196882452904245035160643265 903924505336516539730103886036226155670415801704261978263045838750191134923 prime_903924505336516539730103886036226155670415801704261978263045838750191134923 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 : Nat.Prime 417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 :=
  ECPP.compact_sound 417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 417848113340064258817447946192894577805949277041800313761083313790421737923490496061468 179528692601767704195079191212896475794702118900373433082323708641869821902158139854598 197837368750640756477590674081108882733572737747856959734886376343010069295588805380336 2404487242457227724144530905999464231522889773799449690186494121940830389777 prime_2404487242457227724144530905999464231522889773799449690186494121940830389777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 : Nat.Prime 97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 :=
  ECPP.compact_sound 97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 97384525062952056528710320059410040434598110847771664038417089624018548060505083501593281 31899424477931590639581247380609429423391722210302105387494294921748489081194349438584119 23056389042007211634306313985487987483666969571887362783340381622158436145950612538326651 5514712780091889265242926927468667012405618372206231916148125110127187753805519 prime_5514712780091889265242926927468667012405618372206231916148125110127187753805519 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 : Nat.Prime 35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 :=
  ECPP.compact_sound 35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 10030773611696761771672379980494621131539898097577228721069764148281210938252783782888611032 7073101772098695213750056814005166296240883092800474134860450219728716251496126433494513677 26452036909771507372494827462161343243519336140078137360426951031443549009764747192451182361 4836174176677914781314382620759359069389528439899764097918889415913783825243549489 prime_4836174176677914781314382620759359069389528439899764097918889415913783825243549489 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 : Nat.Prime 111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 :=
  ECPP.compact_sound 111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 101167838933612872860489496986822565063757385269812138908080931093443214340878247624618611414 44643348336709745585061317710482113009631707080797152216338209752569365495382841044506571819 51802730395701058210007594208012477396918931096618160434373031324672800804305992484322134901 417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 prime_417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 : Nat.Prime 518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 :=
  ECPP.compact_sound 518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 441482294126033952964254251642848887947746315282784771514602971647301342365488381296186931140 407731229779373817169790898307456409948177638679437699364665362130706138672010072370211603864 176070883100033298575623701203589661954533656383096160181718943430484991275263016321390068970 97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 prime_97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 : Nat.Prime 738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 :=
  ECPP.compact_sound 738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 738458956771396318908587896555268839922164373728940459757115747851656052001609200040831470762791 466932258665229057530591093498873935747298062192230457308031640607598325980552068671618941915688 105524741212736287238063496334002395476174116358758476461555890701093081633235273055397404240557 35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 prime_35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 : Nat.Prime 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 :=
  ECPP.compact_sound 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579992851583169 3055320848872461630113841211719768913039755396065945465688604909330767136104387580031454931872858704 1578507338017120339703508035809220480202347407551196216248089830903641004378836062059077858507686226 111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 prime_111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901 : Nat.Prime 12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901 :=
  ECPP.compact_sound 12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901 5013072792505340959341899878804768708577722782266198459352628185329624467317837668683285624520780056 2628340084617681896281618831654935845818717270012481302412515307775272538579439008862624217667729741 4580115344839553122514466609306571740533170324810024594147205624829299292303083911423601463755895417 518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 prime_518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 : Nat.Prime 3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 :=
  ECPP.compact_sound 3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923229186713 572004909939701130615486360062444290577228208583110366155100919592106568978846143974690086813268658165 2317851614803734359851644511557903490736742963116154884309696645815556540275581311258314218146197725984 738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 prime_738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 : Nat.Prime 31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 :=
  ECPP.compact_sound 31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 25397767966205863157653565830296368497370412404243534677458734468966124777964883820002249634055443255117 3569995085457636641216837095639430709629891986453043909647817308447042158096015229865144608235184938820 19741806589718878602416343264953720840099887629105318004936094488921801902454702398778197429886794611015 3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 prime_3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629 : Nat.Prime 249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629 :=
  ECPP.compact_sound 249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629 249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954628 220635264870360830144088862286704432886587381052421286536834467922347723233333928105351925092545831621382 229455685520303820094152771466412497713376709955029260341659658820930146766516991860733478327391196673116 31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 prime_31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 (by decide +kernel)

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

private theorem case_619_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 619 ∣ p - 1 → 4 * 619 ∣ q - 1 →
      p * q ∣ 2 ^ 619 - 2 ^ ((619 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (114519953, 1), (1219416313117078333, 1), (255320754650506021612832628610018497830593052490577162112797, 1), (12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_114519953
    · exact prime_1219416313117078333
    · exact prime_255320754650506021612832628610018497830593052490577162112797
    · exact prime_12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_631_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 631 ∣ p - 1 → 4 * 631 ∣ q - 1 →
      p * q ∣ 2 ^ 631 - 2 ^ ((631 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(10523982032237, 1), (3398821468769513009149820053450777920375320076485292879863194644227656481, 1), (249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_10523982032237
    · exact prime_3398821468769513009149820053450777920375320076485292879863194644227656481
    · exact prime_249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_607_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_619_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_631_L p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3.window
