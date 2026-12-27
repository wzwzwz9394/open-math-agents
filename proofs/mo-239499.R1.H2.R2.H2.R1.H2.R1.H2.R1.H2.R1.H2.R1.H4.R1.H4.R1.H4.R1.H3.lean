import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3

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

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_127 : Nat.Prime 127 := by
  norm_num

private theorem prime_131 : Nat.Prime 131 := by
  norm_num

private theorem prime_181 : Nat.Prime 181 := by
  norm_num

private theorem prime_193 : Nat.Prime 193 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_251 : Nat.Prime 251 := by
  norm_num

private theorem prime_269 : Nat.Prime 269 := by
  norm_num

private theorem prime_359 : Nat.Prime 359 := by
  norm_num

private theorem prime_367 : Nat.Prime 367 := by
  norm_num

private theorem prime_397 : Nat.Prime 397 := by
  norm_num

private theorem prime_457 : Nat.Prime 457 := by
  norm_num

private theorem prime_521 : Nat.Prime 521 := by
  norm_num

private theorem prime_593 : Nat.Prime 593 := by
  norm_num

private theorem prime_619 : Nat.Prime 619 := by
  norm_num

private theorem prime_643 : Nat.Prime 643 := by
  norm_num

private theorem prime_739 : Nat.Prime 739 := by
  norm_num

private theorem prime_853 : Nat.Prime 853 := by
  norm_num

private theorem prime_937 : Nat.Prime 937 := by
  norm_num

private theorem prime_1289 : Nat.Prime 1289 := by
  norm_num

private theorem prime_1451 : Nat.Prime 1451 := by
  norm_num

private theorem prime_1613 : Nat.Prime 1613 := by
  norm_num

private theorem prime_2063 : Nat.Prime 2063 := by
  norm_num

private theorem prime_2243 : Nat.Prime 2243 := by
  norm_num

private theorem prime_2671 : Nat.Prime 2671 := by
  norm_num

private theorem prime_2741 : Nat.Prime 2741 := by
  norm_num

private theorem prime_2801 : Nat.Prime 2801 := by
  norm_num

private theorem prime_2837 : Nat.Prime 2837 := by
  norm_num

private theorem prime_2957 : Nat.Prime 2957 := by
  norm_num

private theorem prime_3121 : Nat.Prime 3121 := by
  norm_num

private theorem prime_3347 : Nat.Prime 3347 := by
  norm_num

private theorem prime_3947 : Nat.Prime 3947 := by
  norm_num

private theorem prime_4657 : Nat.Prime 4657 := by
  norm_num

private theorem prime_5171 : Nat.Prime 5171 := by
  norm_num

private theorem prime_7001 : Nat.Prime 7001 := by
  norm_num

private theorem prime_7057 : Nat.Prime 7057 := by
  norm_num

private theorem prime_7703 : Nat.Prime 7703 := by
  norm_num

private theorem prime_8009 : Nat.Prime 8009 := by
  norm_num

private theorem prime_8893 : Nat.Prime 8893 := by
  norm_num

private theorem prime_10313 : Nat.Prime 10313 := by
  apply pocklington_prime 14 10313 2 8 [(1289, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1289
  · decide +kernel
  · decide +kernel

private theorem prime_10343 : Nat.Prime 10343 := by
  apply pocklington_prime 14 10343 2 2 [(5171, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5171
  · decide +kernel
  · decide +kernel

private theorem prime_11489 : Nat.Prime 11489 := by
  apply pocklington_prime 14 11489 2 32 [(359, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_359
  · decide +kernel
  · decide +kernel

private theorem prime_17333 : Nat.Prime 17333 := by
  apply pocklington_prime 15 17333 2 28 [(619, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_619
  · decide +kernel
  · decide +kernel

private theorem prime_17923 : Nat.Prime 17923 := by
  apply pocklington_prime 15 17923 2 6 [(103, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_103
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_21391 : Nat.Prime 21391 := by
  apply pocklington_prime 15 21391 2 30 [(31, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_23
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

private theorem prime_25153 : Nat.Prime 25153 := by
  apply pocklington_prime 15 25153 5 3 [(131, 1), (2, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_41201 : Nat.Prime 41201 := by
  apply pocklington_prime 16 41201 3 16 [(103, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_103
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_49339 : Nat.Prime 49339 := by
  apply pocklington_prime 16 49339 2 18 [(2741, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2741
  · decide +kernel
  · decide +kernel

private theorem prime_53353 : Nat.Prime 53353 := by
  apply pocklington_prime 16 53353 2 104 [(3, 3), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_69941 : Nat.Prime 69941 := by
  apply pocklington_prime 17 69941 2 260 [(269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_269
  · decide +kernel
  · decide +kernel

private theorem prime_70867 : Nat.Prime 70867 := by
  apply pocklington_prime 17 70867 2 18 [(127, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_78941 : Nat.Prime 78941 := by
  apply pocklington_prime 17 78941 2 20 [(3947, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3947
  · decide +kernel
  · decide +kernel

private theorem prime_88609 : Nat.Prime 88609 := by
  apply pocklington_prime 17 88609 7 39 [(71, 1), (2, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_94483 : Nat.Prime 94483 := by
  apply pocklington_prime 17 94483 2 18 [(181, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_181
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_100613 : Nat.Prime 100613 := by
  apply pocklington_prime 17 100613 2 4 [(25153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_25153
  · decide +kernel
  · decide +kernel

private theorem prime_104729 : Nat.Prime 104729 := by
  apply pocklington_prime 17 104729 3 104 [(53, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_107843 : Nat.Prime 107843 := by
  apply pocklington_prime 17 107843 2 14 [(7703, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7703
  · decide +kernel
  · decide +kernel

private theorem prime_128347 : Nat.Prime 128347 := by
  apply pocklington_prime 17 128347 2 6 [(21391, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_21391
  · decide +kernel
  · decide +kernel

private theorem prime_139883 : Nat.Prime 139883 := by
  apply pocklington_prime 18 139883 2 2 [(69941, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_69941
  · decide +kernel
  · decide +kernel

private theorem prime_174763 : Nat.Prime 174763 := by
  apply pocklington_prime 18 174763 3 126 [(73, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_73
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_176017 : Nat.Prime 176017 := by
  apply pocklington_prime 18 176017 2 48 [(193, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_193
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_215687 : Nat.Prime 215687 := by
  apply pocklington_prime 18 215687 2 2 [(107843, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_107843
  · decide +kernel
  · decide +kernel

private theorem prime_279767 : Nat.Prime 279767 := by
  apply pocklington_prime 19 279767 2 2 [(139883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_139883
  · decide +kernel
  · decide +kernel

private theorem prime_362749 : Nat.Prime 362749 := by
  apply pocklington_prime 19 362749 3 228 [(43, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_525313 : Nat.Prime 525313 := by
  apply pocklington_prime 20 525313 5 513 [(2, 10)]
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

private theorem prime_631529 : Nat.Prime 631529 := by
  apply pocklington_prime 20 631529 2 8 [(78941, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_78941
  · decide +kernel
  · decide +kernel

private theorem prime_736937 : Nat.Prime 736937 := by
  apply pocklington_prime 20 736937 2 8 [(367, 1), (251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_367
    · exact prime_251
  · decide +kernel
  · decide +kernel

private theorem prime_1725497 : Nat.Prime 1725497 := by
  apply pocklington_prime 21 1725497 2 8 [(215687, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_215687
  · decide +kernel
  · decide +kernel

private theorem prime_1947733 : Nat.Prime 1947733 := by
  apply pocklington_prime 21 1947733 2 276 [(7057, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7057
  · decide +kernel
  · decide +kernel

private theorem prime_2638949 : Nat.Prime 2638949 := by
  apply pocklington_prime 22 2638949 3 988 [(2671, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2671
  · decide +kernel
  · decide +kernel

private theorem prime_2664307 : Nat.Prime 2664307 := by
  apply pocklington_prime 22 2664307 2 54 [(49339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_49339
  · decide +kernel
  · decide +kernel

private theorem prime_3521299 : Nat.Prime 3521299 := by
  apply pocklington_prime 22 3521299 2 66 [(53353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_53353
  · decide +kernel
  · decide +kernel

private theorem prime_5362897 : Nat.Prime 5362897 := by
  apply pocklington_prime 23 5362897 5 231 [(1451, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1451
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_5622319 : Nat.Prime 5622319 := by
  apply pocklington_prime 23 5622319 2 702 [(8009, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8009
  · decide +kernel
  · decide +kernel

private theorem prime_6139613 : Nat.Prime 6139613 := by
  apply pocklington_prime 23 6139613 3 124 [(739, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_739
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_8481299 : Nat.Prime 8481299 := by
  apply pocklington_prime 24 8481299 2 2534 [(3347, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3347
  · decide +kernel
  · decide +kernel

private theorem prime_14522047 : Nat.Prime 14522047 := by
  apply pocklington_prime 24 14522047 2 462 [(43, 2), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_16166911 : Nat.Prime 16166911 := by
  apply pocklington_prime 24 16166911 2 570 [(251, 1), (113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_251
    · exact prime_113
  · decide +kernel
  · decide +kernel

private theorem prime_17598547 : Nat.Prime 17598547 := by
  apply pocklington_prime 25 17598547 7 98 [(739, 1), (3, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_739
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_29614231 : Nat.Prime 29614231 := by
  apply pocklington_prime 25 29614231 2 4230 [(7001, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7001
  · decide +kernel
  · decide +kernel

private theorem prime_30898013 : Nat.Prime 30898013 := by
  apply pocklington_prime 25 30898013 2 436 [(70867, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_70867
  · decide +kernel
  · decide +kernel

private theorem prime_94286789 : Nat.Prime 94286789 := by
  apply pocklington_prime 27 94286789 2 9116 [(10343, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_10343
  · decide +kernel
  · decide +kernel

private theorem prime_106572281 : Nat.Prime 106572281 := by
  apply pocklington_prime 27 106572281 2 40 [(2664307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2664307
  · decide +kernel
  · decide +kernel

private theorem prime_108077329 : Nat.Prime 108077329 := by
  apply pocklington_prime 27 108077329 2 1296 [(937, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_937
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_114587699 : Nat.Prime 114587699 := by
  apply pocklington_prime 27 114587699 2 554 [(521, 1), (397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_521
    · exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_169551581 : Nat.Prime 169551581 := by
  apply pocklington_prime 28 169551581 2 9460 [(17923, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_17923
  · decide +kernel
  · decide +kernel

private theorem prime_231769777 : Nat.Prime 231769777 := by
  apply pocklington_prime 28 231769777 3 12432 [(181, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_181
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_494614489 : Nat.Prime 494614489 := by
  apply pocklington_prime 29 494614489 2 696 [(17333, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17333
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_520379897 : Nat.Prime 520379897 := by
  apply pocklington_prime 29 520379897 3 824 [(631529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_631529
  · decide +kernel
  · decide +kernel

private theorem prime_656845817 : Nat.Prime 656845817 := by
  apply pocklington_prime 30 656845817 2 6952 [(94483, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_94483
  · decide +kernel
  · decide +kernel

private theorem prime_3201048379 : Nat.Prime 3201048379 := by
  apply pocklington_prime 32 3201048379 2 198 [(16166911, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16166911
  · decide +kernel
  · decide +kernel

private theorem prime_4440478717 : Nat.Prime 4440478717 := by
  apply pocklington_prime 33 4440478717 2 828 [(5362897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5362897
  · decide +kernel
  · decide +kernel

private theorem prime_5074623361 : Nat.Prime 5074623361 := by
  apply pocklington_prime 33 5074623361 7 855 [(521, 1), (2, 7), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_521
    · exact prime_2
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_11893950059 : Nat.Prime 11893950059 := by
  apply pocklington_prime 34 11893950059 2 1238 [(4657, 1), (2063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4657
    · exact prime_2063
  · decide +kernel
  · decide +kernel

private theorem prime_22696239091 : Nat.Prime 22696239091 := by
  apply pocklington_prime 35 22696239091 2 210 [(108077329, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_108077329
  · decide +kernel
  · decide +kernel

private theorem prime_26284465267 : Nat.Prime 26284465267 := by
  apply pocklington_prime 35 26284465267 2 3558 [(11489, 1), (643, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11489
    · exact prime_643
  · decide +kernel
  · decide +kernel

private theorem prime_35168390503 : Nat.Prime 35168390503 := by
  apply pocklington_prime 36 35168390503 2 125706 [(279767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_279767
  · decide +kernel
  · decide +kernel

private theorem prime_41898936913 : Nat.Prime 41898936913 := by
  apply pocklington_prime 36 41898936913 2 9744 [(71, 2), (853, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_853
  · decide +kernel
  · decide +kernel

private theorem prime_43863581617 : Nat.Prime 43863581617 := by
  apply pocklington_prime 36 43863581617 2 48 [(88609, 1), (10313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_88609
    · exact prime_10313
  · decide +kernel
  · decide +kernel

private theorem prime_275415303169 : Nat.Prime 275415303169 := by
  apply pocklington_prime 39 275415303169 7 1539 [(174763, 1), (2, 10)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_174763
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_593394460609 : Nat.Prime 593394460609 := by
  apply pocklington_prime 40 593394460609 2 5568 [(106572281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_106572281
  · decide +kernel
  · decide +kernel

private theorem prime_828885614209 : Nat.Prime 828885614209 := by
  apply pocklington_prime 40 828885614209 2 235392 [(3521299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3521299
  · decide +kernel
  · decide +kernel

private theorem prime_970965353123 : Nat.Prime 970965353123 := by
  apply pocklington_prime 40 970965353123 2 10298 [(94286789, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_94286789
  · decide +kernel
  · decide +kernel

private theorem prime_1257420248261 : Nat.Prime 1257420248261 := by
  apply pocklington_prime 41 1257420248261 2 42460 [(29614231, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_29614231
  · decide +kernel
  · decide +kernel

private theorem prime_2088452028359 : Nat.Prime 2088452028359 := by
  apply pocklington_prime 41 2088452028359 2 246242 [(8481299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8481299
  · decide +kernel
  · decide +kernel

private theorem prime_3354093916639 : Nat.Prime 3354093916639 := by
  apply pocklington_prime 42 3354093916639 2 282 [(11893950059, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11893950059
  · decide +kernel
  · decide +kernel

private theorem prime_5016219442693 : Nat.Prime 5016219442693 := by
  apply pocklington_prime 43 5016219442693 2 285036 [(17598547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_17598547
  · decide +kernel
  · decide +kernel

private theorem prime_5364759977671 : Nat.Prime 5364759977671 := by
  apply pocklington_prime 43 5364759977671 2 1110 [(1725497, 1), (2801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1725497
    · exact prime_2801
  · decide +kernel
  · decide +kernel

private theorem prime_48601523916559 : Nat.Prime 48601523916559 := by
  apply pocklington_prime 46 48601523916559 2 1572966 [(30898013, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_30898013
  · decide +kernel
  · decide +kernel

private theorem prime_85371960267931 : Nat.Prime 85371960267931 := by
  apply pocklington_prime 47 85371960267931 2 26670 [(3201048379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3201048379
  · decide +kernel
  · decide +kernel

private theorem prime_87714985191079 : Nat.Prime 87714985191079 := by
  apply pocklington_prime 47 87714985191079 2 42 [(2088452028359, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2088452028359
  · decide +kernel
  · decide +kernel

private theorem prime_195074519591093 : Nat.Prime 195074519591093 := by
  apply pocklington_prime 48 195074519591093 3 1150532 [(169551581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_169551581
  · decide +kernel
  · decide +kernel

private theorem prime_531455155350809 : Nat.Prime 531455155350809 := by
  apply pocklington_prime 49 531455155350809 3 104728 [(5074623361, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5074623361
  · decide +kernel
  · decide +kernel

private theorem prime_536490644259457 : Nat.Prime 536490644259457 := by
  apply pocklington_prime 49 536490644259457 3 816768 [(656845817, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_656845817
  · decide +kernel
  · decide +kernel

private theorem prime_1973334542987023 : Nat.Prime 1973334542987023 := by
  apply pocklington_prime 51 1973334542987023 2 60582 [(14522047, 1), (2243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_14522047
    · exact prime_2243
  · decide +kernel
  · decide +kernel

private theorem prime_2273003414989897 : Nat.Prime 2273003414989897 := by
  apply pocklington_prime 52 2273003414989897 2 64632 [(35168390503, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_35168390503
  · decide +kernel
  · decide +kernel

private theorem prime_2783056526435417 : Nat.Prime 2783056526435417 := by
  apply pocklington_prime 52 2783056526435417 3 63448 [(43863581617, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_43863581617
  · decide +kernel
  · decide +kernel

private theorem prime_12782703425963929 : Nat.Prime 12782703425963929 := by
  apply pocklington_prime 54 12782703425963929 3 563208 [(22696239091, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_22696239091
  · decide +kernel
  · decide +kernel

private theorem prime_19532502470659147 : Nat.Prime 19532502470659147 := by
  apply pocklington_prime 55 19532502470659147 2 4398738 [(4440478717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4440478717
  · decide +kernel
  · decide +kernel

private theorem prime_27026973239943221 : Nat.Prime 27026973239943221 := by
  apply pocklington_prime 55 27026973239943221 2 1340 [(114587699, 1), (176017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_114587699
    · exact prime_176017
  · decide +kernel
  · decide +kernel

private theorem prime_58253765261435609 : Nat.Prime 58253765261435609 := by
  apply pocklington_prime 56 58253765261435609 2 46328 [(1257420248261, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1257420248261
  · decide +kernel
  · decide +kernel

private theorem prime_157767382575136489 : Nat.Prime 157767382575136489 := by
  apply pocklington_prime 58 157767382575136489 2 1848 [(85371960267931, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_85371960267931
  · decide +kernel
  · decide +kernel

private theorem prime_204976629900415787 : Nat.Prime 204976629900415787 := by
  apply pocklington_prime 58 204976629900415787 2 18718 [(5622319, 1), (1947733, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5622319
    · exact prime_1947733
  · decide +kernel
  · decide +kernel

private theorem prime_391559693892976657 : Nat.Prime 391559693892976657 := by
  apply pocklington_prime 59 391559693892976657 2 4464 [(87714985191079, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_87714985191079
  · decide +kernel
  · decide +kernel

private theorem prime_473000157711296729 : Nat.Prime 473000157711296729 := by
  apply pocklington_prime 59 473000157711296729 3 88168 [(5364759977671, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5364759977671
  · decide +kernel
  · decide +kernel

private theorem prime_748280253235594861 : Nat.Prime 748280253235594861 := by
  apply pocklington_prime 60 748280253235594861 2 10092060 [(736937, 1), (100613, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_736937
    · exact prime_100613
  · decide +kernel
  · decide +kernel

private theorem prime_1539113059389590413 : Nat.Prime 1539113059389590413 := by
  apply pocklington_prime 61 1539113059389590413 2 31668 [(48601523916559, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_48601523916559
  · decide +kernel
  · decide +kernel

private theorem prime_2404543264880040859 : Nat.Prime 2404543264880040859 := by
  apply pocklington_prime 62 2404543264880040859 2 2476446 [(970965353123, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_970965353123
  · decide +kernel
  · decide +kernel

private theorem prime_2839812886352456803 : Nat.Prime 2839812886352456803 := by
  apply pocklington_prime 62 2839812886352456803 2 18 [(157767382575136489, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_157767382575136489
  · decide +kernel
  · decide +kernel

private theorem prime_4700112642629623711 : Nat.Prime 4700112642629623711 := by
  apply pocklington_prime 63 4700112642629623711 2 178817130 [(26284465267, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_26284465267
  · decide +kernel
  · decide +kernel

private theorem prime_6149298897012473611 : Nat.Prime 6149298897012473611 := by
  apply pocklington_prime 63 6149298897012473611 2 30 [(204976629900415787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_204976629900415787
  · decide +kernel
  · decide +kernel

private theorem prime_28200675855777742267 : Nat.Prime 28200675855777742267 := by
  apply pocklington_prime 65 28200675855777742267 2 6 [(4700112642629623711, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4700112642629623711
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_156825945797247142961 : Nat.Prime 156825945797247142961 :=
  ECPP.compact_sound 156825945797247142961 139407512931198174541 152720765875067899747 28012100497866193784 41898936913 prime_41898936913 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_575365354398417863549 : Nat.Prime 575365354398417863549 :=
  ECPP.compact_sound 575365354398417863549 64355029941275550496 281038842998652002155 471121228363540023612 2273003414989897 prime_2273003414989897 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2351612473173706055681 : Nat.Prime 2351612473173706055681 :=
  ECPP.compact_sound 2351612473173706055681 353890654409582039133 2270180201941534304707 267682845326984422044 5016219442693 prime_5016219442693 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9293241317907792356071 : Nat.Prime 9293241317907792356071 :=
  ECPP.compact_sound 9293241317907792356071 0 6904127924662252827740 5420958035413285949940 3354093916639 prime_3354093916639 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_16009878878308676207029 : Nat.Prime 16009878878308676207029 :=
  ECPP.compact_sound 16009878878308676207029 0 8928110209468228834372 1172097155542909892337 593394460609 prime_593394460609 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17112337682345716724761 : Nat.Prime 17112337682345716724761 :=
  ECPP.compact_sound 17112337682345716724761 0 15130573561104085325908 10074918930876581362090 828885614209 prime_828885614209 (by decide +kernel)

private theorem prime_81320594918521479483829 : Nat.Prime 81320594918521479483829 := by
  apply pocklington_prime 77 81320594918521479483829 2 3008868 [(27026973239943221, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_27026973239943221
  · decide +kernel
  · decide +kernel

private theorem prime_125925891745966089707777 : Nat.Prime 125925891745966089707777 := by
  apply pocklington_prime 77 125925891745966089707777 3 1983638272 [(494614489, 1), (128347, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_494614489
    · exact prime_128347
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2009664671132212254750727 : Nat.Prime 2009664671132212254750727 :=
  ECPP.compact_sound 2009664671132212254750727 0 1371954411676974429866301 1461653517511332928107648 6149298897012473611 prime_6149298897012473611 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2854805928058882910667283 : Nat.Prime 2854805928058882910667283 :=
  ECPP.compact_sound 2854805928058882910667283 0 318835476864447443690824 1979569233277041954063095 19532502470659147 prime_19532502470659147 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4497753966782828491046059 : Nat.Prime 4497753966782828491046059 :=
  ECPP.compact_sound 4497753966782828491046059 0 1969182353073901961831543 4319628738519247135395538 748280253235594861 prime_748280253235594861 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8715075825580877910751577 : Nat.Prime 8715075825580877910751577 :=
  ECPP.compact_sound 8715075825580877910751577 6681731047167120530316958 6133920224778588365845741 7904664623543147351851091 2351612473173706055681 prime_2351612473173706055681 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24784920444224654317410553 : Nat.Prime 24784920444224654317410553 :=
  ECPP.compact_sound 24784920444224654317410553 0 24407222585975666864158412 6857828310016868822795634 391559693892976657 prime_391559693892976657 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_56202838548358972668832313 : Nat.Prime 56202838548358972668832313 :=
  ECPP.compact_sound 56202838548358972668832313 818923521243590658651208 12340940943293740614966860 12937374795398008930616266 575365354398417863549 prime_575365354398417863549 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_272261351787203498765133619 : Nat.Prime 272261351787203498765133619 :=
  ECPP.compact_sound 272261351787203498765133619 0 168349258259575913739647698 38009266554075504228686063 81320594918521479483829 prime_81320594918521479483829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_899245416773803494776031947 : Nat.Prime 899245416773803494776031947 :=
  ECPP.compact_sound 899245416773803494776031947 899245416773803494724364072 308327898507792539276939153 147987201575094113775046440 56202838548358972668832313 prime_56202838548358972668832313 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5434201167906683428953759401 : Nat.Prime 5434201167906683428953759401 :=
  ECPP.compact_sound 5434201167906683428953759401 4961454064650079229907262993 365765193094001329491410673 3631592437447933659994560339 16009878878308676207029 prime_16009878878308676207029 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_231079941479245800512651265571 : Nat.Prime 231079941479245800512651265571 :=
  ECPP.compact_sound 231079941479245800512651265571 0 217683896586349050727124621772 117743304145945466267913023707 1973334542987023 prime_1973334542987023 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2662532195044856645899863790813 : Nat.Prime 2662532195044856645899863790813 :=
  ECPP.compact_sound 2662532195044856645899863790813 0 1825204168349277781812999070230 2223735556977166354509474016826 28200675855777742267 prime_28200675855777742267 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11628093275612432019150295440437 : Nat.Prime 11628093275612432019150295440437 :=
  ECPP.compact_sound 11628093275612432019150295440437 11628093275612432019150295440436 3200234344228655587300542628222 9166503248034394463554098360324 24784920444224654317410553 prime_24784920444224654317410553 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15546196279794280749075061880957 : Nat.Prime 15546196279794280749075061880957 :=
  ECPP.compact_sound 15546196279794280749075061880957 1 4760684510682028211039156414117 6887279641029127865960046415741 8715075825580877910751577 prime_8715075825580877910751577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_38076579284342103367042880439853 : Nat.Prime 38076579284342103367042880439853 :=
  ECPP.compact_sound 38076579284342103367042880439853 0 27021506493497656648164976431461 24807782498502504480455308030865 2854805928058882910667283 prime_2854805928058882910667283 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_50528232519561276457861545651439 : Nat.Prime 50528232519561276457861545651439 :=
  ECPP.compact_sound 50528232519561276457861545651439 0 22732355297977626551572152307269 3224972890340558738952081433839 2404543264880040859 prime_2404543264880040859 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_592517967987800506187255638783853 : Nat.Prime 592517967987800506187255638783853 :=
  ECPP.compact_sound 592517967987800506187255638783853 592517967987800506187255638783852 397282995687904228297727304428732 437924050831213237219029573178194 58253765261435609 prime_58253765261435609 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_870732921536023739754807103419461 : Nat.Prime 870732921536023739754807103419461 :=
  ECPP.compact_sound 870732921536023739754807103419461 870732921536023739754807103419460 239700009649027160365912449028917 734596724396717210502691115567065 5434201167906683428953759401 prime_5434201167906683428953759401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7329670258526596038707908280248781 : Nat.Prime 7329670258526596038707908280248781 :=
  ECPP.compact_sound 7329670258526596038707908280248781 51667875 4766414867718301608739931020331260 1289346634457421730528388158894299 899245416773803494776031947 prime_899245416773803494776031947 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22773621472604111191087721187593281 : Nat.Prime 22773621472604111191087721187593281 :=
  ECPP.compact_sound 22773621472604111191087721187593281 0 11028758609620441163719659308229900 17720906653906707373514956669248421 231079941479245800512651265571 prime_231079941479245800512651265571 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_38296543946047935734570118315514613 : Nat.Prime 38296543946047935734570118315514613 :=
  ECPP.compact_sound 38296543946047935734570118315514613 38296543946047935734570118315514612 33187340266837417443582259099769198 22200536070704873769680868114862872 17112337682345716724761 prime_17112337682345716724761 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43507378156710183650009438157144577 : Nat.Prime 43507378156710183650009438157144577 :=
  ECPP.compact_sound 43507378156710183650009438157144577 0 15811697845238614065757515495465872 10973382689650471369458169269957282 1539113059389590413 prime_1539113059389590413 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_105686355614844928171785659002870687 : Nat.Prime 105686355614844928171785659002870687 :=
  ECPP.compact_sound 105686355614844928171785659002870687 0 57706310353271298424131747792598012 90124167515831443740592175297488387 9293241317907792356071 prime_9293241317907792356071 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_155605375043599391581732339063748797 : Nat.Prime 155605375043599391581732339063748797 :=
  ECPP.compact_sound 155605375043599391581732339063748797 0 79841443248187319117644010826176673 38885367132578806600316541775440466 2839812886352456803 prime_2839812886352456803 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6778756380472499167003429636705260331 : Nat.Prime 6778756380472499167003429636705260331 :=
  ECPP.compact_sound 6778756380472499167003429636705260331 0 1029978569411949863996883073562800121 1498147203551990338741214576159224068 2662532195044856645899863790813 prime_2662532195044856645899863790813 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_46441524391397313058245427501784112007 : Nat.Prime 46441524391397313058245427501784112007 :=
  ECPP.compact_sound 46441524391397313058245427501784112007 0 16349252236607059733386734382221428709 30814329234308953218690629118942750046 2009664671132212254750727 prime_2009664671132212254750727 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_188971120613856189508784360594652354479 : Nat.Prime 188971120613856189508784360594652354479 :=
  ECPP.compact_sound 188971120613856189508784360594652354479 188971120613856189508784360594600686604 160476708984817243198024467386167425852 66869315545032358159842050416860092440 11628093275612432019150295440437 prime_11628093275612432019150295440437 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1673678781701310601042193581804711944907 : Nat.Prime 1673678781701310601042193581804711944907 :=
  ECPP.compact_sound 1673678781701310601042193581804711944907 0 103052576167717646995481062829930203537 1512704498331407423089997541325654617751 50528232519561276457861545651439 prime_50528232519561276457861545651439 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1824266557538578174916103390028454586929 : Nat.Prime 1824266557538578174916103390028454586929 :=
  ECPP.compact_sound 1824266557538578174916103390028454586929 496784729604721603222174123454560753677 1049244617490965243435213197237050129445 416051307604814913059923081506641945358 156825945797247142961 prime_156825945797247142961 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3007901833817837165622217320867055025107 : Nat.Prime 3007901833817837165622217320867055025107 :=
  ECPP.compact_sound 3007901833817837165622217320867055025107 0 1327168320521562974886969652100462310793 2849251675479615824317595852431163070981 4497753966782828491046059 prime_4497753966782828491046059 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_59277352069724063100069092862265505140957 : Nat.Prime 59277352069724063100069092862265505140957 :=
  ECPP.compact_sound 59277352069724063100069092862265505140957 0 58683333123626250942196795024150337061949 34150091163841418223255412601707608381683 272261351787203498765133619 prime_272261351787203498765133619 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_67767135724269938762918205072319471398577 : Nat.Prime 67767135724269938762918205072319471398577 :=
  ECPP.compact_sound 67767135724269938762918205072319471398577 0 33837230195740264750659980275342009327051 3737078109025851969912472948270278651372 43507378156710183650009438157144577 prime_43507378156710183650009438157144577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_96968752245608625486226852635399893750873 : Nat.Prime 96968752245608625486226852635399893750873 :=
  ECPP.compact_sound 96968752245608625486226852635399893750873 27680065387773966685395432986338449338301 52347032355584608780921031039636417555429 64340231176437707663368386657641415033884 7329670258526596038707908280248781 prime_7329670258526596038707908280248781 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_474218816557792504801158649350120439135477 : Nat.Prime 474218816557792504801158649350120439135477 :=
  ECPP.compact_sound 474218816557792504801158649350120439135477 474218816557792504801158649350120439135476 224426781682938021845992220076353663345903 19836357426280767189674383179364054638134 59277352069724063100069092862265505140957 prime_59277352069724063100069092862265505140957 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4848437612280431274315561987559517175002653 : Nat.Prime 4848437612280431274315561987559517175002653 :=
  ECPP.compact_sound 4848437612280431274315561987559517175002653 96355172558790180269052035162384150680099 3855795355731799041445687928875423857404246 2389065842306037881810119300845181735225357 96968752245608625486226852635399893750873 prime_96968752245608625486226852635399893750873 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26791854785780240156034912974566967051136487 : Nat.Prime 26791854785780240156034912974566967051136487 :=
  ECPP.compact_sound 26791854785780240156034912974566967051136487 0 6278996334650879091240300193990370634474818 6016825942588259410333115628600340238878861 155605375043599391581732339063748797 prime_155605375043599391581732339063748797 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_47440432745838849835310168585490532651135243 : Nat.Prime 47440432745838849835310168585490532651135243 :=
  ECPP.compact_sound 47440432745838849835310168585490532651135243 47440432745838849835245166873508475555967243 8088212219835688728953919685284795707133712 16648919852648377602993802690868884614394184 592517967987800506187255638783853 prime_592517967987800506187255638783853 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_109359845275145335982678774230588772753952677 : Nat.Prime 109359845275145335982678774230588772753952677 :=
  ECPP.compact_sound 109359845275145335982678774230588772753952677 2348277955559424000 75307875731904189672325758955466277772072176 106818892998650804054406971339370657658121222 1673678781701310601042193581804711944907 prime_1673678781701310601042193581804711944907 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_184559035905132444669295840090708183434568327 : Nat.Prime 184559035905132444669295840090708183434568327 :=
  ECPP.compact_sound 184559035905132444669295840090708183434568327 184559035905132444669295837742430227875144327 144969230815590033340273679062201470609935311 11103109393627849449599859076386371770030221 46441524391397313058245427501784112007 prime_46441524391397313058245427501784112007 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2108646333182174403254958525059887297402591111 : Nat.Prime 2108646333182174403254958525059887297402591111 :=
  ECPP.compact_sound 2108646333182174403254958525059887297402591111 0 557091113245031546940586640616015934140927130 144526303472278750500566121744298967122359975 6778756380472499167003429636705260331 prime_6778756380472499167003429636705260331 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2434910457783335340373575000087565708335321829 : Nat.Prime 2434910457783335340373575000087565708335321829 :=
  ECPP.compact_sound 2434910457783335340373575000087565708335321829 733978657667954689288517082463682955198251732 221487689897383383445605047663720292837662859 1839446752128555089763400399602680231588592606 38296543946047935734570118315514613 prime_38296543946047935734570118315514613 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31010256080917733825352134608918293964054072033 : Nat.Prime 31010256080917733825352134608918293964054072033 :=
  ECPP.compact_sound 31010256080917733825352134608918293964054072033 0 15694930937503070707710871095198849023372645168 15287131946615256221088168459419251015468008149 105686355614844928171785659002870687 prime_105686355614844928171785659002870687 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_51030727004139210232244979951672468247672795573 : Nat.Prime 51030727004139210232244979951672468247672795573 :=
  ECPP.compact_sound 51030727004139210232244979951672468247672795573 0 2912047535713161972011910597308690018352053304 49129490972126541235633970012136382852520384730 3007901833817837165622217320867055025107 prime_3007901833817837165622217320867055025107 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13664552486380438951163406733901891449030596281581 : Nat.Prime 13664552486380438951163406733901891449030596281581 :=
  ECPP.compact_sound 13664552486380438951163406733901891449030596281581 0 10349807303233079915678763565101784504080383158094 6593014852670601281113093383047504546301781168307 47440432745838849835310168585490532651135243 prime_47440432745838849835310168585490532651135243 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_147811814902905373491171347323814297621041903026559 : Nat.Prime 147811814902905373491171347323814297621041903026559 :=
  ECPP.compact_sound 147811814902905373491171347323814297621041903026559 0 112860435693631430933030948044960575300215083300383 60031551126284487496291090033403986747936745101454 26791854785780240156034912974566967051136487 prime_26791854785780240156034912974566967051136487 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_181750785614799949391207816898761374168148975264389 : Nat.Prime 181750785614799949391207816898761374168148975264389 :=
  ECPP.compact_sound 181750785614799949391207816898761374168148975264389 0 2605772104035753676615130840031647280364787693951 34576047510178111293582323849894977057610167215139 184559035905132444669295840090708183434568327 prime_184559035905132444669295840090708183434568327 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4873577646916391872982033317600410422673085798391093 : Nat.Prime 4873577646916391872982033317600410422673085798391093 :=
  ECPP.compact_sound 4873577646916391872982033317600410422673085798391093 4873577646916391872982033317600410422673085746723218 4196733599137023202485759568226383107811991996052483 631807447857346450883114314963068856794868260238144 188971120613856189508784360594652354479 prime_188971120613856189508784360594652354479 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_60478191423069722770867214013641349612266481029101051 : Nat.Prime 60478191423069722770867214013641349612266481029101051 :=
  ECPP.compact_sound 60478191423069722770867214013641349612266481029101051 0 10956946225181105163501559864811754649876341666008197 19407430980830441913884649124352385426915435568015687 67767135724269938762918205072319471398577 prime_67767135724269938762918205072319471398577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_119975362679670053972768095430903898346107317359446571 : Nat.Prime 119975362679670053972768095430903898346107317359446571 :=
  ECPP.compact_sound 119975362679670053972768095430903898346107317359446571 0 61967763547123804903612433356419651488352035813568331 70871069885835414681149992712957194585957023665834498 31010256080917733825352134608918293964054072033 prime_31010256080917733825352134608918293964054072033 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1371770759555245885868343236517512268858225905526855073 : Nat.Prime 1371770759555245885868343236517512268858225905526855073 :=
  ECPP.compact_sound 1371770759555245885868343236517512268858225905526855073 0 115897062654567243282145554181453595771284907834136120 218797595267655449029070143122152606102450882598875903 13664552486380438951163406733901891449030596281581 prime_13664552486380438951163406733901891449030596281581 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4134411243204470602349339450903750554151404445661078193 : Nat.Prime 4134411243204470602349339450903750554151404445661078193 :=
  ECPP.compact_sound 4134411243204470602349339450903750554151404445661078193 0 3151084422157225224315771750292063074992842904711503687 3512485747622265130463994479532830679808499029513618226 2434910457783335340373575000087565708335321829 prime_2434910457783335340373575000087565708335321829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12345936835997212972815089129058700836164551082422636909 : Nat.Prime 12345936835997212972815089129058700836164551082422636909 :=
  ECPP.compact_sound 12345936835997212972815089129058700836164551082422636909 0 6062158963850529400460092459834387808443298938507733589 4399687875681224587836613083736373583097592262760206281 1371770759555245885868343236517512268858225905526855073 prime_1371770759555245885868343236517512268858225905526855073 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_76020438044991427630134104469716645085305817798851074291 : Nat.Prime 76020438044991427630134104469716645085305817798851074291 :=
  ECPP.compact_sound 76020438044991427630134104469716645085305817798851074291 0 32311901002501763120919999297410033972172088811222406817 49361635050434241824013632299178127356107159497241345866 2108646333182174403254958525059887297402591111 prime_2108646333182174403254958525059887297402591111 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_401351203573995153601712878264731676135143991013302974571 : Nat.Prime 401351203573995153601712878264731676135143991013302974571 :=
  ECPP.compact_sound 401351203573995153601712878264731676135143991013302974571 0 239512567914853353894833592024483303690477095028673697396 292077071404385727727844255897577928860498535915165838129 4848437612280431274315561987559517175002653 prime_4848437612280431274315561987559517175002653 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_546727727731256435953904210925366877102245598637137275523 : Nat.Prime 546727727731256435953904210925366877102245598637137275523 :=
  ECPP.compact_sound 546727727731256435953904210925366877102245598637137275523 0 557983232184312475236728056560910872519371788154544251 57509551431393875111269655626942511705650324717126089118 119975362679670053972768095430903898346107317359446571 prime_119975362679670053972768095430903898346107317359446571 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2255655105506231450185034481052897028409540561190375724953 : Nat.Prime 2255655105506231450185034481052897028409540561190375724953 :=
  ECPP.compact_sound 2255655105506231450185034481052897028409540561190375724953 0 902079797958422790606822276314033118652611926391238012880 1818429290084359015556275137522067539183328716566376879401 60478191423069722770867214013641349612266481029101051 prime_60478191423069722770867214013641349612266481029101051 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13285222604936071432268180224079122367826321697693513265392783 : Nat.Prime 13285222604936071432268180224079122367826321697693513265392783 :=
  ECPP.compact_sound 13285222604936071432268180224079122367826321697693513265392783 0 13183916581308001187543335577628853900123839389931917072759706 8669746889263457860130965644727023447022311945560080238186652 147811814902905373491171347323814297621041903026559 prime_147811814902905373491171347323814297621041903026559 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22991317200575027406747238019411904620585689124109317231411143 : Nat.Prime 22991317200575027406747238019411904620585689124109317231411143 :=
  ECPP.compact_sound 22991317200575027406747238019411904620585689124109317231411143 0 11960353560513770384341683091047033755066749489656852355455704 17781419231052632668088714510251235132946963721844226802730861 76020438044991427630134104469716645085305817798851074291 prime_76020438044991427630134104469716645085305817798851074291 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26973647279100986218906115808127831861944151189707844307675149 : Nat.Prime 26973647279100986218906115808127831861944151189707844307675149 :=
  ECPP.compact_sound 26973647279100986218906115808127831861944151189707844307675149 0 20637716189150851396336633265622749515129831229298061161562739 17350455492265567586286038044385566779291281004525167688940520 4134411243204470602349339450903750554151404445661078193 prime_4134411243204470602349339450903750554151404445661078193 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_84324244770225845299543023670707853698966892342775988545556029 : Nat.Prime 84324244770225845299543023670707853698966892342775988545556029 :=
  ECPP.compact_sound 84324244770225845299543023670707853698966892342775988545556029 1 25465790594973341839033346374733624574889649455094082667062848 72023625903794422528670662317795697349590844305408081667224055 4873577646916391872982033317600410422673085798391093 prime_4873577646916391872982033317600410422673085798391093 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12642394631946542929101849281977237099471949976986814409149767309 : Nat.Prime 12642394631946542929101849281977237099471949976986814409149767309 :=
  ECPP.compact_sound 12642394631946542929101849281977237099471949976986814409149767309 1 10341259621100798132912878829101693225333579839945107306553366452 9366598027335458699825813997433834378409329085704358236879825840 12345936835997212972815089129058700836164551082422636909 prime_12345936835997212972815089129058700836164551082422636909 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2185593718083715610359305845585175852011157187484561649893759596279 : Nat.Prime 2185593718083715610359305845585175852011157187484561649893759596279 :=
  ECPP.compact_sound 2185593718083715610359305845585175852011157187484561649893759596279 0 383684750866728812237944940084858934994049394390304572731674441057 592223532579939420493761739150310521222746999959315658333204262160 26973647279100986218906115808127831861944151189707844307675149 prime_26973647279100986218906115808127831861944151189707844307675149 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_46319712637884690957693617866582790218186230582605758547950954092691 : Nat.Prime 46319712637884690957693617866582790218186230582605758547950954092691 :=
  ECPP.compact_sound 46319712637884690957693617866582790218186230582605758547950954092691 0 44100387546877625311272070650795214564007549197848785940837048148017 28444236352023488513736480410452160035537237051254650854403122776475 546727727731256435953904210925366877102245598637137275523 prime_546727727731256435953904210925366877102245598637137275523 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2494935006452691343371741668553816594528090357637914613449108732315403 : Nat.Prime 2494935006452691343371741668553816594528090357637914613449108732315403 :=
  ECPP.compact_sound 2494935006452691343371741668553816594528090357637914613449108732315403 0 1396026287812013443370514582399459439938836345531813238729066522871148 982656516415227972301740851310713757651626858195715900792852488528822 13285222604936071432268180224079122367826321697693513265392783 prime_13285222604936071432268180224079122367826321697693513265392783 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8833664943729208617704783199748500214687261436847579586586681596220201 : Nat.Prime 8833664943729208617704783199748500214687261436847579586586681596220201 :=
  ECPP.compact_sound 8833664943729208617704783199748500214687261436847579586586681596220201 2824022055125616350703775159050946179819009736403392858530420555811506 5485438303565796394113483845461378321439964401215747271948872002664594 5518902745451735299442458032835709768290729220889052797317023752978960 2255655105506231450185034481052897028409540561190375724953 prime_2255655105506231450185034481052897028409540561190375724953 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_66609591326590535019854454659310414607683928575329973715149238553390543 : Nat.Prime 66609591326590535019854454659310414607683928575329973715149238553390543 :=
  ECPP.compact_sound 66609591326590535019854454659310414607683928575329973715149238553390543 66609591326590535019854454659310414607683928575264972003167181458222543 10801238023890175078699141934317891184543606440533730216249311323230917 36290429646291498649766411225409153552533841635545657588889232460258457 401351203573995153601712878264731676135143991013302974571 prime_401351203573995153601712878264731676135143991013302974571 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1265582235205220165377234638526897877063063803584826230823981291480859999 : Nat.Prime 1265582235205220165377234638526897877063063803584826230823981291480859999 :=
  ECPP.compact_sound 1265582235205220165377234638526897877063063803584826230823981291480859999 1265582235205220165377234638526897877063063803584761229111999234385691999 1197034506060555137969870523819490829821753451470902947438289141784678525 123564453262444843957187892633907378914080678293432177470271319663808683 66609591326590535019854454659310414607683928575329973715149238553390543 prime_66609591326590535019854454659310414607683928575329973715149238553390543 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_145355200723374058400905291813168293325489079851935120887371529009715770983 : Nat.Prime 145355200723374058400905291813168293325489079851935120887371529009715770983 :=
  ECPP.compact_sound 145355200723374058400905291813168293325489079851935120887371529009715770983 145355200723374058400905291813168293325489079851935120887371529009664103108 22271115124343414229419532846932007017678855580753293795985056405453439941 45551850468542330691573035096581745557124317803378933167537219963971543475 2185593718083715610359305845585175852011157187484561649893759596279 prime_2185593718083715610359305845585175852011157187484561649893759596279 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21436213035700484092153312151669698045690103783246682015158660079226369604993 : Nat.Prime 21436213035700484092153312151669698045690103783246682015158660079226369604993 :=
  ECPP.compact_sound 21436213035700484092153312151669698045690103783246682015158660079226369604993 20662644430733549803668148220616378055174364736260824574609048018246000740151 11520784925619438359677602898857204240629430150558144070149595271739869197918 12923589206067765474348594462411318915297561169431283503507530628973947062545 8833664943729208617704783199748500214687261436847579586586681596220201 prime_8833664943729208617704783199748500214687261436847579586586681596220201 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_53952826448139684832764845472757852600501870165068861445106291809178416605577 : Nat.Prime 53952826448139684832764845472757852600501870165068861445106291809178416605577 :=
  ECPP.compact_sound 53952826448139684832764845472757852600501870165068861445106291809178416605577 0 50595071142405703931835521624119936863405674818219497588674970361407730819945 5966673294180001563461438634396850684162387048018730954109666890207397488555 22991317200575027406747238019411904620585689124109317231411143 prime_22991317200575027406747238019411904620585689124109317231411143 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_112805362847438049914097996051879730683411767083538124714454932935345428565455301 : Nat.Prime 112805362847438049914097996051879730683411767083538124714454932935345428565455301 :=
  ECPP.compact_sound 112805362847438049914097996051879730683411767083538124714454932935345428565455301 2348277955559424000 107542451591141389046473988168694919907187082755543112492987852402352201896695205 93807418183072287931984314816021560296117142697821043246632978822861267169254016 1265582235205220165377234638526897877063063803584826230823981291480859999 prime_1265582235205220165377234638526897877063063803584826230823981291480859999 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_128371753715654310043285116612425896765040837450018332963456194014256247739759347 : Nat.Prime 128371753715654310043285116612425896765040837450018332963456194014256247739759347 :=
  ECPP.compact_sound 128371753715654310043285116612425896765040837450018332963456194014256247739759347 0 63703413024670427971421140860393052181413730599261004434704059111705287149263371 2410906020915248489171819842180382035805065062687678630590959498145850371515101 145355200723374058400905291813168293325489079851935120887371529009715770983 prime_145355200723374058400905291813168293325489079851935120887371529009715770983 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4130466534390229851741978274857922921536688343967894065479852863481439225230700449 : Nat.Prime 4130466534390229851741978274857922921536688343967894065479852863481439225230700449 :=
  ECPP.compact_sound 4130466534390229851741978274857922921536688343967894065479852863481439225230700449 0 3959244178874592652279840959606916807643236647076967219036202513637521382839698148 3364289482779831058957954367597021506382956367190155747686750829694274642485393617 53952826448139684832764845472757852600501870165068861445106291809178416605577 prime_53952826448139684832764845472757852600501870165068861445106291809178416605577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13502658655081867547416526222310161059733506369851035954389940251777577880661284913 : Nat.Prime 13502658655081867547416526222310161059733506369851035954389940251777577880661284913 :=
  ECPP.compact_sound 13502658655081867547416526222310161059733506369851035954389940251777577880661284913 0 9601727709133594098561906165121784581921179036101528368389963387457796933497909696 1980188400061894895117586240776244690175776722732681693247510025752180749799928368 2494935006452691343371741668553816594528090357637914613449108732315403 prime_2494935006452691343371741668553816594528090357637914613449108732315403 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7153968037563878103217106372053922500101544145969676631551784846346132834245347715433 : Nat.Prime 7153968037563878103217106372053922500101544145969676631551784846346132834245347715433 :=
  ECPP.compact_sound 7153968037563878103217106372053922500101544145969676631551784846346132834245347715433 3205444210893165898665494539222623800444563688433118073408456314998430121058233665548 5349246348095208066366342060285195587163998672799268816039630562434564581288749766826 1531470111107774850189561720064106379245020122843905424807750428227130870836098953150 4130466534390229851741978274857922921536688343967894065479852863481439225230700449 prime_4130466534390229851741978274857922921536688343967894065479852863481439225230700449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_38773422053494937312051815070522151061799922625904717331058857172403678374885836733697 : Nat.Prime 38773422053494937312051815070522151061799922625904717331058857172403678374885836733697 :=
  ECPP.compact_sound 38773422053494937312051815070522151061799922625904717331058857172403678374885836733697 8768276445255031820899325318510455224397275724906565352950385151777389091150574951435 5207503906611478941473437451591247381827200990860380559589555280915389920002433831454 23519749917728786310527835346255027417069301450536152016886345238531458690881029711915 21436213035700484092153312151669698045690103783246682015158660079226369604993 prime_21436213035700484092153312151669698045690103783246682015158660079226369604993 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_98204836398410422672360395214861801387441772618015295396632909604191240305344682544989 : Nat.Prime 98204836398410422672360395214861801387441772618015295396632909604191240305344682544989 :=
  ECPP.compact_sound 98204836398410422672360395214861801387441772618015295396632909604191240305344682544989 0 62249478417498683104649897010973590786036241957177435859094563953301632643510013174302 66963448876159906209504927636033698723108223875242770938180558026328373273720723204803 13502658655081867547416526222310161059733506369851035954389940251777577880661284913 prime_13502658655081867547416526222310161059733506369851035954389940251777577880661284913 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8384450540024865136970448668047197170119009762708977552834757024867713355472681978324137 : Nat.Prime 8384450540024865136970448668047197170119009762708977552834757024867713355472681978324137 :=
  ECPP.compact_sound 8384450540024865136970448668047197170119009762708977552834757024867713355472681978324137 4066275583575515673177137606181143161380386913390565977870507414335832868290730026145966 1395554731700455078298850537907374608480766342551295926163569331465517186162232756481568 1810484971846743231324123293148586130248756486514225527694921211020860246292864941250700 7153968037563878103217106372053922500101544145969676631551784846346132834245347715433 prime_7153968037563878103217106372053922500101544145969676631551784846346132834245347715433 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23136582969662669425871344366633426146682983874164622032997588186540589322669724085873771 : Nat.Prime 23136582969662669425871344366633426146682983874164622032997588186540589322669724085873771 :=
  ECPP.compact_sound 23136582969662669425871344366633426146682983874164622032997588186540589322669724085873771 23136582969662669425871344366633426146682983874164622032997588186540589322669724034205896 3642447399624562905176119870052478085543048309462571780175394229602648319041882694844738 1330371907511150818123786057346545951559478283696974652808084806413395419838303339970580 112805362847438049914097996051879730683411767083538124714454932935345428565455301 prime_112805362847438049914097996051879730683411767083538124714454932935345428565455301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_40479452623848714553782094933625125708519119612837767027890403920009361881646191131657001 : Nat.Prime 40479452623848714553782094933625125708519119612837767027890403920009361881646191131657001 :=
  ECPP.compact_sound 40479452623848714553782094933625125708519119612837767027890403920009361881646191131657001 6149918453246316292359766669355121918371098774804529502958364699548253086316773552870619 13749255012848422149208921847026140239969574195973969561747867954947233975448177758939162 4357984158053569485745750659063469466122523218244619788728715686949196225248921585631899 38773422053494937312051815070522151061799922625904717331058857172403678374885836733697 prime_38773422053494937312051815070522151061799922625904717331058857172403678374885836733697 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_169367182377546883272356707956741545299421719426746684289584830991203847119461284114667457 : Nat.Prime 169367182377546883272356707956741545299421719426746684289584830991203847119461284114667457 :=
  ECPP.compact_sound 169367182377546883272356707956741545299421719426746684289584830991203847119461284114667457 46379678923128203048713562267270237766459800892352603418422973618259809766824533979174318 136276401467209240260614900377474918846728416076502450980431704864769583070744158646088260 33776663431523023897203270203473307194359920260908862898663362618528010072422241313724568 128371753715654310043285116612425896765040837450018332963456194014256247739759347 prime_128371753715654310043285116612425896765040837450018332963456194014256247739759347 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_243642796446947306485037581667451065237371902533813743589654849511181101324754910433411637 : Nat.Prime 243642796446947306485037581667451065237371902533813743589654849511181101324754910433411637 :=
  ECPP.compact_sound 243642796446947306485037581667451065237371902533813743589654849511181101324754910433411637 63291200846072154620028432231098970995579721434984644202849281455724281013515826419057463 230794147653010531861422167739368323300405976555425126968222208144427517993136385218835080 63259525538346383545819571490429129229316722841830746547246558800483125834756140342148847 46319712637884690957693617866582790218186230582605758547950954092691 prime_46319712637884690957693617866582790218186230582605758547950954092691 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14992505764341409787964631149578460143050573556022691534871551072915140623114140994073472609 : Nat.Prime 14992505764341409787964631149578460143050573556022691534871551072915140623114140994073472609 :=
  ECPP.compact_sound 14992505764341409787964631149578460143050573556022691534871551072915140623114140994073472609 6357582040179795249731803921910228134204386317647983692655923873709704998697252520957720067 14729346198644071040828614818835904971305614610990260751076185529552833139992717723517116797 2586451894148177855037739184266761700382216776013440505474929051663503751319733401683166555 23136582969662669425871344366633426146682983874164622032997588186540589322669724085873771 prime_23136582969662669425871344366633426146682983874164622032997588186540589322669724085873771 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_281277997797817937386906626893221526948506562830390878142104313597884568875585401797045539649 : Nat.Prime 281277997797817937386906626893221526948506562830390878142104313597884568875585401797045539649 :=
  ECPP.compact_sound 281277997797817937386906626893221526948506562830390878142104313597884568875585401797045539649 0 62845646534538123082951153820069861285521593402540374276031838195241384074920688742544518724 248309313228566610171763620319788137142304912557175731713202143158252130877918124287986906096 98204836398410422672360395214861801387441772618015295396632909604191240305344682544989 prime_98204836398410422672360395214861801387441772618015295396632909604191240305344682544989 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8750863579083092364916126386708922162530521399169764513804489103099268717075265970976116024829 : Nat.Prime 8750863579083092364916126386708922162530521399169764513804489103099268717075265970976116024829 :=
  ECPP.compact_sound 8750863579083092364916126386708922162530521399169764513804489103099268717075265970976116024829 1 7671799284332276602405197242957061342684162301567466666366000737203881069527239070325800627260 2288934026530489326450893361992117371210016027803861002569291822521857349836991261992401260280 169367182377546883272356707956741545299421719426746684289584830991203847119461284114667457 prime_169367182377546883272356707956741545299421719426746684289584830991203847119461284114667457 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9377236559568129368108845553933329692638461470764102851067371189095844486073082699839003722397 : Nat.Prime 9377236559568129368108845553933329692638461470764102851067371189095844486073082699839003722397 :=
  ECPP.compact_sound 9377236559568129368108845553933329692638461470764102851067371189095844486073082699839003722397 9377236559568129368108845553933329692638461470764102851067371189095844486073082699839003722396 1982316938679155978408376367259794698742356415950771911301130672716291641560231050073786924361 7242545672223419768227274062576943681786167053938454535300685868029276954811184950700783839568 8384450540024865136970448668047197170119009762708977552834757024867713355472681978324137 prime_8384450540024865136970448668047197170119009762708977552834757024867713355472681978324137 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_78757772211747831284245137480380299462774692592162359403555829855937607108344768420085150896133 : Nat.Prime 78757772211747831284245137480380299462774692592162359403555829855937607108344768420085150896133 :=
  ECPP.compact_sound 78757772211747831284245137480380299462774692592162359403555829855937607108344768420085150896133 78757772211747831284245137480380299462774692592162359403555829855937607108342420142129591472133 35516843246230835871117742739529643986938054745455697511446670188373100731915667145014210630369 29664615776312606856339910492556279524818522255965751660752817596409318492421411346909634876079 8750863579083092364916126386708922162530521399169764513804489103099268717075265970976116024829 prime_8750863579083092364916126386708922162530521399169764513804489103099268717075265970976116024829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2603016992688720618482149237191442006267198296489823448482542707753673213633421114944188189692981 : Nat.Prime 2603016992688720618482149237191442006267198296489823448482542707753673213633421114944188189692981 :=
  ECPP.compact_sound 2603016992688720618482149237191442006267198296489823448482542707753673213633421114944188189692981 2219533141724054504378653415172166427757027847359184259675988766588701747225129417929095620956174 1836605458987639239710156901151047161594810950349752016320088469690800723119665454770150036327026 2602721163461399247514882172625595031013625591633199705757922097030676907717714251957011351169079 40479452623848714553782094933625125708519119612837767027890403920009361881646191131657001 prime_40479452623848714553782094933625125708519119612837767027890403920009361881646191131657001 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_839749951818099899897455253513894919195162223727950375062720404528802671306420625559144590537657703 : Nat.Prime 839749951818099899897455253513894919195162223727950375062720404528802671306420625559144590537657703 :=
  ECPP.compact_sound 839749951818099899897455253513894919195162223727950375062720404528802671306420625559144590537657703 726778342726722136830474420111794755565881186959451142407122717267534018595771022861417743467920182 531010309652170953611042639916011296786614167760579910281662957297143690944768812268936532054115639 452153323177750424033992376390247612694222323346665398583091739843171854726505914449711637125099021 243642796446947306485037581667451065237371902533813743589654849511181101324754910433411637 prime_243642796446947306485037581667451065237371902533813743589654849511181101324754910433411637 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2746677305884705616038049169628262943764267404151587127643541364393229600879264688876778713447437241 : Nat.Prime 2746677305884705616038049169628262943764267404151587127643541364393229600879264688876778713447437241 :=
  ECPP.compact_sound 2746677305884705616038049169628262943764267404151587127643541364393229600879264688876778713447437241 2746677305884705616038049169628262943764267404151587127643541364393229600879264688876778710056342457 677951211277992886342415688471218440263111500319433105840155808605037713909242975815589128734650767 1438759999870027030907813512906616044130690169470350983652669520940832819277161363325899729999514937 78757772211747831284245137480380299462774692592162359403555829855937607108344768420085150896133 prime_78757772211747831284245137480380299462774692592162359403555829855937607108344768420085150896133 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24099498874004172378203195610987778267936721526975235615924845204730852929751449245420787352236776461 : Nat.Prime 24099498874004172378203195610987778267936721526975235615924845204730852929751449245420787352236776461 :=
  ECPP.compact_sound 24099498874004172378203195610987778267936721526975235615924845204730852929751449245420787352236776461 16626758453927792846425441709826107090143337368721462565169559924986448483366814999679068005565159477 20627404333997197482568257552937949507520165059637231117125287934427288507547362560839542181556597000 13035778459289857284015742820700453186954628350628082546254479402695513806648172153235374430637120123 281277997797817937386906626893221526948506562830390878142104313597884568875585401797045539649 prime_281277997797817937386906626893221526948506562830390878142104313597884568875585401797045539649 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_93758130950583869260707666311782426131911189523128567034014131369370860442130017490990925973752074601 : Nat.Prime 93758130950583869260707666311782426131911189523128567034014131369370860442130017490990925973752074601 :=
  ECPP.compact_sound 93758130950583869260707666311782426131911189523128567034014131369370860442130017490990925973752074601 65903222080698984723223750487069044977438804495411210987606687174371313960166727070782242958401128099 66459866142298932914780210572469841500044352339984963879161597387519045641902670288335147067289593896 14938069245539098234414619386520500897168116435948255732197477313783090841195105695049119944570381303 9377236559568129368108845553933329692638461470764102851067371189095844486073082699839003722397 prime_9377236559568129368108845553933329692638461470764102851067371189095844486073082699839003722397 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1578105081987463762160987796539683630719551639229921500860919947931145175698074673555403244925698889697 : Nat.Prime 1578105081987463762160987796539683630719551639229921500860919947931145175698074673555403244925698889697 :=
  ECPP.compact_sound 1578105081987463762160987796539683630719551639229921500860919947931145175698074673555403244925698889697 414978700036288467063953914716905899931149031291829677002962795434357274131027502921660446365665687244 260096748963648059220544668377159579988775546840925851049673407301231221260181009547499226602554243327 34364790523324418849570643611216993690746834234955818991075516575821395821304731820134031980590889331 2603016992688720618482149237191442006267198296489823448482542707753673213633421114944188189692981 prime_2603016992688720618482149237191442006267198296489823448482542707753673213633421114944188189692981 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3620120689156042001938148805570050559881304438671788561399766036188117599147270153358233458642314037971 : Nat.Prime 3620120689156042001938148805570050559881304438671788561399766036188117599147270153358233458642314037971 :=
  ECPP.compact_sound 3620120689156042001938148805570050559881304438671788561399766036188117599147270153358233458642314037971 3620120689156042001938148805570050559881304438671788561399766036188117599147270153358233458642163509971 2019149045234606454920453234456784033175740197542829146817452592382371505684918127545566857229761566199 2147569944681649539623603221352072515664482854767641332591519237054493075900452509893143322672082398308 2746677305884705616038049169628262943764267404151587127643541364393229600879264688876778713447437241 prime_2746677305884705616038049169628262943764267404151587127643541364393229600879264688876778713447437241 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7404630259774189738607222357405507931940973774319066206630459577996660636083146230841621630701618366163 : Nat.Prime 7404630259774189738607222357405507931940973774319066206630459577996660636083146230841621630701618366163 :=
  ECPP.compact_sound 7404630259774189738607222357405507931940973774319066206630459577996660636083146230841621630701618366163 0 3727050996488262672094926941733935135805016308390146514294636030552950539800362846002997097402442220581 4719314915911180654864283754486633745382522215802244802596632762468340005358462634745778169886810681278 14992505764341409787964631149578460143050573556022691534871551072915140623114140994073472609 prime_14992505764341409787964631149578460143050573556022691534871551072915140623114140994073472609 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_57921931026496672031010380889120808958100871018748615224988736588365467329467784165353406291604111284853 : Nat.Prime 57921931026496672031010380889120808958100871018748615224988736588365467329467784165353406291604111284853 :=
  ECPP.compact_sound 57921931026496672031010380889120808958100871018748615224988736588365467329467784165353406291604111284853 0 889089936618210935851052339311304463323822549640291001991073675371386728231245387054096015742127575408 27737112694554877786409437202879492720334231362063205847883915283740241915259524344938397878630252330599 3620120689156042001938148805570050559881304438671788561399766036188117599147270153358233458642314037971 prime_3620120689156042001938148805570050559881304438671788561399766036188117599147270153358233458642314037971 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_713868075040759452503227121191148015228130625742235693440996086266692483626015350525344515706682813792589 : Nat.Prime 713868075040759452503227121191148015228130625742235693440996086266692483626015350525344515706682813792589 :=
  ECPP.compact_sound 713868075040759452503227121191148015228130625742235693440996086266692483626015350525344515706682813792589 0 431513578644686727910485408247875729788394505668256443239892609783606833539980969199622652115672989565244 457316857373644467690541161339388623627533093707153710889677932895034336009177251105659741362876349297688 839749951818099899897455253513894919195162223727950375062720404528802671306420625559144590537657703 prime_839749951818099899897455253513894919195162223727950375062720404528802671306420625559144590537657703 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21178170200271763688200456229562554324256382998465546718101890675069105377667143695803190461534039028403091 : Nat.Prime 21178170200271763688200456229562554324256382998465546718101890675069105377667143695803190461534039028403091 :=
  ECPP.compact_sound 21178170200271763688200456229562554324256382998465546718101890675069105377667143695803190461534039028403091 3476334389519919537009890958519801232575094649505438546212641877636336059699081187990955602291121290892263 18268014136621007519945912104512534462604154744099138740506008349821360092765594914104078600702183246000784 4933999824937268032603556970234956496721608765081577256226138845234259075814144574458527755840706110826635 1578105081987463762160987796539683630719551639229921500860919947931145175698074673555403244925698889697 prime_1578105081987463762160987796539683630719551639229921500860919947931145175698074673555403244925698889697 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_87414573524891076477925167444098456760715051383388245141714659678395531630217429636549528492392993332942506369 : Nat.Prime 87414573524891076477925167444098456760715051383388245141714659678395531630217429636549528492392993332942506369 :=
  ECPP.compact_sound 87414573524891076477925167444098456760715051383388245141714659678395531630217429636549528492392993332942506369 37659131383721152824702382973637094133218537049789137172085395064344472518276526577156365450434480174848118273 37870133848481600764349709540794204982281070530247473522076615955691876093633744070726328761462854259993101425 12808158978469405655873975081108772029356303000478175955059854819398594080565885349881332336304506098337558878 713868075040759452503227121191148015228130625742235693440996086266692483626015350525344515706682813792589 prime_713868075040759452503227121191148015228130625742235693440996086266692483626015350525344515706682813792589 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_943255214718003522926892437360368275514358068464321454566534302337983056255354523446576970695506288862496027509 : Nat.Prime 943255214718003522926892437360368275514358068464321454566534302337983056255354523446576970695506288862496027509 :=
  ECPP.compact_sound 943255214718003522926892437360368275514358068464321454566534302337983056255354523446576970695506288862496027509 0 211351083928272604751991447414623183165506581651906673423253165778737553619451656172136269436756917489409073421 217762365673842887363741620533489811830593950031959266715656805708586989305493874532430826779672013321208351942 93758130950583869260707666311782426131911189523128567034014131369370860442130017490990925973752074601 prime_93758130950583869260707666311782426131911189523128567034014131369370860442130017490990925973752074601 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31506191996348895501316237320402013879229466064476235282432724491054820288787922171587519145281840192635522424997 : Nat.Prime 31506191996348895501316237320402013879229466064476235282432724491054820288787922171587519145281840192635522424997 :=
  ECPP.compact_sound 31506191996348895501316237320402013879229466064476235282432724491054820288787922171587519145281840192635522424997 24478022549771356364498235710027866821735135314422334106029354631769824293539163688908844212458265463420169558157 3619741448677638176371243002179531464978364394584575733885967208012076177428654039754389221948246226445604702825 15139105454587873182135025884600272027469702316100833690578284997536175364210694982901839428032768934680490641188 21178170200271763688200456229562554324256382998465546718101890675069105377667143695803190461534039028403091 prime_21178170200271763688200456229562554324256382998465546718101890675069105377667143695803190461534039028403091 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_169445375890816413429862458154430012081932812469157156520116651092374775274555429706811701585420057961737862377907 : Nat.Prime 169445375890816413429862458154430012081932812469157156520116651092374775274555429706811701585420057961737862377907 :=
  ECPP.compact_sound 169445375890816413429862458154430012081932812469157156520116651092374775274555429706811701585420057961737862377907 0 52587028494775279418984441074645326677086400770249362740618711407130711465181010412231872860559244189156103281501 107824438235238721270398672870545513693512903796856412311672405856036309253630376786661294618140328912320026109926 7404630259774189738607222357405507931940973774319066206630459577996660636083146230841621630701618366163 prime_7404630259774189738607222357405507931940973774319066206630459577996660636083146230841621630701618366163 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15498603885963187859536132187838656383674778610274735863618135740409848075426735497849239997341218374943872405047773 : Nat.Prime 15498603885963187859536132187838656383674778610274735863618135740409848075426735497849239997341218374943872405047773 :=
  ECPP.compact_sound 15498603885963187859536132187838656383674778610274735863618135740409848075426735497849239997341218374943872405047773 1 11768168438879228940041303253394814825496576914487234989519713618966425605494915117393980616889808455877556498060896 6592454192545363021003804164149898537238294534150988293979690466836765068650826571271424658516959066110124271877306 87414573524891076477925167444098456760715051383388245141714659678395531630217429636549528492392993332942506369 prime_87414573524891076477925167444098456760715051383388245141714659678395531630217429636549528492392993332942506369 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2810824918954266712149928112539665668235456814942247330722339285978433333142574454266030252785887630029169507542868339 : Nat.Prime 2810824918954266712149928112539665668235456814942247330722339285978433333142574454266030252785887630029169507542868339 :=
  ECPP.compact_sound 2810824918954266712149928112539665668235456814942247330722339285978433333142574454266030252785887630029169507542868339 531778647190519177288874332246816500208115915175237489899003799795177346155508926344366100570298777608332857542445624 2400098279736910008970534150477477052005336796327079879112074553421488513205623762785640820393714795874631943743392695 2328475029519908783000637424742509921115954015226841801519647612098743460307426069972348583179938737567591126815841555 31506191996348895501316237320402013879229466064476235282432724491054820288787922171587519145281840192635522424997 prime_31506191996348895501316237320402013879229466064476235282432724491054820288787922171587519145281840192635522424997 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5621649837908533424299856225079331336470913629884494661444540972324322868145018010861901406257614423809797540728672047 : Nat.Prime 5621649837908533424299856225079331336470913629884494661444540972324322868145018010861901406257614423809797540728672047 :=
  ECPP.compact_sound 5621649837908533424299856225079331336470913629884494661444540972324322868145018010861901406257614423809797540728672047 359891912752942713424437110683539839680389001911621053275574866362894170955046590337181280538451773656178444263830120 4440079815712750964784872456407837985599148693436394726931895209564344318671668124747484561833772234460203684924999160 461064509393617158492426290548605210776311989372845268702285562022298201557814556500600893257120179992985332202962503 2810824918954266712149928112539665668235456814942247330722339285978433333142574454266030252785887630029169507542868339 prime_2810824918954266712149928112539665668235456814942247330722339285978433333142574454266030252785887630029169507542868339 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_188206886701115149958516764068739154330770514823018085084065772808171335636207496902922436985721321985651229343950035329 : Nat.Prime 188206886701115149958516764068739154330770514823018085084065772808171335636207496902922436985721321985651229343950035329 :=
  ECPP.compact_sound 188206886701115149958516764068739154330770514823018085084065772808171335636207496902922436985721321985651229343950035329 62837338185402234661532630025520961313266576144774591703232714462738542792538434527506031376529464221139480465522190607 18444719535528539476806673029215483793117849892833298980253217602409345770202583589370133640065371835474954076123371543 96230276862458011288454831172091929334772639992616121375254052535310740834864604298226649157394773851376306211361224551 943255214718003522926892437360368275514358068464321454566534302337983056255354523446576970695506288862496027509 prime_943255214718003522926892437360368275514358068464321454566534302337983056255354523446576970695506288862496027509 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_516139776135667309582144516404346800032307926704096747140404781710617700320114865066362097633101191326458700696292906184813 : Nat.Prime 516139776135667309582144516404346800032307926704096747140404781710617700320114865066362097633101191326458700696292906184813 :=
  ECPP.compact_sound 516139776135667309582144516404346800032307926704096747140404781710617700320114865066362097633101191326458700696292906184813 1 454361269152253678070544387121717526773138350593615641668180746832811438887861665891528986182549970956229848390195247422131 472007817448611708200623112274939988475418830848997791095828000819198404111798467169225578138944769099002607463273660122191 15498603885963187859536132187838656383674778610274735863618135740409848075426735497849239997341218374943872405047773 prime_15498603885963187859536132187838656383674778610274735863618135740409848075426735497849239997341218374943872405047773 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1182383829855339873069685239834445129161259126694098480897632833709863672344987294549582329907111856117786120320726005015401 : Nat.Prime 1182383829855339873069685239834445129161259126694098480897632833709863672344987294549582329907111856117786120320726005015401 :=
  ECPP.compact_sound 1182383829855339873069685239834445129161259126694098480897632833709863672344987294549582329907111856117786120320726005015401 1182383829855339873069685239834445129161259126694098480897632833709863672344987294549582329907111856052784408338668909847401 402357890342864240071944521124050964016245902383499867608145896204526356879625050706710377092277671142210432751676839219729 1042897792760821520107180506461781772903768351142016150144550349606667254192998542874921372900708985776973289090237413890242 169445375890816413429862458154430012081932812469157156520116651092374775274555429706811701585420057961737862377907 prime_169445375890816413429862458154430012081932812469157156520116651092374775274555429706811701585420057961737862377907 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4729535319421359492278740959337780516645036506776393923590531336397910750110283918988427381847070245019121333727698080747773 : Nat.Prime 4729535319421359492278740959337780516645036506776393923590531336397910750110283918988427381847070245019121333727698080747773 :=
  ECPP.compact_sound 4729535319421359492278740959337780516645036506776393923590531336397910750110283918988427381847070245019121333727698080747773 1343706180826686369186898021375527075140953629380455858273674196466850064502040396110728477367782564600553310008008948782030 4561349773174062240951319514288157968437273300269978368999185808029742983769428816087338623120186407045657366194713500506999 968435156282053311622823541727473302060317052721807224695730263164708696030266466869053097770277700063017916321834764785667 1182383829855339873069685239834445129161259126694098480897632833709863672344987294549582329907111856117786120320726005015401 prime_1182383829855339873069685239834445129161259126694098480897632833709863672344987294549582329907111856117786120320726005015401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6661924897113831717399696019817811441622183255267360629555530455151446479608332165871698593215480541520633609688896080511471 : Nat.Prime 6661924897113831717399696019817811441622183255267360629555530455151446479608332165871698593215480541520633609688896080511471 :=
  ECPP.compact_sound 6661924897113831717399696019817811441622183255267360629555530455151446479608332165871698593215480541520633609688896080511471 6661924897113831717399696019817811441622183255267360629555530455151446479608332165871698593215480541520633609688896028843596 5171964433697041367614357415960640149246666457392764326562540191209964087275927387885049705647182118506319824455468507346753 2932026734302474089651874525537531739769320621450062920343249387528936989307266390279423764740394613435066798389912367717110 5621649837908533424299856225079331336470913629884494661444540972324322868145018010861901406257614423809797540728672047 prime_5621649837908533424299856225079331336470913629884494661444540972324322868145018010861901406257614423809797540728672047 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_306348113621139151890476907209968096287281782387722997453035538795443747920162046134390255634834352618277584534337503595424277 : Nat.Prime 306348113621139151890476907209968096287281782387722997453035538795443747920162046134390255634834352618277584534337503595424277 :=
  ECPP.compact_sound 306348113621139151890476907209968096287281782387722997453035538795443747920162046134390255634834352618277584534337503595424277 306348113621139151890476907209968096287281782387722997453035538795443747920162046134390255634834352618277584534337503595424276 112893284390661043768549925684371966751778644737120842262759528745787138622320094231308586702446022859587232716864814348930115 216860798234425881401815263566431174013410729304345462122553430827188637420870667585159973586165469311120237384228847167217537 188206886701115149958516764068739154330770514823018085084065772808171335636207496902922436985721321985651229343950035329 prime_188206886701115149958516764068739154330770514823018085084065772808171335636207496902922436985721321985651229343950035329 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31276417067333450322439313964100742556573626419312293016704183736652661680725566325856284672569476268091762972165155673524666287 : Nat.Prime 31276417067333450322439313964100742556573626419312293016704183736652661680725566325856284672569476268091762972165155673524666287 :=
  ECPP.compact_sound 31276417067333450322439313964100742556573626419312293016704183736652661680725566325856284672569476268091762972165155673524666287 31124220567326625294834612387691592617883090621522188675212550695986601053782674592577559423501276293924940015028774927642526478 2320325825968994005104181683240114783501758878921102533211332143289627423956516465985543313368963409619556518668245691687308 27998722690934573263652152357039975985923837475918539939391853753215412523102118016388896668691233409051351206714330522850670168 4729535319421359492278740959337780516645036506776393923590531336397910750110283918988427381847070245019121333727698080747773 prime_4729535319421359492278740959337780516645036506776393923590531336397910750110283918988427381847070245019121333727698080747773 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_87484397748898838112892808132247499851382510508170979787323225923004273244353214761832424510137260039008857963640196053477304899 : Nat.Prime 87484397748898838112892808132247499851382510508170979787323225923004273244353214761832424510137260039008857963640196053477304899 :=
  ECPP.compact_sound 87484397748898838112892808132247499851382510508170979787323225923004273244353214761832424510137260039008857963640196053477304899 0 50429070912043352234236704524123660482542204742256609026822847951473603328199213202583998743949579904357095935672650321006723228 65528017041472322911291017210000401476880432901468342252341336593959240975171610117696348799587465767198173923959141450675452509 6661924897113831717399696019817811441622183255267360629555530455151446479608332165871698593215480541520633609688896080511471 prime_6661924897113831717399696019817811441622183255267360629555530455151446479608332165871698593215480541520633609688896080511471 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1934039742512586231750683688887121598724261807543161819531742127329107213720077919090889295784978003269160938205342602136664437357 : Nat.Prime 1934039742512586231750683688887121598724261807543161819531742127329107213720077919090889295784978003269160938205342602136664437357 :=
  ECPP.compact_sound 1934039742512586231750683688887121598724261807543161819531742127329107213720077919090889295784978003269160938205342602136664437357 1133624699187576011820218044383403469296159335266725651978665430939597899600855579583377616524525326400485049868029490204974004453 1025871494887832311387184748464204096022240697889980686758168291275510242314400519157246700781605623746663565581670088913200470848 555247060768357195864150685817076699541683364603676256679112707710671944832731279923808173906131452554196818316220285146606640662 516139776135667309582144516404346800032307926704096747140404781710617700320114865066362097633101191326458700696292906184813 prime_516139776135667309582144516404346800032307926704096747140404781710617700320114865066362097633101191326458700696292906184813 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17406357682613276085756153199984094388518356267888456375785679145748209446613786632408617082293045155149217583189963829538266963279 : Nat.Prime 17406357682613276085756153199984094388518356267888456375785679145748209446613786632408617082293045155149217583189963829538266963279 :=
  ECPP.compact_sound 17406357682613276085756153199984094388518356267888456375785679145748209446613786632408617082293045155149217583189963829538266963279 17406357682613276085756153199984094388518356267888456375785679145748209446613786632408617082293045155149217583187615551582707539279 13767078986641359129143909235738684094271550402232372604546432028006871501453850194774714973297501616095794121503764471777035474856 11634299824655596203126859758219721903715962458671459647654489072931318649514020284241371850768735923269330779622212205953499380558 1934039742512586231750683688887121598724261807543161819531742127329107213720077919090889295784978003269160938205342602136664437357 prime_1934039742512586231750683688887121598724261807543161819531742127329107213720077919090889295784978003269160938205342602136664437357 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_295908080604425693457854604399729604604812056554103758388356545476700271925696715929523896490819114126052832742304985738506367609389 : Nat.Prime 295908080604425693457854604399729604604812056554103758388356545476700271925696715929523896490819114126052832742304985738506367609389 :=
  ECPP.compact_sound 295908080604425693457854604399729604604812056554103758388356545476700271925696715929523896490819114126052832742304985738506367609389 253349650332601044258164549513018648268520097808290762906953296876055846911802091691848191795924556025756636784694093297373585439306 164119888099573500185895001176312969558754919422311473735277968332095788036564290756612063608608250471688463764353045119418381367131 252400465118169028839993185250318473254799870430232544735199831943929509734734040132686089970732106557979785976247694709468861814430 17406357682613276085756153199984094388518356267888456375785679145748209446613786632408617082293045155149217583189963829538266963279 prime_17406357682613276085756153199984094388518356267888456375785679145748209446613786632408617082293045155149217583189963829538266963279 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12779593183422826628126574701351649829187673967950785305872667138245931963426476503612453089796563137685736893485155376671237720749490977 : Nat.Prime 12779593183422826628126574701351649829187673967950785305872667138245931963426476503612453089796563137685736893485155376671237720749490977 :=
  ECPP.compact_sound 12779593183422826628126574701351649829187673967950785305872667138245931963426476503612453089796563137685736893485155376671237720749490977 0 7074175244623264518063166079302333947329368237214683997783531270995851801125644667845137792958159047697800181759496897708762997395347923 11776372355298022247378184114302004046625586945043505859495516706952673809213136081764485965012429173855679329873192686676123041360878716 87484397748898838112892808132247499851382510508170979787323225923004273244353214761832424510137260039008857963640196053477304899 prime_87484397748898838112892808132247499851382510508170979787323225923004273244353214761832424510137260039008857963640196053477304899 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_83027442773412934305295498639149231040442342091247341573336618401716327952942595225034224247622266878630079625293026757975590194280360579103 : Nat.Prime 83027442773412934305295498639149231040442342091247341573336618401716327952942595225034224247622266878630079625293026757975590194280360579103 :=
  ECPP.compact_sound 83027442773412934305295498639149231040442342091247341573336618401716327952942595225034224247622266878630079625293026757975590194280360579103 25821233910023838908066628527987541685418520465941597203793524670210823140085058736962580636369592969604707479478862045732863271775155005847 22823072040122672973828640581199958900535955414361262374879219397004405044234991530714564453426656167275169547201276898030742008123982269052 29592447004514620566116372668053084188873041444654790458482619359568034877855062328572619378921038129361002260750934152894833380199784207278 295908080604425693457854604399729604604812056554103758388356545476700271925696715929523896490819114126052832742304985738506367609389 prime_295908080604425693457854604399729604604812056554103758388356545476700271925696715929523896490819114126052832742304985738506367609389 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_230353920665998972462829931583329363282554300510605673884250145592967325292658882722935380562261973587676362230741171660622006836588460998063 : Nat.Prime 230353920665998972462829931583329363282554300510605673884250145592967325292658882722935380562261973587676362230741171660622006836588460998063 :=
  ECPP.compact_sound 230353920665998972462829931583329363282554300510605673884250145592967325292658882722935380562261973587676362230741171660622006836588460998063 34586312434810767865698816819979072422663172948631703347026237599563173322627542300273216646592292401133245400709771614235087634951951745025 44023152079668893627846612444895445149503933825721539421072057891280442248657626680324583865373312256918720595693552715404496774423613328549 76969061908209574023534977699539672754985938052969407902750345387784987719976828072492341807887284945633259430205179488714378478764481231239 31276417067333450322439313964100742556573626419312293016704183736652661680725566325856284672569476268091762972165155673524666287 prime_31276417067333450322439313964100742556573626419312293016704183736652661680725566325856284672569476268091762972165155673524666287 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2788660587741061844176756118731346212526700711894476763165086441570921387075367918748412469492033592075106780524930165684282304229534390116789 : Nat.Prime 2788660587741061844176756118731346212526700711894476763165086441570921387075367918748412469492033592075106780524930165684282304229534390116789 :=
  ECPP.compact_sound 2788660587741061844176756118731346212526700711894476763165086441570921387075367918748412469492033592075106780524930165684282304229534390116789 1 1863448029785637641753069339021207418179254052692388464873080902419818678106437786276845863661049195914869155852282840160192999137387756427403 2469375497705649019965909124782786819407776060150146050601136256495328084014291467448227016963684657813554122555621572128619045497701318546339 12779593183422826628126574701351649829187673967950785305872667138245931963426476503612453089796563137685736893485155376671237720749490977 prime_12779593183422826628126574701351649829187673967950785305872667138245931963426476503612453089796563137685736893485155376671237720749490977 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1413622292435092991783382365023154459063149471899335762141747499429631392828243502755336735534466153449112393687820931924467624389144219927425236272177 : Nat.Prime 1413622292435092991783382365023154459063149471899335762141747499429631392828243502755336735534466153449112393687820931924467624389144219927425236272177 :=
  ECPP.compact_sound 1413622292435092991783382365023154459063149471899335762141747499429631392828243502755336735534466153449112393687820931924467624389144219927425236272177 495392564038545741953444881806461344185243415118528191136617265081009035133855917514827820043356919283556606112146010594966891598497274307989749467384 966640112133614859227627799424463905441554577299121631578313354503017196671010766872571708402868778214852710020647301088311392025894271945170399356610 355819947625351082040424884532222471001686875008515811488313298714762369802900769438659418320765599709279115980488282381596865643570033410172279203552 2788660587741061844176756118731346212526700711894476763165086441570921387075367918748412469492033592075106780524930165684282304229534390116789 prime_2788660587741061844176756118731346212526700711894476763165086441570921387075367918748412469492033592075106780524930165684282304229534390116789 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8842320076789534692848720967197325406993442049093919667477277517004159211308880902924170280877315290780010983135200223346336256608821252018385323273009 : Nat.Prime 8842320076789534692848720967197325406993442049093919667477277517004159211308880902924170280877315290780010983135200223346336256608821252018385323273009 :=
  ECPP.compact_sound 8842320076789534692848720967197325406993442049093919667477277517004159211308880902924170280877315290780010983135200223346336256608821252018385323273009 3526905226775445234326796975843614827652721415374430539043933001678356513422197495874865731021402439093778175234890512137322372630241959236769852341110 7641836544350071037796683460368120040278321129116440441830175029136625761414577095551844195934642539486624253965088107707958943879882790035687754100964 133069004510391921107632197133644551697074752174423723265458917186808312104386565045916102707792905649970333803455457147148867094188625478142046244388 83027442773412934305295498639149231040442342091247341573336618401716327952942595225034224247622266878630079625293026757975590194280360579103 prime_83027442773412934305295498639149231040442342091247341573336618401716327952942595225034224247622266878630079625293026757975590194280360579103 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5289900371304008416255779876045071715588674663498035643045147748439734933112730489432332540986066593641525711321580368215993944684182446380362027616712773127013 : Nat.Prime 5289900371304008416255779876045071715588674663498035643045147748439734933112730489432332540986066593641525711321580368215993944684182446380362027616712773127013 :=
  ECPP.compact_sound 5289900371304008416255779876045071715588674663498035643045147748439734933112730489432332540986066593641525711321580368215993944684182446380362027616712773127013 2752852931322912935190708465334707996886511301118075568483109372371407331355891429050505335507661960164095907893088997538124141302744514783253796157848176701589 841308133652070745855246652545537321405174132645651539830455788599803287817314372133117918379764376776704660356359194237097385217816630509853796470284874144489 5027862868294762703489556601610196923274625833921127705696869616070535146524062661231085066774061962621890921898602763340115244597752444543060857318405872427635 1413622292435092991783382365023154459063149471899335762141747499429631392828243502755336735534466153449112393687820931924467624389144219927425236272177 prime_1413622292435092991783382365023154459063149471899335762141747499429631392828243502755336735534466153449112393687820931924467624389144219927425236272177 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_124154015148608648424848964422707102417906942549412765907882187444247070228073576636580350451752702463440903560269764135426291404813794402082516723904024707945299 : Nat.Prime 124154015148608648424848964422707102417906942549412765907882187444247070228073576636580350451752702463440903560269764135426291404813794402082516723904024707945299 :=
  ECPP.compact_sound 124154015148608648424848964422707102417906942549412765907882187444247070228073576636580350451752702463440903560269764135426291404813794402082516723904024707945299 70370020546494364065766084400311800242000458335188741363714696205038393274950465767982297537776483138257298875008590305574936206054750278874942460414861551251705 79944244817790833444701354580683066040459672054738651213471336905012197810857811953630148159454534197849328498158737684589485227783362830668283235229757825162793 112722250331284246157672492496703049246566455336636662809373710324372034503672057716647727371171073749013054591263036075620979743789948290948794888517933578866998 230353920665998972462829931583329363282554300510605673884250145592967325292658882722935380562261973587676362230741171660622006836588460998063 prime_230353920665998972462829931583329363282554300510605673884250145592967325292658882722935380562261973587676362230741171660622006836588460998063 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_167039778396617643054749489722477857679779177067973244916876482970846416535270189721733126227256104711614645641439943267149537066098624203003822998535087627730473 : Nat.Prime 167039778396617643054749489722477857679779177067973244916876482970846416535270189721733126227256104711614645641439943267149537066098624203003822998535087627730473 :=
  ECPP.compact_sound 167039778396617643054749489722477857679779177067973244916876482970846416535270189721733126227256104711614645641439943267149537066098624203003822998535087627730473 156525293338166977792712228759403006874673392358248763882065690463517768176355134200344989868168689441876633169580020766997120792976338811633382994169300156565012 165719156809371868942322251617962167663619352122800822855846908594971587247052904627976971878428895745137716796648590476466527771282868230217498902916003300030754 64204055022746183474462912171180737434158300545970849369386042110385410847782235916960217305815595629262676351631617125258711277220803024283826057477634132072476 8842320076789534692848720967197325406993442049093919667477277517004159211308880902924170280877315290780010983135200223346336256608821252018385323273009 prime_8842320076789534692848720967197325406993442049093919667477277517004159211308880902924170280877315290780010983135200223346336256608821252018385323273009 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_334079556793235286109498979444955715359558354135946489833752965941692833070540380120493134790131481866273655005191735229619055226858667206948548390724255906995769 : Nat.Prime 334079556793235286109498979444955715359558354135946489833752965941692833070540380120493134790131481866273655005191735229619055226858667206948548390724255906995769 :=
  ECPP.compact_sound 334079556793235286109498979444955715359558354135946489833752965941692833070540380120493134790131481866273655005191735229619055226858667206948548390724255906995769 173761186726038118194087097307532561700895676796914527223679363822178568116347883481771128319973226317047282911978010602016099980162486381880956440689105003010436 111353215620012566373094003806239890529849779713265935469828608685036592090377166976368663697695546480324926466667318647839856459861896470758168126218625254832381 189974710952959777585701147819130818692599020122420977043275325489950741530610237324791779317266030242547112440819690239625146961815311127807377105538667111798951 167039778396617643054749489722477857679779177067973244916876482970846416535270189721733126227256104711614645641439943267149537066098624203003822998535087627730473 prime_167039778396617643054749489722477857679779177067973244916876482970846416535270189721733126227256104711614645641439943267149537066098624203003822998535087627730473 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2777197694934604418534284434923662650684054198336468712598702567930860839884183509375602959370486845516409474283206260776883055928149552673848630598824391217742241 : Nat.Prime 2777197694934604418534284434923662650684054198336468712598702567930860839884183509375602959370486845516409474283206260776883055928149552673848630598824391217742241 :=
  ECPP.compact_sound 2777197694934604418534284434923662650684054198336468712598702567930860839884183509375602959370486845516409474283206260776883055928149552673848630598824391217742241 0 40918629162635313118060503511285643788367702085712090354594881814076516089834544099208870755376843642355112541121622225060520848527330507318487079081439698547750 2248724912237197605967611107147149121228323674483227988131144243561741897464907974426283884134252069119107200377257678760099689011035932381688075723102893132906771 5289900371304008416255779876045071715588674663498035643045147748439734933112730489432332540986066593641525711321580368215993944684182446380362027616712773127013 prime_5289900371304008416255779876045071715588674663498035643045147748439734933112730489432332540986066593641525711321580368215993944684182446380362027616712773127013 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11172621188917458906447290981738020796365572356998022847590743034811855736542113670340131856623774225475098436267203829948271720875610198084853948841957821272457887044549 : Nat.Prime 11172621188917458906447290981738020796365572356998022847590743034811855736542113670340131856623774225475098436267203829948271720875610198084853948841957821272457887044549 :=
  ECPP.compact_sound 11172621188917458906447290981738020796365572356998022847590743034811855736542113670340131856623774225475098436267203829948271720875610198084853948841957821272457887044549 206777679108328028700194019213312000 11110112960087432071597257829102329721518051568219214755370648621690603482669811287118201323046194633417857104199850359446767074386994763151831865782838407731901434818131 7711512609197546146280806061267999141438454276847449532407946181932431518191759191912417711209518928685438433398308580743750271181705275343943633147468414739122274497839 124154015148608648424848964422707102417906942549412765907882187444247070228073576636580350451752702463440903560269764135426291404813794402082516723904024707945299 prime_124154015148608648424848964422707102417906942549412765907882187444247070228073576636580350451752702463440903560269764135426291404813794402082516723904024707945299 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2429694120869083383726302497638360151024585213410620685689911558054405188403025047693443779076324303012722349441529809922303167576003935454258810628276288749413696863144147 : Nat.Prime 2429694120869083383726302497638360151024585213410620685689911558054405188403025047693443779076324303012722349441529809922303167576003935454258810628276288749413696863144147 :=
  ECPP.compact_sound 2429694120869083383726302497638360151024585213410620685689911558054405188403025047693443779076324303012722349441529809922303167576003935454258810628276288749413696863144147 0 457066557600833145239716381873679021175211347660291388300273187990786300012310619005993208411914377367410393601692086952629810030221393809428146224977840595150684350931417 256691137238491096568754791287355438838117953617962385125887184790640848636172050528111473992882572247238186333972100866185123601442969346722270715374988219041399103444662 2777197694934604418534284434923662650684054198336468712598702567930860839884183509375602959370486845516409474283206260776883055928149552673848630598824391217742241 prime_2777197694934604418534284434923662650684054198336468712598702567930860839884183509375602959370486845516409474283206260776883055928149552673848630598824391217742241 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15017835187780047233525816435176904985725933201671890382908963520644843254253393679579065535839691607003354429336520203581024180097155797991066682239053801110024475816565056449 : Nat.Prime 15017835187780047233525816435176904985725933201671890382908963520644843254253393679579065535839691607003354429336520203581024180097155797991066682239053801110024475816565056449 :=
  ECPP.compact_sound 15017835187780047233525816435176904985725933201671890382908963520644843254253393679579065535839691607003354429336520203581024180097155797991066682239053801110024475816565056449 6306260165778897777036483641033000443387835248849661630500681156080661990139084971506307624384944365132911614890354933327317285106737455531691271080043861413543214507743393819 9672400997130837711624267269442294537604958583305759561834942135198126763655108738394170610233639706366314597401361450714397841315454101795566223109897157118384324804058305685 2951661370551834044932918558693021489289483887758225031869931577904006271056853367179644450685347388618757780763304019448089383075585576609052393779831611864157975465251085483 11172621188917458906447290981738020796365572356998022847590743034811855736542113670340131856623774225475098436267203829948271720875610198084853948841957821272457887044549 prime_11172621188917458906447290981738020796365572356998022847590743034811855736542113670340131856623774225475098436267203829948271720875610198084853948841957821272457887044549 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2091638143423139293314866654368947383739749344825691294462308575442193911633532477077606937308167529090826958057197339293040069617407108417874101892244640580812675644164734364935061 : Nat.Prime 2091638143423139293314866654368947383739749344825691294462308575442193911633532477077606937308167529090826958057197339293040069617407108417874101892244640580812675644164734364935061 :=
  ECPP.compact_sound 2091638143423139293314866654368947383739749344825691294462308575442193911633532477077606937308167529090826958057197339293040069617407108417874101892244640580812675644164734364935061 191783540055326138379481858217346823958266559274346453279438889101695137314615359243607536030462155674147655081674511006122437830234072367314581962539366220793581992051622583953437 531631245079256780299575344609343565599014213528226234446362017913226397003754309925510791424170646571043103072906858809128319860641766198111187152899387548095350615130461837837099 1743517160962603045401028407153233600567284554674050001382621647412002075450560427987868292105580982181331307614230557749073751893229974228000041308543179552660189152062668422286804 2429694120869083383726302497638360151024585213410620685689911558054405188403025047693443779076324303012722349441529809922303167576003935454258810628276288749413696863144147 prime_2429694120869083383726302497638360151024585213410620685689911558054405188403025047693443779076324303012722349441529809922303167576003935454258810628276288749413696863144147 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3814695333883197577835126158515720812329230018489878548053088732842517279856158781943558019623129797343572533118513795877471314143629682721731430665463761334596776414445679561595037 : Nat.Prime 3814695333883197577835126158515720812329230018489878548053088732842517279856158781943558019623129797343572533118513795877471314143629682721731430665463761334596776414445679561595037 :=
  ECPP.compact_sound 3814695333883197577835126158515720812329230018489878548053088732842517279856158781943558019623129797343572533118513795877471314143629682721731430665463761334596776414445679561595037 3814695333883197577835126158515720812329230018489878548053088732842517279856158781943558019623129797343572533118513795877471314143629682721731430665463761334531774702463622466427037 969556776528975336188543585192555824478885383830640417906499258851651704388499627496499281323003102287591666498277768433093221354792736722205658823788874936877892509846392238883307 343462989002224936239899778640542937999720939651647432687671033530306984373403584075043624351878513697283741932416703843245264683559366567616018808159732181308986060786217199643707 15017835187780047233525816435176904985725933201671890382908963520644843254253393679579065535839691607003354429336520203581024180097155797991066682239053801110024475816565056449 prime_15017835187780047233525816435176904985725933201671890382908963520644843254253393679579065535839691607003354429336520203581024180097155797991066682239053801110024475816565056449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4183276286846278586629733308737894767479498689651382588924617150884387823267064954155213870857304491246322977808050953910692451607212427048335224527736990916384158815876847764859981 : Nat.Prime 4183276286846278586629733308737894767479498689651382588924617150884387823267064954155213870857304491246322977808050953910692451607212427048335224527736990916384158815876847764859981 :=
  ECPP.compact_sound 4183276286846278586629733308737894767479498689651382588924617150884387823267064954155213870857304491246322977808050953910692451607212427048335224527736990916384158815876847764859981 2404907604760405225358828131112281116032698930082119547604265954848982041717359046106827774346003151904701415425 2677950413920743223057082787706407374246160529917605697483778551839701165746766868424357864224116304353695850472239913584628888666778442980068128238084923971899681957601840851873890 1205371755562495733230082063377872665495291221938065903903522159054551051029768701491187869968683825694093877473084449356993531150316957076908697350737475567810418563946247642357684 2091638143423139293314866654368947383739749344825691294462308575442193911633532477077606937308167529090826958057197339293040069617407108417874101892244640580812675644164734364935061 prime_2091638143423139293314866654368947383739749344825691294462308575442193911633532477077606937308167529090826958057197339293040069617407108417874101892244640580812675644164734364935061 (by decide +kernel)

private theorem case_703_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 703 ∣ p - 1 → 4 * 703 ∣ q - 1 →
      p * q ∣ 2 ^ 703 - 2 ^ ((703 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(593, 1), (362749, 1), (525313, 1), (231769777, 1), (22773621472604111191087721187593281, 1), (109359845275145335982678774230588772753952677, 1), (51030727004139210232244979951672468247672795573, 1), (12642394631946542929101849281977237099471949976986814409149767309, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_593
    · exact prime_362749
    · exact prime_525313
    · exact prime_231769777
    · exact prime_22773621472604111191087721187593281
    · exact prime_109359845275145335982678774230588772753952677
    · exact prime_51030727004139210232244979951672468247672795573
    · exact prime_12642394631946542929101849281977237099471949976986814409149767309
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

private theorem case_709_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 709 ∣ p - 1 → 4 * 709 ∣ q - 1 →
      p * q ∣ 2 ^ 709 + 2 ^ ((709 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(2837, 1), (536490644259457, 1), (870732921536023739754807103419461, 1), (84324244770225845299543023670707853698966892342775988545556029, 1), (24099498874004172378203195610987778267936721526975235615924845204730852929751449245420787352236776461, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2837
    · exact prime_536490644259457
    · exact prime_870732921536023739754807103419461
    · exact prime_84324244770225845299543023670707853698966892342775988545556029
    · exact prime_24099498874004172378203195610987778267936721526975235615924845204730852929751449245420787352236776461
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_721_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 721 ∣ p - 1 → 4 * 721 ∣ q - 1 →
      p * q ∣ 2 ^ 721 - 2 ^ ((721 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (41201, 1), (520379897, 1), (2783056526435417, 1), (473000157711296729, 1), (125925891745966089707777, 1), (474218816557792504801158649350120439135477, 1), (57921931026496672031010380889120808958100871018748615224988736588365467329467784165353406291604111284853, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_41201
    · exact prime_520379897
    · exact prime_2783056526435417
    · exact prime_473000157711296729
    · exact prime_125925891745966089707777
    · exact prime_474218816557792504801158649350120439135477
    · exact prime_57921931026496672031010380889120808958100871018748615224988736588365467329467784165353406291604111284853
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

private theorem case_739_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 739 ∣ p - 1 → 4 * 739 ∣ q - 1 →
      p * q ∣ 2 ^ 739 + 2 ^ ((739 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(2957, 1), (6139613, 1), (38076579284342103367042880439853, 1), (4183276286846278586629733308737894767479498689651382588924617150884387823267064954155213870857304491246322977808050953910692451607212427048335224527736990916384158815876847764859981, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2957
    · exact prime_6139613
    · exact prime_38076579284342103367042880439853
    · exact prime_4183276286846278586629733308737894767479498689651382588924617150884387823267064954155213870857304491246322977808050953910692451607212427048335224527736990916384158815876847764859981
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_741_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 741 ∣ p - 1 → 4 * 741 ∣ q - 1 →
      p * q ∣ 2 ^ 741 - 2 ^ ((741 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (229, 1), (457, 1), (1613, 1), (3121, 1), (8893, 1), (21841, 1), (104729, 1), (2638949, 1), (275415303169, 1), (531455155350809, 1), (1824266557538578174916103390028454586929, 1), (306348113621139151890476907209968096287281782387722997453035538795443747920162046134390255634834352618277584534337503595424277, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_229
    · exact prime_457
    · exact prime_1613
    · exact prime_3121
    · exact prime_8893
    · exact prime_21841
    · exact prime_104729
    · exact prime_2638949
    · exact prime_275415303169
    · exact prime_531455155350809
    · exact prime_1824266557538578174916103390028454586929
    · exact prime_306348113621139151890476907209968096287281782387722997453035538795443747920162046134390255634834352618277584534337503595424277
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · decide +kernel

private theorem case_751_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 751 ∣ p - 1 → 4 * 751 ∣ q - 1 →
      p * q ∣ 2 ^ 751 - 2 ^ ((751 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(195074519591093, 1), (181750785614799949391207816898761374168148975264389, 1), (334079556793235286109498979444955715359558354135946489833752965941692833070540380120493134790131481866273655005191735229619055226858667206948548390724255906995769, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_195074519591093
    · exact prime_181750785614799949391207816898761374168148975264389
    · exact prime_334079556793235286109498979444955715359558354135946489833752965941692833070540380120493134790131481866273655005191735229619055226858667206948548390724255906995769
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_757_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 757 ∣ p - 1 → 4 * 757 ∣ q - 1 →
      p * q ∣ 2 ^ 757 + 2 ^ ((757 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(12782703425963929, 1), (15546196279794280749075061880957, 1), (3814695333883197577835126158515720812329230018489878548053088732842517279856158781943558019623129797343572533118513795877471314143629682721731430665463761334596776414445679561595037, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_12782703425963929
    · exact prime_15546196279794280749075061880957
    · exact prime_3814695333883197577835126158515720812329230018489878548053088732842517279856158781943558019623129797343572533118513795877471314143629682721731430665463761334596776414445679561595037
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_703_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_709_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_721_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_739_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_741_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_751_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_757_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3.window
