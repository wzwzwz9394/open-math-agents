import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2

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

private theorem prime_7 : Nat.Prime 7 := by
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

private theorem prime_37 : Nat.Prime 37 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_83 : Nat.Prime 83 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_131 : Nat.Prime 131 := by
  norm_num

private theorem prime_139 : Nat.Prime 139 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_233 : Nat.Prime 233 := by
  norm_num

private theorem prime_313 : Nat.Prime 313 := by
  norm_num

private theorem prime_353 : Nat.Prime 353 := by
  norm_num

private theorem prime_359 : Nat.Prime 359 := by
  norm_num

private theorem prime_367 : Nat.Prime 367 := by
  norm_num

private theorem prime_457 : Nat.Prime 457 := by
  norm_num

private theorem prime_487 : Nat.Prime 487 := by
  norm_num

private theorem prime_491 : Nat.Prime 491 := by
  norm_num

private theorem prime_523 : Nat.Prime 523 := by
  norm_num

private theorem prime_647 : Nat.Prime 647 := by
  norm_num

private theorem prime_719 : Nat.Prime 719 := by
  norm_num

private theorem prime_727 : Nat.Prime 727 := by
  norm_num

private theorem prime_929 : Nat.Prime 929 := by
  norm_num

private theorem prime_1163 : Nat.Prime 1163 := by
  norm_num

private theorem prime_1201 : Nat.Prime 1201 := by
  norm_num

private theorem prime_1249 : Nat.Prime 1249 := by
  norm_num

private theorem prime_1291 : Nat.Prime 1291 := by
  norm_num

private theorem prime_1409 : Nat.Prime 1409 := by
  norm_num

private theorem prime_1483 : Nat.Prime 1483 := by
  norm_num

private theorem prime_2129 : Nat.Prime 2129 := by
  norm_num

private theorem prime_2437 : Nat.Prime 2437 := by
  norm_num

private theorem prime_2503 : Nat.Prime 2503 := by
  norm_num

private theorem prime_2591 : Nat.Prime 2591 := by
  norm_num

private theorem prime_2647 : Nat.Prime 2647 := by
  norm_num

private theorem prime_2887 : Nat.Prime 2887 := by
  norm_num

private theorem prime_2909 : Nat.Prime 2909 := by
  norm_num

private theorem prime_3187 : Nat.Prime 3187 := by
  norm_num

private theorem prime_3469 : Nat.Prime 3469 := by
  norm_num

private theorem prime_3821 : Nat.Prime 3821 := by
  norm_num

private theorem prime_4733 : Nat.Prime 4733 := by
  norm_num

private theorem prime_5641 : Nat.Prime 5641 := by
  norm_num

private theorem prime_5717 : Nat.Prime 5717 := by
  norm_num

private theorem prime_6131 : Nat.Prime 6131 := by
  norm_num

private theorem prime_7103 : Nat.Prime 7103 := by
  norm_num

private theorem prime_7793 : Nat.Prime 7793 := by
  norm_num

private theorem prime_8273 : Nat.Prime 8273 := by
  norm_num

private theorem prime_9013 : Nat.Prime 9013 := by
  norm_num

private theorem prime_10589 : Nat.Prime 10589 := by
  apply pocklington_prime 14 10589 2 4 [(2647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2647
  · decide +kernel
  · decide +kernel

private theorem prime_11273 : Nat.Prime 11273 := by
  apply pocklington_prime 14 11273 2 8 [(1409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1409
  · decide +kernel
  · decide +kernel

private theorem prime_12263 : Nat.Prime 12263 := by
  apply pocklington_prime 14 12263 2 2 [(6131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6131
  · decide +kernel
  · decide +kernel

private theorem prime_13159 : Nat.Prime 13159 := by
  apply pocklington_prime 14 13159 2 18 [(43, 1), (17, 1)]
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

private theorem prime_14831 : Nat.Prime 14831 := by
  apply pocklington_prime 14 14831 2 10 [(1483, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1483
  · decide +kernel
  · decide +kernel

private theorem prime_15493 : Nat.Prime 15493 := by
  apply pocklington_prime 14 15493 2 12 [(1291, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1291
  · decide +kernel
  · decide +kernel

private theorem prime_16547 : Nat.Prime 16547 := by
  apply pocklington_prime 15 16547 2 2 [(8273, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8273
  · decide +kernel
  · decide +kernel

private theorem prime_22369 : Nat.Prime 22369 := by
  apply pocklington_prime 15 22369 2 96 [(233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_233
  · decide +kernel
  · decide +kernel

private theorem prime_24371 : Nat.Prime 24371 := by
  apply pocklington_prime 15 24371 2 10 [(2437, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2437
  · decide +kernel
  · decide +kernel

private theorem prime_29663 : Nat.Prime 29663 := by
  apply pocklington_prime 15 29663 2 2 [(14831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_14831
  · decide +kernel
  · decide +kernel

private theorem prime_51157 : Nat.Prime 51157 := by
  apply pocklington_prime 16 51157 5 36 [(7, 2), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_80039 : Nat.Prime 80039 := by
  apply pocklington_prime 17 80039 2 14 [(5717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5717
  · decide +kernel
  · decide +kernel

private theorem prime_84713 : Nat.Prime 84713 := by
  apply pocklington_prime 17 84713 2 8 [(10589, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_10589
  · decide +kernel
  · decide +kernel

private theorem prime_85237 : Nat.Prime 85237 := by
  apply pocklington_prime 17 85237 2 12 [(7103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7103
  · decide +kernel
  · decide +kernel

private theorem prime_131101 : Nat.Prime 131101 := by
  apply pocklington_prime 18 131101 3 228 [(5, 2), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_131591 : Nat.Prime 131591 := by
  apply pocklington_prime 18 131591 2 10 [(13159, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13159
  · decide +kernel
  · decide +kernel

private theorem prime_137993 : Nat.Prime 137993 := by
  apply pocklington_prime 18 137993 2 8 [(367, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_367
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_147487 : Nat.Prime 147487 := by
  apply pocklington_prime 18 147487 2 282 [(523, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_523
  · decide +kernel
  · decide +kernel

private theorem prime_160969 : Nat.Prime 160969 := by
  apply pocklington_prime 18 160969 3 24 [(353, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_353
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_176153 : Nat.Prime 176153 := by
  apply pocklington_prime 18 176153 2 8 [(227, 1), (97, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_227
    · exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_263183 : Nat.Prime 263183 := by
  apply pocklington_prime 19 263183 2 2 [(131591, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_131591
  · decide +kernel
  · decide +kernel

private theorem prime_276487 : Nat.Prime 276487 := by
  apply pocklington_prime 19 276487 2 42 [(227, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_227
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_329597 : Nat.Prime 329597 := by
  apply pocklington_prime 19 329597 2 68 [(131, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_349667 : Nat.Prime 349667 := by
  apply pocklington_prime 19 349667 2 2 [(487, 1), (359, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_487
    · exact prime_359
  · decide +kernel
  · decide +kernel

private theorem prime_515737 : Nat.Prime 515737 := by
  apply pocklington_prime 19 515737 3 72 [(29, 1), (19, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_29
    · exact prime_19
    · exact prime_13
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

private theorem prime_796813 : Nat.Prime 796813 := by
  apply pocklington_prime 20 796813 2 276 [(2887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2887
  · decide +kernel
  · decide +kernel

private theorem prime_1002583 : Nat.Prime 1002583 := by
  apply pocklington_prime 20 1002583 2 126 [(109, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_109
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_1014571 : Nat.Prime 1014571 := by
  apply pocklington_prime 20 1014571 2 90 [(11273, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11273
  · decide +kernel
  · decide +kernel

private theorem prime_1202183 : Nat.Prime 1202183 := by
  apply pocklington_prime 21 1202183 2 254 [(4733, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4733
  · decide +kernel
  · decide +kernel

private theorem prime_1579099 : Nat.Prime 1579099 := by
  apply pocklington_prime 21 1579099 2 6 [(263183, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_263183
  · decide +kernel
  · decide +kernel

private theorem prime_2797337 : Nat.Prime 2797337 := by
  apply pocklington_prime 22 2797337 2 8 [(349667, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_349667
  · decide +kernel
  · decide +kernel

private theorem prime_4217039 : Nat.Prime 4217039 := by
  apply pocklington_prime 23 4217039 2 74 [(1163, 1), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1163
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_4895789 : Nat.Prime 4895789 := by
  apply pocklington_prime 23 4895789 2 316 [(15493, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_15493
  · decide +kernel
  · decide +kernel

private theorem prime_6087427 : Nat.Prime 6087427 := by
  apply pocklington_prime 23 6087427 2 6 [(1014571, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1014571
  · decide +kernel
  · decide +kernel

private theorem prime_6243043 : Nat.Prime 6243043 := by
  apply pocklington_prime 23 6243043 2 78 [(80039, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_80039
  · decide +kernel
  · decide +kernel

private theorem prime_29356031 : Nat.Prime 29356031 := by
  apply pocklington_prime 25 29356031 2 110 [(2591, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2591
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_41674411 : Nat.Prime 41674411 := by
  apply pocklington_prime 26 41674411 2 1710 [(24371, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_24371
  · decide +kernel
  · decide +kernel

private theorem prime_52076327 : Nat.Prime 52076327 := by
  apply pocklington_prime 26 52076327 2 158 [(329597, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_329597
  · decide +kernel
  · decide +kernel

private theorem prime_60154981 : Nat.Prime 60154981 := by
  apply pocklington_prime 26 60154981 2 60 [(1002583, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1002583
  · decide +kernel
  · decide +kernel

private theorem prime_67136089 : Nat.Prime 67136089 := by
  apply pocklington_prime 27 67136089 2 24 [(2797337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2797337
  · decide +kernel
  · decide +kernel

private theorem prime_94743137 : Nat.Prime 94743137 := by
  apply pocklington_prime 27 94743137 2 32 [(3187, 1), (929, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3187
    · exact prime_929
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

private theorem prime_234848249 : Nat.Prime 234848249 := by
  apply pocklington_prime 28 234848249 2 8 [(29356031, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_29356031
  · decide +kernel
  · decide +kernel

private theorem prime_521570281 : Nat.Prime 521570281 := by
  apply pocklington_prime 29 521570281 2 9240 [(1201, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1201
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_879206261 : Nat.Prime 879206261 := by
  apply pocklington_prime 30 879206261 2 20 [(7793, 1), (5641, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7793
    · exact prime_5641
  · decide +kernel
  · decide +kernel

private theorem prime_3204570253 : Nat.Prime 3204570253 := by
  apply pocklington_prime 32 3204570253 3 37596 [(85237, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_85237
  · decide +kernel
  · decide +kernel

private theorem prime_13147848559 : Nat.Prime 13147848559 := by
  apply pocklington_prime 34 13147848559 2 2106 [(6243043, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6243043
  · decide +kernel
  · decide +kernel

private theorem prime_77192401589 : Nat.Prime 77192401589 := by
  apply pocklington_prime 37 77192401589 2 148 [(521570281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_521570281
  · decide +kernel
  · decide +kernel

private theorem prime_88700406103 : Nat.Prime 88700406103 := by
  apply pocklington_prime 37 88700406103 2 12474 [(51157, 1), (139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_51157
    · exact prime_139
  · decide +kernel
  · decide +kernel

private theorem prime_173607275167 : Nat.Prime 173607275167 := by
  apply pocklington_prime 38 173607275167 2 2886 [(60154981, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_60154981
  · decide +kernel
  · decide +kernel

private theorem prime_239580410711 : Nat.Prime 239580410711 := by
  apply pocklington_prime 38 239580410711 2 2770 [(176153, 1), (491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_176153
    · exact prime_491
  · decide +kernel
  · decide +kernel

private theorem prime_247713137401 : Nat.Prime 247713137401 := by
  apply pocklington_prime 38 247713137401 2 100200 [(3821, 1), (647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3821
    · exact prime_647
  · decide +kernel
  · decide +kernel

private theorem prime_365757412873 : Nat.Prime 365757412873 := by
  apply pocklington_prime 39 365757412873 2 5448 [(67136089, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_67136089
  · decide +kernel
  · decide +kernel

private theorem prime_1080693622247 : Nat.Prime 1080693622247 := by
  apply pocklington_prime 40 1080693622247 2 14 [(77192401589, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_77192401589
  · decide +kernel
  · decide +kernel

private theorem prime_1972177283851 : Nat.Prime 1972177283851 := by
  apply pocklington_prime 41 1972177283851 2 150 [(13147848559, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13147848559
  · decide +kernel
  · decide +kernel

private theorem prime_2976474546013 : Nat.Prime 2976474546013 := by
  apply pocklington_prime 42 2976474546013 2 57156 [(52076327, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_52076327
  · decide +kernel
  · decide +kernel

private theorem prime_8623813357177 : Nat.Prime 8623813357177 := by
  apply pocklington_prime 43 8623813357177 3 7512 [(1579099, 1), (727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1579099
    · exact prime_727
  · decide +kernel
  · decide +kernel

private theorem prime_10994036733649 : Nat.Prime 10994036733649 := by
  apply pocklington_prime 44 10994036733649 2 683568 [(22369, 1), (719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_22369
    · exact prime_719
  · decide +kernel
  · decide +kernel

private theorem prime_107495909558413 : Nat.Prime 107495909558413 := by
  apply pocklington_prime 47 107495909558413 2 4548 [(796813, 1), (29663, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_796813
    · exact prime_29663
  · decide +kernel
  · decide +kernel

private theorem prime_944178998917723 : Nat.Prime 944178998917723 := by
  apply pocklington_prime 50 944178998917723 2 64542 [(4217039, 1), (3469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4217039
    · exact prime_3469
  · decide +kernel
  · decide +kernel

private theorem prime_1046111426335097 : Nat.Prime 1046111426335097 := by
  apply pocklington_prime 50 1046111426335097 2 968 [(1080693622247, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1080693622247
  · decide +kernel
  · decide +kernel

private theorem prime_1396795475757457 : Nat.Prime 1396795475757457 := by
  apply pocklington_prime 51 1396795475757457 3 4754448 [(137993, 1), (2129, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_137993
    · exact prime_2129
  · decide +kernel
  · decide +kernel

private theorem prime_3347099912562313 : Nat.Prime 3347099912562313 := by
  apply pocklington_prime 52 3347099912562313 2 13512 [(247713137401, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_247713137401
  · decide +kernel
  · decide +kernel

private theorem prime_9793397901853393 : Nat.Prime 9793397901853393 := by
  apply pocklington_prime 54 9793397901853393 2 48 [(41674411, 1), (4895789, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_41674411
    · exact prime_4895789
  · decide +kernel
  · decide +kernel

private theorem prime_107184589131631147 : Nat.Prime 107184589131631147 := by
  apply pocklington_prime 57 107184589131631147 2 27582 [(234848249, 1), (16547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_234848249
    · exact prime_16547
  · decide +kernel
  · decide +kernel

private theorem prime_259521599585091667 : Nat.Prime 259521599585091667 := by
  apply pocklington_prime 58 259521599585091667 2 2925822 [(88700406103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_88700406103
  · decide +kernel
  · decide +kernel

private theorem prime_397361374019362201 : Nat.Prime 397361374019362201 := by
  apply pocklington_prime 59 397361374019362201 2 3901800 [(1202183, 1), (84713, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1202183
    · exact prime_84713
  · decide +kernel
  · decide +kernel

private theorem prime_1425864562751545339 : Nat.Prime 1425864562751545339 := by
  apply pocklington_prime 61 1425864562751545339 2 426 [(3347099912562313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3347099912562313
  · decide +kernel
  · decide +kernel

private theorem prime_10670336548617989401 : Nat.Prime 10670336548617989401 := by
  apply pocklington_prime 64 10670336548617989401 2 10200 [(1046111426335097, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1046111426335097
  · decide +kernel
  · decide +kernel

private theorem prime_83940354459118810481 : Nat.Prime 83940354459118810481 := by
  apply pocklington_prime 67 83940354459118810481 3 72248080 [(94743137, 1), (12263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_94743137
    · exact prime_12263
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_421125905862945749041 : Nat.Prime 421125905862945749041 :=
  ECPP.compact_sound 421125905862945749041 0 296413164628829178622 286970318171814720205 2976474546013 prime_2976474546013 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_464386934703519762139 : Nat.Prime 464386934703519762139 :=
  ECPP.compact_sound 464386934703519762139 0 271316700307143531229 273700785265205435398 365757412873 prime_365757412873 (by decide +kernel)

private theorem prime_6819070854448194030313 : Nat.Prime 6819070854448194030313 := by
  apply pocklington_prime 73 6819070854448194030313 3 28462555992 [(239580410711, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_239580410711
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7953151378930817365087 : Nat.Prime 7953151378930817365087 :=
  ECPP.compact_sound 7953151378930817365087 0 4235534860396080167419 7815877175365989246742 10994036733649 prime_10994036733649 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8580932552717248271683 : Nat.Prime 8580932552717248271683 :=
  ECPP.compact_sound 8580932552717248271683 0 4947282913967585218070 1465932103808459097917 1972177283851 prime_1972177283851 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28678413950895079048627 : Nat.Prime 28678413950895079048627 :=
  ECPP.compact_sound 28678413950895079048627 0 19699597099170681329509 16388223558103306548361 1425864562751545339 prime_1425864562751545339 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_64919068614267699096127 : Nat.Prime 64919068614267699096127 :=
  ECPP.compact_sound 64919068614267699096127 0 10637078113174233790673 29067835031030142145794 259521599585091667 prime_259521599585091667 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_185986902045524229954019 : Nat.Prime 185986902045524229954019 :=
  ECPP.compact_sound 185986902045524229954019 0 71018153324145861212778 84047147478569950550593 107495909558413 prime_107495909558413 (by decide +kernel)

private theorem prime_3073334200935643727290993 : Nat.Prime 3073334200935643727290993 := by
  apply pocklington_prime 82 3073334200935643727290993 2 313816944 [(9793397901853393, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9793397901853393
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3515404021605986213283721 : Nat.Prime 3515404021605986213283721 :=
  ECPP.compact_sound 3515404021605986213283721 0 81014361095091372695188 242915085591689819598764 397361374019362201 prime_397361374019362201 (by decide +kernel)

private theorem prime_283770297667037407865613613 : Nat.Prime 283770297667037407865613613 := by
  apply pocklington_prime 88 283770297667037407865613613 3 1143153924 [(6087427, 1), (276487, 1), (147487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_6087427
    · exact prime_276487
    · exact prime_147487
  · decide +kernel
  · decide +kernel

private theorem prime_571640161374029733276124699 : Nat.Prime 571640161374029733276124699 := by
  apply pocklington_prime 89 571640161374029733276124699 2 186 [(3073334200935643727290993, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3073334200935643727290993
  · decide +kernel
  · decide +kernel

private theorem prime_1583692983007200270845624287 : Nat.Prime 1583692983007200270845624287 := by
  apply pocklington_prime 91 1583692983007200270845624287 2 10375578 [(173607275167, 1), (879206261, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_173607275167
    · exact prime_879206261
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3001693421814001736596239433 : Nat.Prime 3001693421814001736596239433 :=
  ECPP.compact_sound 3001693421814001736596239433 0 369445630112807004329339076 922231552974838858078833198 107184589131631147 prime_107184589131631147 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3025251855843459836614464061 : Nat.Prime 3025251855843459836614464061 :=
  ECPP.compact_sound 3025251855843459836614464061 0 735845075943713206250957290 977941317423224823965002819 421125905862945749041 prime_421125905862945749041 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_40881835819705394258761789777 : Nat.Prime 40881835819705394258761789777 :=
  ECPP.compact_sound 40881835819705394258761789777 0 33443281411860756058974868211 32963056509049421882507669946 944178998917723 prime_944178998917723 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43323839162272530070410280159 : Nat.Prime 43323839162272530070410280159 :=
  ECPP.compact_sound 43323839162272530070410280159 0 40647009880272983175992617953 15541244352393035328291266673 3515404021605986213283721 prime_3515404021605986213283721 (by decide +kernel)

private theorem prime_427597105411944073128318557491 : Nat.Prime 427597105411944073128318557491 := by
  apply pocklington_prime 99 427597105411944073128318557491 2 270 [(1583692983007200270845624287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1583692983007200270845624287
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3112984159662923266217730282547 : Nat.Prime 3112984159662923266217730282547 :=
  ECPP.compact_sound 3112984159662923266217730282547 0 2266527512607881805742428233456 169856343614721860626790184768 3025251855843459836614464061 prime_3025251855843459836614464061 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28016857436966300112935232251587 : Nat.Prime 28016857436966300112935232251587 :=
  ECPP.compact_sound 28016857436966300112935232251587 0 9157616294559009435749862860596 12933873072930446070046656966440 3112984159662923266217730282547 prime_3112984159662923266217730282547 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_100431194117535487608782480485807 : Nat.Prime 100431194117535487608782480485807 :=
  ECPP.compact_sound 100431194117535487608782480485807 0 27141970470475457073492734419676 29235258511329354746896349762926 28678413950895079048627 prime_28678413950895079048627 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10139995064832104998225206576951589 : Nat.Prime 10139995064832104998225206576951589 :=
  ECPP.compact_sound 10139995064832104998225206576951589 0 3649296799339318391567026367528959 3377734115820014793734470330242201 64919068614267699096127 prime_64919068614267699096127 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13151782356748439517600339259596691 : Nat.Prime 13151782356748439517600339259596691 :=
  ECPP.compact_sound 13151782356748439517600339259596691 0 1986127241166078760776099467840789 9149658532797483647058224399862080 571640161374029733276124699 prime_571640161374029733276124699 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35806784985151632986140514332690537 : Nat.Prime 35806784985151632986140514332690537 :=
  ECPP.compact_sound 35806784985151632986140514332690537 0 8433725457706104242767182229275459 33943585608404974297340704418597708 10670336548617989401 prime_10670336548617989401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_201001437847758813135676833846441499 : Nat.Prime 201001437847758813135676833846441499 :=
  ECPP.compact_sound 201001437847758813135676833846441499 0 137844327018294206808573632076267693 114507493211539849619406054588067069 464386934703519762139 prime_464386934703519762139 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_257060142749702565162318796570541977 : Nat.Prime 257060142749702565162318796570541977 :=
  ECPP.compact_sound 257060142749702565162318796570541977 0 159160385841050062727228494214467966 132053182281203199679878978940950879 185986902045524229954019 prime_185986902045524229954019 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_577175280058942749016785119317668733 : Nat.Prime 577175280058942749016785119317668733 :=
  ECPP.compact_sound 577175280058942749016785119317668733 0 291505279703097283237434093964779177 137214453933588725505703596694254301 28016857436966300112935232251587 prime_28016857436966300112935232251587 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18295788088417448118748919887461063139 : Nat.Prime 18295788088417448118748919887461063139 :=
  ECPP.compact_sound 18295788088417448118748919887461063139 0 7207484145020157870665056711997461550 7943237569273471842581029085519786439 8580932552717248271683 prime_8580932552717248271683 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24006080640526361254391823906631812823 : Nat.Prime 24006080640526361254391823906631812823 :=
  ECPP.compact_sound 24006080640526361254391823906631812823 0 4154308506134410619036342141129851803 8888878688628516520169980510504781410 7953151378930817365087 prime_7953151378930817365087 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_201136766257400082141347888808998821033 : Nat.Prime 201136766257400082141347888808998821033 :=
  ECPP.compact_sound 201136766257400082141347888808998821033 0 22731502748170112552369315920539114409 2283414526605120738944607755438452161 100431194117535487608782480485807 prime_100431194117535487608782480485807 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_677750826198950109207991259610018456781 : Nat.Prime 677750826198950109207991259610018456781 :=
  ECPP.compact_sound 677750826198950109207991259610018456781 0 26035814028704097981998345031210961441 349402236055656138541130620435640130111 35806784985151632986140514332690537 prime_35806784985151632986140514332690537 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14232767350177952293540239368539474230901 : Nat.Prime 14232767350177952293540239368539474230901 :=
  ECPP.compact_sound 14232767350177952293540239368539474230901 0 10116388504540323835957823670750169478597 6374358862266396474170082426671372315651 677750826198950109207991259610018456781 prime_677750826198950109207991259610018456781 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31613348167227359471816350077052765364563 : Nat.Prime 31613348167227359471816350077052765364563 :=
  ECPP.compact_sound 31613348167227359471816350077052765364563 0 6792614542951687863337222388012230849432 29381598939671536890343258635820983662177 427597105411944073128318557491 prime_427597105411944073128318557491 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_126611588256695741979373334624177452799827 : Nat.Prime 126611588256695741979373334624177452799827 :=
  ECPP.compact_sound 126611588256695741979373334624177452799827 0 50262326329512832300047070270318659758680 96741425071036640085468398205072885734582 43323839162272530070410280159 prime_43323839162272530070410280159 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_404950467574974740154631737285322430249407 : Nat.Prime 404950467574974740154631737285322430249407 :=
  ECPP.compact_sound 404950467574974740154631737285322430249407 0 320291541377838710185776066476430273087144 333269226983404094791143405805084766108855 13151782356748439517600339259596691 prime_13151782356748439517600339259596691 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_600653615177319829966039383689926256824033 : Nat.Prime 600653615177319829966039383689926256824033 :=
  ECPP.compact_sound 600653615177319829966039383689926256824033 0 345753683855327313728838893043117052401041 116742945679127318835697217760493714463268 31613348167227359471816350077052765364563 prime_31613348167227359471816350077052765364563 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_758520129998711436555817008448301464542031 : Nat.Prime 758520129998711436555817008448301464542031 :=
  ECPP.compact_sound 758520129998711436555817008448301464542031 0 134028695204482869448150970210632357805971 211945209921397547045266412278203555858219 24006080640526361254391823906631812823 prime_24006080640526361254391823906631812823 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3885545486598580976140214349467243582955277 : Nat.Prime 3885545486598580976140214349467243582955277 :=
  ECPP.compact_sound 3885545486598580976140214349467243582955277 0 1629586108073700452507350232708706166120198 660804142507956671432659295539535136028634 14232767350177952293540239368539474230901 prime_14232767350177952293540239368539474230901 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24466785645317497145078039117614804314854557 : Nat.Prime 24466785645317497145078039117614804314854557 :=
  ECPP.compact_sound 24466785645317497145078039117614804314854557 0 2357917781734773823642529773598756681831274 21209069823046468120462510565209950836944506 10139995064832104998225206576951589 prime_10139995064832104998225206576951589 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2706292647418142693940541283579925977352870613 : Nat.Prime 2706292647418142693940541283579925977352870613 :=
  ECPP.compact_sound 2706292647418142693940541283579925977352870613 0 2681412892329350659823598928311562002367427140 2355772138164605127877800618873803401546624763 18295788088417448118748919887461063139 prime_18295788088417448118748919887461063139 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_27728157862447349599146736255892789922468953153 : Nat.Prime 27728157862447349599146736255892789922468953153 :=
  ECPP.compact_sound 27728157862447349599146736255892789922468953153 19551299640530051748262300095702543366094921891 18373368743330492464300491057736257612731879945 14478696988049773558935220088287925012013954258 577175280058942749016785119317668733 prime_577175280058942749016785119317668733 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28798802867019039373398951737762161081597973533 : Nat.Prime 28798802867019039373398951737762161081597973533 :=
  ECPP.compact_sound 28798802867019039373398951737762161081597973533 0 23046295031096600501592010163505563042495080750 6640286198636548747276346026162411287221361174 201001437847758813135676833846441499 prime_201001437847758813135676833846441499 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_126593975616264943915420340883358653315958349629 : Nat.Prime 126593975616264943915420340883358653315958349629 :=
  ECPP.compact_sound 126593975616264943915420340883358653315958349629 0 67543515267036966159495866859931162889455582938 126338589507150377363848632757742718452542483411 758520129998711436555817008448301464542031 prime_758520129998711436555817008448301464542031 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_371510324209746482427305796313983085568103822877 : Nat.Prime 371510324209746482427305796313983085568103822877 :=
  ECPP.compact_sound 371510324209746482427305796313983085568103822877 0 326667257430123997356325025077408483014124287430 240714718681026816294294622638897005760907934899 257060142749702565162318796570541977 prime_257060142749702565162318796570541977 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_531888117694041966497218722621876217841757606139 : Nat.Prime 531888117694041966497218722621876217841757606139 :=
  ECPP.compact_sound 531888117694041966497218722621876217841757606139 0 311342283551589300107334214020207180350505894382 270932120442161481386468819549438500291728096154 201136766257400082141347888808998821033 prime_201136766257400082141347888808998821033 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_596558959482656040685159757091138733056946909931 : Nat.Prime 596558959482656040685159757091138733056946909931 :=
  ECPP.compact_sound 596558959482656040685159757091138733056946909931 596558959482656040685159757091138733053555815147 384430511288230507545147389308949731143659638718 212977335187572088927119723521723370854574987199 600653615177319829966039383689926256824033 prime_600653615177319829966039383689926256824033 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_187546511267677824895458830143092130841331006459853 : Nat.Prime 187546511267677824895458830143092130841331006459853 :=
  ECPP.compact_sound 187546511267677824895458830143092130841331006459853 0 162827357737178203201869127282778482557836606333167 12435790732784860403492234902446241874390560914135 404950467574974740154631737285322430249407 prime_404950467574974740154631737285322430249407 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_96806484666215692396735614789668591818698679262421487 : Nat.Prime 96806484666215692396735614789668591818698679262421487 :=
  ECPP.compact_sound 96806484666215692396735614789668591818698679262421487 0 43113830416647551671727955085490271345894193834373165 6455000644371334374600722822843077976566994306479445 28798802867019039373398951737762161081597973533 prime_28798802867019039373398951737762161081597973533 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_139704720765110602575998143741984823633446586812824949 : Nat.Prime 139704720765110602575998143741984823633446586812824949 :=
  ECPP.compact_sound 139704720765110602575998143741984823633446586812824949 39660498357983010564347307094818206400875497742152609 29051928366813486188420822400607400545010560854966479 89048232916966128823937917963446637859759493636963984 2706292647418142693940541283579925977352870613 prime_2706292647418142693940541283579925977352870613 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1841196306747849780385090355132766864829073828146847197 : Nat.Prime 1841196306747849780385090355132766864829073828146847197 :=
  ECPP.compact_sound 1841196306747849780385090355132766864829073828146847197 3391094784 355884835834525509871536510250609905482605896295181627 1362620769427381229552610457540494073062485235988526937 596558959482656040685159757091138733056946909931 prime_596558959482656040685159757091138733056946909931 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4263493718277037914195310753566182778587833118382990769 : Nat.Prime 4263493718277037914195310753566182778587833118382990769 :=
  ECPP.compact_sound 4263493718277037914195310753566182778587833118382990769 0 2175771320594511954063763849880650772931390598012766220 507326736972329114760574353058679747991917441961989950 371510324209746482427305796313983085568103822877 prime_371510324209746482427305796313983085568103822877 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12431291333739564869065498795034059052700857261839606177 : Nat.Prime 12431291333739564869065498795034059052700857261839606177 :=
  ECPP.compact_sound 12431291333739564869065498795034059052700857261839606177 0 12173234633372486421646142796108396001126632401391021897 10542613416495547484203837212694360838114099644702827499 126611588256695741979373334624177452799827 prime_126611588256695741979373334624177452799827 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1772317532223735728107284272273552092692374494707458462393 : Nat.Prime 1772317532223735728107284272273552092692374494707458462393 :=
  ECPP.compact_sound 1772317532223735728107284272273552092692374494707458462393 1 1549593869337185682963479430230312684683745585141611392208 300865768076085244320587544165632706111666522312697143985 187546511267677824895458830143092130841331006459853 prime_187546511267677824895458830143092130841331006459853 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2886034299104432184747688982840197250955471977486050164691 : Nat.Prime 2886034299104432184747688982840197250955471977486050164691 :=
  ECPP.compact_sound 2886034299104432184747688982840197250955471977486050164691 0 346786657556682330943967972512228531760246848794635913918 1280014634445520637250188770161589363208898974611733639108 126593975616264943915420340883358653315958349629 prime_126593975616264943915420340883358653315958349629 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26341906336194137957549791946355269716467987028475520207997 : Nat.Prime 26341906336194137957549791946355269716467987028475520207997 :=
  ECPP.compact_sound 26341906336194137957549791946355269716467987028475520207997 0 21464650857079176834123665466182736482077979676035866623582 20214513538454970360564603908669437166263842138129842091772 12431291333739564869065498795034059052700857261839606177 prime_12431291333739564869065498795034059052700857261839606177 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_100319871877063413185018007465640733935158188658416446422313 : Nat.Prime 100319871877063413185018007465640733935158188658416446422313 :=
  ECPP.compact_sound 100319871877063413185018007465640733935158188658416446422313 0 80108824708473389083243475697380313630498524415751839759699 96366965826355777410402134683782366639745521292840783689477 24466785645317497145078039117614804314854557 prime_24466785645317497145078039117614804314854557 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_455077510333569639485518177380382707853487509764858627464461 : Nat.Prime 455077510333569639485518177380382707853487509764858627464461 :=
  ECPP.compact_sound 455077510333569639485518177380382707853487509764858627464461 0 392041731844913037181445388757137495996138248937061678287499 385380357270823065458082962073939222481179260398152182131498 139704720765110602575998143741984823633446586812824949 prime_139704720765110602575998143741984823633446586812824949 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_499571703443214738711509678097447345824964901021470837652129 : Nat.Prime 499571703443214738711509678097447345824964901021470837652129 :=
  ECPP.compact_sound 499571703443214738711509678097447345824964901021470837652129 0 46354400549538555997686925762554302165116698239237153210181 471204096246484187333167655608481695688294662754365721354029 96806484666215692396735614789668591818698679262421487 prime_96806484666215692396735614789668591818698679262421487 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11985700444180706863257152345738624643204860684096536146758707 : Nat.Prime 11985700444180706863257152345738624643204860684096536146758707 :=
  ECPP.compact_sound 11985700444180706863257152345738624643204860684096536146758707 0 1549035183923835336781432928093101859121826935938166701795378 7874497481592593184354977244394843766280696574884249258267677 2886034299104432184747688982840197250955471977486050164691 prime_2886034299104432184747688982840197250955471977486050164691 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_39723594754980760039985086255101593241420115514945744106815729 : Nat.Prime 39723594754980760039985086255101593241420115514945744106815729 :=
  ECPP.compact_sound 39723594754980760039985086255101593241420115514945744106815729 7354391156132067683727266761427855024237688511731984736121409 29740473965195178126084482052271871235314325826632715724399177 23370716481078795710760442072051788709056508707382821708379875 26341906336194137957549791946355269716467987028475520207997 prime_26341906336194137957549791946355269716467987028475520207997 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_432291876270669227911753555633325975092994019655196067781600303 : Nat.Prime 432291876270669227911753555633325975092994019655196067781600303 :=
  ECPP.compact_sound 432291876270669227911753555633325975092994019655196067781600303 0 174608603933575746389590172917634423224395182859221337620634133 253051071470610843853860062723559117986219794949864832844794075 4263493718277037914195310753566182778587833118382990769 prime_4263493718277037914195310753566182778587833118382990769 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1748699628789322225794526602061201592428765761464111698776777841 : Nat.Prime 1748699628789322225794526602061201592428765761464111698776777841 :=
  ECPP.compact_sound 1748699628789322225794526602061201592428765761464111698776777841 888593828680954335158933366391474109934342400220928326996251253 818155331206326833892506598529797404683140979835887099364832106 802019396690728085268291982346820633143922923326243345981693011 1772317532223735728107284272273552092692374494707458462393 prime_1772317532223735728107284272273552092692374494707458462393 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2145074116768961042159194657775466305607197278512606095744732131 : Nat.Prime 2145074116768961042159194657775466305607197278512606095744732131 :=
  ECPP.compact_sound 2145074116768961042159194657775466305607197278512606095744732131 2145074116768961042159194657775466305607197278512606095594204131 504759726439296907945018652129534222064780559603612274659778221 2077997037799413591779534584546561229641916781294362776770572218 39723594754980760039985086255101593241420115514945744106815729 prime_39723594754980760039985086255101593241420115514945744106815729 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15441047268925615925187322139617586991552951916603647302647891789 : Nat.Prime 15441047268925615925187322139617586991552951916603647302647891789 :=
  ECPP.compact_sound 15441047268925615925187322139617586991552951916603647302647891789 0 4632579781568956728488980706064877501685865205195717084992535670 6460121942831419003082898181415963475410075846207350412492675188 1841196306747849780385090355132766864829073828146847197 prime_1841196306747849780385090355132766864829073828146847197 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35296674092964702015519187726144678128791426263678708508249730523 : Nat.Prime 35296674092964702015519187726144678128791426263678708508249730523 :=
  ECPP.compact_sound 35296674092964702015519187726144678128791426263678708508249730523 35296674092964702015519187726144678128791426263678708508198062648 8534054543453521796792235290143937218159481789916253940663839583 27484737117267001146003561500192669518046727463407750476176510535 27728157862447349599146736255892789922468953153 prime_27728157862447349599146736255892789922468953153 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14401043029929598422331828592267032653242149082516799454946833485257 : Nat.Prime 14401043029929598422331828592267032653242149082516799454946833485257 :=
  ECPP.compact_sound 14401043029929598422331828592267032653242149082516799454946833485257 545481144822824497160057168646811922844083316620293991092166180372 4113347658528770154425912566582487767835102390940109746138348159464 2288828223806904638864459108110528790617726947579856604251307140387 35296674092964702015519187726144678128791426263678708508249730523 prime_35296674092964702015519187726144678128791426263678708508249730523 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37846006856136684632634126564202696203349505239521531496571097346717 : Nat.Prime 37846006856136684632634126564202696203349505239521531496571097346717 :=
  ECPP.compact_sound 37846006856136684632634126564202696203349505239521531496571097346717 0 37137366971345220073335041260211282812551240158732163055567307350540 17661799072060855439057515107346056212740719653755421666265872779297 15441047268925615925187322139617586991552951916603647302647891789 prime_15441047268925615925187322139617586991552951916603647302647891789 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_105057326752912160628503061895135299547870859303625836816906946526983961 : Nat.Prime 105057326752912160628503061895135299547870859303625836816906946526983961 :=
  ECPP.compact_sound 105057326752912160628503061895135299547870859303625836816906946526983961 0 95740770846376957027541448415104029687392421834481971862421490661866732 43740504894929361196781017893236956308156052908009483208312141897204109 11985700444180706863257152345738624643204860684096536146758707 prime_11985700444180706863257152345738624643204860684096536146758707 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_123277765460802450892726010725929987010796728721394893317263577470237673 : Nat.Prime 123277765460802450892726010725929987010796728721394893317263577470237673 :=
  ECPP.compact_sound 123277765460802450892726010725929987010796728721394893317263577470237673 0 94835635697795134710330188627914238025989090188282337078402306975275018 54147901030384076787323923208210985056250079763789353933383871526276975 432291876270669227911753555633325975092994019655196067781600303 prime_432291876270669227911753555633325975092994019655196067781600303 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_156606776370693601009840015722670756710154008809898182246849788791163781 : Nat.Prime 156606776370693601009840015722670756710154008809898182246849788791163781 :=
  ECPP.compact_sound 156606776370693601009840015722670756710154008809898182246849788791163781 25711819431893388635761869605952241530872442456966011697156193379539886 45205893176294778812753998100631361463767808477447711543717899593583615 110617499521348743324284279788922507798981283843262361433333073072494786 37846006856136684632634126564202696203349505239521531496571097346717 prime_37846006856136684632634126564202696203349505239521531496571097346717 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_945515940776209445656527557056217694949012090601035519220142763476930361 : Nat.Prime 945515940776209445656527557056217694949012090601035519220142763476930361 :=
  ECPP.compact_sound 945515940776209445656527557056217694949012090601035519220142763476930361 0 527581903103384859596650953593938586073159478340626420821405965808448111 280851788743312395125039947361051323981543201640942913784485471424971991 105057326752912160628503061895135299547870859303625836816906946526983961 prime_105057326752912160628503061895135299547870859303625836816906946526983961 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3533694129556768659166595001485837028996511802181406170435598282024550401 : Nat.Prime 3533694129556768659166595001485837028996511802181406170435598282024550401 :=
  ECPP.compact_sound 3533694129556768659166595001485837028996511802181406170435598282024550401 0 1865519525365232894961242268545674580574224100844727052699670742460344569 3399791398008033286449271780271658310200700533425113886827511322878207802 531888117694041966497218722621876217841757606139 prime_531888117694041966497218722621876217841757606139 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8585585031497368128228944906480574995823335256807446473300439147080098731 : Nat.Prime 8585585031497368128228944906480574995823335256807446473300439147080098731 :=
  ECPP.compact_sound 8585585031497368128228944906480574995823335256807446473300439147080098731 8585585031497368128228944906480574995823335256807446473300439146929570731 7147783972384865209576786959326345888155086927999010580714644171542745338 2893963405834357240578715367431134186489640932715103388290504534973164420 14401043029929598422331828592267032653242149082516799454946833485257 prime_14401043029929598422331828592267032653242149082516799454946833485257 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_84028033729037868221840322473699565337824141810269155512316837102785235861 : Nat.Prime 84028033729037868221840322473699565337824141810269155512316837102785235861 :=
  ECPP.compact_sound 84028033729037868221840322473699565337824141810269155512316837102785235861 2352859840512 43836414909741088508955324197001021525673356263669814359346248895943492012 65461002346721254871365911178015470036906520694389741888543528126419489230 499571703443214738711509678097447345824964901021470837652129 prime_499571703443214738711509678097447345824964901021470837652129 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_319584387982358792631906314285001580886706562570992306499875291429415779413 : Nat.Prime 319584387982358792631906314285001580886706562570992306499875291429415779413 :=
  ECPP.compact_sound 319584387982358792631906314285001580886706562570992306499875291429415779413 157790030765508072369020479979978930124418288950395127325032054443175549039 65709016068296649682395216212706475734146744573866474754127016020405061136 118183236946831091771946250332261659496001628739146284237763419165423356812 945515940776209445656527557056217694949012090601035519220142763476930361 prime_945515940776209445656527557056217694949012090601035519220142763476930361 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1702342663248221044377653482114367190626147073756071660835729201918539876377 : Nat.Prime 1702342663248221044377653482114367190626147073756071660835729201918539876377 :=
  ECPP.compact_sound 1702342663248221044377653482114367190626147073756071660835729201918539876377 0 1189436212073594439211004076861255803539491183936000040203159921399795359065 559263647011671964768713515629576990190388272066829218958836684168775552872 123277765460802450892726010725929987010796728721394893317263577470237673 prime_123277765460802450892726010725929987010796728721394893317263577470237673 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5118548753759801560895893648932125556239904450264076019434749357853610876881 : Nat.Prime 5118548753759801560895893648932125556239904450264076019434749357853610876881 :=
  ECPP.compact_sound 5118548753759801560895893648932125556239904450264076019434749357853610876881 0 2059263782912374847810039072855854014700652619387732244125635904696531308852 1804524040973342031739756445037450476647848572361691467820194030072388342186 2145074116768961042159194657775466305607197278512606095744732131 prime_2145074116768961042159194657775466305607197278512606095744732131 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21763260735820807869456643520688187422782348112221735435565281281700985618907 : Nat.Prime 21763260735820807869456643520688187422782348112221735435565281281700985618907 :=
  ECPP.compact_sound 21763260735820807869456643520688187422782348112221735435565281281700985618907 0 16006938920038459696487031610926861329845400935811268143482860367524638181999 13616728316937886955717623615642813179301525462886290550220044268203672188202 84028033729037868221840322473699565337824141810269155512316837102785235861 prime_84028033729037868221840322473699565337824141810269155512316837102785235861 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1320522691143106531155036890625626532222686925079194923566078581628362622242083 : Nat.Prime 1320522691143106531155036890625626532222686925079194923566078581628362622242083 :=
  ECPP.compact_sound 1320522691143106531155036890625626532222686925079194923566078581628362622242083 1320522691143106531155036890625626532222686925079194923566076233350407062818083 406698358014648511961376234151458078421102625721606228979255022478688647467990 552425472975193357565638530440892215751517852643155997648702987395167901191922 319584387982358792631906314285001580886706562570992306499875291429415779413 prime_319584387982358792631906314285001580886706562570992306499875291429415779413 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_122121734941546263372041365854755638092569532306263572502509165683223577207947109 : Nat.Prime 122121734941546263372041365854755638092569532306263572502509165683223577207947109 :=
  ECPP.compact_sound 122121734941546263372041365854755638092569532306263572502509165683223577207947109 122121734941546263372041365854755638092569532306263572502509165683223577207947108 82456541401478928588564050783364942209312768113781404980780545689673648618165734 121591232166562005087904260421207402036933686251469468025612742381336615181785096 156606776370693601009840015722670756710154008809898182246849788791163781 prime_156606776370693601009840015722670756710154008809898182246849788791163781 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9609443623448386227215203453082684274984638039105660038508454169492916389259074747 : Nat.Prime 9609443623448386227215203453082684274984638039105660038508454169492916389259074747 :=
  ECPP.compact_sound 9609443623448386227215203453082684274984638039105660038508454169492916389259074747 3003117792931481385238679403657382095555930464605711525436322571860336315346519813 7428060432785034205884982589415379639858209411793198888351301865978356221783876728 2657286737386711648363798304480205914114406146838353230643164526224850979707469059 1320522691143106531155036890625626532222686925079194923566078581628362622242083 prime_1320522691143106531155036890625626532222686925079194923566078581628362622242083 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17412924202635883683833570908605896555582125701711039455146179882092644302505949713 : Nat.Prime 17412924202635883683833570908605896555582125701711039455146179882092644302505949713 :=
  ECPP.compact_sound 17412924202635883683833570908605896555582125701711039455146179882092644302505949713 9645518951346317560124813859060621905117262868737843915495742606193150939448164535 10963255865613908986090398731113971459969206922500084389803093459593838746520201879 5048674988136936374825798418147028386689646439558310622927358352164908145268800199 8585585031497368128228944906480574995823335256807446473300439147080098731 prime_8585585031497368128228944906480574995823335256807446473300439147080098731 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1268446558295186981992406855806914324297970592338048760102705948719807053980013462809 : Nat.Prime 1268446558295186981992406855806914324297970592338048760102705948719807053980013462809 :=
  ECPP.compact_sound 1268446558295186981992406855806914324297970592338048760102705948719807053980013462809 542685869481088031748305684785797026043641202072429407397761718684643020173708532797 602381628060874808399064224937148925055204006816955196300403078516444861537455917115 160276509292927511697082578571746138640893658962206370336321566873099842817035497535 9609443623448386227215203453082684274984638039105660038508454169492916389259074747 prime_9609443623448386227215203453082684274984638039105660038508454169492916389259074747 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_111175883579938082861469976457227604883406405764771707008884508460445249314581949879971 : Nat.Prime 111175883579938082861469976457227604883406405764771707008884508460445249314581949879971 :=
  ECPP.compact_sound 111175883579938082861469976457227604883406405764771707008884508460445249314581949879971 0 74110420574114594884048472399168447948563239489734738855283177690706984997267117604953 3878337025737924004708657035730711319252617114967122895842480241832036647953544504216 5118548753759801560895893648932125556239904450264076019434749357853610876881 prime_5118548753759801560895893648932125556239904450264076019434749357853610876881 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_152179796325177753320417518364180758019922326510831040641918607643825292465018132742937 : Nat.Prime 152179796325177753320417518364180758019922326510831040641918607643825292465018132742937 :=
  ECPP.compact_sound 152179796325177753320417518364180758019922326510831040641918607643825292465018132742937 9242265022160454262990029959046725844479127898421619407498070060674853456420868930305 116128489611369345095769896073569473905803855040600800034103658356635724279741849831734 103339860358993746775363149277526211204635227035210829483366165871655631777050204591593 21763260735820807869456643520688187422782348112221735435565281281700985618907 prime_21763260735820807869456643520688187422782348112221735435565281281700985618907 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_187942297031666160672987361016322558133512219804320830389707835823059403285905746563687 : Nat.Prime 187942297031666160672987361016322558133512219804320830389707835823059403285905746563687 :=
  ECPP.compact_sound 187942297031666160672987361016322558133512219804320830389707835823059403285905746563687 187942297031666160672987361016322558133512219804320830389707835823059403285902355468903 115018906836974532742595117346268192561502925941844817061378737773457256838972044797075 186929801856674115175277940467991266773604617092499986699666037823828817403918295198001 122121734941546263372041365854755638092569532306263572502509165683223577207947109 prime_122121734941546263372041365854755638092569532306263572502509165683223577207947109 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5656884446937711624715960680366071796322298369373507662222461599456167621648175795228193 : Nat.Prime 5656884446937711624715960680366071796322298369373507662222461599456167621648175795228193 :=
  ECPP.compact_sound 5656884446937711624715960680366071796322298369373507662222461599456167621648175795228193 0 1240885425348315799853300109996928630441719724254961831683042697796122860974959055016777 3711155279228667954282623826873529138514540974651105442133054383200990744555454204376162 17412924202635883683833570908605896555582125701711039455146179882092644302505949713 prime_17412924202635883683833570908605896555582125701711039455146179882092644302505949713 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2842414235761670076518758408006168198296109211835785017252973635100550728676406169057469083 : Nat.Prime 2842414235761670076518758408006168198296109211835785017252973635100550728676406169057469083 :=
  ECPP.compact_sound 2842414235761670076518758408006168198296109211835785017252973635100550728676406169057469083 2842414235761670076518758408006168198296109211835785017252973635100550728676406168906941083 2807419009199722173161238094020744927505904709281834894999824601966752069504000996673709967 1103782647968442127947074895550077899798514968179117313550076222732767857984975844401897657 152179796325177753320417518364180758019922326510831040641918607643825292465018132742937 prime_152179796325177753320417518364180758019922326510831040641918607643825292465018132742937 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5761881879157322490182313626554346454933836549435936612299527735482187218591061481159430379229 : Nat.Prime 5761881879157322490182313626554346454933836549435936612299527735482187218591061481159430379229 :=
  ECPP.compact_sound 5761881879157322490182313626554346454933836549435936612299527735482187218591061481159430379229 0 4251598624879706993772129604120855643055589417774372937635913046962300894034961247725076749706 1824878809672207714812581547288855176521367547901690633842890887610874935656735487151831572158 5656884446937711624715960680366071796322298369373507662222461599456167621648175795228193 prime_5656884446937711624715960680366071796322298369373507662222461599456167621648175795228193 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6056380708294474887002170015880329251202101123412053068577571687678326532712206357864665783841 : Nat.Prime 6056380708294474887002170015880329251202101123412053068577571687678326532712206357864665783841 :=
  ECPP.compact_sound 6056380708294474887002170015880329251202101123412053068577571687678326532712206357864665783841 1 4257012605982594808773030751412792483118506368094555525498662809865706949308919975705184711764 5733402234586779696781285359618534188186879169028530317232725996882808214436316085659802749536 1268446558295186981992406855806914324297970592338048760102705948719807053980013462809 prime_1268446558295186981992406855806914324297970592338048760102705948719807053980013462809 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_67116474012140607447126894812776831897591842634163038190694796714537585431336609271418476882741037 : Nat.Prime 67116474012140607447126894812776831897591842634163038190694796714537585431336609271418476882741037 :=
  ECPP.compact_sound 67116474012140607447126894812776831897591842634163038190694796714537585431336609271418476882741037 67116474012140607447126894812776831897591842634163038190694796714537585431336609271418476831073162 2925189240158662023725953807719378358558351755265657750337692016020303250187574702512582995602629 56011964008221726043869952548339431216557262963103826718782022217695383094889811391587600932072303 111175883579938082861469976457227604883406405764771707008884508460445249314581949879971 prime_111175883579938082861469976457227604883406405764771707008884508460445249314581949879971 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_82852523834052215378999387390510352902408220296263929594625278182029743420216242519331502548430603 : Nat.Prime 82852523834052215378999387390510352902408220296263929594625278182029743420216242519331502548430603 :=
  ECPP.compact_sound 82852523834052215378999387390510352902408220296263929594625278182029743420216242519331502548430603 0 63375072591876587284085928688811369607566683742504499919017426046560141036532089466316869781108240 78220717076452150721511863938374082084624595460840253739687728047847492286703213595497317902855823 187942297031666160672987361016322558133512219804320830389707835823059403285905746563687 prime_187942297031666160672987361016322558133512219804320830389707835823059403285905746563687 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2581300034334963846311715775441840994424539038801053953117924932202397878772586340992735579059067447 : Nat.Prime 2581300034334963846311715775441840994424539038801053953117924932202397878772586340992735579059067447 :=
  ECPP.compact_sound 2581300034334963846311715775441840994424539038801053953117924932202397878772586340992735579059067447 0 1846721427825168374817985997802791565155825758131833856939784198485703976910621572345416930842043320 634707209271684092394516041561066731480466627455855378642571226677952339844799598888201510441617448 5761881879157322490182313626554346454933836549435936612299527735482187218591061481159430379229 prime_5761881879157322490182313626554346454933836549435936612299527735482187218591061481159430379229 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_27893553885837247482821051277724316918781571542355056719619102013343591855816494357763318122249592441779 : Nat.Prime 27893553885837247482821051277724316918781571542355056719619102013343591855816494357763318122249592441779 :=
  ECPP.compact_sound 27893553885837247482821051277724316918781571542355056719619102013343591855816494357763318122249592441779 27893553885837247482821051277724316918781571542355056719619102013343591855816494357763318122246201346995 26804106701265952593640427038203028548799202032134803465031819373539310449131334165601249303744195607716 1482172472329503391020161562260726937465240049175507101218670320141305515780580031221358600871516649450 2842414235761670076518758408006168198296109211835785017252973635100550728676406169057469083 prime_2842414235761670076518758408006168198296109211835785017252973635100550728676406169057469083 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_814346768789324632224401087740352882842245986631559959638009008798545306937186014753264631904060146909537 : Nat.Prime 814346768789324632224401087740352882842245986631559959638009008798545306937186014753264631904060146909537 :=
  ECPP.compact_sound 814346768789324632224401087740352882842245986631559959638009008798545306937186014753264631904060146909537 0 446427455038210079429833487804489714050806653496962311696097042542704294492204618767694792292438262324393 542013546484864550275721973320703138870343600563911886601192624390945332921427032538803785172201435911732 82852523834052215378999387390510352902408220296263929594625278182029743420216242519331502548430603 prime_82852523834052215378999387390510352902408220296263929594625278182029743420216242519331502548430603 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1710775865174632531006560340462856779278455474350421777030285903127239577421938108513953551927413336880334849 : Nat.Prime 1710775865174632531006560340462856779278455474350421777030285903127239577421938108513953551927413336880334849 :=
  ECPP.compact_sound 1710775865174632531006560340462856779278455474350421777030285903127239577421938108513953551927413336880334849 290502075317878359294665945941391037410112110989394155167681558874221990834210790548929201053181951149682847 400243857473972073814986764357242680543758636337450575288956388762093245197810507786525644334276427871880924 752125230780767040496141173699468304838732767999989828228894316669323481034990047697963443173544684621660527 67116474012140607447126894812776831897591842634163038190694796714537585431336609271418476882741037 prime_67116474012140607447126894812776831897591842634163038190694796714537585431336609271418476882741037 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1042953763118539853371862416652790597666589553488060783326429878092152080892046491163890262686412196910292187921 : Nat.Prime 1042953763118539853371862416652790597666589553488060783326429878092152080892046491163890262686412196910292187921 :=
  ECPP.compact_sound 1042953763118539853371862416652790597666589553488060783326429878092152080892046491163890262686412196910292187921 5662769490157341127401234210586984000219655658003070817598385609167546684249962218779613620985952591435209271 396112750298480869362974875458195401941915237089862920793559994976839216141069608780340118809387995893185064309 169668197860376059241371301771197335677592922420817133961198993301002848491445974103301688686146529497429622841 2581300034334963846311715775441840994424539038801053953117924932202397878772586340992735579059067447 prime_2581300034334963846311715775441840994424539038801053953117924932202397878772586340992735579059067447 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28935401693526302208778540526735649832745859609889971378070239121782359614849827723200226565746739934202634699799 : Nat.Prime 28935401693526302208778540526735649832745859609889971378070239121782359614849827723200226565746739934202634699799 :=
  ECPP.compact_sound 28935401693526302208778540526735649832745859609889971378070239121782359614849827723200226565746739934202634699799 28935401693526302208778540526735649832745859609889971378070239121782359614849827723200226565746739934199243605015 25156574626160061787825338199918690585993330984569630747079758511224494865625867761348345861226252320164493609821 19348557351574832586868556345193404623448214728938941898292912325560906082499303932208949835365705982635423833291 27893553885837247482821051277724316918781571542355056719619102013343591855816494357763318122249592441779 prime_27893553885837247482821051277724316918781571542355056719619102013343591855816494357763318122249592441779 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_308544753523212579259225507634209978179496664182328539811243736484315775187494687224706026251721532512413777765973 : Nat.Prime 308544753523212579259225507634209978179496664182328539811243736484315775187494687224706026251721532512413777765973 :=
  ECPP.compact_sound 308544753523212579259225507634209978179496664182328539811243736484315775187494687224706026251721532512413777765973 0 50910044509967840023858315553696662668744412844243875729187097815627268844865071608345471609903853101393286799251 303553549468384054445377762034289934489579391034534692459931757113727002287315167638246380166616253418715316840074 814346768789324632224401087740352882842245986631559959638009008798545306937186014753264631904060146909537 prime_814346768789324632224401087740352882842245986631559959638009008798545306937186014753264631904060146909537 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6479439823987464164443735660318409541769429947828899336040693418749852753473937118875772315933599740830304860148371 : Nat.Prime 6479439823987464164443735660318409541769429947828899336040693418749852753473937118875772315933599740830304860148371 :=
  ECPP.compact_sound 6479439823987464164443735660318409541769429947828899336040693418749852753473937118875772315933599740830304860148371 0 3778212396528510181051556457308693317983435423879108562209360082522982579504317356890884763090557324780035830525442 2516385240347992991446425937408752925077486790488404639208458985128096228365016433950976324793191662391109667307698 308544753523212579259225507634209978179496664182328539811243736484315775187494687224706026251721532512413777765973 prime_308544753523212579259225507634209978179496664182328539811243736484315775187494687224706026251721532512413777765973 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3924219177676037105554545666235888830316993480293277918293932581233779800427602764186328919834552022712189057952711587 : Nat.Prime 3924219177676037105554545666235888830316993480293277918293932581233779800427602764186328919834552022712189057952711587 :=
  ECPP.compact_sound 3924219177676037105554545666235888830316993480293277918293932581233779800427602764186328919834552022712189057952711587 3924219177676037105554545666235888830316993480293277918293932581233779800427602764186328919834552022712189054561616803 1563675747503145391642584030915412974114506244437786110314711060668145748572561417422097059630471960935572003446523032 1760513019306121316604765749857919646993856796333386505139316203407742928740805130154455495050145152048575589437184275 28935401693526302208778540526735649832745859609889971378070239121782359614849827723200226565746739934202634699799 prime_28935401693526302208778540526735649832745859609889971378070239121782359614849827723200226565746739934202634699799 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_50460875860319964577382789733999579022090394374470065426605062666636267876915058744259255709939261700043717423017639247 : Nat.Prime 50460875860319964577382789733999579022090394374470065426605062666636267876915058744259255709939261700043717423017639247 :=
  ECPP.compact_sound 50460875860319964577382789733999579022090394374470065426605062666636267876915058744259255709939261700043717423017639247 50460875860319964577382789733999579022090394374470065426605062666636267876915058744259255709939261700043717419626544463 71303397390694068528869025493196951111256274962512385236070709580552907254263339357025501047569311472574014066886459 4306248302372240369999955756131671858789431720510135734835423753369811778202159295897517686854656083751311200270562801 1710775865174632531006560340462856779278455474350421777030285903127239577421938108513953551927413336880334849 prime_1710775865174632531006560340462856779278455474350421777030285903127239577421938108513953551927413336880334849 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9068870519609321750936555034671139086862571932957765269177284094583255475408078135232256825116586822428351517765983544937 : Nat.Prime 9068870519609321750936555034671139086862571932957765269177284094583255475408078135232256825116586822428351517765983544937 :=
  ECPP.compact_sound 9068870519609321750936555034671139086862571932957765269177284094583255475408078135232256825116586822428351517765983544937 0 7280044982712745359630777562691560656889171636999500522150760946764680985804101315143205531536286321056816973434003887184 6275179337304025526455590062661528018378285937922648577239782713977276215640838787754864699999715530293998427015675945510 3924219177676037105554545666235888830316993480293277918293932581233779800427602764186328919834552022712189057952711587 prime_3924219177676037105554545666235888830316993480293277918293932581233779800427602764186328919834552022712189057952711587 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19100997191862327812684810398547003289174989980629038386090487430985636592228193961333833762494848737219119664115137565069 : Nat.Prime 19100997191862327812684810398547003289174989980629038386090487430985636592228193961333833762494848737219119664115137565069 :=
  ECPP.compact_sound 19100997191862327812684810398547003289174989980629038386090487430985636592228193961333833762494848737219119664115137565069 18521224487637388440092076118506994053380839426403767723137258327078684650274647666159853204457342451218568598091873090991 3454821681289246389544132418092002413882331507352465380528000860611550044079197136224145860130128812906525594202574102824 8035167242949444447370250320427145729155354459293888726437468980643430437005164602141626920009937920090685519392812418533 1042953763118539853371862416652790597666589553488060783326429878092152080892046491163890262686412196910292187921 prime_1042953763118539853371862416652790597666589553488060783326429878092152080892046491163890262686412196910292187921 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_129245949880342634597541501821373762831304953109748516170245932602801886551257139141752016135773196723447612061018629931093 : Nat.Prime 129245949880342634597541501821373762831304953109748516170245932602801886551257139141752016135773196723447612061018629931093 :=
  ECPP.compact_sound 129245949880342634597541501821373762831304953109748516170245932602801886551257139141752016135773196723447612061018629931093 9671668086635772392578431394330302983216779465210491847805189173705432570916403720473619718949652991686481691969474740302 19176251700573257325157133526368994855828524820207671890155655797180941526921617958177601951267288156374022951904114678642 104845579727222787575675654096339804204197235244855862098413905701424463559155540214227543170007926046577851523941140194112 6479439823987464164443735660318409541769429947828899336040693418749852753473937118875772315933599740830304860148371 prime_6479439823987464164443735660318409541769429947828899336040693418749852753473937118875772315933599740830304860148371 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_401120941029108884066381018369487069072674789593209806107900268569945145622944900087678371798822510604422707563507130916723 : Nat.Prime 401120941029108884066381018369487069072674789593209806107900268569945145622944900087678371798822510604422707563507130916723 :=
  ECPP.compact_sound 401120941029108884066381018369487069072674789593209806107900268569945145622944900087678371798822510604422707563507130916723 0 143304339883793504363385526656123586599718059552498649713072280002733678089405372170300685380146105425494021124943163698420 196965256517019964704003149771383649244970423605860389664515894504894570972941137627343653740320834589674164651798622979816 19100997191862327812684810398547003289174989980629038386090487430985636592228193961333833762494848737219119664115137565069 prime_19100997191862327812684810398547003289174989980629038386090487430985636592228193961333833762494848737219119664115137565069 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_53185460391522080744773996082897152291809143128325202139249176221303520548187682200987265404213363063411889034547584178520723 : Nat.Prime 53185460391522080744773996082897152291809143128325202139249176221303520548187682200987265404213363063411889034547584178520723 :=
  ECPP.compact_sound 53185460391522080744773996082897152291809143128325202139249176221303520548187682200987265404213363063411889034547584178520723 29187069162078054203247447418576836669319125853895518032565077778264163200108132808258006435883561257355206797701422699015845 34483595084546426281694095018006927515107255100515121938413610914171875004487269131180844030777151488032192789966661221467713 30070377273380413560176032172099950432476551115692650970256029709174205162291516214176987463130810835879700926282717273685764 50460875860319964577382789733999579022090394374470065426605062666636267876915058744259255709939261700043717423017639247 prime_50460875860319964577382789733999579022090394374470065426605062666636267876915058744259255709939261700043717423017639247 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3807068699675372644705182477650385557958918698800752292310764187095724599705408881400315017778142639905054053984801815253434273 : Nat.Prime 3807068699675372644705182477650385557958918698800752292310764187095724599705408881400315017778142639905054053984801815253434273 :=
  ECPP.compact_sound 3807068699675372644705182477650385557958918698800752292310764187095724599705408881400315017778142639905054053984801815253434273 1786908502060911593431699013528971247546863046484298449054077692911761406931065431016990166612627990796096283101204659455722116 461787536904841330032777883635802895426528786101196191704488238013785292657413443992096193297478301977491650731227325413534635 1737490895901396800114123335490577425345856258721588145961354103612454230816285556682564132790502565549240125537034453876325169 129245949880342634597541501821373762831304953109748516170245932602801886551257139141752016135773196723447612061018629931093 prime_129245949880342634597541501821373762831304953109748516170245932602801886551257139141752016135773196723447612061018629931093 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_36683952889136889152526530902412667511683563919517203544240049677875697541195099497463550604292761211859042071504319524824656632461 : Nat.Prime 36683952889136889152526530902412667511683563919517203544240049677875697541195099497463550604292761211859042071504319524824656632461 :=
  ECPP.compact_sound 36683952889136889152526530902412667511683563919517203544240049677875697541195099497463550604292761211859042071504319524824656632461 0 17812800878573369030525291408935740102790393534991538007313808685796302265352511573719062743312925652162498937112378332291337123607 4122617891398516470788856071534716854332032893543054709743940422099478724707683461522377154149898799459454040486520245561361617116 401120941029108884066381018369487069072674789593209806107900268569945145622944900087678371798822510604422707563507130916723 prime_401120941029108884066381018369487069072674789593209806107900268569945145622944900087678371798822510604422707563507130916723 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_399690627685033526394708404930718320861376120025710240499069428790322095280429537268415918196631668699192718243191420607256141997904137 : Nat.Prime 399690627685033526394708404930718320861376120025710240499069428790322095280429537268415918196631668699192718243191420607256141997904137 :=
  ECPP.compact_sound 399690627685033526394708404930718320861376120025710240499069428790322095280429537268415918196631668699192718243191420607256141997904137 65244175321202300649762881194809678865425981287405575245771120304368405219488134496740787458632546960307108858699433367496073679461421 328233253168171947815192580363706384064382274479581180768180171588813705838333061766458834946834020706917357689617282996159219384424275 133494208679288993778091764466560954993528069244102063643261382564592855309788940767756693158913383118746542020407759070338677261586244 3807068699675372644705182477650385557958918698800752292310764187095724599705408881400315017778142639905054053984801815253434273 prime_3807068699675372644705182477650385557958918698800752292310764187095724599705408881400315017778142639905054053984801815253434273 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_157388633622429850583034724902764718900372524233687143888808282801312671273636043913648276515005829559524720790063630801286845070419609143 : Nat.Prime 157388633622429850583034724902764718900372524233687143888808282801312671273636043913648276515005829559524720790063630801286845070419609143 :=
  ECPP.compact_sound 157388633622429850583034724902764718900372524233687143888808282801312671273636043913648276515005829559524720790063630801286845070419609143 157388633622429850583034724902764718900372524233687143888808282801312671273636043913648276515005829559524720790063630801286845070367941268 55933849344197004015818375135710495302793644987543157341522354471155429656163305134970122721562764791645015085964419474385194576467028030 145700416213665631980962554098308383334731516189524092096626178003509961839724802558092122082986050866987880913322516328287992752641880312 53185460391522080744773996082897152291809143128325202139249176221303520548187682200987265404213363063411889034547584178520723 prime_53185460391522080744773996082897152291809143128325202139249176221303520548187682200987265404213363063411889034547584178520723 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_222383214208613991960402412759710826158594760351133652080554996033811545965893346355143724986844050025649376027206344374572868118058678929207489 : Nat.Prime 222383214208613991960402412759710826158594760351133652080554996033811545965893346355143724986844050025649376027206344374572868118058678929207489 :=
  ECPP.compact_sound 222383214208613991960402412759710826158594760351133652080554996033811545965893346355143724986844050025649376027206344374572868118058678929207489 0 179082971501923345001744668266225677572219798103548226176027782007445781940567753127706619281428511834116700470088496462385750571905081408644381 198338498470133632976888969794400537930649115155852386072943203718470660932354303876613961025041790403182069623538262053047558066131538161664614 157388633622429850583034724902764718900372524233687143888808282801312671273636043913648276515005829559524720790063630801286845070419609143 prime_157388633622429850583034724902764718900372524233687143888808282801312671273636043913648276515005829559524720790063630801286845070419609143 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3346501278731657406705469105653011482196438016812574180607778227814176332148826007751909686854861642639995920988093929559971526625112198662536794593 : Nat.Prime 3346501278731657406705469105653011482196438016812574180607778227814176332148826007751909686854861642639995920988093929559971526625112198662536794593 :=
  ECPP.compact_sound 3346501278731657406705469105653011482196438016812574180607778227814176332148826007751909686854861642639995920988093929559971526625112198662536794593 1571295226556709798936976321538260988127077639355494701873389703912424314168908756131558765432732464474517599800287163708258969555965133682852235296 3317535233322162305664541972677650411783077266474124585845003451781254051312111405323956525553200790481768652252443497759527019212194968246773164331 2173387625459925501770032914166411380463133368589176479261099832263155323781404127566795784161353277289259301730728177446272432678440120700947497069 399690627685033526394708404930718320861376120025710240499069428790322095280429537268415918196631668699192718243191420607256141997904137 prime_399690627685033526394708404930718320861376120025710240499069428790322095280429537268415918196631668699192718243191420607256141997904137 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_348036132988092370297368786987913194148429553748507714783208935692674338544639237855387785947521896751674113134507240036480495583048708255365383389729 : Nat.Prime 348036132988092370297368786987913194148429553748507714783208935692674338544639237855387785947521896751674113134507240036480495583048708255365383389729 :=
  ECPP.compact_sound 348036132988092370297368786987913194148429553748507714783208935692674338544639237855387785947521896751674113134507240036480495583048708255365383389729 116917405619428754343907413617401905113634585389473201018218852683031231588130479232437890740559624084868461588738811163007314698963291571112474064420 307264970182975417592398841765280657319743495626586127301982387577208820629312529914186230733587036960432784463422051994127103847397988529615572764889 212499419675009994998740485896524975938690215600883608466901430362097160026884430290039393700203868922534393454131079051071684945434039448783869005624 3346501278731657406705469105653011482196438016812574180607778227814176332148826007751909686854861642639995920988093929559971526625112198662536794593 prime_3346501278731657406705469105653011482196438016812574180607778227814176332148826007751909686854861642639995920988093929559971526625112198662536794593 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1122317601121249462047975965850564085264889754481571834711538778998547197269798824331378338004721745725985647889850711810246382611574200365294739380229 : Nat.Prime 1122317601121249462047975965850564085264889754481571834711538778998547197269798824331378338004721745725985647889850711810246382611574200365294739380229 :=
  ECPP.compact_sound 1122317601121249462047975965850564085264889754481571834711538778998547197269798824331378338004721745725985647889850711810246382611574200365294739380229 1122317601121249462047975965850564085264889754481571834711538778998547197269798824331378338004721745725985647889850711810246382546572488383237644212229 209750267260452948666888912139398210225102739386273785920838338341885627970478550531195072015377843260640096076011215107497946905518227865106977048595 630578405473932714331175992661010009160210961860936380157596836735136015899884880855566768964090085323165066406496596764839823168205108518528983168060 222383214208613991960402412759710826158594760351133652080554996033811545965893346355143724986844050025649376027206344374572868118058678929207489 prime_222383214208613991960402412759710826158594760351133652080554996033811545965893346355143724986844050025649376027206344374572868118058678929207489 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_171872075698041607593430817553389124319095560245840558822251201548856139300853556531666151109282571549071323421154874710831648964635217618087059761982059939 : Nat.Prime 171872075698041607593430817553389124319095560245840558822251201548856139300853556531666151109282571549071323421154874710831648964635217618087059761982059939 :=
  ECPP.compact_sound 171872075698041607593430817553389124319095560245840558822251201548856139300853556531666151109282571549071323421154874710831648964635217618087059761982059939 164260962696615512636974637699727368198580015305060552204866772923710787271514905697320087217945120316418440172728384832369625608510963467456070400608792716 8537538437160148155184699101195627581340744042324845729920229888435975079998253912119510194189844309358007527044680833646386607877547486808274057598592195 64360954033631455437016290173689707611264528127050650898605894023096209447145087213634618973487283768837635050860969288482146413584852156039069577760743539 348036132988092370297368786987913194148429553748507714783208935692674338544639237855387785947521896751674113134507240036480495583048708255365383389729 prime_348036132988092370297368786987913194148429553748507714783208935692674338544639237855387785947521896751674113134507240036480495583048708255365383389729 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19748385805467190749155300741279930287191480251479078603043674432205640372746381432394109155193501957790752999446247347524217877512767630505947530350335027593 : Nat.Prime 19748385805467190749155300741279930287191480251479078603043674432205640372746381432394109155193501957790752999446247347524217877512767630505947530350335027593 :=
  ECPP.compact_sound 19748385805467190749155300741279930287191480251479078603043674432205640372746381432394109155193501957790752999446247347524217877512767630505947530350335027593 10405914319415535892414801387246880539062687923345187314882632498598568496077167590907124053756191470941574342011843616794883227732042542685659132631686070872 14800533591217777800273213209530500381067075725000448161065477161168035497226798953551746079027601425906660051996889704291474219579250758489456833420159354259 15596128799087462079366027095838839640161059442621224501103795666058950667640708002708532676965070830078066442128745639821022689778501035799587141812933610770 1122317601121249462047975965850564085264889754481571834711538778998547197269798824331378338004721745725985647889850711810246382611574200365294739380229 prime_1122317601121249462047975965850564085264889754481571834711538778998547197269798824331378338004721745725985647889850711810246382611574200365294739380229 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_42280530621718235467983981118133724582497507820476777470273795581018610268009980813250673055333469467451186806784472610209734085530026120545582406015699193723 : Nat.Prime 42280530621718235467983981118133724582497507820476777470273795581018610268009980813250673055333469467451186806784472610209734085530026120545582406015699193723 :=
  ECPP.compact_sound 42280530621718235467983981118133724582497507820476777470273795581018610268009980813250673055333469467451186806784472610209734085530026120545582406015699193723 42280530621718235467983981118133724582497507820476777470273795581018610268009980813250673055333469467451186806784472610209734085530026120545582406015548665723 11044471406023418859781632602260965942681581723555480531675951733972717221518592044878302477973631445879332716314707619744474689177476842320609477112295856770 17106878600403048648788299348434255087162022389730839151259085465851090202125140790215599816413608415411355361226462780619673677118775544421970792384977200478 171872075698041607593430817553389124319095560245840558822251201548856139300853556531666151109282571549071323421154874710831648964635217618087059761982059939 prime_171872075698041607593430817553389124319095560245840558822251201548856139300853556531666151109282571549071323421154874710831648964635217618087059761982059939 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_197483858054671907491553007412799302871914802514790786030436744322056403727463839051982190684226278107484002045821390571874523975813324757083804059026828300513 : Nat.Prime 197483858054671907491553007412799302871914802514790786030436744322056403727463839051982190684226278107484002045821390571874523975813324757083804059026828300513 :=
  ECPP.compact_sound 197483858054671907491553007412799302871914802514790786030436744322056403727463839051982190684226278107484002045821390571874523975813324757083804059026828300513 50806919663901660283251347460855763295962869801856008234074708360567079347698760754389363879496384339628632787538460152259431705217390153360950851017254504742 173881842819731444686094370432311088086537808480069519427812817568019459129077100364182759728034477027218464769294212704198225614386523381868859313321847574229 147719202816693474004990072301781166736806867797852752493584058477233492366050387464282627164420392645071124448721359980563296674280753536959225933378606013422 19748385805467190749155300741279930287191480251479078603043674432205640372746381432394109155193501957790752999446247347524217877512767630505947530350335027593 prime_19748385805467190749155300741279930287191480251479078603043674432205640372746381432394109155193501957790752999446247347524217877512767630505947530350335027593 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_823455614388584353974456016256772419968721462311605718011052442735918453579762387417304899170792445933358863718416389505851019193147888343819070032817672540654461 : Nat.Prime 823455614388584353974456016256772419968721462311605718011052442735918453579762387417304899170792445933358863718416389505851019193147888343819070032817672540654461 :=
  ECPP.compact_sound 823455614388584353974456016256772419968721462311605718011052442735918453579762387417304899170792445933358863718416389505851019193147888343819070032817672540654461 51667875 296742744922449612411781137534656985012223355304755918410666538941931116548711935723676296358016445854064305588940247818472390206487303826446036631363072999938100 496965369673221818735102330909629833031715591381755273693694420173056257391543923431999673690888386692551534885326644317758606700054680395827397670863766633936223 42280530621718235467983981118133724582497507820476777470273795581018610268009980813250673055333469467451186806784472610209734085530026120545582406015699193723 prime_42280530621718235467983981118133724582497507820476777470273795581018610268009980813250673055333469467451186806784472610209734085530026120545582406015699193723 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_778617237345858273604056143690354857841464028897435454592770586597639918299426948678554546331722242863217112333648652433800734603742708224232047601872624769985593181 : Nat.Prime 778617237345858273604056143690354857841464028897435454592770586597639918299426948678554546331722242863217112333648652433800734603742708224232047601872624769985593181 :=
  ECPP.compact_sound 778617237345858273604056143690354857841464028897435454592770586597639918299426948678554546331722242863217112333648652433800734603742708224232047601872624769985593181 674573460896167401395717300355344716112531726349803885232747593911816943455227131394220555989126685537383466144542869336744614690470007947153089751169352657139793357 260713592402904547414953554052406933384386185443865423203769099643599952433817706515510969321056821445317566151308693821851299751415541660915545454968958732274982985 476233817833976625222522953050561204180500188677009014427925340867241788297499804984302629633270130188530309141182574355526668438613047965435104342289805821714109182 197483858054671907491553007412799302871914802514790786030436744322056403727463839051982190684226278107484002045821390571874523975813324757083804059026828300513 prime_197483858054671907491553007412799302871914802514790786030436744322056403727463839051982190684226278107484002045821390571874523975813324757083804059026828300513 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7744067277542126435052737359852426478050105590254536168994395073000862916678199147389766267938856778936781592758343333997610797100353083990942812818243945506147229425401 : Nat.Prime 7744067277542126435052737359852426478050105590254536168994395073000862916678199147389766267938856778936781592758343333997610797100353083990942812818243945506147229425401 :=
  ECPP.compact_sound 7744067277542126435052737359852426478050105590254536168994395073000862916678199147389766267938856778936781592758343333997610797100353083990942812818243945506147229425401 0 7608615318006925031536165207520323046332828874294839740751815185202625961298579559669901407777419881202997440165675480281524445157845350695275416407265373827109256323384 5421359843211814461522635180247100362592636726797586992937736844099271264646984117075999275017190500027530477584073286584801854484759213371903332094468881200228782109246 823455614388584353974456016256772419968721462311605718011052442735918453579762387417304899170792445933358863718416389505851019193147888343819070032817672540654461 prime_823455614388584353974456016256772419968721462311605718011052442735918453579762387417304899170792445933358863718416389505851019193147888343819070032817672540654461 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12176922668078802261650705096381024839979341948027732253790892418176692695231339156403509730844670923700815117194795020978839108946331082741698347693534332811273538318801437 : Nat.Prime 12176922668078802261650705096381024839979341948027732253790892418176692695231339156403509730844670923700815117194795020978839108946331082741698347693534332811273538318801437 :=
  ECPP.compact_sound 12176922668078802261650705096381024839979341948027732253790892418176692695231339156403509730844670923700815117194795020978839108946331082741698347693534332811273538318801437 12176922668078802261650705096381024839979341948027732253790892418176692695231339156403509730844670923700815117194795020978839108946331082741698347693469331099291481223633437 857517240757755357427628130500898282434282631327115521619167295900122902464164561997783252536218876732744718352740388120597662724681093559511112738232589926578000572371483 434539946633511229634106769807051478711674200238576199321530102235177157941687060337148320412044905481075558699914654829954515121098971507089157322035492680081982244712459 778617237345858273604056143690354857841464028897435454592770586597639918299426948678554546331722242863217112333648652433800734603742708224232047601872624769985593181 prime_778617237345858273604056143690354857841464028897435454592770586597639918299426948678554546331722242863217112333648652433800734603742708224232047601872624769985593181 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_314114856911663732458609132790334122802668382951904496086750652951061001626301113816424789338184071973297616041099587827451854658500491195910634824394519677895666879226454681 : Nat.Prime 314114856911663732458609132790334122802668382951904496086750652951061001626301113816424789338184071973297616041099587827451854658500491195910634824394519677895666879226454681 :=
  ECPP.compact_sound 314114856911663732458609132790334122802668382951904496086750652951061001626301113816424789338184071973297616041099587827451854658500491195910634824394519677895666879226454681 16872713737115485943876803325952126239755215573117301373674953020938398277986417987977404222451807103939966554774939410325831066637627971044552555538253987706839622668021292 168689520678934136935833287526448411027833564789466286875316860037183470796268772833155538398291005341007783453846276145744330209829786550187782550244522170567800035881212895 198057895810587582075272296370712226789132390655112603242832097029026240326810286931772018503917326127313105253224995748835108740743252147206104815508350751603597853264779877 7744067277542126435052737359852426478050105590254536168994395073000862916678199147389766267938856778936781592758343333997610797100353083990942812818243945506147229425401 prime_7744067277542126435052737359852426478050105590254536168994395073000862916678199147389766267938856778936781592758343333997610797100353083990942812818243945506147229425401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_67644948550783696448693935355531243679677438937075585136777839863663937761225571161480894349925297621673646868779143197174999305921739717583987314238947260612178462626934105952477 : Nat.Prime 67644948550783696448693935355531243679677438937075585136777839863663937761225571161480894349925297621673646868779143197174999305921739717583987314238947260612178462626934105952477 :=
  ECPP.compact_sound 67644948550783696448693935355531243679677438937075585136777839863663937761225571161480894349925297621673646868779143197174999305921739717583987314238947260612178462626934105952477 11996580091937938582143928622506316549263353255961355566483620558731909357042098964316272913145916627072443359906581418156330555425633162083109315864812372850796420074307118355341 31193964360405037168559172665872198723542769075416229058631959303793765751950590916694117850389989612200170136632568534378564059460198886460750106919729235768568073161600561354522 54477530616310633744478058918493453267238449951490285475063860424940949524246741712902453463549293022012578866961359511995884067912595122264806552472915785440291336841654581428587 314114856911663732458609132790334122802668382951904496086750652951061001626301113816424789338184071973297616041099587827451854658500491195910634824394519677895666879226454681 prime_314114856911663732458609132790334122802668382951904496086750652951061001626301113816424789338184071973297616041099587827451854658500491195910634824394519677895666879226454681 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6800602037529037460836250067311015968835562593002769659135699765274584085646042673056618234816178059833111169470325088017412261253458463418240624809485648033243901966206221861909343 : Nat.Prime 6800602037529037460836250067311015968835562593002769659135699765274584085646042673056618234816178059833111169470325088017412261253458463418240624809485648033243901966206221861909343 :=
  ECPP.compact_sound 6800602037529037460836250067311015968835562593002769659135699765274584085646042673056618234816178059833111169470325088017412261253458463418240624809485648033243901966206221861909343 1939611861146697487562777033770032480214207140576701636564544454608052020110315148241993615048182359479228105842208121883773515940649393909829558440181583485209430134661356432855927 1806370712714156649621779842005721976932296007521277343491501586678448228886727124163751927461319895905483533919940835259593115388571838966438513405666639904004579741680452831408262 6679050084446646425622386931598801661867937786171121896563952635047811480525699070249530627094234547781595141770914205802371372591780475103733396365168020761594809750777342375453984 12176922668078802261650705096381024839979341948027732253790892418176692695231339156403509730844670923700815117194795020978839108946331082741698347693534332811273538318801437 prime_12176922668078802261650705096381024839979341948027732253790892418176692695231339156403509730844670923700815117194795020978839108946331082741698347693534332811273538318801437 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2778780397350664938797378467503819612993961560001675704880120009689317254067658204552318663690378632775408303816741499726180406966889867130375290075633027058560603401053528562279783232203 : Nat.Prime 2778780397350664938797378467503819612993961560001675704880120009689317254067658204552318663690378632775408303816741499726180406966889867130375290075633027058560603401053528562279783232203 :=
  ECPP.compact_sound 2778780397350664938797378467503819612993961560001675704880120009689317254067658204552318663690378632775408303816741499726180406966889867130375290075633027058560603401053528562279783232203 2778780397350664938797378467503819612993961560001675704880120009689317254067658204552318663690378632775408303816741499726180406966889867130375290075633027058560603401053528562279731564328 2694538987307887752664386099065740212518909204317145235613317195349875877113948605951547163138155282462193119992068907550175852033680269665282987623211876311649577946590769014099211587217 139829693425602159325456577268939849598575139571714736222632345973261579544261414516360465876068074472483903471580005409982236892626037463220072074450077183577910563003629296733677547737 6800602037529037460836250067311015968835562593002769659135699765274584085646042673056618234816178059833111169470325088017412261253458463418240624809485648033243901966206221861909343 prime_6800602037529037460836250067311015968835562593002769659135699765274584085646042673056618234816178059833111169470325088017412261253458463418240624809485648033243901966206221861909343 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14067975905964959748412915314237407340806201527973123497257110286333563860402105403327568768820114981594213602983736077352429027574476485648950807589136172783251342986079310919449258747411886771 : Nat.Prime 14067975905964959748412915314237407340806201527973123497257110286333563860402105403327568768820114981594213602983736077352429027574476485648950807589136172783251342986079310919449258747411886771 :=
  ECPP.compact_sound 14067975905964959748412915314237407340806201527973123497257110286333563860402105403327568768820114981594213602983736077352429027574476485648950807589136172783251342986079310919449258747411886771 14067975905964959748412915314237407340806201527973123497257110286333563860402105403327568768820114981594213602983736077352429027574476485648950807589136172783251342986079310919449258744020791987 328155544536570918321903495451966058205879682794091555030709532496524907811103382143401386632579613740737333248176700008287580187745973058163055477751509286871128910317709831613376409007525128 13424134978412832579161120270736129828603919248394994548444111599006818333618089634504162216557762835129849635238774833939781794966590507884801650753570710394725961628182314648118557072669962455 2778780397350664938797378467503819612993961560001675704880120009689317254067658204552318663690378632775408303816741499726180406966889867130375290075633027058560603401053528562279783232203 prime_2778780397350664938797378467503819612993961560001675704880120009689317254067658204552318663690378632775408303816741499726180406966889867130375290075633027058560603401053528562279783232203 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28135951811929919496825830628474814681612403055946246994514220572667127720804210806655137537640240409361692997344757769418052677834282524862373879305223621120398168987604665004790148989005389067 : Nat.Prime 28135951811929919496825830628474814681612403055946246994514220572667127720804210806655137537640240409361692997344757769418052677834282524862373879305223621120398168987604665004790148989005389067 :=
  ECPP.compact_sound 28135951811929919496825830628474814681612403055946246994514220572667127720804210806655137537640240409361692997344757769418052677834282524862373879305223621120398168987604665004790148989005389067 28135951811929919496825830628474814681612403055946246994514220572667127720804210806655137537640240409361692997344757769418052677834282524862373879305223621120398168987604665004790148988854861067 27390973839470969980532626195064878589044219701830082901624695983168104046306261178214702736716008654269128233518007673401863779562322623735717406622324535148595449263770835124642405021932573334 10193821848062467911373675346538167613861736501231611325861020150488543155170990595254321221559822738719037826855315851044742004008709209934266790238592170831746814609041934106471503404208352990 14067975905964959748412915314237407340806201527973123497257110286333563860402105403327568768820114981594213602983736077352429027574476485648950807589136172783251342986079310919449258747411886771 prime_14067975905964959748412915314237407340806201527973123497257110286333563860402105403327568768820114981594213602983736077352429027574476485648950807589136172783251342986079310919449258747411886771 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_84407855435789758490477491885424444044837209167838740983542661718001383162412632419965412612920706894199615363942894628842931024083904443363793879822394146414038079792342968928670420343322848039 : Nat.Prime 84407855435789758490477491885424444044837209167838740983542661718001383162412632419965412612920706894199615363942894628842931024083904443363793879822394146414038079792342968928670420343322848039 :=
  ECPP.compact_sound 84407855435789758490477491885424444044837209167838740983542661718001383162412632419965412612920706894199615363942894628842931024083904443363793879822394146414038079792342968928670420343322848039 63314294803540024174535804046354521837487631767115136838570671711080325253650544970861243761314929360885038811242846157138859317546721665513214647428949736174352546670966070951596566451695089482 27008317818749713260749480733604257501063362176902865717828502277617269971538036594742631780124912846115060210581754245326698013356725926511415561510368502079285824912730656154387286133929707626 12123721650115634225700240653454977286399232554642755913301289481080402894767797997684481558313981943582351851905314246186251701021124832031702415676036319749710034770470147522185557388004734629 28135951811929919496825830628474814681612403055946246994514220572667127720804210806655137537640240409361692997344757769418052677834282524862373879305223621120398168987604665004790148989005389067 prime_28135951811929919496825830628474814681612403055946246994514220572667127720804210806655137537640240409361692997344757769418052677834282524862373879305223621120398168987604665004790148989005389067 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1806200318406812595415112024861030701589006404045983731010530815505595297453179780958019009399063118305034786234584049239333970257126450738662902294653214105943437175475822492744103396265304328368058222259997 : Nat.Prime 1806200318406812595415112024861030701589006404045983731010530815505595297453179780958019009399063118305034786234584049239333970257126450738662902294653214105943437175475822492744103396265304328368058222259997 :=
  ECPP.compact_sound 1806200318406812595415112024861030701589006404045983731010530815505595297453179780958019009399063118305034786234584049239333970257126450738662902294653214105943437175475822492744103396265304328368058222259997 206777679108328028700194019213312000 363034765254800922479698586640288094856634965106689659986360650944628671875698660442820634700144604451159389420338500759158222214848758203364871236253155679164330687579373550141841329120697683078802655021682 1357086461941649681370583536657409107418431516977588614629886248150935285772356729555527394597397973102240461856854244168724716355955556096204260177925302144955470555137684858092715228133884735049356918794903 84407855435789758490477491885424444044837209167838740983542661718001383162412632419965412612920706894199615363942894628842931024083904443363793879822394146414038079792342968928670420343322848039 prime_84407855435789758490477491885424444044837209167838740983542661718001383162412632419965412612920706894199615363942894628842931024083904443363793879822394146414038079792342968928670420343322848039 (by decide +kernel)

private theorem case_703_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 703 ∣ p - 1 → 4 * 703 ∣ q - 1 →
      p * q ∣ 2 ^ 703 + 2 ^ ((703 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (149, 1), (229, 1), (457, 1), (184481113, 1), (283770297667037407865613613, 1), (1702342663248221044377653482114367190626147073756071660835729201918539876377, 1), (6056380708294474887002170015880329251202101123412053068577571687678326532712206357864665783841, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_149
    · exact prime_229
    · exact prime_457
    · exact prime_184481113
    · exact prime_283770297667037407865613613
    · exact prime_1702342663248221044377653482114367190626147073756071660835729201918539876377
    · exact prime_6056380708294474887002170015880329251202101123412053068577571687678326532712206357864665783841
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

private theorem case_723_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 723 ∣ p - 1 → 4 * 723 ∣ q - 1 →
      p * q ∣ 2 ^ 723 + 2 ^ ((723 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (3204570253, 1), (1396795475757457, 1), (3001693421814001736596239433, 1), (40881835819705394258761789777, 1), (1748699628789322225794526602061201592428765761464111698776777841, 1), (3533694129556768659166595001485837028996511802181406170435598282024550401, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_3204570253
    · exact prime_1396795475757457
    · exact prime_3001693421814001736596239433
    · exact prime_40881835819705394258761789777
    · exact prime_1748699628789322225794526602061201592428765761464111698776777841
    · exact prime_3533694129556768659166595001485837028996511802181406170435598282024550401
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_727_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 727 ∣ p - 1 → 4 * 727 ∣ q - 1 →
      p * q ∣ 2 ^ 727 - 2 ^ ((727 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(2909, 1), (8623813357177, 1), (6819070854448194030313, 1), (455077510333569639485518177380382707853487509764858627464461, 1), (9068870519609321750936555034671139086862571932957765269177284094583255475408078135232256825116586822428351517765983544937, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2909
    · exact prime_8623813357177
    · exact prime_6819070854448194030313
    · exact prime_455077510333569639485518177380382707853487509764858627464461
    · exact prime_9068870519609321750936555034671139086862571932957765269177284094583255475408078135232256825116586822428351517765983544937
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_741_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 741 ∣ p - 1 → 4 * 741 ∣ q - 1 →
      p * q ∣ 2 ^ 741 + 2 ^ ((741 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 2), (53, 1), (157, 1), (313, 1), (1249, 1), (131101, 1), (160969, 1), (515737, 1), (525313, 1), (100319871877063413185018007465640733935158188658416446422313, 1), (36683952889136889152526530902412667511683563919517203544240049677875697541195099497463550604292761211859042071504319524824656632461, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_53
    · exact prime_157
    · exact prime_313
    · exact prime_1249
    · exact prime_131101
    · exact prime_160969
    · exact prime_515737
    · exact prime_525313
    · exact prime_100319871877063413185018007465640733935158188658416446422313
    · exact prime_36683952889136889152526530902412667511683563919517203544240049677875697541195099497463550604292761211859042071504319524824656632461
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

private theorem case_751_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 751 ∣ p - 1 → 4 * 751 ∣ q - 1 →
      p * q ∣ 2 ^ 751 + 2 ^ ((751 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (9013, 1), (3885545486598580976140214349467243582955277, 1), (67644948550783696448693935355531243679677438937075585136777839863663937761225571161480894349925297621673646868779143197174999305921739717583987314238947260612178462626934105952477, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_9013
    · exact prime_3885545486598580976140214349467243582955277
    · exact prime_67644948550783696448693935355531243679677438937075585136777839863663937761225571161480894349925297621673646868779143197174999305921739717583987314238947260612178462626934105952477
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_757_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 757 ∣ p - 1 → 4 * 757 ∣ q - 1 →
      p * q ∣ 2 ^ 757 - 2 ^ ((757 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (83940354459118810481, 1), (1806200318406812595415112024861030701589006404045983731010530815505595297453179780958019009399063118305034786234584049239333970257126450738662902294653214105943437175475822492744103396265304328368058222259997, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_83940354459118810481
    · exact prime_1806200318406812595415112024861030701589006404045983731010530815505595297453179780958019009399063118305034786234584049239333970257126450738662902294653214105943437175475822492744103396265304328368058222259997
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_703_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_723_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_727_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_741_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_751_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_757_L p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2.window
