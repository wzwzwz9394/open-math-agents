import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3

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

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_61 : Nat.Prime 61 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_107 : Nat.Prime 107 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_131 : Nat.Prime 131 := by
  norm_num

private theorem prime_137 : Nat.Prime 137 := by
  norm_num

private theorem prime_139 : Nat.Prime 139 := by
  norm_num

private theorem prime_151 : Nat.Prime 151 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_163 : Nat.Prime 163 := by
  norm_num

private theorem prime_191 : Nat.Prime 191 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_211 : Nat.Prime 211 := by
  norm_num

private theorem prime_223 : Nat.Prime 223 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_239 : Nat.Prime 239 := by
  norm_num

private theorem prime_241 : Nat.Prime 241 := by
  norm_num

private theorem prime_269 : Nat.Prime 269 := by
  norm_num

private theorem prime_281 : Nat.Prime 281 := by
  norm_num

private theorem prime_347 : Nat.Prime 347 := by
  norm_num

private theorem prime_367 : Nat.Prime 367 := by
  norm_num

private theorem prime_383 : Nat.Prime 383 := by
  norm_num

private theorem prime_389 : Nat.Prime 389 := by
  norm_num

private theorem prime_419 : Nat.Prime 419 := by
  norm_num

private theorem prime_443 : Nat.Prime 443 := by
  norm_num

private theorem prime_457 : Nat.Prime 457 := by
  norm_num

private theorem prime_461 : Nat.Prime 461 := by
  norm_num

private theorem prime_499 : Nat.Prime 499 := by
  norm_num

private theorem prime_509 : Nat.Prime 509 := by
  norm_num

private theorem prime_541 : Nat.Prime 541 := by
  norm_num

private theorem prime_631 : Nat.Prime 631 := by
  norm_num

private theorem prime_647 : Nat.Prime 647 := by
  norm_num

private theorem prime_661 : Nat.Prime 661 := by
  norm_num

private theorem prime_719 : Nat.Prime 719 := by
  norm_num

private theorem prime_761 : Nat.Prime 761 := by
  norm_num

private theorem prime_839 : Nat.Prime 839 := by
  norm_num

private theorem prime_907 : Nat.Prime 907 := by
  norm_num

private theorem prime_919 : Nat.Prime 919 := by
  norm_num

private theorem prime_1051 : Nat.Prime 1051 := by
  norm_num

private theorem prime_1117 : Nat.Prime 1117 := by
  norm_num

private theorem prime_1319 : Nat.Prime 1319 := by
  norm_num

private theorem prime_1381 : Nat.Prime 1381 := by
  norm_num

private theorem prime_1453 : Nat.Prime 1453 := by
  norm_num

private theorem prime_1483 : Nat.Prime 1483 := by
  norm_num

private theorem prime_1553 : Nat.Prime 1553 := by
  norm_num

private theorem prime_1993 : Nat.Prime 1993 := by
  norm_num

private theorem prime_2411 : Nat.Prime 2411 := by
  norm_num

private theorem prime_2677 : Nat.Prime 2677 := by
  norm_num

private theorem prime_2719 : Nat.Prime 2719 := by
  norm_num

private theorem prime_2749 : Nat.Prime 2749 := by
  norm_num

private theorem prime_2801 : Nat.Prime 2801 := by
  norm_num

private theorem prime_2833 : Nat.Prime 2833 := by
  norm_num

private theorem prime_3881 : Nat.Prime 3881 := by
  norm_num

private theorem prime_4831 : Nat.Prime 4831 := by
  norm_num

private theorem prime_5399 : Nat.Prime 5399 := by
  norm_num

private theorem prime_5623 : Nat.Prime 5623 := by
  norm_num

private theorem prime_5821 : Nat.Prime 5821 := by
  norm_num

private theorem prime_6203 : Nat.Prime 6203 := by
  norm_num

private theorem prime_6619 : Nat.Prime 6619 := by
  norm_num

private theorem prime_6703 : Nat.Prime 6703 := by
  norm_num

private theorem prime_8273 : Nat.Prime 8273 := by
  norm_num

private theorem prime_8663 : Nat.Prime 8663 := by
  norm_num

private theorem prime_8731 : Nat.Prime 8731 := by
  norm_num

private theorem prime_9239 : Nat.Prime 9239 := by
  norm_num

private theorem prime_9829 : Nat.Prime 9829 := by
  norm_num

private theorem prime_10321 : Nat.Prime 10321 := by
  apply pocklington_prime 14 10321 7 15 [(43, 1), (2, 4)]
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

private theorem prime_11903 : Nat.Prime 11903 := by
  apply pocklington_prime 14 11903 2 22 [(541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_541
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

private theorem prime_16573 : Nat.Prime 16573 := by
  apply pocklington_prime 15 16573 2 12 [(1381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1381
  · decide +kernel
  · decide +kernel

private theorem prime_17327 : Nat.Prime 17327 := by
  apply pocklington_prime 15 17327 2 2 [(8663, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8663
  · decide +kernel
  · decide +kernel

private theorem prime_19819 : Nat.Prime 19819 := by
  apply pocklington_prime 15 19819 2 54 [(367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_367
  · decide +kernel
  · decide +kernel

private theorem prime_19961 : Nat.Prime 19961 := by
  apply pocklington_prime 15 19961 2 40 [(499, 1)]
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

private theorem prime_26813 : Nat.Prime 26813 := by
  apply pocklington_prime 15 26813 2 4 [(6703, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6703
  · decide +kernel
  · decide +kernel

private theorem prime_33521 : Nat.Prime 33521 := by
  apply pocklington_prime 16 33521 2 80 [(419, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_419
  · decide +kernel
  · decide +kernel

private theorem prime_33613 : Nat.Prime 33613 := by
  apply pocklington_prime 16 33613 2 12 [(2801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2801
  · decide +kernel
  · decide +kernel

private theorem prime_33997 : Nat.Prime 33997 := by
  apply pocklington_prime 16 33997 2 12 [(2833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2833
  · decide +kernel
  · decide +kernel

private theorem prime_34283 : Nat.Prime 34283 := by
  apply pocklington_prime 16 34283 2 122 [(281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_281
  · decide +kernel
  · decide +kernel

private theorem prime_36529 : Nat.Prime 36529 := by
  apply pocklington_prime 16 36529 2 48 [(761, 1)]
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

private theorem prime_38053 : Nat.Prime 38053 := by
  apply pocklington_prime 16 38053 3 28 [(151, 1), (3, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_151
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_48221 : Nat.Prime 48221 := by
  apply pocklington_prime 16 48221 2 20 [(2411, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2411
  · decide +kernel
  · decide +kernel

private theorem prime_53617 : Nat.Prime 53617 := by
  apply pocklington_prime 16 53617 2 48 [(1117, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1117
  · decide +kernel
  · decide +kernel

private theorem prime_61927 : Nat.Prime 61927 := by
  apply pocklington_prime 16 61927 2 6 [(10321, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_10321
  · decide +kernel
  · decide +kernel

private theorem prime_67763 : Nat.Prime 67763 := by
  apply pocklington_prime 17 67763 2 34 [(1993, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1993
  · decide +kernel
  · decide +kernel

private theorem prime_68567 : Nat.Prime 68567 := by
  apply pocklington_prime 17 68567 2 2 [(34283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_34283
  · decide +kernel
  · decide +kernel

private theorem prime_72547 : Nat.Prime 72547 := by
  apply pocklington_prime 17 72547 2 6 [(113, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_113
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_96443 : Nat.Prime 96443 := by
  apply pocklington_prime 17 96443 2 2 [(48221, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_48221
  · decide +kernel
  · decide +kernel

private theorem prime_99139 : Nat.Prime 99139 := by
  apply pocklington_prime 17 99139 2 78 [(41, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_41
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_139697 : Nat.Prime 139697 := by
  apply pocklington_prime 18 139697 2 16 [(8731, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8731
  · decide +kernel
  · decide +kernel

private theorem prime_160879 : Nat.Prime 160879 := by
  apply pocklington_prime 18 160879 2 6 [(26813, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_26813
  · decide +kernel
  · decide +kernel

private theorem prime_166303 : Nat.Prime 166303 := by
  apply pocklington_prime 18 166303 2 18 [(9239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9239
  · decide +kernel
  · decide +kernel

private theorem prime_192887 : Nat.Prime 192887 := by
  apply pocklington_prime 18 192887 2 2 [(96443, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_96443
  · decide +kernel
  · decide +kernel

private theorem prime_198553 : Nat.Prime 198553 := by
  apply pocklington_prime 18 198553 2 24 [(8273, 1)]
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

private theorem prime_240841 : Nat.Prime 240841 := by
  apply pocklington_prime 18 240841 7 40 [(223, 1), (3, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_223
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_303643 : Nat.Prime 303643 := by
  apply pocklington_prime 19 303643 2 54 [(5623, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5623
  · decide +kernel
  · decide +kernel

private theorem prime_422869 : Nat.Prime 422869 := by
  apply pocklington_prime 19 422869 2 12 [(269, 1), (131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_269
    · exact prime_131
  · decide +kernel
  · decide +kernel

private theorem prime_665213 : Nat.Prime 665213 := by
  apply pocklington_prime 20 665213 2 4 [(166303, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_166303
  · decide +kernel
  · decide +kernel

private theorem prime_686449 : Nat.Prime 686449 := by
  apply pocklington_prime 20 686449 2 112 [(227, 1), (3, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_227
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_1025819 : Nat.Prime 1025819 := by
  apply pocklington_prime 20 1025819 2 706 [(1453, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1453
  · decide +kernel
  · decide +kernel

private theorem prime_1214573 : Nat.Prime 1214573 := by
  apply pocklington_prime 21 1214573 2 4 [(303643, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_303643
  · decide +kernel
  · decide +kernel

private theorem prime_1361089 : Nat.Prime 1361089 := by
  apply pocklington_prime 21 1361089 13 153 [(139, 1), (2, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_1608511 : Nat.Prime 1608511 := by
  apply pocklington_prime 21 1608511 2 30 [(53617, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_53617
  · decide +kernel
  · decide +kernel

private theorem prime_1891447 : Nat.Prime 1891447 := by
  apply pocklington_prime 21 1891447 2 6 [(1319, 1), (239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1319
    · exact prime_239
  · decide +kernel
  · decide +kernel

private theorem prime_1976983 : Nat.Prime 1976983 := by
  apply pocklington_prime 21 1976983 2 42 [(457, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_457
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_2897003 : Nat.Prime 2897003 := by
  apply pocklington_prime 22 2897003 2 194 [(137, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_137
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_3579769 : Nat.Prime 3579769 := by
  apply pocklington_prime 22 3579769 2 216 [(16573, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16573
  · decide +kernel
  · decide +kernel

private theorem prime_4460429 : Nat.Prime 4460429 := by
  apply pocklington_prime 23 4460429 2 28 [(661, 1), (241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_661
    · exact prime_241
  · decide +kernel
  · decide +kernel

private theorem prime_5013737 : Nat.Prime 5013737 := by
  apply pocklington_prime 23 5013737 2 728 [(97, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_97
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_5513293 : Nat.Prime 5513293 := by
  apply pocklington_prime 23 5513293 2 108 [(719, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_719
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_5523481 : Nat.Prime 5523481 := by
  apply pocklington_prime 23 5523481 3 360 [(229, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_229
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_5794007 : Nat.Prime 5794007 := by
  apply pocklington_prime 23 5794007 2 2 [(2897003, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2897003
  · decide +kernel
  · decide +kernel

private theorem prime_11301847 : Nat.Prime 11301847 := by
  apply pocklington_prime 24 11301847 2 114 [(99139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_99139
  · decide +kernel
  · decide +kernel

private theorem prime_15410179 : Nat.Prime 15410179 := by
  apply pocklington_prime 24 15410179 2 2394 [(157, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_15780433 : Nat.Prime 15780433 := by
  apply pocklington_prime 24 15780433 2 2544 [(6203, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6203
  · decide +kernel
  · decide +kernel

private theorem prime_19855301 : Nat.Prime 19855301 := by
  apply pocklington_prime 25 19855301 2 100 [(198553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_198553
  · decide +kernel
  · decide +kernel

private theorem prime_20699101 : Nat.Prime 20699101 := by
  apply pocklington_prime 25 20699101 3 900 [(211, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_211
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_28341997 : Nat.Prime 28341997 := by
  apply pocklington_prime 25 28341997 2 228 [(631, 1), (197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_631
    · exact prime_197
  · decide +kernel
  · decide +kernel

private theorem prime_31563601 : Nat.Prime 31563601 := by
  apply pocklington_prime 25 31563601 2 1200 [(907, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_907
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_34764043 : Nat.Prime 34764043 := by
  apply pocklington_prime 26 34764043 2 6 [(5794007, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5794007
  · decide +kernel
  · decide +kernel

private theorem prime_39708497 : Nat.Prime 39708497 := by
  apply pocklington_prime 26 39708497 2 1168 [(33997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_33997
  · decide +kernel
  · decide +kernel

private theorem prime_54649241 : Nat.Prime 54649241 := by
  apply pocklington_prime 26 54649241 2 5560 [(9829, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9829
  · decide +kernel
  · decide +kernel

private theorem prime_72254363 : Nat.Prime 72254363 := by
  apply pocklington_prime 27 72254363 2 1978 [(36529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36529
  · decide +kernel
  · decide +kernel

private theorem prime_95110361 : Nat.Prime 95110361 := by
  apply pocklington_prime 27 95110361 3 2360 [(211, 1), (191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_211
    · exact prime_191
  · decide +kernel
  · decide +kernel

private theorem prime_95768689 : Nat.Prime 95768689 := by
  apply pocklington_prime 27 95768689 3 1104 [(389, 1), (223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_389
    · exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_119131807 : Nat.Prime 119131807 := by
  apply pocklington_prime 27 119131807 2 6 [(19855301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_19855301
  · decide +kernel
  · decide +kernel

private theorem prime_147828871 : Nat.Prime 147828871 := by
  apply pocklington_prime 28 147828871 2 630 [(509, 1), (461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_509
    · exact prime_461
  · decide +kernel
  · decide +kernel

private theorem prime_431485013 : Nat.Prime 431485013 := by
  apply pocklington_prime 29 431485013 2 28 [(15410179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_15410179
  · decide +kernel
  · decide +kernel

private theorem prime_638689631 : Nat.Prime 638689631 := by
  apply pocklington_prime 30 638689631 2 3970 [(160879, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_160879
  · decide +kernel
  · decide +kernel

private theorem prime_662778187 : Nat.Prime 662778187 := by
  apply pocklington_prime 30 662778187 2 42 [(15780433, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_15780433
  · decide +kernel
  · decide +kernel

private theorem prime_862970027 : Nat.Prime 862970027 := by
  apply pocklington_prime 30 862970027 2 2 [(431485013, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_431485013
  · decide +kernel
  · decide +kernel

private theorem prime_1093308299 : Nat.Prime 1093308299 := by
  apply pocklington_prime 31 1093308299 2 38 [(5399, 1), (73, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5399
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_1217198513 : Nat.Prime 1217198513 := by
  apply pocklington_prime 31 1217198513 2 4912 [(647, 1), (383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_647
    · exact prime_383
  · decide +kernel
  · decide +kernel

private theorem prime_2108973133 : Nat.Prime 2108973133 := by
  apply pocklington_prime 31 2108973133 2 2484 [(17327, 1), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17327
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_2168311979 : Nat.Prime 2168311979 := by
  apply pocklington_prime 32 2168311979 2 35014 [(61927, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_61927
  · decide +kernel
  · decide +kernel

private theorem prime_3555339061 : Nat.Prime 3555339061 := by
  apply pocklington_prime 32 3555339061 3 780 [(7, 3), (137, 1), (97, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_7
    · exact prime_137
    · exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_3631555567 : Nat.Prime 3631555567 := by
  apply pocklington_prime 32 3631555567 2 1566 [(347, 1), (163, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_347
    · exact prime_163
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_16188623569 : Nat.Prime 16188623569 := by
  apply pocklington_prime 34 16188623569 2 24336 [(665213, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_665213
  · decide +kernel
  · decide +kernel

private theorem prime_84948746297 : Nat.Prime 84948746297 := by
  apply pocklington_prime 37 84948746297 3 18584 [(19961, 1), (229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19961
    · exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_93405283373 : Nat.Prime 93405283373 := by
  apply pocklington_prime 37 93405283373 3 2644 [(33613, 1), (1051, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_33613
    · exact prime_1051
  · decide +kernel
  · decide +kernel

private theorem prime_134409524789 : Nat.Prime 134409524789 := by
  apply pocklington_prime 37 134409524789 3 29876 [(19819, 1), (227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19819
    · exact prime_227
  · decide +kernel
  · decide +kernel

private theorem prime_153705119201 : Nat.Prime 153705119201 := by
  apply pocklington_prime 38 153705119201 2 13600 [(11301847, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11301847
  · decide +kernel
  · decide +kernel

private theorem prime_217187360209 : Nat.Prime 217187360209 := by
  apply pocklington_prime 38 217187360209 2 39312 [(47, 2), (61, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_47
    · exact prime_61
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_228321703387 : Nat.Prime 228321703387 := by
  apply pocklington_prime 38 228321703387 2 2898 [(11903, 1), (6619, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11903
    · exact prime_6619
  · decide +kernel
  · decide +kernel

private theorem prime_348629334433 : Nat.Prime 348629334433 := by
  apply pocklington_prime 39 348629334433 2 96 [(3631555567, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3631555567
  · decide +kernel
  · decide +kernel

private theorem prime_394563864677 : Nat.Prime 394563864677 := by
  apply pocklington_prime 39 394563864677 3 388 [(68567, 1), (14831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_68567
    · exact prime_14831
  · decide +kernel
  · decide +kernel

private theorem prime_875858623667 : Nat.Prime 875858623667 := by
  apply pocklington_prime 40 875858623667 2 853814 [(1025819, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1025819
  · decide +kernel
  · decide +kernel

private theorem prime_2629065686029 : Nat.Prime 2629065686029 := by
  apply pocklington_prime 42 2629065686029 3 48108 [(54649241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_54649241
  · decide +kernel
  · decide +kernel

private theorem prime_3678659056693 : Nat.Prime 3678659056693 := by
  apply pocklington_prime 42 3678659056693 3 733716 [(5013737, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5013737
  · decide +kernel
  · decide +kernel

private theorem prime_6211454306149 : Nat.Prime 6211454306149 := by
  apply pocklington_prime 43 6211454306149 3 809172 [(33521, 1), (229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_33521
    · exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_7162333424513 : Nat.Prime 7162333424513 := by
  apply pocklington_prime 43 7162333424513 2 6272 [(1361089, 1), (839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1361089
    · exact prime_839
  · decide +kernel
  · decide +kernel

private theorem prime_18455044087121 : Nat.Prime 18455044087121 := by
  apply pocklington_prime 45 18455044087121 3 16880 [(1093308299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1093308299
  · decide +kernel
  · decide +kernel

private theorem prime_24658743965797 : Nat.Prime 24658743965797 := by
  apply pocklington_prime 45 24658743965797 2 108 [(228321703387, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_228321703387
  · decide +kernel
  · decide +kernel

private theorem prime_36371821254913 : Nat.Prime 36371821254913 := by
  apply pocklington_prime 46 36371821254913 5 485199 [(661, 1), (443, 1), (2, 8)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_661
    · exact prime_443
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_62568609029827 : Nat.Prime 62568609029827 := by
  apply pocklington_prime 46 62568609029827 2 6 [(5513293, 1), (1891447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5513293
    · exact prime_1891447
  · decide +kernel
  · decide +kernel

private theorem prime_125884112169659 : Nat.Prime 125884112169659 := by
  apply pocklington_prime 47 125884112169659 2 189934 [(662778187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_662778187
  · decide +kernel
  · decide +kernel

private theorem prime_163122046383649 : Nat.Prime 163122046383649 := by
  apply pocklington_prime 48 163122046383649 2 189024 [(862970027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_862970027
  · decide +kernel
  · decide +kernel

private theorem prime_398850178146143 : Nat.Prime 398850178146143 := by
  apply pocklington_prime 49 398850178146143 2 624482 [(638689631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_638689631
  · decide +kernel
  · decide +kernel

private theorem prime_5167327614316331 : Nat.Prime 5167327614316331 := by
  apply pocklington_prime 53 5167327614316331 2 509870 [(139697, 1), (72547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139697
    · exact prime_72547
  · decide +kernel
  · decide +kernel

private theorem prime_5940384928821821 : Nat.Prime 5940384928821821 := by
  apply pocklington_prime 53 5940384928821821 2 5380 [(1608511, 1), (686449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1608511
    · exact prime_686449
  · decide +kernel
  · decide +kernel

private theorem prime_6617352662213311 : Nat.Prime 6617352662213311 := by
  apply pocklington_prime 53 6617352662213311 2 48330 [(28341997, 1), (4831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_28341997
    · exact prime_4831
  · decide +kernel
  · decide +kernel

private theorem prime_8093436769699691 : Nat.Prime 8093436769699691 := by
  apply pocklington_prime 53 8093436769699691 2 1130 [(7162333424513, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7162333424513
  · decide +kernel
  · decide +kernel

private theorem prime_9687706639663331 : Nat.Prime 9687706639663331 := by
  apply pocklington_prime 54 9687706639663331 2 102490 [(34764043, 1), (2719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_34764043
    · exact prime_2719
  · decide +kernel
  · decide +kernel

private theorem prime_15333472360063007 : Nat.Prime 15333472360063007 := by
  apply pocklington_prime 54 15333472360063007 2 94 [(163122046383649, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_163122046383649
  · decide +kernel
  · decide +kernel

private theorem prime_33988710285807931 : Nat.Prime 33988710285807931 := by
  apply pocklington_prime 55 33988710285807931 2 270 [(125884112169659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_125884112169659
  · decide +kernel
  · decide +kernel

private theorem prime_39704115973279867 : Nat.Prime 39704115973279867 := by
  apply pocklington_prime 56 39704115973279867 2 6 [(6617352662213311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6617352662213311
  · decide +kernel
  · decide +kernel

private theorem prime_52016435676012089 : Nat.Prime 52016435676012089 := by
  apply pocklington_prime 56 52016435676012089 3 1425416 [(39708497, 1), (919, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_39708497
    · exact prime_919
  · decide +kernel
  · decide +kernel

private theorem prime_1716851334995347601 : Nat.Prime 1716851334995347601 := by
  apply pocklington_prime 61 1716851334995347601 2 305200 [(147828871, 1), (38053, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_147828871
    · exact prime_38053
  · decide +kernel
  · decide +kernel

private theorem prime_23122142527488201997 : Nat.Prime 23122142527488201997 := by
  apply pocklington_prime 65 23122142527488201997 2 57972 [(398850178146143, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_398850178146143
  · decide +kernel
  · decide +kernel

private theorem prime_26019406339489677259 : Nat.Prime 26019406339489677259 := by
  apply pocklington_prime 65 26019406339489677259 2 415854 [(62568609029827, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_62568609029827
  · decide +kernel
  · decide +kernel

private theorem prime_1852137258438855443857 : Nat.Prime 1852137258438855443857 := by
  apply pocklington_prime 71 1852137258438855443857 2 245328 [(2108973133, 1), (3579769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2108973133
    · exact prime_3579769
  · decide +kernel
  · decide +kernel

private theorem prime_5425645767924200053817 : Nat.Prime 5425645767924200053817 := by
  apply pocklington_prime 73 5425645767924200053817 2 670376 [(8093436769699691, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8093436769699691
  · decide +kernel
  · decide +kernel

private theorem prime_8580142989824705173363 : Nat.Prime 8580142989824705173363 := by
  apply pocklington_prime 73 8580142989824705173363 2 55822102962 [(153705119201, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_153705119201
  · decide +kernel
  · decide +kernel

private theorem prime_14992671232670210577871 : Nat.Prime 14992671232670210577871 := by
  apply pocklington_prime 74 14992671232670210577871 2 377610 [(39704115973279867, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_39704115973279867
  · decide +kernel
  · decide +kernel

private theorem prime_17410023291940196226817 : Nat.Prime 17410023291940196226817 := by
  apply pocklington_prime 74 17410023291940196226817 2 706038528 [(24658743965797, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_24658743965797
  · decide +kernel
  · decide +kernel

private theorem prime_47574035146726164617701 : Nat.Prime 47574035146726164617701 := by
  apply pocklington_prime 76 47574035146726164617701 2 9206700 [(5167327614316331, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5167327614316331
  · decide +kernel
  · decide +kernel

private theorem prime_87010881757473495441157 : Nat.Prime 87010881757473495441157 := by
  apply pocklington_prime 77 87010881757473495441157 3 257969028 [(217187360209, 1), (1553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_217187360209
    · exact prime_1553
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5921210747013933921747233 : Nat.Prime 5921210747013933921747233 :=
  ECPP.compact_sound 5921210747013933921747233 1786445056937648817391013 1354869994849317213233568 3724421044027674827192584 23122142527488201997 prime_23122142527488201997 (by decide +kernel)

private theorem prime_10764972639028762380261311 : Nat.Prime 10764972639028762380261311 := by
  apply pocklington_prime 84 10764972639028762380261311 2 316722010 [(33988710285807931, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_33988710285807931
  · decide +kernel
  · decide +kernel

private theorem prime_22402048912739873390219441 : Nat.Prime 22402048912739873390219441 := by
  apply pocklington_prime 85 22402048912739873390219441 2 2312420240 [(9687706639663331, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9687706639663331
  · decide +kernel
  · decide +kernel

private theorem prime_51227141422941008487274909 : Nat.Prime 51227141422941008487274909 := by
  apply pocklington_prime 86 51227141422941008487274909 2 29584428 [(875858623667, 1), (1976983, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_875858623667
    · exact prime_1976983
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1876759301994586227777489883 : Nat.Prime 1876759301994586227777489883 :=
  ECPP.compact_sound 1876759301994586227777489883 0 222723140652107153010626204 159276466500338600473163092 26019406339489677259 prime_26019406339489677259 (by decide +kernel)

private theorem prime_46761349069002335115960248551 : Nat.Prime 46761349069002335115960248551 := by
  apply pocklington_prime 96 46761349069002335115960248551 2 110194950 [(348629334433, 1), (1217198513, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_348629334433
    · exact prime_1217198513
  · decide +kernel
  · decide +kernel

private theorem prime_186203759436734387391060022301 : Nat.Prime 186203759436734387391060022301 := by
  apply pocklington_prime 98 186203759436734387391060022301 2 108456542300 [(1716851334995347601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1716851334995347601
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1388947105264499513395122570493 : Nat.Prime 1388947105264499513395122570493 :=
  ECPP.compact_sound 1388947105264499513395122570493 0 1081380788966365969080142001730 983295573590342936952717189148 14992671232670210577871 prime_14992671232670210577871 (by decide +kernel)

private theorem prime_6509001252581452900955035828249 : Nat.Prime 6509001252581452900955035828249 := by
  apply pocklington_prime 103 6509001252581452900955035828249 2 424496232799464 [(15333472360063007, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_15333472360063007
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29670948505307119196620641845083 : Nat.Prime 29670948505307119196620641845083 :=
  ECPP.compact_sound 29670948505307119196620641845083 0 1331497825805607149558678883430 29606874856480518258632233364075 17410023291940196226817 prime_17410023291940196226817 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_220080307110577010755237651686133 : Nat.Prime 220080307110577010755237651686133 :=
  ECPP.compact_sound 220080307110577010755237651686133 0 82917187141624574100455070481819 197874627976877607241678322653455 47574035146726164617701 prime_47574035146726164617701 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_800033532632351718340261495758361 : Nat.Prime 800033532632351718340261495758361 :=
  ECPP.compact_sound 800033532632351718340261495758361 0 699388549241239621822800853680186 743381851572845243528990447159592 1388947105264499513395122570493 prime_1388947105264499513395122570493 (by decide +kernel)

private theorem prime_2415618372697821132292518858727507 : Nat.Prime 2415618372697821132292518858727507 := by
  apply pocklington_prime 111 2415618372697821132292518858727507 2 1304232913458 [(1852137258438855443857, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1852137258438855443857
  · decide +kernel
  · decide +kernel

private theorem prime_3576601811260794113007480908357609 : Nat.Prime 3576601811260794113007480908357609 := by
  apply pocklington_prime 112 3576601811260794113007480908357609 2 19208 [(186203759436734387391060022301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_186203759436734387391060022301
  · decide +kernel
  · decide +kernel

private theorem prime_8938133543985081601982530536810551 : Nat.Prime 8938133543985081601982530536810551 := by
  apply pocklington_prime 113 8938133543985081601982530536810551 2 3558167616950 [(5940384928821821, 1), (422869, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5940384928821821
    · exact prime_422869
  · decide +kernel
  · decide +kernel

private theorem prime_21535805979875847804128272826013997 : Nat.Prime 21535805979875847804128272826013997 := by
  apply pocklington_prime 115 21535805979875847804128272826013997 3 120676613291676 [(2168311979, 1), (1214573, 1), (67763, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2168311979
    · exact prime_1214573
    · exact prime_67763
  · decide +kernel
  · decide +kernel

private theorem prime_26300074501301139029607543064193681 : Nat.Prime 26300074501301139029607543064193681 := by
  apply pocklington_prime 115 26300074501301139029607543064193681 3 684996799120 [(119131807, 1), (72254363, 1), (4460429, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_119131807
    · exact prime_72254363
    · exact prime_4460429
  · decide +kernel
  · decide +kernel

private theorem prime_289139207177523205725285870791508089 : Nat.Prime 289139207177523205725285870791508089 := by
  apply pocklington_prime 118 289139207177523205725285870791508089 3 53291206161464 [(5425645767924200053817, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5425645767924200053817
  · decide +kernel
  · decide +kernel

private theorem prime_311062283450412931228172986252206259 : Nat.Prime 311062283450412931228172986252206259 := by
  apply pocklington_prime 118 311062283450412931228172986252206259 2 3156079453086 [(16188623569, 1), (31563601, 1), (192887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_16188623569
    · exact prime_31563601
    · exact prime_192887
  · decide +kernel
  · decide +kernel

private theorem prime_1023588708289184065400224464425080961 : Nat.Prime 1023588708289184065400224464425080961 := by
  apply pocklington_prime 120 1023588708289184065400224464425080961 2 95085119360 [(10764972639028762380261311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_10764972639028762380261311
  · decide +kernel
  · decide +kernel

private theorem prime_3177526701612828276510236174361543739 : Nat.Prime 3177526701612828276510236174361543739 := by
  apply pocklington_prime 122 3177526701612828276510236174361543739 2 62028186882 [(51227141422941008487274909, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_51227141422941008487274909
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15875473582049921370326676516958907797 : Nat.Prime 15875473582049921370326676516958907797 :=
  ECPP.compact_sound 15875473582049921370326676516958907797 0 1852587316146626312598058685053943859 4788792465668432212445300373149632788 6509001252581452900955035828249 prime_6509001252581452900955035828249 (by decide +kernel)

private theorem prime_20884355027399074643422296325180908469 : Nat.Prime 20884355027399074643422296325180908469 := by
  apply pocklington_prime 124 20884355027399074643422296325180908469 3 2434033448179836 [(8580142989824705173363, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8580142989824705173363
  · decide +kernel
  · decide +kernel

private theorem prime_158677139665774474538030978792092479817 : Nat.Prime 158677139665774474538030978792092479817 := by
  apply pocklington_prime 127 158677139665774474538030978792092479817 2 65688 [(2415618372697821132292518858727507, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2415618372697821132292518858727507
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_342597497319182233716391396181357735677 : Nat.Prime 342597497319182233716391396181357735677 :=
  ECPP.compact_sound 342597497319182233716391396181357735677 0 99729341985998369327746648554828017409 281074377502824371288539839140086212363 46761349069002335115960248551 prime_46761349069002335115960248551 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10039756590748683519128153815190997636557 : Nat.Prime 10039756590748683519128153815190997636557 :=
  ECPP.compact_sound 10039756590748683519128153815190997636557 2348277955559424000 2905615778470994664575106699679648309868 2960626438821929705062827758269390787848 29670948505307119196620641845083 prime_29670948505307119196620641845083 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12654323451300671009614372064414870001671 : Nat.Prime 12654323451300671009614372064414870001671 :=
  ECPP.compact_sound 12654323451300671009614372064414870001671 12654323451300671009614372064414818333796 10795053779456174646730426480255419935139 9943058102479944552177385206252403923567 8938133543985081601982530536810551 prime_8938133543985081601982530536810551 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12908602115180873098695578643132244191641 : Nat.Prime 12908602115180873098695578643132244191641 :=
  ECPP.compact_sound 12908602115180873098695578643132244191641 811514494978817153848841686663718190417 4070517159544245214880164724309008098395 6436946740393661063756324473149394561476 5921210747013933921747233 prime_5921210747013933921747233 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_140331340021106074525598123912299784470069 : Nat.Prime 140331340021106074525598123912299784470069 :=
  ECPP.compact_sound 140331340021106074525598123912299784470069 0 10885241155860617992425583776230772800839 114699747357489464229047290451723356508135 1876759301994586227777489883 prime_1876759301994586227777489883 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_400154554491434063842166050702550206988479 : Nat.Prime 400154554491434063842166050702550206988479 :=
  ECPP.compact_sound 400154554491434063842166050702550206988479 0 395457921935782868759421426440073625458669 2110087500873743722331237546730185792411 800033532632351718340261495758361 prime_800033532632351718340261495758361 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2509939147687170879785206361164724454656261 : Nat.Prime 2509939147687170879785206361164724454656261 :=
  ECPP.compact_sound 2509939147687170879785206361164724454656261 1768014040865130132529705546696138464415733 267234633167545329065781346098535247230996 2094998353383909881860419634910051678227577 10039756590748683519128153815190997636557 prime_10039756590748683519128153815190997636557 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2705981985587527191852752325795076108854553 : Nat.Prime 2705981985587527191852752325795076108854553 :=
  ECPP.compact_sound 2705981985587527191852752325795076108854553 0 1366135158661967225112128321069021708907403 2580517941718282313112804462684519642629648 220080307110577010755237651686133 prime_220080307110577010755237651686133 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4402566526102665951110153162164451383880029 : Nat.Prime 4402566526102665951110153162164451383880029 :=
  ECPP.compact_sound 4402566526102665951110153162164451383880029 0 942289768822551839261197503574090986354084 1160141117134508139028915791566828115091137 311062283450412931228172986252206259 prime_311062283450412931228172986252206259 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19588892702613438722888002036897481049624559 : Nat.Prime 19588892702613438722888002036897481049624559 :=
  ECPP.compact_sound 19588892702613438722888002036897481049624559 19588892702613438722887999688619525490200559 649843033792911716844947311060289495709046 18929447427645172684209052682829983578390998 12654323451300671009614372064414870001671 prime_12654323451300671009614372064414870001671 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37382406281439665198575444080943323460894519 : Nat.Prime 37382406281439665198575444080943323460894519 :=
  ECPP.compact_sound 37382406281439665198575444080943323460894519 0 17393064327918103563300948801014373122658479 1389002213897497796575655396021731505842251 15875473582049921370326676516958907797 prime_15875473582049921370326676516958907797 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_41166172680375618021115991056338286856529619 : Nat.Prime 41166172680375618021115991056338286856529619 :=
  ECPP.compact_sound 41166172680375618021115991056338286856529619 0 38233107309951124465366366890297165936363570 10784201966962191578351138500971914622387790 342597497319182233716391396181357735677 prime_342597497319182233716391396181357735677 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_73228283471932433683132421702137224231158689 : Nat.Prime 73228283471932433683132421702137224231158689 :=
  ECPP.compact_sound 73228283471932433683132421702137224231158689 0 22784560792006439877734384864265447860654431 36928817303209540785803259387337476679632546 400154554491434063842166050702550206988479 prime_400154554491434063842166050702550206988479 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_971597601536372372952196876765723199108589859 : Nat.Prime 971597601536372372952196876765723199108589859 :=
  ECPP.compact_sound 971597601536372372952196876765723199108589859 417667304935985366037688927294372481440709920 712150016511468000486369284340458929649591887 155668043527691994995294928948754049620514589 3177526701612828276510236174361543739 prime_3177526701612828276510236174361543739 (by decide +kernel)

private theorem prime_2068603589502711119480208499042016933052024677 : Nat.Prime 2068603589502711119480208499042016933052024677 := by
  apply pocklington_prime 151 2068603589502711119480208499042016933052024677 2 92339928261040092836 [(22402048912739873390219441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_22402048912739873390219441
  · decide +kernel
  · decide +kernel

private theorem prime_5940116811783453114279251317155540793606900553 : Nat.Prime 5940116811783453114279251317155540793606900553 := by
  apply pocklington_prime 153 5940116811783453114279251317155540793606900553 2 1660826987528 [(3576601811260794113007480908357609, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3576601811260794113007480908357609
  · decide +kernel
  · decide +kernel

private theorem prime_111704593833146400451931258948268914384809332559 : Nat.Prime 111704593833146400451931258948268914384809332559 := by
  apply pocklington_prime 157 111704593833146400451931258948268914384809332559 2 54 [(2068603589502711119480208499042016933052024677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2068603589502711119480208499042016933052024677
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24524371819600587837782106468291791178079642241687 : Nat.Prime 24524371819600587837782106468291791178079642241687 :=
  ECPP.compact_sound 24524371819600587837782106468291791178079642241687 24524371819600587837782106403290079196022547073687 4488963456521003009378770328648321941886268433071 11865777969814140155207059885404429866090009262259 73228283471932433683132421702137224231158689 prime_73228283471932433683132421702137224231158689 (by decide +kernel)

private theorem prime_37565298717718557494701985329691639978770039097173 : Nat.Prime 37565298717718557494701985329691639978770039097173 := by
  apply pocklington_prime 165 37565298717718557494701985329691639978770039097173 2 6324 [(5940116811783453114279251317155540793606900553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5940116811783453114279251317155540793606900553
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_46235968412893410068053175666122059760388625944873 : Nat.Prime 46235968412893410068053175666122059760388625944873 :=
  ECPP.compact_sound 46235968412893410068053175666122059760388625944873 6955471953178765104436203570213774317275303276260 16068933185280351369719524191013807963645480058328 30913801199471774570212500605507683436498730814770 158677139665774474538030978792092479817 prime_158677139665774474538030978792092479817 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_49068898707263970003776500501546206486407369256467 : Nat.Prime 49068898707263970003776500501546206486407369256467 :=
  ECPP.compact_sound 49068898707263970003776500501546206486407369256467 49068898707263970003776500501546206486403978161683 24028269478592661077401320624383519407940370022399 5216367370059932501970720109394203005191456144041 2509939147687170879785206361164724454656261 prime_2509939147687170879785206361164724454656261 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_66425700087849739348048555762345270482320735770603 : Nat.Prime 66425700087849739348048555762345270482320735770603 :=
  ECPP.compact_sound 66425700087849739348048555762345270482320735770603 0 3497749128821592843575753206511608756081473154221 39695401860378589121547860970187163008243891001580 19588892702613438722888002036897481049624559 prime_19588892702613438722888002036897481049624559 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_178325724886188112393573476458482965256782477560753 : Nat.Prime 178325724886188112393573476458482965256782477560753 :=
  ECPP.compact_sound 178325724886188112393573476458482965256782477560753 1 152646659835392402434306815157512391515964929979251 133934241963051742887436865699840587877660269871915 12908602115180873098695578643132244191641 prime_12908602115180873098695578643132244191641 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_184943873651573640272212684651104959859232223437201 : Nat.Prime 184943873651573640272212684651104959859232223437201 :=
  ECPP.compact_sound 184943873651573640272212684651104959859232223437201 107748834000132796350337865061010750801097539222397 97584955811396709180377191907492363010967426137425 154198251697505872759514465202472659942684766188403 46235968412893410068053175666122059760388625944873 prime_46235968412893410068053175666122059760388625944873 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10766199228804658060786344781559715649833559994364407 : Nat.Prime 10766199228804658060786344781559715649833559994364407 :=
  ECPP.compact_sound 10766199228804658060786344781559715649833559994364407 10766199228804658060786344781494713937851502899196407 1869813913937180845249298349984469447128198836971559 4338839033847336366715642915383953798231238810310589 24524371819600587837782106468291791178079642241687 prime_24524371819600587837782106468291791178079642241687 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6920400848110359047653995057624941367485834954585997077 : Nat.Prime 6920400848110359047653995057624941367485834954585997077 :=
  ECPP.compact_sound 6920400848110359047653995057624941367485834954585997077 2860989364724591447542373430829093608830826846189094178 6088171185966396829624104096950679163845510606426670920 3995577146173893653993015389110843964095886842713004258 140331340021106074525598123912299784470069 prime_140331340021106074525598123912299784470069 (by decide +kernel)

private theorem prime_11520802666237842360203571053947472019030619712448972769 : Nat.Prime 11520802666237842360203571053947472019030619712448972769 := by
  apply pocklington_prime 183 11520802666237842360203571053947472019030619712448972769 2 11255304570029496288 [(1023588708289184065400224464425080961, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1023588708289184065400224464425080961
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18371646880279702400689565028269123483771345296083868321 : Nat.Prime 18371646880279702400689565028269123483771345296083868321 :=
  ECPP.compact_sound 18371646880279702400689565028269123483771345296083868321 0 16663190733269799485756830173252576547304122369409810711 11285755066738423895096498586434648544695684926016597513 971597601536372372952196876765723199108589859 prime_971597601536372372952196876765723199108589859 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_60173558200369212986789748475977537686024488630986270841 : Nat.Prime 60173558200369212986789748475977537686024488630986270841 :=
  ECPP.compact_sound 60173558200369212986789748475977537686024488630986270841 0 26413024327148302390839531569878653927909470163406981816 30179335408755752566168182581126219296927078748081657912 37382406281439665198575444080943323460894519 prime_37382406281439665198575444080943323460894519 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_134486685916968796996580533254962519776812354390333236401 : Nat.Prime 134486685916968796996580533254962519776812354390333236401 :=
  ECPP.compact_sound 134486685916968796996580533254962519776812354390333236401 0 66511302735937065737182844184623726464719379921627307985 119597400151888813999929312010846816646047593804389072655 41166172680375618021115991056338286856529619 prime_41166172680375618021115991056338286856529619 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_454749428328849673488254501950914688290515817474325421587 : Nat.Prime 454749428328849673488254501950914688290515817474325421587 :=
  ECPP.compact_sound 454749428328849673488254501950914688290515817474325421587 454749428328849673488254501950914688290515815121465581075 191813453379445729834208699296022437254432932598191493926 83775948081806615884704372544018779933301723686385508740 37565298717718557494701985329691639978770039097173 prime_37565298717718557494701985329691639978770039097173 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12529788792076691488407634347736911440882018705955009681769 : Nat.Prime 12529788792076691488407634347736911440882018705955009681769 :=
  ECPP.compact_sound 12529788792076691488407634347736911440882018705955009681769 1819935150194185431192573148891563863165247905457618199932 10222040257468480127694417791376206692745137178968111118237 8028695156384341694202778472154324789474757070600208306151 10766199228804658060786344781559715649833559994364407 prime_10766199228804658060786344781559715649833559994364407 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4197443160206430534147128263507717391709158393674308995451217 : Nat.Prime 4197443160206430534147128263507717391709158393674308995451217 :=
  ECPP.compact_sound 4197443160206430534147128263507717391709158393674308995451217 0 992556995396272092260667220856312596657723440537503499691036 162895873308486815073660272688021828279373245853739154689922 11520802666237842360203571053947472019030619712448972769 prime_11520802666237842360203571053947472019030619712448972769 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5301014086029400643852582729245148454473672092218592033082507 : Nat.Prime 5301014086029400643852582729245148454473672092218592033082507 :=
  ECPP.compact_sound 5301014086029400643852582729245148454473672092218592033082507 5301014086029400643852582729245148454473669743940636473658507 2692318918326059411985518503211698961221151193324223780240390 2555164481498517292608766818936837769874071677900387179608204 454749428328849673488254501950914688290515817474325421587 prime_454749428328849673488254501950914688290515817474325421587 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26950352726106762004884432178181123076952144598251459992023299 : Nat.Prime 26950352726106762004884432178181123076952144598251459992023299 :=
  ECPP.compact_sound 26950352726106762004884432178181123076952144598251459992023299 0 18248262316141634704222102012677985079793611369602384613503852 11794337996961111811348444748664215956357180338126964640564972 60173558200369212986789748475977537686024488630986270841 prime_60173558200369212986789748475977537686024488630986270841 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_100719267634558612233199071855662759237773777526020090510199719 : Nat.Prime 100719267634558612233199071855662759237773777526020090510199719 :=
  ECPP.compact_sound 100719267634558612233199071855662759237773777526020090510199719 100719267634558612233199071855662759237708775814038033415031719 89367749259516323704030810692820947365241893314004196898189956 76358205271403788606678159296289663047049014402216023812041146 5301014086029400643852582729245148454473672092218592033082507 prime_5301014086029400643852582729245148454473672092218592033082507 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_165106614566544252696761989066458696891112196417032656588350249 : Nat.Prime 165106614566544252696761989066458696891112196417032656588350249 :=
  ECPP.compact_sound 165106614566544252696761989066458696891112196417032656588350249 1 52389655222034684810468754587218551470955711851533791315423203 71214771963867660237193324711436404967836048737489289468685345 134486685916968796996580533254962519776812354390333236401 prime_134486685916968796996580533254962519776812354390333236401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1688723083481709987955540604076523360973662287114337188343906633 : Nat.Prime 1688723083481709987955540604076523360973662287114337188343906633 :=
  ECPP.compact_sound 1688723083481709987955540604076523360973662287114337188343906633 0 757809842302105859376584463123129600053755947612103481847858802 1640313424944769779224312459796079564829198289560049165314760214 66425700087849739348048555762345270482320735770603 prime_66425700087849739348048555762345270482320735770603 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5613624895262504591689907628259701321951122290507033562772951437 : Nat.Prime 5613624895262504591689907628259701321951122290507033562772951437 :=
  ECPP.compact_sound 5613624895262504591689907628259701321951122290507033562772951437 4571465326979035031278391185489731033768528363440443800351135191 1611658634691096610793662855502435039318405934935513087559624079 1242814442421797715551226150023427172327256376560377955754749516 165106614566544252696761989066458696891112196417032656588350249 prime_165106614566544252696761989066458696891112196417032656588350249 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15815106481337533177350381735202287399897278232100311419184743197 : Nat.Prime 15815106481337533177350381735202287399897278232100311419184743197 :=
  ECPP.compact_sound 15815106481337533177350381735202287399897278232100311419184743197 1 8294495887516188947684823436376192263967386285797193511694215623 11292857691208486270451094675649072200966265696022068732921217902 18371646880279702400689565028269123483771345296083868321 prime_18371646880279702400689565028269123483771345296083868321 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_95481865717561564397072720119168436912352232598466645149190347599 : Nat.Prime 95481865717561564397072720119168436912352232598466645149190347599 :=
  ECPP.compact_sound 95481865717561564397072720119168436912352232598466645149190347599 0 31387221616897878728971249809915666607617495188191913747455057887 27002941191339349694613380676176355631702776129138959443952433122 100719267634558612233199071855662759237773777526020090510199719 prime_100719267634558612233199071855662759237773777526020090510199719 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_288771647275372407940397443297086292390138154422307590220667456097 : Nat.Prime 288771647275372407940397443297086292390138154422307590220667456097 :=
  ECPP.compact_sound 288771647275372407940397443297086292390138154422307590220667456097 0 210274550601328452930774710216214254975633305730680669816512153570 252220935302252365092395058054424761221304894199647007937867386227 1688723083481709987955540604076523360973662287114337188343906633 prime_1688723083481709987955540604076523360973662287114337188343906633 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_326018416927713499973086976059458070194546669769004059790085893917 : Nat.Prime 326018416927713499973086976059458070194546669769004059790085893917 :=
  ECPP.compact_sound 326018416927713499973086976059458070194546669769004059790085893917 0 95123459740090925399047919137999506194224128657293636087364391581 123153097286709246796814898259868876542085297847020759285737046036 26950352726106762004884432178181123076952144598251459992023299 prime_26950352726106762004884432178181123076952144598251459992023299 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_509707970800250317458208664644643508111605771185387331063544080599 : Nat.Prime 509707970800250317458208664644643508111605771185387331063544080599 :=
  ECPP.compact_sound 509707970800250317458208664644643508111605771185387331063544080599 509707970800250317458208664644643508111605771185387331060152985815 412158224716358538837036612053227172488437794271470952856541489424 121352449697747653101491002556648517796542237087835543853737813099 49068898707263970003776500501546206486407369256467 prime_49068898707263970003776500501546206486407369256467 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1432227985763423465956090801787528069562018275602182291925587902423 : Nat.Prime 1432227985763423465956090801787528069562018275602182291925587902423 :=
  ECPP.compact_sound 1432227985763423465956090801787528069562018275602182291925587902423 1432227985763423465956090801787528069562018275602182291922196807639 754982832198603835268069527773281767249286811445344786766578733722 687178786229806235435093421571552786438171073762084213458309081976 95481865717561564397072720119168436912352232598466645149190347599 prime_95481865717561564397072720119168436912352232598466645149190347599 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22427150715211013968161181244364319068765868141069504243883204301331 : Nat.Prime 22427150715211013968161181244364319068765868141069504243883204301331 :=
  ECPP.compact_sound 22427150715211013968161181244364319068765868141069504243883204301331 22427150715211013968161181244364319068765868141067155965927644877331 1352921749039261480525468396214005956670495621986806414296851487647 6847323982238190397341662044632302682203107188317396942517142620566 509707970800250317458208664644643508111605771185387331063544080599 prime_509707970800250317458208664644643508111605771185387331063544080599 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_70460281935190867537456976164489071950725170511746877550081240279449 : Nat.Prime 70460281935190867537456976164489071950725170511746877550081240279449 :=
  ECPP.compact_sound 70460281935190867537456976164489071950725170511746877550081240279449 0 6879295967674989117989226539635329282502898735769940564787252928456 53053140734111109955452219663916012215225452673137232080557015586321 288771647275372407940397443297086292390138154422307590220667456097 prime_288771647275372407940397443297086292390138154422307590220667456097 (by decide +kernel)

private theorem prime_9529808687165728591711663516941143639597873342901420501897104082445189 : Nat.Prime 9529808687165728591711663516941143639597873342901420501897104082445189 := by
  apply pocklington_prime 233 9529808687165728591711663516941143639597873342901420501897104082445189 3 85312594228671043068732 [(111704593833146400451931258948268914384809332559, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_111704593833146400451931258948268914384809332559
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23967237764474158229351890444378957680256027852847531650904838474086383 : Nat.Prime 23967237764474158229351890444378957680256027852847531650904838474086383 :=
  ECPP.compact_sound 23967237764474158229351890444378957680256027852847531650904838474086383 0 10744564785591176785075788002983048070364606726324389723869426498445391 9177813608330919011545711572851226398073347799392379220816117137289525 4197443160206430534147128263507717391709158393674308995451217 prime_4197443160206430534147128263507717391709158393674308995451217 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_95868951057896632917407561777515831005423479205028308447763606110152839 : Nat.Prime 95868951057896632917407561777515831005423479205028308447763606110152839 :=
  ECPP.compact_sound 95868951057896632917407561777515831005423479205028308447763606110152839 0 16789404182246941948085041098633942116920467332543111455052045295018169 53681081358251703806217306104548258155906443475036369407228683359674423 23967237764474158229351890444378957680256027852847531650904838474086383 prime_23967237764474158229351890444378957680256027852847531650904838474086383 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1003510068340699435140071797901785249029764119796238082637617541305329043 : Nat.Prime 1003510068340699435140071797901785249029764119796238082637617541305329043 :=
  ECPP.compact_sound 1003510068340699435140071797901785249029764119796238082637617541305329043 0 960567558236636942157704065996458122713401905350858371657703393479180883 893182938376230357861441692776672875647428537773713446271263016417521416 15815106481337533177350381735202287399897278232100311419184743197 prime_15815106481337533177350381735202287399897278232100311419184743197 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2992870935479167289521022519562837817888742242071685840011229939067703481 : Nat.Prime 2992870935479167289521022519562837817888742242071685840011229939067703481 :=
  ECPP.compact_sound 2992870935479167289521022519562837817888742242071685840011229939067703481 213274862029286786301767045778912659989203506948818253441768355683623494 678018553534210314154338915865104971843198603514204502679008816054151203 71951423248494037778291019840345041111949012916185478196314800389219341 70460281935190867537456976164489071950725170511746877550081240279449 prime_70460281935190867537456976164489071950725170511746877550081240279449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_27509354920125394250151448946806029633211049769032399178017798337154677563 : Nat.Prime 27509354920125394250151448946806029633211049769032399178017798337154677563 :=
  ECPP.compact_sound 27509354920125394250151448946806029633211049769032399178017798337154677563 27509354920125394250151448946806029633211049769032399178017798333763582779 10726125765296528335180675960356376814194906924944706460667462158628602375 25311238837232836809887732879632104903962622678859172631006065745482728898 5613624895262504591689907628259701321951122290507033562772951437 prime_5613624895262504591689907628259701321951122290507033562772951437 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_308265706354354230820665319514972295247130019763629863466303483882380946259 : Nat.Prime 308265706354354230820665319514972295247130019763629863466303483882380946259 :=
  ECPP.compact_sound 308265706354354230820665319514972295247130019763629863466303483882380946259 0 123638957787260845227793883063542955984857089493519007260022051541434849956 171485237473393229005334477659652747950948093252731320254094049807823091773 2992870935479167289521022519562837817888742242071685840011229939067703481 prime_2992870935479167289521022519562837817888742242071685840011229939067703481 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_514597495975115600186212155302197326601138507068401550859293755199467779201 : Nat.Prime 514597495975115600186212155302197326601138507068401550859293755199467779201 :=
  ECPP.compact_sound 514597495975115600186212155302197326601138507068401550859293755199467779201 371925868244714366141672560026893514600678453198623821783396943231896195928 409133808117301234315742538635711437758863810430738999143301392696088977076 492952906860684159501276950668458307096508821368254749637964734206158895766 326018416927713499973086976059458070194546669769004059790085893917 prime_326018416927713499973086976059458070194546669769004059790085893917 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1029194991950231200372424310604394653167308825230661751627262175934867998441 : Nat.Prime 1029194991950231200372424310604394653167308825230661751627262175934867998441 :=
  ECPP.compact_sound 1029194991950231200372424310604394653167308825230661751627262175934867998441 803062788153030496621248083273183749918945103371900109072282657434810436146 656791226417107303217748549511529921983574821304910486007731252547275904295 916466009718007457947268797332947877749296020245245869137283627396621139220 514597495975115600186212155302197326601138507068401550859293755199467779201 prime_514597495975115600186212155302197326601138507068401550859293755199467779201 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1093977842207201066647336783642021150554589932964578600889000742260301721037 : Nat.Prime 1093977842207201066647336783642021150554589932964578600889000742260301721037 :=
  ECPP.compact_sound 1093977842207201066647336783642021150554589932964578600889000742260301721037 0 637463158429058893257737057527680410959339600630037641643403347204659382212 1042497572675328866221086021519780669751425572847715715539470678219619346363 22427150715211013968161181244364319068765868141069504243883204301331 prime_22427150715211013968161181244364319068765868141069504243883204301331 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3481576826618574121028573013512264918839532542499631471813213111342945400567 : Nat.Prime 3481576826618574121028573013512264918839532542499631471813213111342945400567 :=
  ECPP.compact_sound 3481576826618574121028573013512264918839532542499631471813213111342945400567 0 2189695308237706626074163762047409165003015074020327883831234558600164816110 2007213219214534291732705072313291026013840779205865011772793070943291019878 95868951057896632917407561777515831005423479205028308447763606110152839 prime_95868951057896632917407561777515831005423479205028308447763606110152839 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5240517008024021923951310431754529019208488034669121246819601961895289984669 : Nat.Prime 5240517008024021923951310431754529019208488034669121246819601961895289984669 :=
  ECPP.compact_sound 5240517008024021923951310431754529019208488034669121246819601961895289984669 65001711982057095168000 3367632622522167846573163262243754783448912765235019193220388027393902174136 1204275055973495838339889429847268589545573005819630197217422045377101184533 308265706354354230820665319514972295247130019763629863466303483882380946259 prime_308265706354354230820665319514972295247130019763629863466303483882380946259 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7418776305867466304383516313412095491631889023566221769414833739326222608669 : Nat.Prime 7418776305867466304383516313412095491631889023566221769414833739326222608669 :=
  ECPP.compact_sound 7418776305867466304383516313412095491631889023566221769414833739326222608669 3428667230378362439741833043600785886589476451770621694608487719140274744959 6192616774304087117121676049875568259021293343274037704801925376801152609888 7045924796642250318707430379777675351208582184568989946604049113454391803140 1432227985763423465956090801787528069562018275602182291925587902423 prime_1432227985763423465956090801787528069562018275602182291925587902423 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_181525295900213978196886710207160711347043095954613175412553404852057053996110829 : Nat.Prime 181525295900213978196886710207160711347043095954613175412553404852057053996110829 :=
  ECPP.compact_sound 181525295900213978196886710207160711347043095954613175412553404852057053996110829 42724886507470533299179062375573370972864405763359132455801475133969099899355744 5944924617030510599940462450130483394413894342767420739649261167534219787961059 117072353442890550934986692922177827612466930275332366036628030945393623322967168 1029194991950231200372424310604394653167308825230661751627262175934867998441 prime_1029194991950231200372424310604394653167308825230661751627262175934867998441 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_297095252055929237522286731704995776320622643579347580633239354689535136067844641 : Nat.Prime 297095252055929237522286731704995776320622643579347580633239354689535136067844641 :=
  ECPP.compact_sound 297095252055929237522286731704995776320622643579347580633239354689535136067844641 0 93505632116054740222632331816293056904882376362977224895026463851026573297735896 288658581872271796907086075955074546153461003815963831763068817873105941439221332 1003510068340699435140071797901785249029764119796238082637617541305329043 prime_1003510068340699435140071797901785249029764119796238082637617541305329043 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3630505918004279563937734204143214226940782355340986228101338167369585747994710613 : Nat.Prime 3630505918004279563937734204143214226940782355340986228101338167369585747994710613 :=
  ECPP.compact_sound 3630505918004279563937734204143214226940782355340986228101338167369585747994710613 1 1994452900704215826232114128602362499755167244231461475552111601805919043490199214 268142071557782993327703964134045380067657777365883731190951634881734928757195348 181525295900213978196886710207160711347043095954613175412553404852057053996110829 prime_181525295900213978196886710207160711347043095954613175412553404852057053996110829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8815578141488661323529109195570380102973618015735405520191889824909897873792939967 : Nat.Prime 8815578141488661323529109195570380102973618015735405520191889824909897873792939967 :=
  ECPP.compact_sound 8815578141488661323529109195570380102973618015735405520191889824909897873792939967 8815578141488661323529109195570380102973618015735405520191889824909897870401845183 7782487560144208943740331052722522062711549517198298521558781547278183016550972752 573988788044230641968548016756668668064450163191369098151040768746402583621827565 27509354920125394250151448946806029633211049769032399178017798337154677563 prime_27509354920125394250151448946806029633211049769032399178017798337154677563 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_106341853570837293398852582810692835692480730666511461620506176304719929220539189711 : Nat.Prime 106341853570837293398852582810692835692480730666511461620506176304719929220539189711 :=
  ECPP.compact_sound 106341853570837293398852582810692835692480730666511461620506176304719929220539189711 0 9949353826267104432712851627639262930889794649757647122856034034814518584587657202 23281733354577670741708067753729627942736872620491188004373873461688567375893613138 3481576826618574121028573013512264918839532542499631471813213111342945400567 prime_3481576826618574121028573013512264918839532542499631471813213111342945400567 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_774917195585310963394010504066826653683283088054084694751733595871817489868177022176181 : Nat.Prime 774917195585310963394010504066826653683283088054084694751733595871817489868177022176181 :=
  ECPP.compact_sound 774917195585310963394010504066826653683283088054084694751733595871817489868177022176181 2352859840512 604765591615478325452299478280044068236756310357648974566514770708616100043175022462509 428024190708505483367063197752459087156053987614016549265229483265441973798641952397531 7418776305867466304383516313412095491631889023566221769414833739326222608669 prime_7418776305867466304383516313412095491631889023566221769414833739326222608669 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1330897303539694149399350349732137874187716899609081968075817058166793685252555772893079 : Nat.Prime 1330897303539694149399350349732137874187716899609081968075817058166793685252555772893079 :=
  ECPP.compact_sound 1330897303539694149399350349732137874187716899609081968075817058166793685252555772893079 0 1067062281870199980773493567677429317930082916262176855812425678258657221440531683145532 525170660852630533017504053415982736732076321708458001727466188806147769596662635103616 297095252055929237522286731704995776320622643579347580633239354689535136067844641 prime_297095252055929237522286731704995776320622643579347580633239354689535136067844641 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_42529403840438529586296512296063196471329511457231025358508332652796222743852926228547409 : Nat.Prime 42529403840438529586296512296063196471329511457231025358508332652796222743852926228547409 :=
  ECPP.compact_sound 42529403840438529586296512296063196471329511457231025358508332652796222743852926228547409 0 1778193332571117625012753706078428741284734633996772292409289262559555630304870607099959 31528270491530333345053108920423307455339999419566535447113546465517470644429837240659009 106341853570837293398852582810692835692480730666511461620506176304719929220539189711 prime_106341853570837293398852582810692835692480730666511461620506176304719929220539189711 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_610915134757308106928036794285794587699016749892489430687796146753730255341129514109171197971 : Nat.Prime 610915134757308106928036794285794587699016749892489430687796146753730255341129514109171197971 :=
  ECPP.compact_sound 610915134757308106928036794285794587699016749892489430687796146753730255341129514109171197971 0 170943954706332214859094848701489217952879417129430395205941163365086986773062621091919813355 329551786005936813442836183780244564228749015194881904263481102647111207765830035945872052425 1330897303539694149399350349732137874187716899609081968075817058166793685252555772893079 prime_1330897303539694149399350349732137874187716899609081968075817058166793685252555772893079 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_775753054701919800163056736292461500069854611912357463014411035995073788653198310524010560273 : Nat.Prime 775753054701919800163056736292461500069854611912357463014411035995073788653198310524010560273 :=
  ECPP.compact_sound 775753054701919800163056736292461500069854611912357463014411035995073788653198310524010560273 416409653731645615288427518725110693466731549896233924754371398626495034943254053047630028612 227543065030168063842092347104257344986047839499799528406689205430047397014044299541199845928 167511938134678919145918474492776253142979430023682119797106152110940873962686510910060327765 8815578141488661323529109195570380102973618015735405520191889824909897873792939967 prime_8815578141488661323529109195570380102973618015735405520191889824909897873792939967 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_126140535194419463302287181210542294878917580484323487157387820233463838438899609170914739936280839 : Nat.Prime 126140535194419463302287181210542294878917580484323487157387820233463838438899609170914739936280839 :=
  ECPP.compact_sound 126140535194419463302287181210542294878917580484323487157387820233463838438899609170914739936280839 102467162104171261452516340377164634323670605099314182777475800569230751121022331577423007449760480 80820575773689628864046441054016505185315503643721126774090491213024661224576066398735014143882322 25385322517624533821976793602388892329606314318640250996234476675443332752444095886405163486370080 610915134757308106928036794285794587699016749892489430687796146753730255341129514109171197971 prime_610915134757308106928036794285794587699016749892489430687796146753730255341129514109171197971 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4798922805368572307914359843185392927931549723083470927299089562139922983078943865909916768716918923 : Nat.Prime 4798922805368572307914359843185392927931549723083470927299089562139922983078943865909916768716918923 :=
  ECPP.compact_sound 4798922805368572307914359843185392927931549723083470927299089562139922983078943865909916768716918923 4798922805368572307914359843185392927931549723083470927299089562139922983078943865909916768665251048 2857036069764945549435952640487490010386733532815786149832248947956212811164987432281358226156520941 4461139573180048925772980211877833755418857478583716687888457214956525401813196627348538395128867052 42529403840438529586296512296063196471329511457231025358508332652796222743852926228547409 prime_42529403840438529586296512296063196471329511457231025358508332652796222743852926228547409 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_16087459296555480671720497942867722119677632544648683443054460667595937911125362688349661886222036367371 : Nat.Prime 16087459296555480671720497942867722119677632544648683443054460667595937911125362688349661886222036367371 :=
  ECPP.compact_sound 16087459296555480671720497942867722119677632544648683443054460667595937911125362688349661886222036367371 15696802373683397877355736628835225076857785129870113190421570801174832709273382842902279392014740918032 6726868894323965616477844083919264474449785960353844022809182645209231667976881189266327410765265479669 1473526088013350144847629591828919631490278883554505842784368742700075492531440640957481997143444206058 126140535194419463302287181210542294878917580484323487157387820233463838438899609170914739936280839 prime_126140535194419463302287181210542294878917580484323487157387820233463838438899609170914739936280839 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_450448860303553458808173942400296219350973711250163105957443586965507856782965113734657191943977074348899 : Nat.Prime 450448860303553458808173942400296219350973711250163105957443586965507856782965113734657191943977074348899 :=
  ECPP.compact_sound 450448860303553458808173942400296219350973711250163105957443586965507856782965113734657191943977074348899 0 248957270674577331956763572228864287920329663988610414681242438005034287895994983785674053462589381217576 262857123140136692570442509435458615733105054812152900051195182767398463626361776240559760884745506477924 16087459296555480671720497942867722119677632544648683443054460667595937911125362688349661886222036367371 prime_16087459296555480671720497942867722119677632544648683443054460667595937911125362688349661886222036367371 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18237688941939106214881148334035373435590179301831944947054424575167625395897249061449938707341915460885075193 : Nat.Prime 18237688941939106214881148334035373435590179301831944947054424575167625395897249061449938707341915460885075193 :=
  ECPP.compact_sound 18237688941939106214881148334035373435590179301831944947054424575167625395897249061449938707341915460885075193 0 5105666286147368266175571984797404644498496958153231815112546524392895859908829891329035775033806649168932664 18052078614232501805335032709149429576243586289825182704294381360016412294890226696575856991860117190441939228 4798922805368572307914359843185392927931549723083470927299089562139922983078943865909916768716918923 prime_4798922805368572307914359843185392927931549723083470927299089562139922983078943865909916768716918923 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6237289618143174325489352730240097714971841321226525171765992626708568352011222055338063906610267394352948763683 : Nat.Prime 6237289618143174325489352730240097714971841321226525171765992626708568352011222055338063906610267394352948763683 :=
  ECPP.compact_sound 6237289618143174325489352730240097714971841321226525171765992626708568352011222055338063906610267394352948763683 6237289618143174325489352730240097714971841321226525171765992626708568352011222055338063906610267394352798235683 323231070116008852913929371633837540401610186111385999301843467523175205544119067653185094141884269114902934010 2867078587895814694836903249653763588403609893927388384157716718746770549094307514414882011555431524145374125801 18237688941939106214881148334035373435590179301831944947054424575167625395897249061449938707341915460885075193 prime_18237688941939106214881148334035373435590179301831944947054424575167625395897249061449938707341915460885075193 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26715854497747765925995437665565678070495164617916612076926565272207399993829506188867925657502112388006169018255479147151 : Nat.Prime 26715854497747765925995437665565678070495164617916612076926565272207399993829506188867925657502112388006169018255479147151 :=
  ECPP.compact_sound 26715854497747765925995437665565678070495164617916612076926565272207399993829506188867925657502112388006169018255479147151 18086077349005230404219658121376091048672217179076155081310199907008778370612516335431341312329268212722635908962049498260 13934234795382348874333630944248305602932910631316604912418096013939893952441308313022333509662586148878325685261931258481 13918642565921962320231076635965927275065429241377261286865190637223763934734608885312257972263029958795176530471706741374 450448860303553458808173942400296219350973711250163105957443586965507856782965113734657191943977074348899 prime_450448860303553458808173942400296219350973711250163105957443586965507856782965113734657191943977074348899 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_187010981484234361481968063658959746493466152325416284538485964783353847379065799689485531819256130493053439616457189222809 : Nat.Prime 187010981484234361481968063658959746493466152325416284538485964783353847379065799689485531819256130493053439616457189222809 :=
  ECPP.compact_sound 187010981484234361481968063658959746493466152325416284538485964783353847379065799689485531819256130493053439616457189222809 0 11921220920891981547351934817887586512868650074573953894593648924116719641052377417197353433693427725549440873439545508451 94180346250187625526505296594738918637605059869573317414075865316205307537988719086669836220904142827142313271978261129359 26715854497747765925995437665565678070495164617916612076926565272207399993829506188867925657502112388006169018255479147151 prime_26715854497747765925995437665565678070495164617916612076926565272207399993829506188867925657502112388006169018255479147151 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21679832418815511599117917211954398023847549127135741161635220605421028131125561630236430850572770638033201097733412607477257 : Nat.Prime 21679832418815511599117917211954398023847549127135741161635220605421028131125561630236430850572770638033201097733412607477257 :=
  ECPP.compact_sound 21679832418815511599117917211954398023847549127135741161635220605421028131125561630236430850572770638033201097733412607477257 11264006122142072361725842024633301154096633123734389230684552138373585860077627131554665490265004724092500623002324028050365 2719806652419327614456164772144328518158299836797031779429280404897592935603171238024366194149915349465007273656019659673266 20552281864629112356780585165146595953025054373900304073525889311959948271103484943069566737446032831540737542906799476274636 6237289618143174325489352730240097714971841321226525171765992626708568352011222055338063906610267394352948763683 prime_6237289618143174325489352730240097714971841321226525171765992626708568352011222055338063906610267394352948763683 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_833133922512264080402167723600665670628391708609729547618954974696349866168680199439507308365995179215712997102668751529856709 : Nat.Prime 833133922512264080402167723600665670628391708609729547618954974696349866168680199439507308365995179215712997102668751529856709 :=
  ECPP.compact_sound 833133922512264080402167723600665670628391708609729547618954974696349866168680199439507308365995179215712997102668751529856709 3391094784 437560084754172860875757198345436557017416171603028342718633034608884590925761019912865518384800045472171578307343566433974274 123890380122302213767819511471464800467348301288616507956347192171755776044517619978691457755137862590429954190590870746981114 187010981484234361481968063658959746493466152325416284538485964783353847379065799689485531819256130493053439616457189222809 prime_187010981484234361481968063658959746493466152325416284538485964783353847379065799689485531819256130493053439616457189222809 (by decide +kernel)

private theorem case_633_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 633 ∣ p - 1 → 4 * 633 ∣ q - 1 →
      p * q ∣ 2 ^ 633 - 2 ^ ((633 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (18455044087121, 1), (178325724886188112393573476458482965256782477560753, 1), (833133922512264080402167723600665670628391708609729547618954974696349866168680199439507308365995179215712997102668751529856709, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_18455044087121
    · exact prime_178325724886188112393573476458482965256782477560753
    · exact prime_833133922512264080402167723600665670628391708609729547618954974696349866168680199439507308365995179215712997102668751529856709
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_633_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 633 ∣ p - 1 → 4 * 633 ∣ q - 1 →
      p * q ∣ 2 ^ 633 + 2 ^ ((633 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (20699101, 1), (95110361, 1), (2629065686029, 1), (20884355027399074643422296325180908469, 1), (6920400848110359047653995057624941367485834954585997077, 1), (9529808687165728591711663516941143639597873342901420501897104082445189, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_20699101
    · exact prime_95110361
    · exact prime_2629065686029
    · exact prime_20884355027399074643422296325180908469
    · exact prime_6920400848110359047653995057624941367485834954585997077
    · exact prime_9529808687165728591711663516941143639597873342901420501897104082445189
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

private theorem case_643_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 643 ∣ p - 1 → 4 * 643 ∣ q - 1 →
      p * q ∣ 2 ^ 643 + 2 ^ ((643 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(87010881757473495441157, 1), (26300074501301139029607543064193681, 1), (289139207177523205725285870791508089, 1), (4402566526102665951110153162164451383880029, 1), (12529788792076691488407634347736911440882018705955009681769, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_87010881757473495441157
    · exact prime_26300074501301139029607543064193681
    · exact prime_289139207177523205725285870791508089
    · exact prime_4402566526102665951110153162164451383880029
    · exact prime_12529788792076691488407634347736911440882018705955009681769
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_661_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 661 ∣ p - 1 → 4 * 661 ∣ q - 1 →
      p * q ∣ 2 ^ 661 + 2 ^ ((661 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(93405283373, 1), (36371821254913, 1), (3630505918004279563937734204143214226940782355340986228101338167369585747994710613, 1), (775753054701919800163056736292461500069854611912357463014411035995073788653198310524010560273, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_93405283373
    · exact prime_36371821254913
    · exact prime_3630505918004279563937734204143214226940782355340986228101338167369585747994710613
    · exact prime_775753054701919800163056736292461500069854611912357463014411035995073788653198310524010560273
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_669_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 669 ∣ p - 1 → 4 * 669 ∣ q - 1 →
      p * q ∣ 2 ^ 669 + 2 ^ ((669 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (2677, 1), (240841, 1), (95768689, 1), (52016435676012089, 1), (2705981985587527191852752325795076108854553, 1), (21679832418815511599117917211954398023847549127135741161635220605421028131125561630236430850572770638033201097733412607477257, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_2677
    · exact prime_240841
    · exact prime_95768689
    · exact prime_52016435676012089
    · exact prime_2705981985587527191852752325795076108854553
    · exact prime_21679832418815511599117917211954398023847549127135741161635220605421028131125561630236430850572770638033201097733412607477257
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

private theorem case_679_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 679 ∣ p - 1 → 4 * 679 ∣ q - 1 →
      p * q ∣ 2 ^ 679 + 2 ^ ((679 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (3881, 1), (5821, 1), (3555339061, 1), (134409524789, 1), (394563864677, 1), (5240517008024021923951310431754529019208488034669121246819601961895289984669, 1), (774917195585310963394010504066826653683283088054084694751733595871817489868177022176181, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_3881
    · exact prime_5821
    · exact prime_3555339061
    · exact prime_134409524789
    · exact prime_394563864677
    · exact prime_5240517008024021923951310431754529019208488034669121246819601961895289984669
    · exact prime_774917195585310963394010504066826653683283088054084694751733595871817489868177022176181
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

private theorem case_687_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 687 ∣ p - 1 → 4 * 687 ∣ q - 1 →
      p * q ∣ 2 ^ 687 + 2 ^ ((687 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (2749, 1), (5523481, 1), (84948746297, 1), (3678659056693, 1), (6211454306149, 1), (21535805979875847804128272826013997, 1), (184943873651573640272212684651104959859232223437201, 1), (1093977842207201066647336783642021150554589932964578600889000742260301721037, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_2749
    · exact prime_5523481
    · exact prime_84948746297
    · exact prime_3678659056693
    · exact prime_6211454306149
    · exact prime_21535805979875847804128272826013997
    · exact prime_184943873651573640272212684651104959859232223437201
    · exact prime_1093977842207201066647336783642021150554589932964578600889000742260301721037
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

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_633_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_633_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_643_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_661_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_669_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_679_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_687_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3.window
