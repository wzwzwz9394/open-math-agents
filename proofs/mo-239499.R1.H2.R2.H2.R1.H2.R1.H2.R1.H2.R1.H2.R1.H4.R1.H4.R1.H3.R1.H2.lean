import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2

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

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
  norm_num

private theorem prime_37 : Nat.Prime 37 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_101 : Nat.Prime 101 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_151 : Nat.Prime 151 := by
  norm_num

private theorem prime_181 : Nat.Prime 181 := by
  norm_num

private theorem prime_223 : Nat.Prime 223 := by
  norm_num

private theorem prime_331 : Nat.Prime 331 := by
  norm_num

private theorem prime_373 : Nat.Prime 373 := by
  norm_num

private theorem prime_389 : Nat.Prime 389 := by
  norm_num

private theorem prime_463 : Nat.Prime 463 := by
  norm_num

private theorem prime_509 : Nat.Prime 509 := by
  norm_num

private theorem prime_673 : Nat.Prime 673 := by
  norm_num

private theorem prime_733 : Nat.Prime 733 := by
  norm_num

private theorem prime_1117 : Nat.Prime 1117 := by
  norm_num

private theorem prime_1283 : Nat.Prime 1283 := by
  norm_num

private theorem prime_1567 : Nat.Prime 1567 := by
  norm_num

private theorem prime_1597 : Nat.Prime 1597 := by
  norm_num

private theorem prime_1789 : Nat.Prime 1789 := by
  norm_num

private theorem prime_2731 : Nat.Prime 2731 := by
  norm_num

private theorem prime_3037 : Nat.Prime 3037 := by
  norm_num

private theorem prime_3851 : Nat.Prime 3851 := by
  norm_num

private theorem prime_4007 : Nat.Prime 4007 := by
  norm_num

private theorem prime_4027 : Nat.Prime 4027 := by
  norm_num

private theorem prime_4657 : Nat.Prime 4657 := by
  norm_num

private theorem prime_5179 : Nat.Prime 5179 := by
  norm_num

private theorem prime_6481 : Nat.Prime 6481 := by
  norm_num

private theorem prime_6673 : Nat.Prime 6673 := by
  norm_num

private theorem prime_6907 : Nat.Prime 6907 := by
  norm_num

private theorem prime_7321 : Nat.Prime 7321 := by
  norm_num

private theorem prime_8681 : Nat.Prime 8681 := by
  norm_num

private theorem prime_8839 : Nat.Prime 8839 := by
  norm_num

private theorem prime_10601 : Nat.Prime 10601 := by
  apply pocklington_prime 14 10601 2 8 [(53, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_11171 : Nat.Prime 11171 := by
  apply pocklington_prime 14 11171 2 10 [(1117, 1)]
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

private theorem prime_11597 : Nat.Prime 11597 := by
  apply pocklington_prime 14 11597 2 52 [(223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_13381 : Nat.Prime 13381 := by
  apply pocklington_prime 14 13381 2 60 [(223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_223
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

private theorem prime_15667 : Nat.Prime 15667 := by
  apply pocklington_prime 14 15667 2 42 [(373, 1)]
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

private theorem prime_16057 : Nat.Prime 16057 := by
  apply pocklington_prime 14 16057 2 72 [(223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_18223 : Nat.Prime 18223 := by
  apply pocklington_prime 15 18223 2 6 [(3037, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3037
  · decide +kernel
  · decide +kernel

private theorem prime_21751 : Nat.Prime 21751 := by
  apply pocklington_prime 15 21751 2 6 [(5, 3), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_22343 : Nat.Prime 22343 := by
  apply pocklington_prime 15 22343 2 2 [(11171, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11171
  · decide +kernel
  · decide +kernel

private theorem prime_30119 : Nat.Prime 30119 := by
  apply pocklington_prime 15 30119 2 22 [(37, 2)]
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

private theorem prime_31249 : Nat.Prime 31249 := by
  apply pocklington_prime 15 31249 17 63 [(31, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_32057 : Nat.Prime 32057 := by
  apply pocklington_prime 15 32057 2 8 [(4007, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4007
  · decide +kernel
  · decide +kernel

private theorem prime_36161 : Nat.Prime 36161 := by
  apply pocklington_prime 16 36161 3 5 [(113, 1), (2, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_113
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_39821 : Nat.Prime 39821 := by
  apply pocklington_prime 16 39821 2 20 [(181, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_181
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_49477 : Nat.Prime 49477 := by
  apply pocklington_prime 16 49477 3 84 [(31, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_59797 : Nat.Prime 59797 := by
  apply pocklington_prime 16 59797 2 36 [(151, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_151
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_72893 : Nat.Prime 72893 := by
  apply pocklington_prime 17 72893 2 4 [(18223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18223
  · decide +kernel
  · decide +kernel

private theorem prime_85429 : Nat.Prime 85429 := by
  apply pocklington_prime 17 85429 3 28 [(113, 1), (3, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_113
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_90749 : Nat.Prime 90749 := by
  apply pocklington_prime 17 90749 2 196 [(463, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_463
  · decide +kernel
  · decide +kernel

private theorem prime_124297 : Nat.Prime 124297 := by
  apply pocklington_prime 17 124297 2 24 [(5179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5179
  · decide +kernel
  · decide +kernel

private theorem prime_185243 : Nat.Prime 185243 := by
  apply pocklington_prime 18 185243 2 46 [(4027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4027
  · decide +kernel
  · decide +kernel

private theorem prime_348017 : Nat.Prime 348017 := by
  apply pocklington_prime 19 348017 2 16 [(21751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_21751
  · decide +kernel
  · decide +kernel

private theorem prime_454921 : Nat.Prime 454921 := by
  apply pocklington_prime 19 454921 3 120 [(223, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_223
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_536233 : Nat.Prime 536233 := by
  apply pocklington_prime 20 536233 2 24 [(22343, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_22343
  · decide +kernel
  · decide +kernel

private theorem prime_672293 : Nat.Prime 672293 := by
  apply pocklington_prime 20 672293 2 524 [(1283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1283
  · decide +kernel
  · decide +kernel

private theorem prime_755569 : Nat.Prime 755569 := by
  apply pocklington_prime 20 755569 3 176 [(3, 4), (53, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_53
  · decide +kernel
  · decide +kernel

private theorem prime_855739 : Nat.Prime 855739 := by
  apply pocklington_prime 20 855739 2 598 [(53, 1), (3, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_1556671 : Nat.Prime 1556671 := by
  apply pocklington_prime 21 1556671 2 570 [(2731, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2731
  · decide +kernel
  · decide +kernel

private theorem prime_2458949 : Nat.Prime 2458949 := by
  apply pocklington_prime 22 2458949 2 68 [(36161, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36161
  · decide +kernel
  · decide +kernel

private theorem prime_3217399 : Nat.Prime 3217399 := by
  apply pocklington_prime 22 3217399 2 6 [(536233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_536233
  · decide +kernel
  · decide +kernel

private theorem prime_4033759 : Nat.Prime 4033759 := by
  apply pocklington_prime 22 4033759 2 6 [(672293, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_672293
  · decide +kernel
  · decide +kernel

private theorem prime_6530333 : Nat.Prime 6530333 := by
  apply pocklington_prime 23 6530333 3 892 [(7321, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7321
  · decide +kernel
  · decide +kernel

private theorem prime_10516193 : Nat.Prime 10516193 := by
  apply pocklington_prime 24 10516193 2 992 [(10601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_10601
  · decide +kernel
  · decide +kernel

private theorem prime_29817811 : Nat.Prime 29817811 := by
  apply pocklington_prime 25 29817811 2 990 [(30119, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_30119
  · decide +kernel
  · decide +kernel

private theorem prime_42847397 : Nat.Prime 42847397 := by
  apply pocklington_prime 26 42847397 2 1076 [(39821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_39821
  · decide +kernel
  · decide +kernel

private theorem prime_100497979 : Nat.Prime 100497979 := by
  apply pocklington_prime 27 100497979 2 126 [(1567, 1), (509, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1567
    · exact prime_509
  · decide +kernel
  · decide +kernel

private theorem prime_568210697 : Nat.Prime 568210697 := by
  apply pocklington_prime 30 568210697 2 664 [(855739, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_855739
  · decide +kernel
  · decide +kernel

private theorem prime_621009421 : Nat.Prime 621009421 := by
  apply pocklington_prime 30 621009421 2 60 [(6481, 1), (1597, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6481
    · exact prime_1597
  · decide +kernel
  · decide +kernel

private theorem prime_715827883 : Nat.Prime 715827883 := by
  apply pocklington_prime 30 715827883 3 14322 [(331, 1), (151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_331
    · exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_993936553 : Nat.Prime 993936553 := by
  apply pocklington_prime 30 993936553 2 2856 [(348017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_348017
  · decide +kernel
  · decide +kernel

private theorem prime_1352582911 : Nat.Prime 1352582911 := by
  apply pocklington_prime 31 1352582911 2 18270 [(733, 1), (101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_733
    · exact prime_101
  · decide +kernel
  · decide +kernel

private theorem prime_4959325597 : Nat.Prime 4959325597 := by
  apply pocklington_prime 33 4959325597 3 26772 [(185243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_185243
  · decide +kernel
  · decide +kernel

private theorem prime_29818096591 : Nat.Prime 29818096591 := by
  apply pocklington_prime 35 29818096591 2 30 [(993936553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_993936553
  · decide +kernel
  · decide +kernel

private theorem prime_34244569283 : Nat.Prime 34244569283 := by
  apply pocklington_prime 35 34244569283 2 154 [(124297, 1), (1789, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_124297
    · exact prime_1789
  · decide +kernel
  · decide +kernel

private theorem prime_34549741777 : Nat.Prime 34549741777 := by
  apply pocklington_prime 36 34549741777 3 5808 [(8839, 1), (673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_8839
    · exact prime_673
  · decide +kernel
  · decide +kernel

private theorem prime_161414752739 : Nat.Prime 161414752739 := by
  apply pocklington_prime 38 161414752739 2 5206 [(6907, 1), (67, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6907
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_364204675897 : Nat.Prime 364204675897 := by
  apply pocklington_prime 39 364204675897 2 3624 [(100497979, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_100497979
  · decide +kernel
  · decide +kernel

private theorem prime_1291318021913 : Nat.Prime 1291318021913 := by
  apply pocklington_prime 41 1291318021913 2 8 [(161414752739, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_161414752739
  · decide +kernel
  · decide +kernel

private theorem prime_1932686882153 : Nat.Prime 1932686882153 := by
  apply pocklington_prime 41 1932686882153 2 479128 [(4033759, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4033759
  · decide +kernel
  · decide +kernel

private theorem prime_5546165965927 : Nat.Prime 5546165965927 := by
  apply pocklington_prime 43 5546165965927 2 186 [(29818096591, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_29818096591
  · decide +kernel
  · decide +kernel

private theorem prime_17637260034881 : Nat.Prime 17637260034881 := by
  apply pocklington_prime 45 17637260034881 3 31040 [(568210697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_568210697
  · decide +kernel
  · decide +kernel

private theorem prime_22807998834211 : Nat.Prime 22807998834211 := by
  apply pocklington_prime 45 22807998834211 2 46890 [(72893, 1), (6673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_72893
    · exact prime_6673
  · decide +kernel
  · decide +kernel

private theorem prime_54382222333111 : Nat.Prime 54382222333111 := by
  apply pocklington_prime 46 54382222333111 2 18690 [(755569, 1), (3851, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_755569
    · exact prime_3851
  · decide +kernel
  · decide +kernel

private theorem prime_68726411321627 : Nat.Prime 68726411321627 := by
  apply pocklington_prime 46 68726411321627 2 2818 [(1556671, 1), (15667, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1556671
    · exact prime_15667
  · decide +kernel
  · decide +kernel

private theorem prime_309498021695021 : Nat.Prime 309498021695021 := by
  apply pocklington_prime 49 309498021695021 3 228820 [(1352582911, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1352582911
  · decide +kernel
  · decide +kernel

private theorem prime_614232689668333 : Nat.Prime 614232689668333 := by
  apply pocklington_prime 50 614232689668333 2 14335356 [(42847397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_42847397
  · decide +kernel
  · decide +kernel

private theorem prime_2794665231593239 : Nat.Prime 2794665231593239 := by
  apply pocklington_prime 52 2794665231593239 2 1446 [(1932686882153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1932686882153
  · decide +kernel
  · decide +kernel

private theorem prime_8374710608549771 : Nat.Prime 8374710608549771 := by
  apply pocklington_prime 53 8374710608549771 2 1510 [(5546165965927, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5546165965927
  · decide +kernel
  · decide +kernel

private theorem prime_43702375879584619 : Nat.Prime 43702375879584619 := by
  apply pocklington_prime 56 43702375879584619 2 119994 [(364204675897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_364204675897
  · decide +kernel
  · decide +kernel

private theorem prime_323643798056032231 : Nat.Prime 323643798056032231 := by
  apply pocklington_prime 59 323643798056032231 2 521157630 [(621009421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_621009421
  · decide +kernel
  · decide +kernel

private theorem prime_565919061885282241 : Nat.Prime 565919061885282241 := by
  apply pocklington_prime 59 565919061885282241 3 1938240 [(3217399, 1), (90749, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3217399
    · exact prime_90749
  · decide +kernel
  · decide +kernel

private theorem prime_934862153675202827 : Nat.Prime 934862153675202827 := by
  apply pocklington_prime 60 934862153675202827 2 1522 [(614232689668333, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_614232689668333
  · decide +kernel
  · decide +kernel

private theorem prime_4611545283086450689 : Nat.Prime 4611545283086450689 := by
  apply pocklington_prime 62 4611545283086450689 11 98301 [(715827883, 1), (2, 16)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_715827883
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_6912010464887165201 : Nat.Prime 6912010464887165201 := by
  apply pocklington_prime 63 6912010464887165201 3 47008400 [(2458949, 1), (59797, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2458949
    · exact prime_59797
  · decide +kernel
  · decide +kernel

private theorem prime_20873617828595205913 : Nat.Prime 20873617828595205913 := by
  apply pocklington_prime 65 20873617828595205913 3 61917912 [(10516193, 1), (32057, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10516193
    · exact prime_32057
  · decide +kernel
  · decide +kernel

private theorem prime_37118743606021400399 : Nat.Prime 37118743606021400399 := by
  apply pocklington_prime 66 37118743606021400399 2 13282 [(2794665231593239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2794665231593239
  · decide +kernel
  · decide +kernel

private theorem prime_83226215125647675853 : Nat.Prime 83226215125647675853 := by
  apply pocklington_prime 67 83226215125647675853 2 2430347844 [(34244569283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_34244569283
  · decide +kernel
  · decide +kernel

private theorem prime_9987145815077721102361 : Nat.Prime 9987145815077721102361 := by
  apply pocklington_prime 74 9987145815077721102361 2 120 [(83226215125647675853, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_83226215125647675853
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14204362298093165119861 : Nat.Prime 14204362298093165119861 :=
  ECPP.compact_sound 14204362298093165119861 0 720982823056472841404 7477772866356992695312 22807998834211 prime_22807998834211 (by decide +kernel)

private theorem prime_22956667268117433010417 : Nat.Prime 22956667268117433010417 := by
  apply pocklington_prime 75 22956667268117433010417 3 9012136464 [(29817811, 1), (85429, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29817811
    · exact prime_85429
  · decide +kernel
  · decide +kernel

private theorem prime_45165123581794832079829 : Nat.Prime 45165123581794832079829 := by
  apply pocklington_prime 76 45165123581794832079829 3 34975987956 [(1291318021913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1291318021913
  · decide +kernel
  · decide +kernel

private theorem prime_776729668507005203702993 : Nat.Prime 776729668507005203702993 := by
  apply pocklington_prime 80 776729668507005203702993 3 17773168 [(43702375879584619, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_43702375879584619
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15392595233365646100313627 : Nat.Prime 15392595233365646100313627 :=
  ECPP.compact_sound 15392595233365646100313627 0 12007784235333702775526811 14552560802455418054897179 54382222333111 prime_54382222333111 (by decide +kernel)

private theorem prime_139335546032913681584758997 : Nat.Prime 139335546032913681584758997 := by
  apply pocklington_prime 87 139335546032913681584758997 3 2027394466748 [(68726411321627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_68726411321627
  · decide +kernel
  · decide +kernel

private theorem prime_218098884035378979701677747 : Nat.Prime 218098884035378979701677747 := by
  apply pocklington_prime 88 218098884035378979701677747 2 673885566 [(323643798056032231, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_323643798056032231
  · decide +kernel
  · decide +kernel

private theorem prime_2015033931406687824943965043 : Nat.Prime 2015033931406687824943965043 := by
  apply pocklington_prime 91 2015033931406687824943965043 2 240609380502 [(8374710608549771, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8374710608549771
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_224264207570155954903804405153717 : Nat.Prime 224264207570155954903804405153717 :=
  ECPP.compact_sound 224264207570155954903804405153717 0 99462352719637222770861040730362 169400622176783534453193243111858 14204362298093165119861 prime_14204362298093165119861 (by decide +kernel)

private theorem prime_593584273021159974005210624128141 : Nat.Prime 593584273021159974005210624128141 := by
  apply pocklington_prime 109 593584273021159974005210624128141 2 634943099030820 [(934862153675202827, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_934862153675202827
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5150313398606574060240971858429891941 : Nat.Prime 5150313398606574060240971858429891941 :=
  ECPP.compact_sound 5150313398606574060240971858429891941 0 1705773310042260690245636521764112746 2561795675110185107103876129805575778 15392595233365646100313627 prime_15392595233365646100313627 (by decide +kernel)

private theorem prime_48929017473224525832500638535337159263 : Nat.Prime 48929017473224525832500638535337159263 := by
  apply pocklington_prime 126 48929017473224525832500638535337159263 2 1318175474702415938 [(37118743606021400399, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_37118743606021400399
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_165632841376551620115662641201375442257 : Nat.Prime 165632841376551620115662641201375442257 :=
  ECPP.compact_sound 165632841376551620115662641201375442257 0 43735016225472660390221246358308772161 119228408148757020738590681899420456779 2015033931406687824943965043 prime_2015033931406687824943965043 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_931364590752397099581970804062632090659 : Nat.Prime 931364590752397099581970804062632090659 :=
  ECPP.compact_sound 931364590752397099581970804062632090659 0 636432391147497820792791966597325635399 91914898585973516161712630633800178475 593584273021159974005210624128141 prime_593584273021159974005210624128141 (by decide +kernel)

private theorem prime_5862381299536923338095231505472886399937083 : Nat.Prime 5862381299536923338095231505472886399937083 := by
  apply pocklington_prime 143 5862381299536923338095231505472886399937083 2 119814 [(48929017473224525832500638535337159263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_48929017473224525832500638535337159263
  · decide +kernel
  · decide +kernel

private theorem prime_51702155551631062672237346833616345151073829 : Nat.Prime 51702155551631062672237346833616345151073829 := by
  apply pocklington_prime 146 51702155551631062672237346833616345151073829 2 5176869999592442180548 [(9987145815077721102361, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9987145815077721102361
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_460847581785602856447051924793721270428952431 : Nat.Prime 460847581785602856447051924793721270428952431 :=
  ECPP.compact_sound 460847581785602856447051924793721270428952431 0 393302972107416841912561339012145952883549956 252618976902290289101023126156072627821889354 931364590752397099581970804062632090659 prime_931364590752397099581970804062632090659 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_756247187640263110614235640417746677182312113 : Nat.Prime 756247187640263110614235640417746677182312113 :=
  ECPP.compact_sound 756247187640263110614235640417746677182312113 0 111039010487455967117888616822477650217914577 30980090782840906774458106996372242034745285 5862381299536923338095231505472886399937083 prime_5862381299536923338095231505472886399937083 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6806224688762367995527973092394953089412094239 : Nat.Prime 6806224688762367995527973092394953089412094239 :=
  ECPP.compact_sound 6806224688762367995527973092394953089412094239 0 3373648973007273451160491405990711857799396113 474587552380520946544833648799252048398793159 756247187640263110614235640417746677182312113 prime_756247187640263110614235640417746677182312113 (by decide +kernel)

private theorem prime_45911514129848383652946763988251314494153560153 : Nat.Prime 45911514129848383652946763988251314494153560153 := by
  apply pocklington_prime 156 45911514129848383652946763988251314494153560153 2 888 [(51702155551631062672237346833616345151073829, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_51702155551631062672237346833616345151073829
  · decide +kernel
  · decide +kernel

private theorem prime_35715382525959860119962385990456681312026308898799 : Nat.Prime 35715382525959860119962385990456681312026308898799 := by
  apply pocklington_prime 165 35715382525959860119962385990456681312026308898799 2 163757749994567959398234 [(218098884035378979701677747, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_218098884035378979701677747
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5857302112429112140743828947874800685782292362828777 : Nat.Prime 5857302112429112140743828947874800685782292362828777 :=
  ECPP.compact_sound 5857302112429112140743828947874800685782292362828777 1 1140107911119561566150456615744836243762919817971453 4443303046242297103397066976632419195869087771052735 165632841376551620115662641201375442257 prime_165632841376551620115662641201375442257 (by decide +kernel)

private theorem prime_537445076250643975085193984384392140383371896309127353 : Nat.Prime 537445076250643975085193984384392140383371896309127353 := by
  apply pocklington_prime 179 537445076250643975085193984384392140383371896309127353 2 15048 [(35715382525959860119962385990456681312026308898799, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_35715382525959860119962385990456681312026308898799
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_811632028282966596353227075820788917510516517864886233 : Nat.Prime 811632028282966596353227075820788917510516517864886233 :=
  ECPP.compact_sound 811632028282966596353227075820788917510516517864886233 0 182062471440364688671940602943142351372879174216619645 272388937558551899147580879070946098533924650450066738 460847581785602856447051924793721270428952431 prime_460847581785602856447051924793721270428952431 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4408889354417055233714725208989958650958973452691846673 : Nat.Prime 4408889354417055233714725208989958650958973452691846673 :=
  ECPP.compact_sound 4408889354417055233714725208989958650958973452691846673 0 2366283272735258254605138996797169344588341069668603104 462955644086426849892890882832840056631303435918854187 6806224688762367995527973092394953089412094239 prime_6806224688762367995527973092394953089412094239 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_941772177449027224661637281159531489635059476196538528721 : Nat.Prime 941772177449027224661637281159531489635059476196538528721 :=
  ECPP.compact_sound 941772177449027224661637281159531489635059476196538528721 338527371737196293112044328149181602703026748651719777976 646183691812235429205573718291032951737097721643409464398 40865729287516980193663003105325309620569764311345094485 5857302112429112140743828947874800685782292362828777 prime_5857302112429112140743828947874800685782292362828777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1653294441612402956771523553404549681426661611941664176923 : Nat.Prime 1653294441612402956771523553404549681426661611941664176923 :=
  ECPP.compact_sound 1653294441612402956771523553404549681426661611941664176923 0 311732014775626037901919967734727304535536734517778364976 1044083572083734938505229284733144116794580485702842148315 811632028282966596353227075820788917510516517864886233 prime_811632028282966596353227075820788917510516517864886233 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_153894799271194344853238379967183201246208658999545791567495147 : Nat.Prime 153894799271194344853238379967183201246208658999545791567495147 :=
  ECPP.compact_sound 153894799271194344853238379967183201246208658999545791567495147 0 41002450988780497938817849225515859963447903892136380099013224 76633229003753402065613605913098838839699013200811891908169655 45911514129848383652946763988251314494153560153 prime_45911514129848383652946763988251314494153560153 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6056681962747928112182442312236453069302408353711544455231528349 : Nat.Prime 6056681962747928112182442312236453069302408353711544455231528349 :=
  ECPP.compact_sound 6056681962747928112182442312236453069302408353711544455231528349 0 4825677685326685504960388503866094245708734464766225039219388030 3960893744052861431423452785819159409117932353866924511208990298 537445076250643975085193984384392140383371896309127353 prime_537445076250643975085193984384392140383371896309127353 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_706208464866823625847762978542597463702615124802481240296947317973 : Nat.Prime 706208464866823625847762978542597463702615124802481240296947317973 :=
  ECPP.compact_sound 706208464866823625847762978542597463702615124802481240296947317973 0 32610122171826869605038814116266013622284747651124053357244623639 25589833505951813057074853768337134276551282194667765842336644251 4408889354417055233714725208989958650958973452691846673 prime_4408889354417055233714725208989958650958973452691846673 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6132735718154153845487117240351206068078561869420733871051991611596637 : Nat.Prime 6132735718154153845487117240351206068078561869420733871051991611596637 :=
  ECPP.compact_sound 6132735718154153845487117240351206068078561869420733871051991611596637 0 4238859703188764300726967707937869627750240537103139155374243525699950 3173357382073249749633322661379787758473465621835121441657793957625876 6056681962747928112182442312236453069302408353711544455231528349 prime_6056681962747928112182442312236453069302408353711544455231528349 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17014061757517038399883737173492611674876118559042848177800097046063929 : Nat.Prime 17014061757517038399883737173492611674876118559042848177800097046063929 :=
  ECPP.compact_sound 17014061757517038399883737173492611674876118559042848177800097046063929 0 7642456732124124647433632356596305673711886097334663031251417740103209 5214511783689938128245095760829127372352218580208128487149245117733339 153894799271194344853238379967183201246208658999545791567495147 prime_153894799271194344853238379967183201246208658999545791567495147 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22021515444482030387076191394980708604082997676455251917769761407346153103 : Nat.Prime 22021515444482030387076191394980708604082997676455251917769761407346153103 :=
  ECPP.compact_sound 22021515444482030387076191394980708604082997676455251917769761407346153103 0 16565876956517103646243483844610862377251920337304712981232430572863845912 4974600514867204216021549675303207298962744930893780796802954374410112010 1653294441612402956771523553404549681426661611941664176923 prime_1653294441612402956771523553404549681426661611941664176923 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19935137964418108654606176473860864202868968029131336875353159986099123228029 : Nat.Prime 19935137964418108654606176473860864202868968029131336875353159986099123228029 :=
  ECPP.compact_sound 19935137964418108654606176473860864202868968029131336875353159986099123228029 18624481709896005522155767727082581080011740276057061441337861572261310805020 10323259730546835588276072563387400950848532270925277710622676795477008381037 19697038554361253484081323941173771806483641100957705715388911779988097597827 17014061757517038399883737173492611674876118559042848177800097046063929 prime_17014061757517038399883737173492611674876118559042848177800097046063929 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_38973959750275232892907480631641435400966577369212565026860187043164955983042980031813633 : Nat.Prime 38973959750275232892907480631641435400966577369212565026860187043164955983042980031813633 :=
  ECPP.compact_sound 38973959750275232892907480631641435400966577369212565026860187043164955983042980031813633 14160579888096073627208366753059268074121809063541578972646127888089482486153953112544928 5413671743940984750622841372939407513398513733996221698667289140472951268896401675418669 2841841301237201330026297901662842863762897692647389203291877935279424719508187626266282 19935137964418108654606176473860864202868968029131336875353159986099123228029 prime_19935137964418108654606176473860864202868968029131336875353159986099123228029 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_558803901903544970460011145250401431173586694285314714260783064815625501182746403327870591 : Nat.Prime 558803901903544970460011145250401431173586694285314714260783064815625501182746403327870591 :=
  ECPP.compact_sound 558803901903544970460011145250401431173586694285314714260783064815625501182746403327870591 0 290179623280641042311021117980365126795239941914272822725023425221558553585000843846345071 537892643522029042843827149303022444002317223749316440915052828429313300589527044678656527 22021515444482030387076191394980708604082997676455251917769761407346153103 prime_22021515444482030387076191394980708604082997676455251917769761407346153103 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_543296998918836746527130280005081609489474088543555855333166040014203751162410054311762721677 : Nat.Prime 543296998918836746527130280005081609489474088543555855333166040014203751162410054311762721677 :=
  ECPP.compact_sound 543296998918836746527130280005081609489474088543555855333166040014203751162410054311762721677 1 415946215125823419069487892284720262197337507009013909170530499192495622482233729994742419112 257228998958568192707402221654655817995751973884566190325625047912532879482287103760826968080 38973959750275232892907480631641435400966577369212565026860187043164955983042980031813633 prime_38973959750275232892907480631641435400966577369212565026860187043164955983042980031813633 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2479064206066652074403295467663187384100470266022394884859563475693304737033469846763578918102429 : Nat.Prime 2479064206066652074403295467663187384100470266022394884859563475693304737033469846763578918102429 :=
  ECPP.compact_sound 2479064206066652074403295467663187384100470266022394884859563475693304737033469846763578918102429 2479064206066652074403295467663187384100470266022394884859563475693304737033469846763575527007645 1393925396520288405856129535508723591432142398747970406946796383931242221535310735628599652069661 1391539643462635738287944664038105938224448470766067847385243845378652217129428506096358860133680 543296998918836746527130280005081609489474088543555855333166040014203751162410054311762721677 prime_543296998918836746527130280005081609489474088543555855333166040014203751162410054311762721677 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20245116113526744564159666285456262350524562442266065651252509338502325283571824904391364662901001 : Nat.Prime 20245116113526744564159666285456262350524562442266065651252509338502325283571824904391364662901001 :=
  ECPP.compact_sound 20245116113526744564159666285456262350524562442266065651252509338502325283571824904391364662901001 0 1936981788368707675765627916979130187469973961781599880462982859720221113101281538908434715935687 20010900168328371661050911857889842267248375389374203111177541094263246014705835458748928439856090 558803901903544970460011145250401431173586694285314714260783064815625501182746403327870591 prime_558803901903544970460011145250401431173586694285314714260783064815625501182746403327870591 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_80980464454106978256638665141825049402098249769075874996220089267286367135046437859600120800311261 : Nat.Prime 80980464454106978256638665141825049402098249769075874996220089267286367135046437859600120800311261 :=
  ECPP.compact_sound 80980464454106978256638665141825049402098249769075874996220089267286367135046437859600120800311261 23201527970468564821553374228267534515195902788614594285889007890430260440511123672224543006923453 44905704611695220425600398980949113581370130025690678445732518471425502091154084787667987823053703 10342173258156213248789622156440398974248785526932411214723451111230205691184885433740508920610017 20245116113526744564159666285456262350524562442266065651252509338502325283571824904391364662901001 prime_20245116113526744564159666285456262350524562442266065651252509338502325283571824904391364662901001 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4881619532605675132486356430603353479152831818694809405545243196562160943436402069564385806606853234201 : Nat.Prime 4881619532605675132486356430603353479152831818694809405545243196562160943436402069564385806606853234201 :=
  ECPP.compact_sound 4881619532605675132486356430603353479152831818694809405545243196562160943436402069564385806606853234201 4080672198187631738857774690347347650859143189678208901687772112751891473309183873759684613997853019957 2446984746687917643348227292850618206579948764732910773195379839841415653175364560988815222938172657242 287659089058253653306092117590552803181605842018465624940550804423592270117323252187866736569359628740 2479064206066652074403295467663187384100470266022394884859563475693304737033469846763578918102429 prime_2479064206066652074403295467663187384100470266022394884859563475693304737033469846763578918102429 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_908010522781851208693257214230807367243301635268146718003929966333699448878078800302149745013640048637539409 : Nat.Prime 908010522781851208693257214230807367243301635268146718003929966333699448878078800302149745013640048637539409 :=
  ECPP.compact_sound 908010522781851208693257214230807367243301635268146718003929966333699448878078800302149745013640048637539409 765444147234936998886691107916855790787404555642846655513997835866935291648910607088137514886963435236002008 76156621691866982342934501113669060238263699919316725303873216942375402251452978345975580457322811892838232 769260917708480710442143216527038843511249820789085124752818267083922840078258727361003816315609265045824007 4881619532605675132486356430603353479152831818694809405545243196562160943436402069564385806606853234201 prime_4881619532605675132486356430603353479152831818694809405545243196562160943436402069564385806606853234201 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_70003935679884507256557340911992041706235955194154546500197833923651416653825905528986513445711100562016550602457433 : Nat.Prime 70003935679884507256557340911992041706235955194154546500197833923651416653825905528986513445711100562016550602457433 :=
  ECPP.compact_sound 70003935679884507256557340911992041706235955194154546500197833923651416653825905528986513445711100562016550602457433 1 50240738353271553299129846685462411742642814481144919806169940481451322296636188887330960789424904286002715614581238 11822772737842098409521650132591987451811141579520147953132120632604910761618820929035722024564564256606511229867058 908010522781851208693257214230807367243301635268146718003929966333699448878078800302149745013640048637539409 prime_908010522781851208693257214230807367243301635268146718003929966333699448878078800302149745013640048637539409 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_194795956551797495974223966315239725246138534220339015757822653280563481695866070624602532702245325864680886214709181105317439 : Nat.Prime 194795956551797495974223966315239725246138534220339015757822653280563481695866070624602532702245325864680886214709181105317439 :=
  ECPP.compact_sound 194795956551797495974223966315239725246138534220339015757822653280563481695866070624602532702245325864680886214709181105317439 122326228641322069875775459733074118670367184266277490382304665298399060433678294834054538140289342186099920480358269198367023 187783715352587007550735175305329578834294348291214458837853431304816260499914508805547860769210100478745576975575796403595220 136404219555490162125933677833126181929309551951080575790283806895612484307596155512189433713137952709225284542127301087865985 70003935679884507256557340911992041706235955194154546500197833923651416653825905528986513445711100562016550602457433 prime_70003935679884507256557340911992041706235955194154546500197833923651416653825905528986513445711100562016550602457433 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5241824976394806428191640693230309806202893366419245100461150459967911475011421226271413733632120010849570733842704472209322975883459 : Nat.Prime 5241824976394806428191640693230309806202893366419245100461150459967911475011421226271413733632120010849570733842704472209322975883459 :=
  ECPP.compact_sound 5241824976394806428191640693230309806202893366419245100461150459967911475011421226271413733632120010849570733842704472209322975883459 5241824976394806428191640693230309806202893366419245100461150459967911475011421226271413733632120010849570733842702123931367416459459 5083529305179885566736961063537746908493549263886819133224540016163524659752595215211685157157986863623629351528736704614266767674762 2645774886844192702101569026230012308189386596939804613497819507970982719999484205705734590781354490263954330666664451446154503680815 194795956551797495974223966315239725246138534220339015757822653280563481695866070624602532702245325864680886214709181105317439 prime_194795956551797495974223966315239725246138534220339015757822653280563481695866070624602532702245325864680886214709181105317439 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2793892712418431826226144489491755126706142164301457638545793195162822958294474256266562343498886987586417321202938499904164282842318683 : Nat.Prime 2793892712418431826226144489491755126706142164301457638545793195162822958294474256266562343498886987586417321202938499904164282842318683 :=
  ECPP.compact_sound 2793892712418431826226144489491755126706142164301457638545793195162822958294474256266562343498886987586417321202938499904164282842318683 773216678986940616453743339848086570794963252021591954341982140903820649363311916242823320699590357242027092355681638968719873330170434 2426227559031268804005975517536316294148285800571125147402083870564560983314271910524889176822941730184831451290444575611054469975348470 309925111223198509650152019152409465917268079155597003352798593037396122345147148809262856819085814358881165775186631958297720597286320 5241824976394806428191640693230309806202893366419245100461150459967911475011421226271413733632120010849570733842704472209322975883459 prime_5241824976394806428191640693230309806202893366419245100461150459967911475011421226271413733632120010849570733842704472209322975883459 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11175570849673727304904577957967020506824568657205830554183172780651256295383507859448674119228792801287256146329758730705953261869727327 : Nat.Prime 11175570849673727304904577957967020506824568657205830554183172780651256295383507859448674119228792801287256146329758730705953261869727327 :=
  ECPP.compact_sound 11175570849673727304904577957967020506824568657205830554183172780651256295383507859448674119228792801287256146329758730705953261869727327 2529844398126778766316982428130440571183297639936467347884913814671084506020501148706253222120147820062973379935748463115162118802431656 5118796554286261737009030087015528164619072036318441526993629601505052361959350263868481270831871657656990721844600849766022346900272384 994524059300093117400091143280052955264930964662410381075699792335185372434342839878783200355553143564444647512174220541424901477781051 2793892712418431826226144489491755126706142164301457638545793195162822958294474256266562343498886987586417321202938499904164282842318683 prime_2793892712418431826226144489491755126706142164301457638545793195162822958294474256266562343498886987586417321202938499904164282842318683 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5051358024052524741816869237001093269084705033057035410490794096854363863694284916893890822014302851771784531477669930007057524398894399329 : Nat.Prime 5051358024052524741816869237001093269084705033057035410490794096854363863694284916893890822014302851771784531477669930007057524398894399329 :=
  ECPP.compact_sound 5051358024052524741816869237001093269084705033057035410490794096854363863694284916893890822014302851771784531477669930007057524398894399329 634180138041842282812122704862360235969245174410046932371938984048125411263282719260409951967165537761192690373525970839717898193816894092 3345481719251417981423235521871103161268073492662218595076662764594462502287825249703839074249912948963902732977650650840418863854665253119 1564521719026603562204168513118945778410664192507776743743186776581455974998967386503848264280518963753254049308725954421095018444239036633 11175570849673727304904577957967020506824568657205830554183172780651256295383507859448674119228792801287256146329758730705953261869727327 prime_11175570849673727304904577957967020506824568657205830554183172780651256295383507859448674119228792801287256146329758730705953261869727327 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_727395555463563562821629170128157430748197524760213099110674349947028411110053616606059867177020930838153161808069317901399413767291271551883 : Nat.Prime 727395555463563562821629170128157430748197524760213099110674349947028411110053616606059867177020930838153161808069317901399413767291271551883 :=
  ECPP.compact_sound 727395555463563562821629170128157430748197524760213099110674349947028411110053616606059867177020930838153161808069317901399413767291271551883 727395555463563562821629170128157430748197524760213099110674349947028411110053616606059867177020930838153161808069317901399413767291219884008 139956612042579330094071803039718435547860580229251972530228686877426242539343331683984676291489711334950358848977640675149824273453423847415 578135922260912934407778884179558172618847253813767326014672132152263065852289589704310278363769172104574609852638594987801214813961803594536 5051358024052524741816869237001093269084705033057035410490794096854363863694284916893890822014302851771784531477669930007057524398894399329 prime_5051358024052524741816869237001093269084705033057035410490794096854363863694284916893890822014302851771784531477669930007057524398894399329 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6546559999172072065394662531153416876733777722841917891996069149523255538760229854521673683323927586247405573034007430792049349630004149053367 : Nat.Prime 6546559999172072065394662531153416876733777722841917891996069149523255538760229854521673683323927586247405573034007430792049349630004149053367 :=
  ECPP.compact_sound 6546559999172072065394662531153416876733777722841917891996069149523255538760229854521673683323927586247405573034007430792049349630004149053367 0 4245854703078157453764140589530222013106732614285810258817659973980646507939006507665311771549609462055374345158452030287966241473953930738102 5188698653891779044452548301661674745210873632963802263902307942017748697385844262464271218651703094582928996574598777824587821219755606051164 727395555463563562821629170128157430748197524760213099110674349947028411110053616606059867177020930838153161808069317901399413767291271551883 prime_727395555463563562821629170128157430748197524760213099110674349947028411110053616606059867177020930838153161808069317901399413767291271551883 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14851264335025475781489733462723946262178851339476037492640303605732412771661758625322230916040929907473681718055647517503346479473747904009648131970171 : Nat.Prime 14851264335025475781489733462723946262178851339476037492640303605732412771661758625322230916040929907473681718055647517503346479473747904009648131970171 :=
  ECPP.compact_sound 14851264335025475781489733462723946262178851339476037492640303605732412771661758625322230916040929907473681718055647517503346479473747904009648131970171 0 2332201596217883680224736386116554567824347433571118092408823926824652668372548838337706186753163881327085148028456800813684324996159007882024716634957 7455419980040633621978281139209058203516034889390333491055701527888092569101850063046916858988662291503867231038069411619342679122864053108296503930314 6546559999172072065394662531153416876733777722841917891996069149523255538760229854521673683323927586247405573034007430792049349630004149053367 prime_6546559999172072065394662531153416876733777722841917891996069149523255538760229854521673683323927586247405573034007430792049349630004149053367 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_133973255566264817024818885567232719231115417933413334221108178827312095613160863501481310384058539713186139692998410670046274470891400467047178914459053553 : Nat.Prime 133973255566264817024818885567232719231115417933413334221108178827312095613160863501481310384058539713186139692998410670046274470891400467047178914459053553 :=
  ECPP.compact_sound 133973255566264817024818885567232719231115417933413334221108178827312095613160863501481310384058539713186139692998410670046274470891400467047178914459053553 0 61002879962069842758162976568112731959740208169785325810168983850664746398522377392941627514714224771109178198219378293679331905652576376494776949967848944 108362985691030983816157562270419900988966335957466922653695407848352428650593011792769045176395384990673386871770742094456002812182005649479515568536244389 14851264335025475781489733462723946262178851339476037492640303605732412771661758625322230916040929907473681718055647517503346479473747904009648131970171 prime_14851264335025475781489733462723946262178851339476037492640303605732412771661758625322230916040929907473681718055647517503346479473747904009648131970171 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20090981486432700104980981303693489263484207444612992610039715569237680034336874468503145055532960797614475515845428824533076875587756817242715356651251135046147541 : Nat.Prime 20090981486432700104980981303693489263484207444612992610039715569237680034336874468503145055532960797614475515845428824533076875587756817242715356651251135046147541 :=
  ECPP.compact_sound 20090981486432700104980981303693489263484207444612992610039715569237680034336874468503145055532960797614475515845428824533076875587756817242715356651251135046147541 1 18642423752483734533791962887384575682425049886660967768382235328933194049902553788606558617855690133161264561039930960150790944260460716212491387301367972540654312 1489158742200718032150380390901401511634622770644634167002224950180681625926124108149360059578415078771004665611475776919369960781262677125804492857047958636624759 133973255566264817024818885567232719231115417933413334221108178827312095613160863501481310384058539713186139692998410670046274470891400467047178914459053553 prime_133973255566264817024818885567232719231115417933413334221108178827312095613160863501481310384058539713186139692998410670046274470891400467047178914459053553 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_140080935347599525807916753409841603960972249280132785283776683660072114981600309883876907940369300250274478096460638431743278164900263192495947544589850178954583455274090641 : Nat.Prime 140080935347599525807916753409841603960972249280132785283776683660072114981600309883876907940369300250274478096460638431743278164900263192495947544589850178954583455274090641 :=
  ECPP.compact_sound 140080935347599525807916753409841603960972249280132785283776683660072114981600309883876907940369300250274478096460638431743278164900263192495947544589850178954583455274090641 0 53259163925645415675174678253464747877861991583358552484692418632054480502923411752726743778980855151817877307279671245694760916259354627893929858436435276726095295623573177 25602004969721051031460811363304281190985092973734308621308424062205891428542526682732853484289782653343484738499219630485574115627001416446721430146230913335197999147623105 20090981486432700104980981303693489263484207444612992610039715569237680034336874468503145055532960797614475515845428824533076875587756817242715356651251135046147541 prime_20090981486432700104980981303693489263484207444612992610039715569237680034336874468503145055532960797614475515845428824533076875587756817242715356651251135046147541 (by decide +kernel)

private theorem case_651_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 651 ∣ p - 1 → 4 * 651 ∣ q - 1 →
      p * q ∣ 2 ^ 651 - 2 ^ ((651 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (8681, 1), (14449, 1), (31249, 1), (49477, 1), (4611545283086450689, 1), (20873617828595205913, 1), (45165123581794832079829, 1), (776729668507005203702993, 1), (139335546032913681584758997, 1), (706208464866823625847762978542597463702615124802481240296947317973, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_8681
    · exact prime_14449
    · exact prime_31249
    · exact prime_49477
    · exact prime_4611545283086450689
    · exact prime_20873617828595205913
    · exact prime_45165123581794832079829
    · exact prime_776729668507005203702993
    · exact prime_139335546032913681584758997
    · exact prime_706208464866823625847762978542597463702615124802481240296947317973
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

private theorem case_669_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 669 ∣ p - 1 → 4 * 669 ∣ q - 1 →
      p * q ∣ 2 ^ 669 - 2 ^ ((669 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (11597, 1), (13381, 1), (16057, 1), (454921, 1), (6530333, 1), (6912010464887165201, 1), (22956667268117433010417, 1), (5150313398606574060240971858429891941, 1), (80980464454106978256638665141825049402098249769075874996220089267286367135046437859600120800311261, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_11597
    · exact prime_13381
    · exact prime_16057
    · exact prime_454921
    · exact prime_6530333
    · exact prime_6912010464887165201
    · exact prime_22956667268117433010417
    · exact prime_5150313398606574060240971858429891941
    · exact prime_80980464454106978256638665141825049402098249769075874996220089267286367135046437859600120800311261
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

private theorem case_673_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 673 ∣ p - 1 → 4 * 673 ∣ q - 1 →
      p * q ∣ 2 ^ 673 + 2 ^ ((673 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (34549741777, 1), (309498021695021, 1), (565919061885282241, 1), (224264207570155954903804405153717, 1), (941772177449027224661637281159531489635059476196538528721, 1), (6132735718154153845487117240351206068078561869420733871051991611596637, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_34549741777
    · exact prime_309498021695021
    · exact prime_565919061885282241
    · exact prime_224264207570155954903804405153717
    · exact prime_941772177449027224661637281159531489635059476196538528721
    · exact prime_6132735718154153845487117240351206068078561869420733871051991611596637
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

private theorem case_679_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 679 ∣ p - 1 → 4 * 679 ∣ q - 1 →
      p * q ∣ 2 ^ 679 - 2 ^ ((679 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (389, 1), (4657, 1), (4959325597, 1), (17637260034881, 1), (140080935347599525807916753409841603960972249280132785283776683660072114981600309883876907940369300250274478096460638431743278164900263192495947544589850178954583455274090641, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_389
    · exact prime_4657
    · exact prime_4959325597
    · exact prime_17637260034881
    · exact prime_140080935347599525807916753409841603960972249280132785283776683660072114981600309883876907940369300250274478096460638431743278164900263192495947544589850178954583455274090641
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_651_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_669_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_673_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_679_L p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2.window
