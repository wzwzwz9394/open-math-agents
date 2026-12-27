import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Factors from FactorDB and the Cunningham Project. Lean checks each certificate.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4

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

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_139 : Nat.Prime 139 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_1907 : Nat.Prime 1907 := by
  norm_num

private theorem prime_1776421 : Nat.Prime 1776421 := by
  apply pocklington_prime 21 1776421 2 180 [(139, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_21064723 : Nat.Prime 21064723 := by
  apply pocklington_prime 25 21064723 2 42 [(1907, 1), (263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1907
    · exact prime_263
  · decide +kernel
  · decide +kernel

private theorem prime_31975579 : Nat.Prime 31975579 := by
  apply pocklington_prime 25 31975579 2 18 [(1776421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1776421
  · decide +kernel
  · decide +kernel

private theorem prime_17062425631 : Nat.Prime 17062425631 := by
  apply pocklington_prime 34 17062425631 2 810 [(21064723, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_21064723
  · decide +kernel
  · decide +kernel

private theorem prime_2673695194184892295909420759 : Nat.Prime 2673695194184892295909420759 := by
  apply pocklington_prime 92 2673695194184892295909420759 2 4900638942 [(17062425631, 1), (31975579, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17062425631
    · exact prime_31975579
  · decide +kernel
  · decide +kernel

private theorem prime_846724678283231725568735674114139600222231 : Nat.Prime 846724678283231725568735674114139600222231 := by
  apply pocklington_prime 140 846724678283231725568735674114139600222231 2 316687062954970 [(2673695194184892295909420759, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2673695194184892295909420759
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43784043261296502469175067805349893083225468627290743 : Nat.Prime 43784043261296502469175067805349893083225468627290743 := by
  apply pocklington_prime 175 43784043261296502469175067805349893083225468627290743 2 51709893882 [(846724678283231725568735674114139600222231, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_846724678283231725568735674114139600222231
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4278007514931497366755688350172403406828699178557725334333 : Nat.Prime 4278007514931497366755688350172403406828699178557725334333 :=
  ECPP.compact_sound 4278007514931497366755688350172403406828699178557725334333 0 1568681915445256200726503100734992406898660610937937145387 732585894389314732834849800442539551775030012496466454097 43784043261296502469175067805349893083225468627290743 prime_43784043261296502469175067805349893083225468627290743 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9625516908595869075200298787888325236866659874396492917910241 : Nat.Prime 9625516908595869075200298787888325236866659874396492917910241 :=
  ECPP.compact_sound 9625516908595869075200298787888325236866659874396492917910241 7718135437277506508786524436159070607481850137165148323473562 2859291769084248447445711754410307413701011814790202352346065 7711175003510298126399999462109646550565017832024965907267334 4278007514931497366755688350172403406828699178557725334333 prime_4278007514931497366755688350172403406828699178557725334333 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2569918056012015222977079810084151579002051545261989421857329663052348427 : Nat.Prime 2569918056012015222977079810084151579002051545261989421857329663052348427 :=
  ECPP.compact_sound 2569918056012015222977079810084151579002051545261989421857329663052348427 1856346177087578533245031540116633413353287289054349381791477028218802061 956869884539713306415552434726715150568385850474019036626762559258605592 549737229967826969638662095657440194542030750230991587532870025424467865 9625516908595869075200298787888325236866659874396492917910241 prime_9625516908595869075200298787888325236866659874396492917910241 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 : Nat.Prime 3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 :=
  ECPP.compact_sound 3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 2887086309150280441409245582789487805996344363042246703044134456636528969088841796188 3159522756330138184760253251942215580765326415108599138730283516151556150083320669848 2833776058959274326888513956731873572224069347692385950611035462155436865396301037296 2569918056012015222977079810084151579002051545261989421857329663052348427 prime_2569918056012015222977079810084151579002051545261989421857329663052348427 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 : Nat.Prime 23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 :=
  ECPP.compact_sound 23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 23363033782527191878228669097121591670514149234753790985579360909806874919955854173828086423558755 14355194261175399242413636810263380064496130571945298143560214712080326978779359305419196614271598 23192374495213133752620999597253164842836686384429612278124917054765347227426956121973251434680373 3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 prime_3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 : Nat.Prime 5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 :=
  ECPP.compact_sound 5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285360150404209 759931989833169980760110867568879572901123970962246490644356359097937124836041479099036108648143476045222682169357 4006789522171892265975046940888375625416829853976099663328144880454455585345960960863324881001331451449310019661783 23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 prime_23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 : Nat.Prime 148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 :=
  ECPP.compact_sound 148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 125887076817369123625371063629574948370897116733485015293339699473325476608658238391419035291598956227480047228074499631444 4830319310418228977462079525520099743889038573083822939855534702492669504320665503210625964739657588006640154623900199122 26290306856132814894329815093585712212793836863041453753127412055603765267461837369287040303238462185845304361059454290523 5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 prime_5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 : Nat.Prime 31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 :=
  ECPP.compact_sound 31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 23699490658784113616082464183290483742170035684698610561909715522896344444007519195569121882774951826577432321781755303755334997 1916224412313463024369169384722012016654271297463201464450770663466055653964192648473618211817828387306844891071285078175925052 16271854370664592279573571865140259400854858765582919172107502882907838431283942259565306868614429778457932803822451337900588776 148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 prime_148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 : Nat.Prime 171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 :=
  ECPP.compact_sound 171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512424250244 91389060119973471647139864851260235989606065390267446293369213759527973120918412183622122588795532976275929291401013917891982102644568 151122182635929028031786615037239043145343040160355917151516245826853707293145755778473484927030175303145956640533834062384780406799256 31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 prime_31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 : Nat.Prime 684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 :=
  ECPP.compact_sound 684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112040819621084920427483 458776506967392550819610180950050488944955396250667380068805042993834661109777166421303283400844860118027286829529933844929119477681180 77969019247441531433445611481907336416945145661412323557973731164174660661111077813861897319377913716985601585976325778346249667728947 171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 prime_171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 : Nat.Prime 18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 :=
  ECPP.compact_sound 18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 14879980888002797553310923904941851170476445782607821215410124437126057820617458619492985578366645101113505892924986615920298658915845646854767 6832945113695124371649348384318472612952712938228663895792050040675513591861299819177565138376128415328636442153758963138091194062655322846828 10911018610700972853695033191553835039946931536698446770357844842419936226589715483760366489460425331430543198084547220878129921078222010913145 684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 prime_684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 : Nat.Prime 20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 :=
  ECPP.compact_sound 20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 0 8772597075507972246041355892138215270305654270665029044056324578781253284864327957128647501128120282581699033325912240195404098473347702760949623682165 17443383289652410541487564757476367139484038973922461358317710416334556782814016246628882130389462583392457743841296618308618886378489004745636357991985 18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 prime_18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 : Nat.Prime 21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 :=
  ECPP.compact_sound 21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 14405445798586667935279317349720505092806485372744993669613432943274655314163509138571371038531071720929324453773254228860193736489139487440491663857237554418 4270944283200845897826801693154279309244904707461599894902738705738021024213432363024374641088238767288588554047188622382091148026248800052310979661425219141 10079601267458876818707331207163365022455887333105663861704491716720547733799255629307947746337562853201198646715750260258185891349885643962851483968162576011 20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 prime_20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 : Nat.Prime 9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 :=
  ECPP.compact_sound 9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 3891380063439128547104701377430766573843747196786178632503913136099233979445375790042569847968488191923881128728887594067395735730622910195287742067470717931134 2551642932076711675323734611544844329676260108977220614991415673520560985663007391410556236093696996068577688742045302536716403529429225789437823660030630599404 6296258235623915726699485441382768038169486298820173663643994831731156449615554865025230825046137336012851857691765446204146489113469921443247699208761001315967 21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 prime_21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 : Nat.Prime 35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 :=
  ECPP.compact_sound 35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 17797186859032427691487014104425422840587563493068672901933340564770714221694393401798915127593326857240932489175781120817596707771192420091208830089126081457077954094906626 9865789827296523869798663803008504970257081665179518350737276830265245629357418834069873706637852283690307048156502381565505246334905385876930093322556280966670062959415204 17652347808053460286756351661505787605189814069180873256123134985951350674200197165405035868422418781483914790536761469316516643509225773407807468431797032510608637912874419 9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 prime_9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 : Nat.Prime 318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 :=
  ECPP.compact_sound 318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 70583559356104302912323449423442773596210429191985168653790722511137404650826588035021848567395898497543339093046769262000853659346577587073106496455551121150494807479151327 28914496360769806032966154674501502727571046593628345125353157785651030406003403635817812724702142881690203309333325506300362614328687889195067697949755554458139120364853370 264831684114825151933030912753897504965481303025170237163812892337974774335031316620822860461512600450829889122157908581544406438781314773111601699582884747977765258998758329 35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 prime_35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 : Nat.Prime 57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 :=
  ECPP.compact_sound 57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 47827496389960732391080174170246382268175195187390198525731335673736228166879451668633070049579371710571404055041470964696288748605389459057508306440093556457447303664977150205808 34155638119745158225532156491011918020312059402571979164694793223089706287144415408671283153599023131942149611597896840335563410897129464270607391549949012161749169229095218589405 45042187697593790879119687958611759224362416912474178494472759582043507875390118790636272603869377856664503308704920496100691040525698761482630894205138454686103672933248413951526 318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 prime_318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213 : Nat.Prime 6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213 :=
  ECPP.compact_sound 6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213 2247433370283956838471028023934955666578370194719340603095418575319271960506424328241006274512401425977398243258149332664922273047436777118112356451742974018072183979213226227832037818 6532024742994028731974199960544985097346687540895984634971998036242159008752763921898059560159532857652995697128876148462689279092953051319355555495981152677220580970637590657310420397 3547016630113151515349605252142315488303127294185520678089866538478909328567530216020590733835411061280102660025875972220526805077762720513861369285867616333820469297264515907698706795 57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 prime_57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 (by decide +kernel)

private theorem case_613_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 613 ∣ p - 1 → 4 * 613 ∣ q - 1 →
      p * q ∣ 2 ^ 613 - 2 ^ ((613 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel

end Part1

namespace Part3

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_293 : Nat.Prime 293 := by
  norm_num

private theorem prime_353 : Nat.Prime 353 := by
  norm_num

private theorem prime_373 : Nat.Prime 373 := by
  norm_num

private theorem prime_421 : Nat.Prime 421 := by
  norm_num

private theorem prime_491 : Nat.Prime 491 := by
  norm_num

private theorem prime_577 : Nat.Prime 577 := by
  norm_num

private theorem prime_619 : Nat.Prime 619 := by
  norm_num

private theorem prime_761 : Nat.Prime 761 := by
  norm_num

private theorem prime_953 : Nat.Prime 953 := by
  norm_num

private theorem prime_2099 : Nat.Prime 2099 := by
  norm_num

private theorem prime_2389 : Nat.Prime 2389 := by
  norm_num

private theorem prime_4283 : Nat.Prime 4283 := by
  norm_num

private theorem prime_8893 : Nat.Prime 8893 := by
  norm_num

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

private theorem prime_17811854140208745764504519815473296483139342629 : Nat.Prime 17811854140208745764504519815473296483139342629 :=
  ECPP.compact_sound 17811854140208745764504519815473296483139342629 2352859840512 5773149216670358183258700827282939921252443115 6179925065382339649181203519287020868535337246 937466007379407671816014488827669784665944879 prime_937466007379407671816014488827669784665944879 (by decide +kernel)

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
private theorem prime_71977634094661428362161457266790010031437286158084601956666703981 : Nat.Prime 71977634094661428362161457266790010031437286158084601956666703981 :=
  ECPP.compact_sound 71977634094661428362161457266790010031437286158084601956666703981 69180124697233095414361398221420054991022386728203708185132289390 47205683326053369119593559051664369593861181131534290512864681136 2809190732490877373994737565531974387132821519598435254313801479 3099783317448922449231191073328610730812233228867273 prime_3099783317448922449231191073328610730812233228867273 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_260024113264276028461231271844877173274177109625718769269156797613 : Nat.Prime 260024113264276028461231271844877173274177109625718769269156797613 :=
  ECPP.compact_sound 260024113264276028461231271844877173274177109625718769269156797613 0 224581611161553222747590396188288368873061315503774082413391657051 108618525253836714875901790031438169325085160679288838310456839049 7375802040946939868116189534204743957380118406586385971569 prime_7375802040946939868116189534204743957380118406586385971569 (by decide +kernel)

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
private theorem prime_97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 : Nat.Prime 97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 :=
  ECPP.compact_sound 97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 97384525062952056528710320059410040434598110847771664038417089624018548060505083501593281 31899424477931590639581247380609429423391722210302105387494294921748489081194349438584119 23056389042007211634306313985487987483666969571887362783340381622158436145950612538326651 5514712780091889265242926927468667012405618372206231916148125110127187753805519 prime_5514712780091889265242926927468667012405618372206231916148125110127187753805519 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 : Nat.Prime 35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 :=
  ECPP.compact_sound 35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 10030773611696761771672379980494621131539898097577228721069764148281210938252783782888611032 7073101772098695213750056814005166296240883092800474134860450219728716251496126433494513677 26452036909771507372494827462161343243519336140078137360426951031443549009764747192451182361 4836174176677914781314382620759359069389528439899764097918889415913783825243549489 prime_4836174176677914781314382620759359069389528439899764097918889415913783825243549489 (by decide +kernel)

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

end Part3

namespace Part4

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_251 : Nat.Prime 251 := by
  norm_num

private theorem prime_383 : Nat.Prime 383 := by
  norm_num

private theorem prime_613 : Nat.Prime 613 := by
  norm_num

private theorem prime_619 : Nat.Prime 619 := by
  norm_num

private theorem prime_631 : Nat.Prime 631 := by
  norm_num

private theorem prime_733 : Nat.Prime 733 := by
  norm_num

private theorem prime_919 : Nat.Prime 919 := by
  norm_num

private theorem prime_1277 : Nat.Prime 1277 := by
  norm_num

private theorem prime_1549 : Nat.Prime 1549 := by
  norm_num

private theorem prime_1669 : Nat.Prime 1669 := by
  norm_num

private theorem prime_1747 : Nat.Prime 1747 := by
  norm_num

private theorem prime_2477 : Nat.Prime 2477 := by
  norm_num

private theorem prime_2833 : Nat.Prime 2833 := by
  norm_num

private theorem prime_6661 : Nat.Prime 6661 := by
  norm_num

private theorem prime_7487 : Nat.Prime 7487 := by
  norm_num

private theorem prime_17471 : Nat.Prime 17471 := by
  apply pocklington_prime 15 17471 2 10 [(1747, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1747
  · decide +kernel
  · decide +kernel

private theorem prime_45329 : Nat.Prime 45329 := by
  apply pocklington_prime 16 45329 2 16 [(2833, 1)]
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

private theorem prime_47189 : Nat.Prime 47189 := by
  apply pocklington_prime 16 47189 2 188 [(251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_251
  · decide +kernel
  · decide +kernel

private theorem prime_103993 : Nat.Prime 103993 := by
  apply pocklington_prime 17 103993 2 168 [(619, 1)]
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

private theorem prime_141233 : Nat.Prime 141233 := by
  apply pocklington_prime 18 141233 3 91 [(97, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_97
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_284741 : Nat.Prime 284741 := by
  apply pocklington_prime 19 284741 2 460 [(619, 1)]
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

private theorem prime_315593 : Nat.Prime 315593 := by
  apply pocklington_prime 19 315593 2 8 [(383, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_383
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_328121 : Nat.Prime 328121 := by
  apply pocklington_prime 19 328121 2 520 [(631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_631
  · decide +kernel
  · decide +kernel

private theorem prime_446951 : Nat.Prime 446951 := by
  apply pocklington_prime 19 446951 2 350 [(1277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1277
  · decide +kernel
  · decide +kernel

private theorem prime_631187 : Nat.Prime 631187 := by
  apply pocklington_prime 20 631187 2 2 [(315593, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_315593
  · decide +kernel
  · decide +kernel

private theorem prime_651193 : Nat.Prime 651193 := by
  apply pocklington_prime 20 651193 3 24 [(631, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_631
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_893903 : Nat.Prime 893903 := by
  apply pocklington_prime 20 893903 2 2 [(446951, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_446951
  · decide +kernel
  · decide +kernel

private theorem prime_1251329 : Nat.Prime 1251329 := by
  apply pocklington_prime 21 1251329 3 611 [(2, 11)]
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

private theorem prime_1518709 : Nat.Prime 1518709 := by
  apply pocklington_prime 21 1518709 2 228 [(6661, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6661
  · decide +kernel
  · decide +kernel

private theorem prime_5240951 : Nat.Prime 5240951 := by
  apply pocklington_prime 23 5240951 2 286 [(733, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_733
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_17458241 : Nat.Prime 17458241 := by
  apply pocklington_prime 25 17458241 3 320 [(613, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_613
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_607235609 : Nat.Prime 607235609 := by
  apply pocklington_prime 30 607235609 2 4088 [(1669, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1669
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_763895533 : Nat.Prime 763895533 := by
  apply pocklington_prime 30 763895533 2 16188 [(47189, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_47189
  · decide +kernel
  · decide +kernel

private theorem prime_1745639881 : Nat.Prime 1745639881 := by
  apply pocklington_prime 31 1745639881 2 12360 [(141233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_141233
  · decide +kernel
  · decide +kernel

private theorem prime_17593685741 : Nat.Prime 17593685741 := by
  apply pocklington_prime 35 17593685741 2 14060 [(1251329, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1251329
  · decide +kernel
  · decide +kernel

private theorem prime_143142470243 : Nat.Prime 143142470243 := by
  apply pocklington_prime 38 143142470243 2 82 [(1745639881, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1745639881
  · decide +kernel
  · decide +kernel

private theorem prime_618590811011 : Nat.Prime 618590811011 := by
  apply pocklington_prime 40 618590811011 2 8810 [(45329, 1), (1549, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_45329
    · exact prime_1549
  · decide +kernel
  · decide +kernel

private theorem prime_1237181622023 : Nat.Prime 1237181622023 := by
  apply pocklington_prime 41 1237181622023 2 2 [(618590811011, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_618590811011
  · decide +kernel
  · decide +kernel

private theorem prime_2003994583403 : Nat.Prime 2003994583403 := by
  apply pocklington_prime 41 2003994583403 2 14 [(143142470243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_143142470243
  · decide +kernel
  · decide +kernel

private theorem prime_5601953783117 : Nat.Prime 5601953783117 := by
  apply pocklington_prime 43 5601953783117 2 508 [(631187, 1), (17471, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_631187
    · exact prime_17471
  · decide +kernel
  · decide +kernel

private theorem prime_7423089732139 : Nat.Prime 7423089732139 := by
  apply pocklington_prime 43 7423089732139 2 6 [(1237181622023, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1237181622023
  · decide +kernel
  · decide +kernel

private theorem prime_64917013069133 : Nat.Prime 64917013069133 := by
  apply pocklington_prime 46 64917013069133 2 351764 [(157, 2), (7487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_7487
  · decide +kernel
  · decide +kernel

private theorem prime_9918043278133553 : Nat.Prime 9918043278133553 := by
  apply pocklington_prime 54 9918043278133553 2 12073136 [(893903, 1), (919, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_893903
    · exact prime_919
  · decide +kernel
  · decide +kernel

private theorem prime_12649211642278187 : Nat.Prime 12649211642278187 := by
  apply pocklington_prime 54 12649211642278187 2 2258 [(5601953783117, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5601953783117
  · decide +kernel
  · decide +kernel

private theorem prime_18201416023204829 : Nat.Prime 18201416023204829 := by
  apply pocklington_prime 55 18201416023204829 3 2452 [(7423089732139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7423089732139
  · decide +kernel
  · decide +kernel

private theorem prime_277671279398657939 : Nat.Prime 277671279398657939 := by
  apply pocklington_prime 58 277671279398657939 2 363493786 [(763895533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_763895533
  · decide +kernel
  · decide +kernel

private theorem prime_1130854367664296861 : Nat.Prime 1130854367664296861 := by
  apply pocklington_prime 60 1130854367664296861 2 17420 [(64917013069133, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_64917013069133
  · decide +kernel
  · decide +kernel

private theorem prime_13883563969932896951 : Nat.Prime 13883563969932896951 := by
  apply pocklington_prime 64 13883563969932896951 2 50 [(277671279398657939, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_277671279398657939
  · decide +kernel
  · decide +kernel

private theorem prime_944082349955436992669 : Nat.Prime 944082349955436992669 := by
  apply pocklington_prime 70 944082349955436992669 2 68 [(13883563969932896951, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13883563969932896951
  · decide +kernel
  · decide +kernel

private theorem prime_1888164699910873985339 : Nat.Prime 1888164699910873985339 := by
  apply pocklington_prime 71 1888164699910873985339 2 2 [(944082349955436992669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_944082349955436992669
  · decide +kernel
  · decide +kernel

private theorem prime_22061405182131487143329 : Nat.Prime 22061405182131487143329 := by
  apply pocklington_prime 75 22061405182131487143329 3 11008714976 [(2003994583403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2003994583403
  · decide +kernel
  · decide +kernel

private theorem prime_52574875485906530523839 : Nat.Prime 52574875485906530523839 := by
  apply pocklington_prime 76 52574875485906530523839 2 57009398 [(607235609, 1), (1518709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_607235609
    · exact prime_1518709
  · decide +kernel
  · decide +kernel

private theorem prime_1102609612271103591049519 : Nat.Prime 1102609612271103591049519 := by
  apply pocklington_prime 80 1102609612271103591049519 2 11957898 [(17593685741, 1), (5240951, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17593685741
    · exact prime_5240951
  · decide +kernel
  · decide +kernel

private theorem prime_3514735575983823378579684829 : Nat.Prime 3514735575983823378579684829 := by
  apply pocklington_prime 92 3514735575983823378579684829 3 66852 [(52574875485906530523839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_52574875485906530523839
  · decide +kernel
  · decide +kernel

private theorem prime_26075875493768154586109097631 : Nat.Prime 26075875493768154586109097631 := by
  apply pocklington_prime 95 26075875493768154586109097631 2 13810170 [(1888164699910873985339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1888164699910873985339
  · decide +kernel
  · decide +kernel

private theorem prime_63095057790153977730058936543 : Nat.Prime 63095057790153977730058936543 := by
  apply pocklington_prime 96 63095057790153977730058936543 2 55794149622 [(1130854367664296861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1130854367664296861
  · decide +kernel
  · decide +kernel

private theorem prime_324109557879556474691230572769 : Nat.Prime 324109557879556474691230572769 := by
  apply pocklington_prime 99 324109557879556474691230572769 2 25622905762464 [(12649211642278187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12649211642278187
  · decide +kernel
  · decide +kernel

private theorem prime_478378432621123177908381690793 : Nat.Prime 478378432621123177908381690793 := by
  apply pocklington_prime 99 478378432621123177908381690793 2 48233146317864 [(9918043278133553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9918043278133553
  · decide +kernel
  · decide +kernel

private theorem prime_15259726204085277941412517827110059 : Nat.Prime 15259726204085277941412517827110059 := by
  apply pocklington_prime 114 15259726204085277941412517827110059 2 47082 [(324109557879556474691230572769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_324109557879556474691230572769
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8934625191464590236848250329432415281 : Nat.Prime 8934625191464590236848250329432415281 :=
  ECPP.compact_sound 8934625191464590236848250329432415281 1914418424769964358950855950938070932 7020276724978936704124072790071873775 2467800271478538862277616092142757688 478378432621123177908381690793 prime_478378432621123177908381690793 (by decide +kernel)

private theorem prime_15611941650451428178747476398487086923 : Nat.Prime 15611941650451428178747476398487086923 := by
  apply pocklington_prime 124 15611941650451428178747476398487086923 2 247435254 [(63095057790153977730058936543, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_63095057790153977730058936543
  · decide +kernel
  · decide +kernel

private theorem prime_23976607462796037392994465734063240923 : Nat.Prime 23976607462796037392994465734063240923 := by
  apply pocklington_prime 125 23976607462796037392994465734063240923 2 919493862 [(26075875493768154586109097631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_26075875493768154586109097631
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9077114249849226866961086634987051454347721 : Nat.Prime 9077114249849226866961086634987051454347721 :=
  ECPP.compact_sound 9077114249849226866961086634987051454347721 0 5583257548621048246109285972703849626260896 1320311468753190539967506262220918222635069 1102609612271103591049519 prime_1102609612271103591049519 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_378335509339194578390873024416804837578005227 : Nat.Prime 378335509339194578390873024416804837578005227 :=
  ECPP.compact_sound 378335509339194578390873024416804837578005227 0 9539348141851956922324591180609299372647083 348468110917157885230596596463667964030995748 15259726204085277941412517827110059 prime_15259726204085277941412517827110059 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9478762725119130693420244224963028166940828757909 : Nat.Prime 9478762725119130693420244224963028166940828757909 :=
  ECPP.compact_sound 9478762725119130693420244224963028166940828757909 0 9119977743807510556691261073571220705822669247410 1486628825366954436605922120443405671112591848233 15611941650451428178747476398487086923 prime_15611941650451428178747476398487086923 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1903080269967211861769654524260131317757992079210269 : Nat.Prime 1903080269967211861769654524260131317757992079210269 :=
  ECPP.compact_sound 1903080269967211861769654524260131317757992079210269 873049451839314018824195255800509312616467370137993 1172246874737099992013392619413000758784252177657067 1493825571593036758439222389622171397886156659508052 9077114249849226866961086634987051454347721 prime_9077114249849226866961086634987051454347721 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5146968159739687966527192489855797859822579298700173 : Nat.Prime 5146968159739687966527192489855797859822579298700173 :=
  ECPP.compact_sound 5146968159739687966527192489855797859822579298700173 0 1477202963160310346171964216609873482708348137646066 1061529344200722628870980225100799874390249672430329 9478762725119130693420244224963028166940828757909 prime_9478762725119130693420244224963028166940828757909 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20243600651080765008240780023580526984749037837072577 : Nat.Prime 20243600651080765008240780023580526984749037837072577 :=
  ECPP.compact_sound 20243600651080765008240780023580526984749037837072577 1 11092348230927265631616266041397006986495448448732472 14731716924012336418078703096193739219226805591916510 8934625191464590236848250329432415281 prime_8934625191464590236848250329432415281 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3724672582751643097721782364063541271745392513530851257 : Nat.Prime 3724672582751643097721782364063541271745392513530851257 :=
  ECPP.compact_sound 3724672582751643097721782364063541271745392513530851257 0 2025827558904465538849969414941107028621108857894193856 441551179341544768285370787629997282643855949517613262 23976607462796037392994465734063240923 prime_23976607462796037392994465734063240923 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17373523880209118260267246322289604570093722329026516309 : Nat.Prime 17373523880209118260267246322289604570093722329026516309 :=
  ECPP.compact_sound 17373523880209118260267246322289604570093722329026516309 17373523880209118260267246322289604570093719976166675797 7502904501285533686918562405723568261958857263403485682 14411371098735005610622775555380767669931583789090046554 378335509339194578390873024416804837578005227 prime_378335509339194578390873024416804837578005227 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29515169749275755382015057274509405444270210392356518611 : Nat.Prime 29515169749275755382015057274509405444270210392356518611 :=
  ECPP.compact_sound 29515169749275755382015057274509405444270210392356518611 29515169749275755382015057274509405444270210392205990611 391795735309156068944350685256545166062036297720854226 17682044035289867533755801364391134094781764478038893659 20243600651080765008240780023580526984749037837072577 prime_20243600651080765008240780023580526984749037837072577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_95852443957438559841752189408254267161471275651599198057 : Nat.Prime 95852443957438559841752189408254267161471275651599198057 :=
  ECPP.compact_sound 95852443957438559841752189408254267161471275651599198057 0 17010750624529802156655694201568526740028196790854851542 77201408495389612585944479530415883912248604462374172795 1903080269967211861769654524260131317757992079210269 prime_1903080269967211861769654524260131317757992079210269 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3067278206638033914936070060979964425377932183065846430361 : Nat.Prime 3067278206638033914936070060979964425377932183065846430361 :=
  ECPP.compact_sound 3067278206638033914936070060979964425377932183065846430361 1 566788881489629588698521879277794896419425012644476828118 1075868182669637400810495255575355575879191515821819425273 95852443957438559841752189408254267161471275651599198057 prime_95852443957438559841752189408254267161471275651599198057 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23316450368025285791738357599244217344774950871225789430449 : Nat.Prime 23316450368025285791738357599244217344774950871225789430449 :=
  ECPP.compact_sound 23316450368025285791738357599244217344774950871225789430449 21827458270337583720763714202038541034331698352088688979708 10387871253390976972536001953950239586598862309764948850402 15260416993312031609545489114233646467399651840196288775014 3724672582751643097721782364063541271745392513530851257 prime_3724672582751643097721782364063541271745392513530851257 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11028681024075960179492243144447818610618031733896965547782587 : Nat.Prime 11028681024075960179492243144447818610618031733896965547782587 :=
  ECPP.compact_sound 11028681024075960179492243144447818610618031733896965547782587 459644648325383990625945783721789861290863595981280118043068 2966935431679055695597911657993225996737520893202562760523381 5877974113898087939515677779732171539368134984197504304206544 23316450368025285791738357599244217344774950871225789430449 prime_23316450368025285791738357599244217344774950871225789430449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_163494662167258458320615844550899145631598373489879170728087167577 : Nat.Prime 163494662167258458320615844550899145631598373489879170728087167577 :=
  ECPP.compact_sound 163494662167258458320615844550899145631598373489879170728087167577 122072751932996992896484509007373038477769208543603519204864129304 32406003798397876121887993393067798787210093776432940119873148445 90437485534823598619201710650478480586049769206058126318719078013 29515169749275755382015057274509405444270210392356518611 prime_29515169749275755382015057274509405444270210392356518611 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1365692599892350224986703960820118463358370505289190964191363182879 : Nat.Prime 1365692599892350224986703960820118463358370505289190964191363182879 :=
  ECPP.compact_sound 1365692599892350224986703960820118463358370505289190964191363182879 0 1177828092885333574493170225575221567703074295072583297344401598257 1066064914751004134621178534597581194685894339859567838904914370706 11028681024075960179492243144447818610618031733896965547782587 prime_11028681024075960179492243144447818610618031733896965547782587 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_897598530066714904370876645025860711224363813208358168060198012721981 : Nat.Prime 897598530066714904370876645025860711224363813208358168060198012721981 :=
  ECPP.compact_sound 897598530066714904370876645025860711224363813208358168060198012721981 0 773468233952454708907022948674688393748282755753445206025632110959161 443464455468443724256723204363698567576242168878829389699544009985455 17373523880209118260267246322289604570093722329026516309 prime_17373523880209118260267246322289604570093722329026516309 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3631543436059144876217519139164571934954374482004613570702005111328561 : Nat.Prime 3631543436059144876217519139164571934954374482004613570702005111328561 :=
  ECPP.compact_sound 3631543436059144876217519139164571934954374482004613570702005111328561 2222193620573627885980345267172022287582308198657237533327038954226056 3139523114269840338423395986665135267861191877944411931996414167294418 2920058322057960057371338267073107751897527724453950054257168361075213 163494662167258458320615844550899145631598373489879170728087167577 prime_163494662167258458320615844550899145631598373489879170728087167577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_381479375278353834357622574135990803170190059914445259531378960535574059 : Nat.Prime 381479375278353834357622574135990803170190059914445259531378960535574059 :=
  ECPP.compact_sound 381479375278353834357622574135990803170190059914445259531378960535574059 381479375278353834357622574135990803170190059914445259531376607675733547 13313427936488182238571566766806697079311861894937834630318879331241256 261666477788380381978514368401203601713751698855101449973063756763974211 897598530066714904370876645025860711224363813208358168060198012721981 prime_897598530066714904370876645025860711224363813208358168060198012721981 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4908446698813895082426512599215274325713864466991618161000251960389325609 : Nat.Prime 4908446698813895082426512599215274325713864466991618161000251960389325609 :=
  ECPP.compact_sound 4908446698813895082426512599215274325713864466991618161000251960389325609 0 4669219123249704747836260705456088130110139181079390743028056974415822653 3643711215823495121747309323456256628409675749261849622463977658834676353 1365692599892350224986703960820118463358370505289190964191363182879 prime_1365692599892350224986703960820118463358370505289190964191363182879 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_34906395507400500550202793965649865436071825686485540467516730211795271433 : Nat.Prime 34906395507400500550202793965649865436071825686485540467516730211795271433 :=
  ECPP.compact_sound 34906395507400500550202793965649865436071825686485540467516730211795271433 9989545966480288540712298648322593325057143885448724631118383430521002731 30699711079074439247194299983855567094182702515982032573493402219110821765 1124314258077469717872907210685494636673444979021879751472951415430194136 3631543436059144876217519139164571934954374482004613570702005111328561 prime_3631543436059144876217519139164571934954374482004613570702005111328561 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_490844669881389508242651259921527432586127648433610150011316906368960242117 : Nat.Prime 490844669881389508242651259921527432586127648433610150011316906368960242117 :=
  ECPP.compact_sound 490844669881389508242651259921527432586127648433610150011316906368960242117 1 312892756011763260825694063849681117212473081358893178505983535827393417970 461300096760795609564005354830140743177280578560000765554845856556260666744 4908446698813895082426512599215274325713864466991618161000251960389325609 prime_4908446698813895082426512599215274325713864466991618161000251960389325609 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_197290947407827629109746191493853039444999666829264226937986805166714517850459 : Nat.Prime 197290947407827629109746191493853039444999666829264226937986805166714517850459 :=
  ECPP.compact_sound 197290947407827629109746191493853039444999666829264226937986805166714517850459 197290947407827629109746191493853039444999666829264226937986805166711126755675 162189808157963138727859113259750455407660903057940833752944536699691887004302 106119418917386480044439453859871272937620244783885151323279543045080770208132 34906395507400500550202793965649865436071825686485540467516730211795271433 prime_34906395507400500550202793965649865436071825686485540467516730211795271433 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9890668962429638681502404656237532262526779202262705131169713260789051631187228777 : Nat.Prime 9890668962429638681502404656237532262526779202262705131169713260789051631187228777 :=
  ECPP.compact_sound 9890668962429638681502404656237532262526779202262705131169713260789051631187228777 7984493418805291532012689743072847733728695942761315011538954638482649599980609663 6278706480974567277975608281271661365142339291165401328776199706060225504412681889 1286584542795466335430522265664709532089930989752478329702700921905029254217679109 381479375278353834357622574135990803170190059914445259531378960535574059 prime_381479375278353834357622574135990803170190059914445259531378960535574059 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 : Nat.Prime 68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 :=
  ECPP.compact_sound 68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 68694756285353822225106470268833371140482709231957853693276492573215346530701235080078 19284747360623522941581966037399321766701428513428820441345951120014930670297551678744 6564225428737941969176911640545258364198485883962945747520793280795223365134790021163 197290947407827629109746191493853039444999666829264226937986805166714517850459 prime_197290947407827629109746191493853039444999666829264226937986805166714517850459 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877 : Nat.Prime 2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877 :=
  ECPP.compact_sound 2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877 1 2312357205074837209291754354705747738363926922052017213750555933967047253922148444790113 2452264205049157909602281587086819136221717496442367587426180296830433378784762031176154 490844669881389508242651259921527432586127648433610150011316906368960242117 prime_490844669881389508242651259921527432586127648433610150011316906368960242117 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 : Nat.Prime 178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 :=
  ECPP.compact_sound 178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 165715442341868776037837567110430884121685141505398266448984739795637819635177947081406289 14869825650007580616390170749939817331885307987243108074356580453506528190812589060451226 138386625246394519753442091956453268069489054437567044499899119857967261855728751895353078 9890668962429638681502404656237532262526779202262705131169713260789051631187228777 prime_9890668962429638681502404656237532262526779202262705131169713260789051631187228777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 : Nat.Prime 2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 :=
  ECPP.compact_sound 2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 2886024154494684929749503523537229903849810329921245040511733569538863900774321953249999113907 842267423471003078170121414952798116151421988416160200346208164798347426162398571046680635654 1524532556716236183386168615518381883389119306070103553247961005992781833537032956091280463061 178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 prime_178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 : Nat.Prime 183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 :=
  ECPP.compact_sound 183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 183679101630624738368176831001038311809441368383363885987237735273752848259300614473287140739723 172042836418045136972086959036999537442998252571961686503850029617552075843035873510033431820982 173484697504993759411248614271089811392912824925010495856603259798469434499314158274120743856455 68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 prime_68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 : Nat.Prime 3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 :=
  ECPP.compact_sound 3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 3224715217682341712472536485590360885661737926788939249575743012641371494237640711697618065756357534 1880840124417715794172836776201607847076117229100439134246572582150068396037377010353799846826835765 701561249187111326801094410661586999732074570055062998937753435658546467149715245325551881667351384 2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 prime_2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 : Nat.Prime 4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 :=
  ECPP.compact_sound 4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 0 682988538661646049489017682337068192071571368159185915944142003710481118490999186737289710063190087897 3586926001905342615082740852361506324126624486383075233398443030403588369029643431580204222691149299633 3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 prime_3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 : Nat.Prime 26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 :=
  ECPP.compact_sound 26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 3391094784 10225174008817967227633368554534599611204732916452816129917683688322526927214015449509864236994843035731 22053000850779153857649643038243777904886239219673329984031364365610760043940416829582076563396656303039 183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 prime_183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 : Nat.Prime 53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 :=
  ECPP.compact_sound 53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 16497193927173012530954311019461572441529107385413866516207975775014093036247964181723353750699469966804 16381912374003480091211044424460313728112907855599765883897728549458126600234521182684848747033569896564 45905306826843995826299345666665069789557498783808415224389207560485572191226849659416906028788228186255 26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 prime_26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 : Nat.Prime 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 :=
  ECPP.compact_sound 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509678215883252310474317 4833687404846739721280859295375827823351527636519145283794335978675803532075709167169119980346491575385995 41486267400731987387445783931824105670992288361523799235128624236485826890972106554899764733492679504508695 53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 prime_53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 : Nat.Prime 79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 :=
  ECPP.compact_sound 79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452513335968 30616271210619147403830310231219117778988974363339897984763624558753217699106650951695908274440441714414564766633 31352279064390280775722990942754732463108559742125672584506293253913088098824112284225521550489308563690305124347 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 prime_56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 : Nat.Prime 65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 :=
  ECPP.compact_sound 65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 0 41281948428875078279564641792140357873729677196531017589867873972449596138153047118861932839146563435140951318907510 6294637900143853146346966465668753155834974984771576621073464883417301557505715220802150700955090512733096997549911 4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 prime_4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 : Nat.Prime 17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 :=
  ECPP.compact_sound 17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 1 8887503379330364787716625047958545851501680601115094094772957737138670847059084465447233533423792649573545106532309199836433 6479360384494498635672606117515395920864148615872625511259550018012808591644340671444126168306975479865089660321501343366466 65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 prime_65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 : Nat.Prime 912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 :=
  ECPP.compact_sound 912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 596881363827338970378045593827550468316186331487725447618739569599518099975169248114801860497064216458245943110178959376350631 134498711448215904340616358633220766421597608500895215163235373088466626750546769393898752214355275436002386731630535529695418 613084690002408713134913810546817554707162746804979420103756332570680534299761203753360618368673603007064361509983610718238453 17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 prime_17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073 : Nat.Prime 1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073 :=
  ECPP.compact_sound 1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073 0 504246846947400230696862800982567349989891160672819705672692239018169898000792567093665773618023395649943178047946552683707573 1608077134963826086760550290784537170223975049428147435860249699175867568635251666290102614978975600857395429523417699484345735 79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 prime_79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 : Nat.Prime 361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 :=
  ECPP.compact_sound 361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583104876296730492302565277 235275185235262093455772379536993295304536510727851391507429297720859365189980037226233047245643552284474334053880446184480169253268 18863637452018240545735532348905496719616527100971018997236661100049742655219697893301566952418113933956771156637346849638071684966 912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 prime_912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 : Nat.Prime 5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 :=
  ECPP.compact_sound 5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791469562168 1247537570958445077004641692223878097413154151659185497521115361091952230573618184527085542934179759399313912895498145285010428019248 3786028758955985754727173336234325041494210998184195480064822931876129869826316506070744932850198642898573435351400122732939449243083 361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 prime_361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541 : Nat.Prime 4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541 :=
  ECPP.compact_sound 4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541 1172226672631674076827690438492090820044733889452679372273701590349779277486572293017374645184711318262945891104423033859342768166720975158 3049476947155698860459495702302031936134167498918093351632069941749607371702743834943963488717343734170821793321578563084956986451668943737 371983765140771049934988000109344446754579771421029356335388898907211126570371110725676320949049213628460422716497433701310001298611028116 5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 prime_5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 (by decide +kernel)

private theorem case_613_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 613 ∣ p - 1 → 4 * 613 ∣ q - 1 →
      p * q ∣ 2 ^ 613 + 2 ^ ((613 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(17458241, 1), (18201416023204829, 1), (22061405182131487143329, 1), (4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_17458241
    · exact prime_18201416023204829
    · exact prime_22061405182131487143329
    · exact prime_4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_619_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 619 ∣ p - 1 → 4 * 619 ∣ q - 1 →
      p * q ∣ 2 ^ 619 + 2 ^ ((619 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(2477, 1), (103993, 1), (284741, 1), (3514735575983823378579684829, 1), (3067278206638033914936070060979964425377932183065846430361, 1), (2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2477
    · exact prime_103993
    · exact prime_284741
    · exact prime_3514735575983823378579684829
    · exact prime_3067278206638033914936070060979964425377932183065846430361
    · exact prime_2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_631_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 631 ∣ p - 1 → 4 * 631 ∣ q - 1 →
      p * q ∣ 2 ^ 631 + 2 ^ ((631 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (328121, 1), (651193, 1), (5146968159739687966527192489855797859822579298700173, 1), (1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_328121
    · exact prime_651193
    · exact prime_5146968159739687966527192489855797859822579298700173
    · exact prime_1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

end Part4

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part1.case_613_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part4.case_613_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part3.case_619_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part4.case_619_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part3.case_631_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact Part4.case_631_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4.window
