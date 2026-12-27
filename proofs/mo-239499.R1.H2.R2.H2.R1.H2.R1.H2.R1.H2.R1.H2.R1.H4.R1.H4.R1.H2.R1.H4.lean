import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4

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

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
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

private theorem prime_367 : Nat.Prime 367 := by
  norm_num

private theorem prime_383 : Nat.Prime 383 := by
  norm_num

private theorem prime_607 : Nat.Prime 607 := by
  norm_num

private theorem prime_613 : Nat.Prime 613 := by
  norm_num

private theorem prime_619 : Nat.Prime 619 := by
  norm_num

private theorem prime_631 : Nat.Prime 631 := by
  norm_num

private theorem prime_661 : Nat.Prime 661 := by
  norm_num

private theorem prime_683 : Nat.Prime 683 := by
  norm_num

private theorem prime_733 : Nat.Prime 733 := by
  norm_num

private theorem prime_919 : Nat.Prime 919 := by
  norm_num

private theorem prime_953 : Nat.Prime 953 := by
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

private theorem prime_8941 : Nat.Prime 8941 := by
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
private theorem prime_125700223182136014015004060153767821 : Nat.Prime 125700223182136014015004060153767821 :=
  ECPP.compact_sound 125700223182136014015004060153767821 1 49975292500326811761918985250811015 122997113994213141469796934565202281 74972134207564643096321 prime_74972134207564643096321 (by decide +kernel)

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
private theorem prime_2280045643161707961300003580011036179865373 : Nat.Prime 2280045643161707961300003580011036179865373 :=
  ECPP.compact_sound 2280045643161707961300003580011036179865373 0 1038731938837397126723339637344340073915859 522416163059995987238529879309810900900424 12261301833398564613112983301 prime_12261301833398564613112983301 (by decide +kernel)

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
private theorem prime_676192011120191789829720548357749284707368349 : Nat.Prime 676192011120191789829720548357749284707368349 :=
  ECPP.compact_sound 676192011120191789829720548357749284707368349 672485281816437748343077835372792601409371602 362441103346172655617374042772070283136584403 261169003588372189577049430055013532664318374 125700223182136014015004060153767821 prime_125700223182136014015004060153767821 (by decide +kernel)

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
private theorem prime_3318664361596237890633278866044662502588513448137458402509 : Nat.Prime 3318664361596237890633278866044662502588513448137458402509 :=
  ECPP.compact_sound 3318664361596237890633278866044662502588513448137458402509 2545694849895330689544727481480442946616805165475881334260 3166738449212710647525860729635832636900636119557648211668 941898684631704497062049994082797094557636079081348262874 676192011120191789829720548357749284707368349 prime_676192011120191789829720548357749284707368349 (by decide +kernel)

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
private theorem prime_907893227888614243878335664896711243531119585004299646853951295338001 : Nat.Prime 907893227888614243878335664896711243531119585004299646853951295338001 :=
  ECPP.compact_sound 907893227888614243878335664896711243531119585004299646853951295338001 907893227888614243878335664896711243531119585004299646853951243670126 301371538065092876198834457139285307306208186391428160130930162722155 817544964398134609076629290135714568112250099834433864170779242583321 3318664361596237890633278866044662502588513448137458402509 prime_3318664361596237890633278866044662502588513448137458402509 (by decide +kernel)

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
private theorem prime_255374049568256702368313473998868749585207618860762420180955556932606007909974473377 : Nat.Prime 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 :=
  ECPP.compact_sound 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 1 75604503708339561269291323778678105559896718712020477756565073747787423449349424953 27712361970189500313481511033728307455426436565786956624426005626754756915447907787 907893227888614243878335664896711243531119585004299646853951295338001 prime_907893227888614243878335664896711243531119585004299646853951295338001 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 : Nat.Prime 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 :=
  ECPP.compact_sound 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 0 1584278748867392613738374290027779127350537535719110763593367249445210155919735578451 756068233476599025765926838006701564217086910107995992089492480202037339031684317890 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 prime_255374049568256702368313473998868749585207618860762420180955556932606007909974473377 (by decide +kernel)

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
private theorem prime_35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 : Nat.Prime 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 :=
  ECPP.compact_sound 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 0 25877141435541281966167401197909398592547431515984183507256627424938354452405592384601853 23839202312659919460545899370116325546386824385261014929705713902764094050717872365737719 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 prime_2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 (by decide +kernel)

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
private theorem prime_17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 : Nat.Prime 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 :=
  ECPP.compact_sound 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 0 1576050629112062041242256926168712768006426750852086185071558744671400097935561229404217608304034895423 13330129395249426462193106484746371899234768562137408811304280041686327465447446558076353901277681952640 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 prime_35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 (by decide +kernel)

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
private theorem prime_1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 : Nat.Prime 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 :=
  ECPP.compact_sound 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 0 443509321438130213882586286458345124746809210011444880831024831946471492482675824293206330474210179949524 1578354981531318386723752371744245139341835327345880681462633917259464495047889612156404612775136108217189 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 prime_17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 : Nat.Prime 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 :=
  ECPP.compact_sound 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509678215883252310474317 4833687404846739721280859295375827823351527636519145283794335978675803532075709167169119980346491575385995 41486267400731987387445783931824105670992288361523799235128624236485826890972106554899764733492679504508695 53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 prime_53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 (by decide +kernel)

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

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_607_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_613_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_619_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_631_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4.window
