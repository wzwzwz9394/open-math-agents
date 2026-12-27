import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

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

private theorem prime_11 : Nat.Prime 11 := by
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

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_151 : Nat.Prime 151 := by
  norm_num

private theorem prime_181 : Nat.Prime 181 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_223 : Nat.Prime 223 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_277 : Nat.Prime 277 := by
  norm_num

private theorem prime_317 : Nat.Prime 317 := by
  norm_num

private theorem prime_463 : Nat.Prime 463 := by
  norm_num

private theorem prime_593 : Nat.Prime 593 := by
  norm_num

private theorem prime_607 : Nat.Prime 607 := by
  norm_num

private theorem prime_757 : Nat.Prime 757 := by
  norm_num

private theorem prime_769 : Nat.Prime 769 := by
  norm_num

private theorem prime_773 : Nat.Prime 773 := by
  norm_num

private theorem prime_1033 : Nat.Prime 1033 := by
  norm_num

private theorem prime_1061 : Nat.Prime 1061 := by
  norm_num

private theorem prime_1123 : Nat.Prime 1123 := by
  norm_num

private theorem prime_1151 : Nat.Prime 1151 := by
  norm_num

private theorem prime_1187 : Nat.Prime 1187 := by
  norm_num

private theorem prime_1429 : Nat.Prime 1429 := by
  norm_num

private theorem prime_1987 : Nat.Prime 1987 := by
  norm_num

private theorem prime_2753 : Nat.Prime 2753 := by
  norm_num

private theorem prime_3253 : Nat.Prime 3253 := by
  norm_num

private theorem prime_3691 : Nat.Prime 3691 := by
  norm_num

private theorem prime_5197 : Nat.Prime 5197 := by
  norm_num

private theorem prime_5647 : Nat.Prime 5647 := by
  norm_num

private theorem prime_5659 : Nat.Prime 5659 := by
  norm_num

private theorem prime_5669 : Nat.Prime 5669 := by
  norm_num

private theorem prime_5693 : Nat.Prime 5693 := by
  norm_num

private theorem prime_6217 : Nat.Prime 6217 := by
  norm_num

private theorem prime_7433 : Nat.Prime 7433 := by
  norm_num

private theorem prime_11779 : Nat.Prime 11779 := by
  apply pocklington_prime 14 11779 2 78 [(151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_11923 : Nat.Prime 11923 := by
  apply pocklington_prime 14 11923 2 6 [(1987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1987
  · decide +kernel
  · decide +kernel

private theorem prime_12113 : Nat.Prime 12113 := by
  apply pocklington_prime 14 12113 2 16 [(757, 1)]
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

private theorem prime_15541 : Nat.Prime 15541 := by
  apply pocklington_prime 14 15541 2 60 [(37, 1), (7, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_16519 : Nat.Prime 16519 := by
  apply pocklington_prime 15 16519 2 6 [(2753, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2753
  · decide +kernel
  · decide +kernel

private theorem prime_16529 : Nat.Prime 16529 := by
  apply pocklington_prime 15 16529 2 16 [(1033, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1033
  · decide +kernel
  · decide +kernel

private theorem prime_50929 : Nat.Prime 50929 := by
  apply pocklington_prime 16 50929 2 48 [(1061, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1061
  · decide +kernel
  · decide +kernel

private theorem prime_51521 : Nat.Prime 51521 := by
  apply pocklington_prime 16 51521 3 35 [(2, 6), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_63647 : Nat.Prime 63647 := by
  apply pocklington_prime 16 63647 2 242 [(263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_263
  · decide +kernel
  · decide +kernel

private theorem prime_73877 : Nat.Prime 73877 := by
  apply pocklington_prime 17 73877 2 44 [(73, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_73
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_98057 : Nat.Prime 98057 := by
  apply pocklington_prime 17 98057 2 56 [(103, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_103
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_101863 : Nat.Prime 101863 := by
  apply pocklington_prime 17 101863 2 18 [(5659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5659
  · decide +kernel
  · decide +kernel

private theorem prime_104639 : Nat.Prime 104639 := by
  apply pocklington_prime 17 104639 2 226 [(463, 1)]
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

private theorem prime_114547 : Nat.Prime 114547 := by
  apply pocklington_prime 17 114547 2 102 [(1123, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1123
  · decide +kernel
  · decide +kernel

private theorem prime_132233 : Nat.Prime 132233 := by
  apply pocklington_prime 18 132233 2 8 [(16529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16529
  · decide +kernel
  · decide +kernel

private theorem prime_135721 : Nat.Prime 135721 := by
  apply pocklington_prime 18 135721 3 360 [(29, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_150893 : Nat.Prime 150893 := by
  apply pocklington_prime 18 150893 2 28 [(317, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_317
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_167861 : Nat.Prime 167861 := by
  apply pocklington_prime 18 167861 3 140 [(109, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_109
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_182821 : Nat.Prime 182821 := by
  apply pocklington_prime 18 182821 2 60 [(277, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_277
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_228901 : Nat.Prime 228901 := by
  apply pocklington_prime 18 228901 3 84 [(109, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_109
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_302663 : Nat.Prime 302663 := by
  apply pocklington_prime 19 302663 2 82 [(3691, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3691
  · decide +kernel
  · decide +kernel

private theorem prime_416459 : Nat.Prime 416459 := by
  apply pocklington_prime 19 416459 2 14 [(197, 1), (151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_197
    · exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_561277 : Nat.Prime 561277 := by
  apply pocklington_prime 20 561277 2 108 [(5197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5197
  · decide +kernel
  · decide +kernel

private theorem prime_824531 : Nat.Prime 824531 := by
  apply pocklington_prime 20 824531 2 70 [(11779, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11779
  · decide +kernel
  · decide +kernel

private theorem prime_832919 : Nat.Prime 832919 := by
  apply pocklington_prime 20 832919 2 2 [(416459, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_416459
  · decide +kernel
  · decide +kernel

private theorem prime_1359223 : Nat.Prime 1359223 := by
  apply pocklington_prime 21 1359223 2 114 [(11923, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11923
  · decide +kernel
  · decide +kernel

private theorem prime_3017291 : Nat.Prime 3017291 := by
  apply pocklington_prime 22 3017291 2 530 [(5693, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5693
  · decide +kernel
  · decide +kernel

private theorem prime_6034583 : Nat.Prime 6034583 := by
  apply pocklington_prime 23 6034583 2 2 [(3017291, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3017291
  · decide +kernel
  · decide +kernel

private theorem prime_6872821 : Nat.Prime 6872821 := by
  apply pocklington_prime 23 6872821 2 60 [(114547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_114547
  · decide +kernel
  · decide +kernel

private theorem prime_28229969 : Nat.Prime 28229969 := by
  apply pocklington_prime 25 28229969 2 208 [(135721, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_135721
  · decide +kernel
  · decide +kernel

private theorem prime_32575469 : Nat.Prime 32575469 := by
  apply pocklington_prime 25 32575469 2 1972 [(16519, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16519
  · decide +kernel
  · decide +kernel

private theorem prime_41752433 : Nat.Prime 41752433 := by
  apply pocklington_prime 26 41752433 2 656 [(63647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_63647
  · decide +kernel
  · decide +kernel

private theorem prime_51432877 : Nat.Prime 51432877 := by
  apply pocklington_prime 26 51432877 2 396 [(5647, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5647
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_56459939 : Nat.Prime 56459939 := by
  apply pocklington_prime 26 56459939 2 2 [(28229969, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_28229969
  · decide +kernel
  · decide +kernel

private theorem prime_89585357 : Nat.Prime 89585357 := by
  apply pocklington_prime 27 89585357 3 3052 [(197, 1), (149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_197
    · exact prime_149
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

private theorem prime_286936789 : Nat.Prime 286936789 := by
  apply pocklington_prime 29 286936789 2 348 [(824531, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_824531
  · decide +kernel
  · decide +kernel

private theorem prime_666184021 : Nat.Prime 666184021 := by
  apply pocklington_prime 30 666184021 3 6540 [(101863, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_101863
  · decide +kernel
  · decide +kernel

private theorem prime_865975447 : Nat.Prime 865975447 := by
  apply pocklington_prime 30 865975447 2 126 [(6872821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6872821
  · decide +kernel
  · decide +kernel

private theorem prime_1508116661 : Nat.Prime 1508116661 := by
  apply pocklington_prime 31 1508116661 3 15380 [(98057, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_98057
  · decide +kernel
  · decide +kernel

private theorem prime_2491586893 : Nat.Prime 2491586893 := by
  apply pocklington_prime 32 2491586893 2 16892 [(607, 1), (3, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_607
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_19360714147 : Nat.Prime 19360714147 := by
  apply pocklington_prime 35 19360714147 2 3162 [(89, 2), (773, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_89
    · exact prime_773
  · decide +kernel
  · decide +kernel

private theorem prime_19839734921 : Nat.Prime 19839734921 := by
  apply pocklington_prime 35 19839734921 2 108520 [(182821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_182821
  · decide +kernel
  · decide +kernel

private theorem prime_46531191151 : Nat.Prime 46531191151 := by
  apply pocklington_prime 36 46531191151 2 4050 [(51521, 1), (223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_51521
    · exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_379456562071 : Nat.Prime 379456562071 := by
  apply pocklington_prime 39 379456562071 2 9630 [(12113, 1), (3253, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_12113
    · exact prime_3253
  · decide +kernel
  · decide +kernel

private theorem prime_542188617809 : Nat.Prime 542188617809 := by
  apply pocklington_prime 39 542188617809 2 398896 [(1359223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1359223
  · decide +kernel
  · decide +kernel

private theorem prime_728725553653 : Nat.Prime 728725553653 := by
  apply pocklington_prime 40 728725553653 3 823308 [(1151, 1), (769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1151
    · exact prime_769
  · decide +kernel
  · decide +kernel

private theorem prime_1833003177463 : Nat.Prime 1833003177463 := by
  apply pocklington_prime 41 1833003177463 2 1854 [(832919, 1), (1187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_832919
    · exact prime_1187
  · decide +kernel
  · decide +kernel

private theorem prime_2504074354183 : Nat.Prime 2504074354183 := by
  apply pocklington_prime 42 2504074354183 2 414954 [(6034583, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6034583
  · decide +kernel
  · decide +kernel

private theorem prime_4746181497403 : Nat.Prime 4746181497403 := by
  apply pocklington_prime 43 4746181497403 2 102 [(46531191151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_46531191151
  · decide +kernel
  · decide +kernel

private theorem prime_10998019064779 : Nat.Prime 10998019064779 := by
  apply pocklington_prime 44 10998019064779 2 6 [(1833003177463, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1833003177463
  · decide +kernel
  · decide +kernel

private theorem prime_16265658534271 : Nat.Prime 16265658534271 := by
  apply pocklington_prime 44 16265658534271 2 30 [(542188617809, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_542188617809
  · decide +kernel
  · decide +kernel

private theorem prime_74323515777853 : Nat.Prime 74323515777853 := by
  apply pocklington_prime 47 74323515777853 3 198132 [(7433, 1), (463, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_7433
    · exact prime_463
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_82324334351173 : Nat.Prime 82324334351173 := by
  apply pocklington_prime 47 82324334351173 2 2527188 [(32575469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_32575469
  · decide +kernel
  · decide +kernel

private theorem prime_473233849808107 : Nat.Prime 473233849808107 := by
  apply pocklington_prime 49 473233849808107 2 11334282 [(41752433, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_41752433
  · decide +kernel
  · decide +kernel

private theorem prime_3457622042749267 : Nat.Prime 3457622042749267 := by
  apply pocklington_prime 52 3457622042749267 2 42 [(82324334351173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_82324334351173
  · decide +kernel
  · decide +kernel

private theorem prime_10279410594502393 : Nat.Prime 10279410594502393 := by
  apply pocklington_prime 54 10279410594502393 2 258552 [(51432877, 1), (773, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_51432877
    · exact prime_773
  · decide +kernel
  · decide +kernel

private theorem prime_87636691058748361 : Nat.Prime 87636691058748361 := by
  apply pocklington_prime 57 87636691058748361 2 1034760 [(561277, 1), (150893, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_561277
    · exact prime_150893
  · decide +kernel
  · decide +kernel

private theorem prime_88056613134598763 : Nat.Prime 88056613134598763 := by
  apply pocklington_prime 57 88056613134598763 2 4154 [(286936789, 1), (73877, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_286936789
    · exact prime_73877
  · decide +kernel
  · decide +kernel

private theorem prime_164522764718646319 : Nat.Prime 164522764718646319 := by
  apply pocklington_prime 58 164522764718646319 2 30872178 [(104639, 1), (50929, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_104639
    · exact prime_50929
  · decide +kernel
  · decide +kernel

private theorem prime_1746518852140345553 : Nat.Prime 1746518852140345553 := by
  apply pocklington_prime 61 1746518852140345553 3 367984 [(4746181497403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4746181497403
  · decide +kernel
  · decide +kernel

private theorem prime_12881559310478536633 : Nat.Prime 12881559310478536633 := by
  apply pocklington_prime 64 12881559310478536633 2 665345256 [(19360714147, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_19360714147
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_32606290416784655491 : Nat.Prime 32606290416784655491 :=
  ECPP.compact_sound 32606290416784655491 0 28715558569263735597 462204137036601997 10279410594502393 prime_10279410594502393 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_154564653203257252573 : Nat.Prime 154564653203257252573 :=
  ECPP.compact_sound 154564653203257252573 0 88939646768377872926 725965616783525146 10998019064779 prime_10998019064779 (by decide +kernel)

private theorem prime_171857646012809566969 : Nat.Prime 171857646012809566969 := by
  apply pocklington_prime 68 171857646012809566969 3 49704 [(3457622042749267, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3457622042749267
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_432421438022769243199 : Nat.Prime 432421438022769243199 :=
  ECPP.compact_sound 432421438022769243199 0 145398076675932763981 146090772787273521939 379456562071 prime_379456562071 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1100497745952322969051 : Nat.Prime 1100497745952322969051 :=
  ECPP.compact_sound 1100497745952322969051 0 658448344493719013264 901047479843185938236 473233849808107 prime_473233849808107 (by decide +kernel)

private theorem prime_1193769557014682568929 : Nat.Prime 1193769557014682568929 := by
  apply pocklington_prime 71 1193769557014682568929 3 24416 [(865975447, 1), (56459939, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_865975447
    · exact prime_56459939
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1239071737761486013969 : Nat.Prime 1239071737761486013969 :=
  ECPP.compact_sound 1239071737761486013969 0 536830754102879230470 618786999704326696269 16265658534271 prime_16265658534271 (by decide +kernel)

private theorem prime_1453030298001690873541 : Nat.Prime 1453030298001690873541 := by
  apply pocklington_prime 71 1453030298001690873541 3 241980 [(19839734921, 1), (302663, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19839734921
    · exact prime_302663
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8959936499566872627263 : Nat.Prime 8959936499566872627263 :=
  ECPP.compact_sound 8959936499566872627263 8959936499566820959388 1397682894404154465382 3425742241693697613040 88056613134598763 prime_88056613134598763 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_422553252206612539808311 : Nat.Prime 422553252206612539808311 :=
  ECPP.compact_sound 422553252206612539808311 0 339255974836448482300181 334205222294850200485262 2504074354183 prime_2504074354183 (by decide +kernel)

private theorem prime_487854440461236965376721 : Nat.Prime 487854440461236965376721 := by
  apply pocklington_prime 79 487854440461236965376721 3 1480724880 [(2491586893, 1), (132233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2491586893
    · exact prime_132233
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1314714684674768151156301 : Nat.Prime 1314714684674768151156301 :=
  ECPP.compact_sound 1314714684674768151156301 0 392885493144021396699000 978530808650797544694829 87636691058748361 prime_87636691058748361 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12536890421216538245598739 : Nat.Prime 12536890421216538245598739 :=
  ECPP.compact_sound 12536890421216538245598739 0 4125319563235096263149506 6457059570836632044070747 32606290416784655491 prime_32606290416784655491 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_94769307771083706129261793 : Nat.Prime 94769307771083706129261793 :=
  ECPP.compact_sound 94769307771083706129261793 0 35556247411495531977393301 59604557403266947461086629 154564653203257252573 prime_154564653203257252573 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_516020104382469049607915029 : Nat.Prime 516020104382469049607915029 :=
  ECPP.compact_sound 516020104382469049607915029 0 80705678258768417559134720 64343066840399887227098486 12881559310478536633 prime_12881559310478536633 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_60432701306791338796225956019 : Nat.Prime 60432701306791338796225956019 :=
  ECPP.compact_sound 60432701306791338796225956019 0 43704838759739122806994996441 238955333259632483092559405 1100497745952322969051 prime_1100497745952322969051 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_183839360901200987850756802861 : Nat.Prime 183839360901200987850756802861 :=
  ECPP.compact_sound 183839360901200987850756802861 0 146455299945240380883002044754 91902527346357115173760624250 164522764718646319 prime_164522764718646319 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_188293013878865273594354123357 : Nat.Prime 188293013878865273594354123357 :=
  ECPP.compact_sound 188293013878865273594354123357 1 88971064127839995142823958011 108162189348760024539219991973 1239071737761486013969 prime_1239071737761486013969 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_268794731996442046818667485691 : Nat.Prime 268794731996442046818667485691 :=
  ECPP.compact_sound 268794731996442046818667485691 0 52972395508104348725516485840 95458121889131129373824036941 1314714684674768151156301 prime_1314714684674768151156301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_470251954292856228701855993141 : Nat.Prime 470251954292856228701855993141 :=
  ECPP.compact_sound 470251954292856228701855993141 2352859840512 57161449350052368698949511808 291606498956531431741862640265 8959936499566872627263 prime_8959936499566872627263 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8824289323257648265114912928869 : Nat.Prime 8824289323257648265114912928869 :=
  ECPP.compact_sound 8824289323257648265114912928869 0 8550158507642541192884327591913 5625573875155463777758811968187 183839360901200987850756802861 prime_183839360901200987850756802861 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_195624812985828179260097456993177 : Nat.Prime 195624812985828179260097456993177 :=
  ECPP.compact_sound 195624812985828179260097456993177 1 165057835385418636542407457486523 114498557285087695481988372759956 470251954292856228701855993141 prime_470251954292856228701855993141 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_722470879944315760736719678375579 : Nat.Prime 722470879944315760736719678375579 :=
  ECPP.compact_sound 722470879944315760736719678375579 0 662409697561154128907377991547539 78026625828160263496787676517365 94769307771083706129261793 prime_94769307771083706129261793 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35265398569372677342564932404322077 : Nat.Prime 35265398569372677342564932404322077 :=
  ECPP.compact_sound 35265398569372677342564932404322077 12920335656603557958683758201991156 31400382804232207507897521121585232 27761934754092438254108745213747379 188293013878865273594354123357 prime_188293013878865273594354123357 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1142133006307895890168532857162894879 : Nat.Prime 1142133006307895890168532857162894879 :=
  ECPP.compact_sound 1142133006307895890168532857162894879 0 377036413265790911436566881005977316 954767049494672483799826520265605148 432421438022769243199 prime_432421438022769243199 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26949677948560956418555434041273937193 : Nat.Prime 26949677948560956418555434041273937193 :=
  ECPP.compact_sound 26949677948560956418555434041273937193 0 11252931397200292148904050644780808425 5642176859448859880130608837721242707 12536890421216538245598739 prime_12536890421216538245598739 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_47739475833138463185874912900102538119 : Nat.Prime 47739475833138463185874912900102538119 :=
  ECPP.compact_sound 47739475833138463185874912900102538119 47739475833138463185874912900050870244 7013382247766249635722921817555580173 25390715208955636152448736418392534906 8824289323257648265114912928869 prime_8824289323257648265114912928869 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_247497968036203152934613922142360815517 : Nat.Prime 247497968036203152934613922142360815517 :=
  ECPP.compact_sound 247497968036203152934613922142360815517 0 119801145811451261309738956465875859070 124886074521299397470011532546683879279 422553252206612539808311 prime_422553252206612539808311 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37758371473604749016833337633563530782873 : Nat.Prime 37758371473604749016833337633563530782873 :=
  ECPP.compact_sound 37758371473604749016833337633563530782873 1 26922680539032645025550310211851001285706 33471209576279645722094039004102026415161 195624812985828179260097456993177 prime_195624812985828179260097456993177 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_113989442561553241422827915493631573904731 : Nat.Prime 113989442561553241422827915493631573904731 :=
  ECPP.compact_sound 113989442561553241422827915493631573904731 0 58327883283200877632426675084505376041314 9687268162840956270721169754967720507507 1142133006307895890168532857162894879 prime_1142133006307895890168532857162894879 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_265642859539876599440647060458251800451977 : Nat.Prime 265642859539876599440647060458251800451977 :=
  ECPP.compact_sound 265642859539876599440647060458251800451977 0 111996306666494951351007116835506900076775 16454243056043552216560946053135779551692 268794731996442046818667485691 prime_268794731996442046818667485691 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_98188101456485291323199458517110675006762003 : Nat.Prime 98188101456485291323199458517110675006762003 :=
  ECPP.compact_sound 98188101456485291323199458517110675006762003 0 42376418981891028144702970188263120802713846 5155381604259177966217137210282444686104671 60432701306791338796225956019 prime_60432701306791338796225956019 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_396341291786520620427206695101600603729570289 : Nat.Prime 396341291786520620427206695101600603729570289 :=
  ECPP.compact_sound 396341291786520620427206695101600603729570289 0 331609368826044379204686053458530399249230510 359230128569937755062050123514279868831604884 113989442561553241422827915493631573904731 prime_113989442561553241422827915493631573904731 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14136716056133612992432926407422717057399959367 : Nat.Prime 14136716056133612992432926407422717057399959367 :=
  ECPP.compact_sound 14136716056133612992432926407422717057399959367 0 11182691224022614769350763228477760348621275008 673511917286767410661562941018676330788149589 265642859539876599440647060458251800451977 prime_265642859539876599440647060458251800451977 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24893127938427271896716478052048454094786468799 : Nat.Prime 24893127938427271896716478052048454094786468799 :=
  ECPP.compact_sound 24893127938427271896716478052048454094786468799 0 21633932686122863615030837634019918324938030914 2232490348905378724023626439086740325168489628 722470879944315760736719678375579 prime_722470879944315760736719678375579 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_827560617250255055452006401922175500127061388021 : Nat.Prime 827560617250255055452006401922175500127061388021 :=
  ECPP.compact_sound 827560617250255055452006401922175500127061388021 827560617250255055452006401922175500127061388020 130821941585338636168219432806221990425548034253 664400133322970967481869049567982394292774995889 396341291786520620427206695101600603729570289 prime_396341291786520620427206695101600603729570289 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1069692455409646738616719384847906698451459105671 : Nat.Prime 1069692455409646738616719384847906698451459105671 :=
  ECPP.compact_sound 1069692455409646738616719384847906698451459105671 0 653755284701587322058720292430939696686734094083 282066275884478261316650926329352023102825986212 516020104382469049607915029 prime_516020104382469049607915029 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1940641409388116742372878923109376063216648399517 : Nat.Prime 1940641409388116742372878923109376063216648399517 :=
  ECPP.compact_sound 1940641409388116742372878923109376063216648399517 0 631758835211289536584822608178333186706006806162 375366692180624016399478760549126532833930011944 47739475833138463185874912900102538119 prime_47739475833138463185874912900102538119 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_41920027448311525874070561418457293427450592182509 : Nat.Prime 41920027448311525874070561418457293427450592182509 :=
  ECPP.compact_sound 41920027448311525874070561418457293427450592182509 0 3691232794583564273143563094906347207246517983524 36496352039283732134417684974727781180621352118419 24893127938427271896716478052048454094786468799 prime_24893127938427271896716478052048454094786468799 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_58023940775396337496088317549973016234295004562061 : Nat.Prime 58023940775396337496088317549973016234295004562061 :=
  ECPP.compact_sound 58023940775396337496088317549973016234295004562061 42934658546199630888561886235879776882944791496634 46802057528249292130715128406231103277862467924742 21902122371139402477328405076294996718288807255051 37758371473604749016833337633563530782873 prime_37758371473604749016833337633563530782873 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_69642758412954430944427580978792632988373155904037 : Nat.Prime 69642758412954430944427580978792632988373155904037 :=
  ECPP.compact_sound 69642758412954430944427580978792632988373155904037 0 63311640239506392795267610482317413395406898687517 52558872904942631236296647573878065621482201644324 98188101456485291323199458517110675006762003 prime_98188101456485291323199458517110675006762003 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_157244790945218070576657760066610460962873678219569 : Nat.Prime 157244790945218070576657760066610460962873678219569 :=
  ECPP.compact_sound 157244790945218070576657760066610460962873678219569 0 132719398634070384740344991135325476989876708572292 46212981818885952306119374808892505934663033844195 1069692455409646738616719384847906698451459105671 prime_1069692455409646738616719384847906698451459105671 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_165512123450051011090401294094673316581373177754397 : Nat.Prime 165512123450051011090401294094673316581373177754397 :=
  ECPP.compact_sound 165512123450051011090401294094673316581373177754397 165512123450051011090401294094673316581373177754396 620393697130196431898293288040585439595582567504 164966933827852760984641420763923661418007622276720 827560617250255055452006401922175500127061388021 prime_827560617250255055452006401922175500127061388021 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_260000367830797072849909247635427094611096157175063 : Nat.Prime 260000367830797072849909247635427094611096157175063 :=
  ECPP.compact_sound 260000367830797072849909247635427094611096157175063 260000367830797072849909247635427094611096105507188 236734178707652735102428904779230671810024269377775 238584331200690417952669713387661786200192821995896 35265398569372677342564932404322077 prime_35265398569372677342564932404322077 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_509862859767313637123006376798403461292341749863573 : Nat.Prime 509862859767313637123006376798403461292341749863573 :=
  ECPP.compact_sound 509862859767313637123006376798403461292341749863573 0 204179667276562345884174123495196392762460994659385 104652772052616260184395891718921307471776422656513 247497968036203152934613922142360815517 prime_247497968036203152934613922142360815517 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_81100940490524995434296633553178345665740792232320957 : Nat.Prime 81100940490524995434296633553178345665740792232320957 :=
  ECPP.compact_sound 81100940490524995434296633553178345665740792232320957 13284556278997177275347435561850127367682376982096850 38046129729302882828943993873398828441131515753364900 27503617068849485269312672022773446655866567134187424 165512123450051011090401294094673316581373177754397 prime_165512123450051011090401294094673316581373177754397 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_58696335564031001384854808665907286005504734910911303289 : Nat.Prime 58696335564031001384854808665907286005504734910911303289 :=
  ECPP.compact_sound 58696335564031001384854808665907286005504734910911303289 1 16633389152972883034748244835628146648324658228087525071 16068546712264688468583055094442490678144733008908910402 157244790945218070576657760066610460962873678219569 prime_157244790945218070576657760066610460962873678219569 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_101504177683987463969371642263455792121560910306176559241 : Nat.Prime 101504177683987463969371642263455792121560910306176559241 :=
  ECPP.compact_sound 101504177683987463969371642263455792121560910306176559241 0 28624836338438357279554149430701877242597223137454026872 58030405766909935156129329439300282545526572192285812792 1940641409388116742372878923109376063216648399517 prime_1940641409388116742372878923109376063216648399517 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_164872823408895623453285410618493547757159505971808795713 : Nat.Prime 164872823408895623453285410618493547757159505971808795713 :=
  ECPP.compact_sound 164872823408895623453285410618493547757159505971808795713 0 30730772684528271991853709268547701923981571292637329985 88189102249248637809513416473115419237513315613312558524 69642758412954430944427580978792632988373155904037 prime_69642758412954430944427580978792632988373155904037 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_463700516011881178341971996707994433230172949079448101377 : Nat.Prime 463700516011881178341971996707994433230172949079448101377 :=
  ECPP.compact_sound 463700516011881178341971996707994433230172949079448101377 0 71600575638534165941542120125847412054757332607016753937 167270567979260279693847624302274806021993991127760737344 260000367830797072849909247635427094611096157175063 prime_260000367830797072849909247635427094611096157175063 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_621490704696189982893806023884757257087432002372426980771 : Nat.Prime 621490704696189982893806023884757257087432002372426980771 :=
  ECPP.compact_sound 621490704696189982893806023884757257087432002372426980771 0 585444340058498113562374217475937928066689513029496408829 197621497716075705350444446492009208144904021551250438830 509862859767313637123006376798403461292341749863573 prime_509862859767313637123006376798403461292341749863573 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5180977148964550101168133104759897272661870159430227382116569 : Nat.Prime 5180977148964550101168133104759897272661870159430227382116569 :=
  ECPP.compact_sound 5180977148964550101168133104759897272661870159430227382116569 1 4951974186305545865213067116363866142387893904673030530680054 2605559133468537198797270461469193442033120000382592465140225 41920027448311525874070561418457293427450592182509 prime_41920027448311525874070561418457293427450592182509 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9593963676285821579895400611891812054374771943664575363659273 : Nat.Prime 9593963676285821579895400611891812054374771943664575363659273 :=
  ECPP.compact_sound 9593963676285821579895400611891812054374771943664575363659273 3291422695404935136879260563768049129037225371018759251454440 4684322516139067436036561738246927427962842176538418754604217 4764372255893803529616912096529934789464420907763544487566679 463700516011881178341971996707994433230172949079448101377 prime_463700516011881178341971996707994433230172949079448101377 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_165791268766865603237380259352296331959576346228848927201221193 : Nat.Prime 165791268766865603237380259352296331959576346228848927201221193 :=
  ECPP.compact_sound 165791268766865603237380259352296331959576346228848927201221193 1 44595997567779868521921818471654845258290764312010731213711236 99127272780944960418460004112888730172507125018382573710042137 5180977148964550101168133104759897272661870159430227382116569 prime_5180977148964550101168133104759897272661870159430227382116569 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1449052076641030016133567771668188996252436517434583924493676551 : Nat.Prime 1449052076641030016133567771668188996252436517434583924493676551 :=
  ECPP.compact_sound 1449052076641030016133567771668188996252436517434583924493676551 0 88330747216073244242911481848305586057668169486249266959314789 1303847189638745053299754397684796723224900619451015320228972298 164872823408895623453285410618493547757159505971808795713 prime_164872823408895623453285410618493547757159505971808795713 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_78356075036131895146786152541855337657643254130165712590568777531 : Nat.Prime 78356075036131895146786152541855337657643254130165712590568777531 :=
  ECPP.compact_sound 78356075036131895146786152541855337657643254130165712590568777531 0 11274252327645448968136710196392313685019411260550526963778049114 67996336007236389731864278703929202362035671984056284224880010636 14136716056133612992432926407422717057399959367 prime_14136716056133612992432926407422717057399959367 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_216552452960373289318381390352051423717326395615396938282174119651 : Nat.Prime 216552452960373289318381390352051423717326395615396938282174119651 :=
  ECPP.compact_sound 216552452960373289318381390352051423717326395615396938282174119651 0 187614280400041689220899991613544183069492707001208855241740474679 18646727858807177703170862790078612045034170469201732231669137196 621490704696189982893806023884757257087432002372426980771 prime_621490704696189982893806023884757257087432002372426980771 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_338342025120529274616188799214502821574394111570165705177699502337 : Nat.Prime 338342025120529274616188799214502821574394111570165705177699502337 :=
  ECPP.compact_sound 338342025120529274616188799214502821574394111570165705177699502337 112280603726611209561080103931881950961572774070503376228810038918 19851506784621684085855193545105632963019435116412453414708777812 24057505925265420161948102470994397362215099236370507877341188595 58696335564031001384854808665907286005504734910911303289 prime_58696335564031001384854808665907286005504734910911303289 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_86712725318275877195448829024396088194325267738387169971911443549823 : Nat.Prime 86712725318275877195448829024396088194325267738387169971911443549823 :=
  ECPP.compact_sound 86712725318275877195448829024396088194325267738387169971911443549823 0 21820516699500176949655763320727421958272640106070553678616688121359 51991348738857850164253404843566038066448026732515093946146779288827 1449052076641030016133567771668188996252436517434583924493676551 prime_1449052076641030016133567771668188996252436517434583924493676551 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9917885793132136277492549296733602957134534187246472410120856484968833 : Nat.Prime 9917885793132136277492549296733602957134534187246472410120856484968833 :=
  ECPP.compact_sound 9917885793132136277492549296733602957134534187246472410120856484968833 0 6081342254660761720898947819685535853058685157340339057528941283416778 1055188510003840432042817096144722805662735844138469242947674834381140 216552452960373289318381390352051423717326395615396938282174119651 prime_216552452960373289318381390352051423717326395615396938282174119651 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2156820110643184833134678717443911557601367771433999037605887305118941893 : Nat.Prime 2156820110643184833134678717443911557601367771433999037605887305118941893 :=
  ECPP.compact_sound 2156820110643184833134678717443911557601367771433999037605887305118941893 726294532289361748938112047472398932544816486340892352156061532477394025 238805329927251551271489528854908007261419201892075564600100459630000540 1107493236043217833519864797468964204164558895017207241972414795458733264 338342025120529274616188799214502821574394111570165705177699502337 prime_338342025120529274616188799214502821574394111570165705177699502337 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4313640221286369666269357434887823111050636594768599377214673308269067549 : Nat.Prime 4313640221286369666269357434887823111050636594768599377214673308269067549 :=
  ECPP.compact_sound 4313640221286369666269357434887823111050636594768599377214673308269067549 4121294341378989663445477489021539769289477689290718689008412568158414632 1315223744671971211328947790282253409624363587807190661128708824308839827 2219247376540968885765839452386930231459276740244680057585496114055903575 2156820110643184833134678717443911557601367771433999037605887305118941893 prime_2156820110643184833134678717443911557601367771433999037605887305118941893 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17281152459916209273394846857403126828013443123767909708845521882854324109 : Nat.Prime 17281152459916209273394846857403126828013443123767909708845521882854324109 :=
  ECPP.compact_sound 17281152459916209273394846857403126828013443123767909708845521882854324109 6810423378998907207836065401213774367693858842134784415172480690456030028 9969522786612978100992374426578300739058611582351861208623144552525983102 5701141514376634879736176675263288314614624018719637045588521558763988764 165791268766865603237380259352296331959576346228848927201221193 prime_165791268766865603237380259352296331959576346228848927201221193 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_34333548679171817124690042048900463911493644692569514524182269258920398221 : Nat.Prime 34333548679171817124690042048900463911493644692569514524182269258920398221 :=
  ECPP.compact_sound 34333548679171817124690042048900463911493644692569514524182269258920398221 34333548679171817124690042048900463911493644692569514524182269258920398220 5691522567747359009896900084857952154637604690624908988063557309935694873 6984603448305531686447532661372458851241529904649180010870900430087114236 101504177683987463969371642263455792121560910306176559241 prime_101504177683987463969371642263455792121560910306176559241 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2380123986293229460281494457878020238364520058667215815086856542628370211463 : Nat.Prime 2380123986293229460281494457878020238364520058667215815086856542628370211463 :=
  ECPP.compact_sound 2380123986293229460281494457878020238364520058667215815086856542628370211463 0 1376059372526642686939729767659174745187578689810465564355827048622141644743 2372368307894000765815737253509983727597004183970586368005440895927507069912 9917885793132136277492549296733602957134534187246472410120856484968833 prime_9917885793132136277492549296733602957134534187246472410120856484968833 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2855215313383388063246561859793194144130985475505462593022528079655105206947 : Nat.Prime 2855215313383388063246561859793194144130985475505462593022528079655105206947 :=
  ECPP.compact_sound 2855215313383388063246561859793194144130985475505462593022528079655105206947 0 1731130792641279986882361864389124198950341578143034317815960541882632115324 461634002770500560641635715486653355621516829969610558243706093351326341227 86712725318275877195448829024396088194325267738387169971911443549823 prime_86712725318275877195448829024396088194325267738387169971911443549823 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21561468570519901154305346406709491336129424392905308111628705572263061714853 : Nat.Prime 21561468570519901154305346406709491336129424392905308111628705572263061714853 :=
  ECPP.compact_sound 21561468570519901154305346406709491336129424392905308111628705572263061714853 1 16096752927751862985899771170257105493168927684688480483241775409728522177819 8473211044419032754251218749606305590450179853002323008812123900647588468478 34333548679171817124690042048900463911493644692569514524182269258920398221 prime_34333548679171817124690042048900463911493644692569514524182269258920398221 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_74237748208338421956495641454419435741497745411180380914863711190160292742269 : Nat.Prime 74237748208338421956495641454419435741497745411180380914863711190160292742269 :=
  ECPP.compact_sound 74237748208338421956495641454419435741497745411180380914863711190160292742269 74206722270153429117566682954543016410973696852940793129286063441146284330717 42094589575288958523287208705877823573383089278942698160219007675897743202876 10065145846129798537442780613970111891891842161919552500977980727071670268968 4313640221286369666269357434887823111050636594768599377214673308269067549 prime_4313640221286369666269357434887823111050636594768599377214673308269067549 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_468752491486272633393419934791737673871962809634080612403546969141962544568833 : Nat.Prime 468752491486272633393419934791737673871962809634080612403546969141962544568833 :=
  ECPP.compact_sound 468752491486272633393419934791737673871962809634080612403546969141962544568833 468752491486272633393419934791737673871962809634080612403546969139609684728321 426164991267656865883441513762666256615326265633799367002406544683096570069880 128724170930469366647668300575803322639946822953575822681426960434870824885286 78356075036131895146786152541855337657643254130165712590568777531 prime_78356075036131895146786152541855337657643254130165712590568777531 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6435855258936892460601161014102166724542053623654758662599978545736793610582629 : Nat.Prime 6435855258936892460601161014102166724542053623654758662599978545736793610582629 :=
  ECPP.compact_sound 6435855258936892460601161014102166724542053623654758662599978545736793610582629 0 410477533104086823314475794904368101645058219029853664541272728684199319985524 1176080274162431219603357383798509565475113566745841480425551052371951745615941 2380123986293229460281494457878020238364520058667215815086856542628370211463 prime_2380123986293229460281494457878020238364520058667215815086856542628370211463 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21380471484001465523470744738872797493552903384557998803266080117027016065082023 : Nat.Prime 21380471484001465523470744738872797493552903384557998803266080117027016065082023 :=
  ECPP.compact_sound 21380471484001465523470744738872797493552903384557998803266080117027016065082023 21380471484001465523470744738872797493552903384557998803266080117027016013414148 19471183860303866881595722371066782799218855757314817495606863948071422437342094 3885170804464428784380894359562121562027563917148285135940356484805332441266998 74237748208338421956495641454419435741497745411180380914863711190160292742269 prime_74237748208338421956495641454419435741497745411180380914863711190160292742269 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43125229216737082272194634000839865996208236725833746045943422097093188432757397 : Nat.Prime 43125229216737082272194634000839865996208236725833746045943422097093188432757397 :=
  ECPP.compact_sound 43125229216737082272194634000839865996208236725833746045943422097093188432757397 2352859840512 41466825686867225612629233982350346862396254854091638172009587254776025166041100 35952627050305015123071006997176517824058378871500183669697643437591746909894723 468752491486272633393419934791737673871962809634080612403546969141962544568833 prime_468752491486272633393419934791737673871962809634080612403546969141962544568833 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_94039371561595269251088761414148642331098683330319343852054239369386987122918039 : Nat.Prime 94039371561595269251088761414148642331098683330319343852054239369386987122918039 :=
  ECPP.compact_sound 94039371561595269251088761414148642331098683330319343852054239369386987122918039 94039371561595269251088761414148642331098683330319343852054239369386987071250164 70166202746580437170975867358882922868007124813901004601558587724872241071250776 42883972866477529292373104987276400086726013536537060511632148721628320872714301 2855215313383388063246561859793194144130985475505462593022528079655105206947 prime_2855215313383388063246561859793194144130985475505462593022528079655105206947 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_217351703804816732179422409768258374621233303485023091039740248230972148696302991911 : Nat.Prime 217351703804816732179422409768258374621233303485023091039740248230972148696302991911 :=
  ECPP.compact_sound 217351703804816732179422409768258374621233303485023091039740248230972148696302991911 0 136991229590884922655520984385163920472721115247825421158379012868736494255567832532 116304499241313003326820974056144047181581187551599384596669560212865414866774186677 6435855258936892460601161014102166724542053623654758662599978545736793610582629 prime_6435855258936892460601161014102166724542053623654758662599978545736793610582629 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4321227665483238010864553393014825531542029500447414443890755656870126362427207933607 : Nat.Prime 4321227665483238010864553393014825531542029500447414443890755656870126362427207933607 :=
  ECPP.compact_sound 4321227665483238010864553393014825531542029500447414443890755656870126362427207933607 1039256567256863218303753996449022800768830394970198414852203845222165595080285826991 3933137630859924854320540267576891227014528821070758462304855071344357230102452941702 738545005772247972058732467174220005428277476114152814525763668970673251517264893021 21561468570519901154305346406709491336129424392905308111628705572263061714853 prime_21561468570519901154305346406709491336129424392905308111628705572263061714853 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13910509043508270859483034225168535975758927614044806144710362343451712004892682826103 : Nat.Prime 13910509043508270859483034225168535975758927614044806144710362343451712004892682826103 :=
  ECPP.compact_sound 13910509043508270859483034225168535975758927614044806144710362343451712004892682826103 13910509043508270859483034225168535975758927614044806144710362343451712004892631158228 813136337618735102561604272514313219036372968300380941795335628660841585727574123071 467031924722105005425554174956549097179855899006884838822249192436031469151510146928 217351703804816732179422409768258374621233303485023091039740248230972148696302991911 prime_217351703804816732179422409768258374621233303485023091039740248230972148696302991911 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43948090980483200393897539217357426792105740258446933547276062328127090516118095898731297299 : Nat.Prime 43948090980483200393897539217357426792105740258446933547276062328127090516118095898731297299 :=
  ECPP.compact_sound 43948090980483200393897539217357426792105740258446933547276062328127090516118095898731297299 0 1687067169336063065726954680662029812114634574501081484611594887854059097325650326228398605 23590034431428064324063371279663906566249009305084767567657179167148360638555581933067083625 4321227665483238010864553393014825531542029500447414443890755656870126362427207933607 prime_4321227665483238010864553393014825531542029500447414443890755656870126362427207933607 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1713975548238844815362004029476939644892123870148638324969099897437088831102880635171501123963 : Nat.Prime 1713975548238844815362004029476939644892123870148638324969099897437088831102880635171501123963 :=
  ECPP.compact_sound 1713975548238844815362004029476939644892123870148638324969099897437088831102880635171501123963 0 844834857617156678176466914328305471763851435092935974804465681903796124692068325609884193545 271393989400163356494336847160372157933568311109020136656860744291660279563627662714803572595 43948090980483200393897539217357426792105740258446933547276062328127090516118095898731297299 prime_43948090980483200393897539217357426792105740258446933547276062328127090516118095898731297299 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_194569015408034533869557343920912878838351171105166890646391507470529401065413434293853485133617 : Nat.Prime 194569015408034533869557343920912878838351171105166890646391507470529401065413434293853485133617 :=
  ECPP.compact_sound 194569015408034533869557343920912878838351171105166890646391507470529401065413434293853485133617 194569015408034533869557343920912878838351171105166890646391507470529401065413434291500625293105 130802322784854489900485543129444662836313162153757637019341651156027872148825362648882187476392 129360542224405733156575695859418781393756178525810654505252357766616887839317690146293318062651 13910509043508270859483034225168535975758927614044806144710362343451712004892682826103 prime_13910509043508270859483034225168535975758927614044806144710362343451712004892682826103 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_406212204932606221240794954986034695839433357224346625367086296171906992659385593741168193301941 : Nat.Prime 406212204932606221240794954986034695839433357224346625367086296171906992659385593741168193301941 :=
  ECPP.compact_sound 406212204932606221240794954986034695839433357224346625367086296171906992659385593741168193301941 0 380581274657852054410367360029290905870801517397464278397268494100645590544740450958483022647528 91332472746506720858404691525980664811943084265540705528663421693211263846532488622646766640331 1713975548238844815362004029476939644892123870148638324969099897437088831102880635171501123963 prime_1713975548238844815362004029476939644892123870148638324969099897437088831102880635171501123963 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_407927290713237043642557192295933281864558320868968076350299455860362223022451527614645574470617 : Nat.Prime 407927290713237043642557192295933281864558320868968076350299455860362223022451527614645574470617 :=
  ECPP.compact_sound 407927290713237043642557192295933281864558320868968076350299455860362223022451527614645574470617 0 23308933701228982822851337591549449932430783152718013796744437374985077009555094807546890144470 153718527226749811097896598699644244274294719414371410566073889267593028273429934474033532436131 21380471484001465523470744738872797493552903384557998803266080117027016065082023 prime_21380471484001465523470744738872797493552903384557998803266080117027016065082023 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9878880490031282492080952193937807971975071042867246318090082990193354502206485638919915261918678937 : Nat.Prime 9878880490031282492080952193937807971975071042867246318090082990193354502206485638919915261918678937 :=
  ECPP.compact_sound 9878880490031282492080952193937807971975071042867246318090082990193354502206485638919915261918678937 4500660582010988814539763249185225354096191725845380055257981902627570924820490329854203032090429865 619571118967159561472695520609528165484711430440109203974730874767169507607071811290665415118330295 7000914532758336871191737304033756956974839267398833223927855881468516398448438216657301086645111743 94039371561595269251088761414148642331098683330319343852054239369386987122918039 prime_94039371561595269251088761414148642331098683330319343852054239369386987122918039 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_79416320259361479953838774687066038286707596113609810813996746966736562361242111643373696913387603218803 : Nat.Prime 79416320259361479953838774687066038286707596113609810813996746966736562361242111643373696913387603218803 :=
  ECPP.compact_sound 79416320259361479953838774687066038286707596113609810813996746966736562361242111643373696913387603218803 55432483083966631643234349351709907471479711589708639303421645768996264648029637207380176153094437072972 61249823281911252816465361632818601009406921695751401863825044812730558326532497416187693935289489161564 41934328366832140133280567808015291751646009878734304716273012843949025404249767592812336093154823610262 9878880490031282492080952193937807971975071042867246318090082990193354502206485638919915261918678937 prime_9878880490031282492080952193937807971975071042867246318090082990193354502206485638919915261918678937 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_283744004638228682581494395251185600728075446794087249660089416207386071907226079039765418008673254338669 : Nat.Prime 283744004638228682581494395251185600728075446794087249660089416207386071907226079039765418008673254338669 :=
  ECPP.compact_sound 283744004638228682581494395251185600728075446794087249660089416207386071907226079039765418008673254338669 193731720737685747892732905499874595848888242449017854480418553775937248696524836752766841212945680618776 233629756599771613631626766036021792037093826466784256194135467316808144894041186441616679746092158639083 101472706788348505800412566248298619994099980658166088729051816187596947690185638516620815670085152228633 406212204932606221240794954986034695839433357224346625367086296171906992659385593741168193301941 prime_406212204932606221240794954986034695839433357224346625367086296171906992659385593741168193301941 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2738631497842084289735370134354529214039311373169778514006206756647760410095503168401339998986622555680011 : Nat.Prime 2738631497842084289735370134354529214039311373169778514006206756647760410095503168401339998986622555680011 :=
  ECPP.compact_sound 2738631497842084289735370134354529214039311373169778514006206756647760410095503168401339998986622555680011 2738631497842084289735370134354529214039311373169778514006206756647760410095503168401339998986622405152011 1420810916546925812290392710398437952879058184358042577770231985016153246450696430772281812822987036403584 2093740858487465316648172095382434635553175317579216358471384856867010091036862479827122229288951056383047 407927290713237043642557192295933281864558320868968076350299455860362223022451527614645574470617 prime_407927290713237043642557192295933281864558320868968076350299455860362223022451527614645574470617 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7754345928531925550526373407540767687111827416927507751461824494526242997029685189624273668670005626321811 : Nat.Prime 7754345928531925550526373407540767687111827416927507751461824494526242997029685189624273668670005626321811 :=
  ECPP.compact_sound 7754345928531925550526373407540767687111827416927507751461824494526242997029685189624273668670005626321811 5695727244539546393920270181939325791992793242001368904876939995158972204656957035561314775519253052468470 2693974390075113787984641260902913313223633810345538168185691438176368790094022665327401741668029367254615 1872607588466624036140812455228623366014587523998599404782490506012776186235463465444223753748838820058297 194569015408034533869557343920912878838351171105166890646391507470529401065413434293853485133617 prime_194569015408034533869557343920912878838351171105166890646391507470529401065413434293853485133617 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_114632577873844387762923735681478982694142480504811248186751921050675792254412324897493589258897151206218771 : Nat.Prime 114632577873844387762923735681478982694142480504811248186751921050675792254412324897493589258897151206218771 :=
  ECPP.compact_sound 114632577873844387762923735681478982694142480504811248186751921050675792254412324897493589258897151206218771 114632577873844387762923735681478982694142480504811248186751921050675792254412324897493586910619195646794771 62368914983733596849650849470316029645982354771479082035712639360909182782860717270287474754290494547395658 88865575067879155675310666198994942585052844257553728094060345290059070190000284985241609830553569223223685 283744004638228682581494395251185600728075446794087249660089416207386071907226079039765418008673254338669 prime_283744004638228682581494395251185600728075446794087249660089416207386071907226079039765418008673254338669 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_56628493469679127554884325426650617450906385369376756608611650065159792305640946321339745335738954208464036823 : Nat.Prime 56628493469679127554884325426650617450906385369376756608611650065159792305640946321339745335738954208464036823 :=
  ECPP.compact_sound 56628493469679127554884325426650617450906385369376756608611650065159792305640946321339745335738954208464036823 18798025391693171782536043050139746232625276189899654799617750505989663346932851855348499435600081115562800786 14300991294495741095512276520150006929110901421576621812790562602305411864654231767162500591970241236450339910 6116055028746917130094428194382838694089102298671016121014318269423014105479607474654233444281365245771308751 114632577873844387762923735681478982694142480504811248186751921050675792254412324897493589258897151206218771 prime_114632577873844387762923735681478982694142480504811248186751921050675792254412324897493589258897151206218771 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_113122830234401754167686658149948102784658327716916995601916694159107036627899210093258115077663328429052852297 : Nat.Prime 113122830234401754167686658149948102784658327716916995601916694159107036627899210093258115077663328429052852297 :=
  ECPP.compact_sound 113122830234401754167686658149948102784658327716916995601916694159107036627899210093258115077663328429052852297 113122830234401754167686658149948102784658327716916995601916694159107036627899210093258115075315050473493428297 48742739566789209153785196372231126710635654252524919333044403941312612995251259342629519532257573753124575830 40005810351507980464925026484046248112228268423358315382162082333331160019278546542686861180146851684521873498 79416320259361479953838774687066038286707596113609810813996746966736562361242111643373696913387603218803 prime_79416320259361479953838774687066038286707596113609810813996746966736562361242111643373696913387603218803 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24180366711552987465935606957179813651537026552723875071909309494675602326982130729669881567838416625599431409413 : Nat.Prime 24180366711552987465935606957179813651537026552723875071909309494675602326982130729669881567838416625599431409413 :=
  ECPP.compact_sound 24180366711552987465935606957179813651537026552723875071909309494675602326982130729669881567838416625599431409413 0 798683518822494640710505823469332238019237015217088248531711407321948384043108033238525955085730433376937508266 21717472174742210708015335595600514433865936873654373609920400293421268674971607035149258411348223891901354989071 56628493469679127554884325426650617450906385369376756608611650065159792305640946321339745335738954208464036823 prime_56628493469679127554884325426650617450906385369376756608611650065159792305640946321339745335738954208464036823 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_58626388382501101333874379774232128118314921798738111888641008499412875318385467797248932294239606168534944986197 : Nat.Prime 58626388382501101333874379774232128118314921798738111888641008499412875318385467797248932294239606168534944986197 :=
  ECPP.compact_sound 58626388382501101333874379774232128118314921798738111888641008499412875318385467797248932294239606168534944986197 58626388382501101333874379774232128118314921798738111888641008499412875318385467797248932229237894186477849818197 43018089015173993522427460807710800153362592581764141746221891242649821962644610714484759100701846683116037981302 54164123376270534397157627274322255140718058546975530893620086824120135366202211847952878791681440398297219594014 2738631497842084289735370134354529214039311373169778514006206756647760410095503168401339998986622555680011 prime_2738631497842084289735370134354529214039311373169778514006206756647760410095503168401339998986622555680011 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13256690266010980592209781231138867245255821051320818662415601899772163622145725121992568268610058427056338065333974527 : Nat.Prime 13256690266010980592209781231138867245255821051320818662415601899772163622145725121992568268610058427056338065333974527 :=
  ECPP.compact_sound 13256690266010980592209781231138867245255821051320818662415601899772163622145725121992568268610058427056338065333974527 13256690266010980592209781231138867245255821051320818662415601899772163622145725121992568268610058427056338061942879743 12176391725103040274100580987810764992432723081971236588840576892294849626821702691098061621237837346071628811228732364 13124814736643708465072424819463562421023605033379928389231102116616738535117109301845175777153830536457307998129421527 113122830234401754167686658149948102784658327716916995601916694159107036627899210093258115077663328429052852297 prime_113122830234401754167686658149948102784658327716916995601916694159107036627899210093258115077663328429052852297 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21435029890579326389217783255300636494092104875462474994353808582658589988324752208267925160474431706528692031139943759 : Nat.Prime 21435029890579326389217783255300636494092104875462474994353808582658589988324752208267925160474431706528692031139943759 :=
  ECPP.compact_sound 21435029890579326389217783255300636494092104875462474994353808582658589988324752208267925160474431706528692031139943759 0 17456539436082749837095889859857438356321986846309471055522136909427727106295399929717861774075689787668230822770452302 3997707925848574079516573498733174705407838499938200843368415741422120147223746586932191567242996586291074176302783808 7754345928531925550526373407540767687111827416927507751461824494526242997029685189624273668670005626321811 prime_7754345928531925550526373407540767687111827416927507751461824494526242997029685189624273668670005626321811 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_48629715822405290364442281606151295550133750988820250530118679885880555433501396476933004259582775712842729984492230287 : Nat.Prime 48629715822405290364442281606151295550133750988820250530118679885880555433501396476933004259582775712842729984492230287 :=
  ECPP.compact_sound 48629715822405290364442281606151295550133750988820250530118679885880555433501396476933004259582775712842729984492230287 48629715822405290364442281606151295550133750988820250530118679885880555433501396476933004259582775710494452028932806287 17181817322297519254419244332875114282826357140881608652784908779899768429202269788115141069509814806725312717976906937 8696375652282410969626473042292543788530575025847132491101268800067342689850907360551727119875366960688030295612654331 24180366711552987465935606957179813651537026552723875071909309494675602326982130729669881567838416625599431409413 prime_24180366711552987465935606957179813651537026552723875071909309494675602326982130729669881567838416625599431409413 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_232131126174124728230374272841692337052339814547181755284961379971508706807916851206846657620139636384367779648865990931 : Nat.Prime 232131126174124728230374272841692337052339814547181755284961379971508706807916851206846657620139636384367779648865990931 :=
  ECPP.compact_sound 232131126174124728230374272841692337052339814547181755284961379971508706807916851206846657620139636384367779648865990931 0 142930082124951301334307643358351510886950637232012770192061027605933887453475093351123820956091141360641303081168114552 89583230377298501462858066584247833347856648776645764954608633934952544895902848551263642864198381878471646734524705349 58626388382501101333874379774232128118314921798738111888641008499412875318385467797248932294239606168534944986197 prime_58626388382501101333874379774232128118314921798738111888641008499412875318385467797248932294239606168534944986197 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_672869827831919341918791865948915484767449709101890792848228664748115487607226361985084131434418811359378976564937552342637 : Nat.Prime 672869827831919341918791865948915484767449709101890792848228664748115487607226361985084131434418811359378976564937552342637 :=
  ECPP.compact_sound 672869827831919341918791865948915484767449709101890792848228664748115487607226361985084131434418811359378976564937552342637 58884349121844786439506031138720740630320291088078774593719871137677456464388068972393077448332420383030625316341346849995 421179770036841729777236163590070301161935429552150881337666900945388213610848826767820857017357974085957288379202351563204 188590609798882976241397409345283120028222555650393555372049653573370609497448161184405174290727113436556185637218348768056 13256690266010980592209781231138867245255821051320818662415601899772163622145725121992568268610058427056338065333974527 prime_13256690266010980592209781231138867245255821051320818662415601899772163622145725121992568268610058427056338065333974527 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_60558284504872740772691267935402393629070473819170171356340580263611707036910600023692323462353449067313058588569367521966669 : Nat.Prime 60558284504872740772691267935402393629070473819170171356340580263611707036910600023692323462353449067313058588569367521966669 :=
  ECPP.compact_sound 60558284504872740772691267935402393629070473819170171356340580263611707036910600023692323462353449067313058588569367521966669 125116951898421861654334270925027740280698551083990325304401212446699573537073757525278097974891212640125539570873976790416 56453054128093300252716103910120751384305705156816285447992766487109827227304573151477733411352660175022630500170772493682615 7370153818693216199443909303442531086532456215331347976842398285023769670087240318182613017513348687579330891254309061981164 672869827831919341918791865948915484767449709101890792848228664748115487607226361985084131434418811359378976564937552342637 prime_672869827831919341918791865948915484767449709101890792848228664748115487607226361985084131434418811359378976564937552342637 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_681847555045698926121402492163547818983081950969458362575906397480447363018229136073409824111650986547063733051790803671254471 : Nat.Prime 681847555045698926121402492163547818983081950969458362575906397480447363018229136073409824111650986547063733051790803671254471 :=
  ECPP.compact_sound 681847555045698926121402492163547818983081950969458362575906397480447363018229136073409824111650986547063733051790803671254471 0 346442693595094536979310306438839201203781486635071360010132909763516978913139023205878932552965393281926576128803063577813931 512928097134573524407388976696396166624961127654118337733958216460715378822478415092841469925677294960948729920277549973387198 48629715822405290364442281606151295550133750988820250530118679885880555433501396476933004259582775712842729984492230287 prime_48629715822405290364442281606151295550133750988820250530118679885880555433501396476933004259582775712842729984492230287 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_815189732177748952109212077891632848336273076493469189666537116053613532374926353126628075772169052594591744660166581080058629 : Nat.Prime 815189732177748952109212077891632848336273076493469189666537116053613532374926353126628075772169052594591744660166581080058629 :=
  ECPP.compact_sound 815189732177748952109212077891632848336273076493469189666537116053613532374926353126628075772169052594591744660166581080058629 0 802344335188659766744349255456131953025611339108011856154734690899663552605672143013876973507444087334455964243985572303257092 393369652560573761133383439466306089853753019754739909136388554891396164285300669459957136858907356118388132795443767141931328 232131126174124728230374272841692337052339814547181755284961379971508706807916851206846657620139636384367779648865990931 prime_232131126174124728230374272841692337052339814547181755284961379971508706807916851206846657620139636384367779648865990931 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2045542665137096778364207476490643456949245852908375087727719195067463259500883058813451080439090860318365666443084194143701481 : Nat.Prime 2045542665137096778364207476490643456949245852908375087727719195067463259500883058813451080439090860318365666443084194143701481 :=
  ECPP.compact_sound 2045542665137096778364207476490643456949245852908375087727719195067463259500883058813451080439090860318365666443084194143701481 0 269694324218647981864867529225488121434543916724214077979735443931023982201234984557909746419894016037687591163572113039035521 1689878366035808315288573898827611866876489408227348781110662753699924380235861118584311350607337438798826004241087317455232285 681847555045698926121402492163547818983081950969458362575906397480447363018229136073409824111650986547063733051790803671254471 prime_681847555045698926121402492163547818983081950969458362575906397480447363018229136073409824111650986547063733051790803671254471 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29517188077834052170953044106221116308570020923227835420631391002672442490073878433983443401456573718420033869129668081257763337 : Nat.Prime 29517188077834052170953044106221116308570020923227835420631391002672442490073878433983443401456573718420033869129668081257763337 :=
  ECPP.compact_sound 29517188077834052170953044106221116308570020923227835420631391002672442490073878433983443401456573718420033869129668081257763337 24883148644231599686351552176860771380473950626114892662058606107448080584467150828167215697842480487476458979290674927239650116 4407322069412739394787390579107789753191896413637427729700691223784034350390690618723690308679980453635945942181364462395685467 28779885456515859437355575508069171673361406903398576052087613269680715237024716971208522661369360513001870158178332366738853148 21435029890579326389217783255300636494092104875462474994353808582658589988324752208267925160474431706528692031139943759 prime_21435029890579326389217783255300636494092104875462474994353808582658589988324752208267925160474431706528692031139943759 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_193721687954720260979233158190167630078631933897908018232355880258461467902040932906762332261276940017408809287571470841767192851717 : Nat.Prime 193721687954720260979233158190167630078631933897908018232355880258461467902040932906762332261276940017408809287571470841767192851717 :=
  ECPP.compact_sound 193721687954720260979233158190167630078631933897908018232355880258461467902040932906762332261276940017408809287571470841767192851717 193721687954720260979233158190167630078631933897908018232355880258461467902040932906762332261276940017408809287571470841767192851716 17609972936793706844153864551547875269780766293852457927891029759087122165619942514074202345591294902102163548255181719537633029956 97861150812081624930732679203825222770939295927429994143769001987768759609616189536506092531891666202851047017357332373007622445172 815189732177748952109212077891632848336273076493469189666537116053613532374926353126628075772169052594591744660166581080058629 prime_815189732177748952109212077891632848336273076493469189666537116053613532374926353126628075772169052594591744660166581080058629 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_349465630257373281104674225995400525791873113523447521291517989426881462367973501926709807061158912335074054780470102517150886718127 : Nat.Prime 349465630257373281104674225995400525791873113523447521291517989426881462367973501926709807061158912335074054780470102517150886718127 :=
  ECPP.compact_sound 349465630257373281104674225995400525791873113523447521291517989426881462367973501926709807061158912335074054780470102517150886718127 0 58735873798509009697234483364484344065668912137176779081569794857578551478662800621807044842787125140106407508263604179517869699025 141508915778638479658840760005035051561684072244921402971175139087554826356291230908289996286987576172740140366693134833250507687537 60558284504872740772691267935402393629070473819170171356340580263611707036910600023692323462353449067313058588569367521966669 prime_60558284504872740772691267935402393629070473819170171356340580263611707036910600023692323462353449067313058588569367521966669 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12439229109011201940920879074306281715561723475867114520371582833649626012292802961269563406153555175255828933892143696532774081940782963 : Nat.Prime 12439229109011201940920879074306281715561723475867114520371582833649626012292802961269563406153555175255828933892143696532774081940782963 :=
  ECPP.compact_sound 12439229109011201940920879074306281715561723475867114520371582833649626012292802961269563406153555175255828933892143696532774081940782963 2048493610308570512726048285134590706878949310165472101138187202175306507023370171495297429331693234721586117250085451597257710697619099 11458009048486888473005178261054661770684949478227575690649067210754814581110498809312606536213207314892985620772340302434567967402750834 1622276227495783300424443110652378983482424855519225823482610852962975110182038228282054398856353256677556603983252614085583711692009503 349465630257373281104674225995400525791873113523447521291517989426881462367973501926709807061158912335074054780470102517150886718127 prime_349465630257373281104674225995400525791873113523447521291517989426881462367973501926709807061158912335074054780470102517150886718127 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_189340478259936307556926821084538798956773594080872930492012919670535867070173114738309353256564597114834763985330229063415837545856579093 : Nat.Prime 189340478259936307556926821084538798956773594080872930492012919670535867070173114738309353256564597114834763985330229063415837545856579093 :=
  ECPP.compact_sound 189340478259936307556926821084538798956773594080872930492012919670535867070173114738309353256564597114834763985330229063415837545856579093 189340478259936307556926821084538798956773594080872930492012919670535867070173114738309353256564597114834763985330229063415837545856579092 54005030604373779228272032643187017270908626808202425225522053945716901920886722023557876067184749890260374426438281728282304667707550586 132514649131176204179301699096460097506000303355206053750168800358320886030572681895426609316437266369362431659012938746030815516697372252 193721687954720260979233158190167630078631933897908018232355880258461467902040932906762332261276940017408809287571470841767192851717 prime_193721687954720260979233158190167630078631933897908018232355880258461467902040932906762332261276940017408809287571470841767192851717 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_46112222307104525594993698728453386319587308925039393527017457564339172739873605496657631920343226807949416953145531191899251982045898846753 : Nat.Prime 46112222307104525594993698728453386319587308925039393527017457564339172739873605496657631920343226807949416953145531191899251982045898846753 :=
  ECPP.compact_sound 46112222307104525594993698728453386319587308925039393527017457564339172739873605496657631920343226807949416953145531191899251982045898846753 7875041518897067556895200426659195132272294350057888992627911994908369371444437260822290987851254116891809764693113239795275696115980357765 35289821143427638930756363592741241733902175741993291896169163115725030034031542927087101207621791732684572280070593570468253463499954183903 17707732615882594276836967855014580042699186605354130067867100155803076633831103801549836900891073310904746663527255052809627983831461242438 12439229109011201940920879074306281715561723475867114520371582833649626012292802961269563406153555175255828933892143696532774081940782963 prime_12439229109011201940920879074306281715561723475867114520371582833649626012292802961269563406153555175255828933892143696532774081940782963 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_61934847484008222775980671554243782127586260998414935746123538830763566101300017644080428811879924704775033832303885471403896316881359093722285639 : Nat.Prime 61934847484008222775980671554243782127586260998414935746123538830763566101300017644080428811879924704775033832303885471403896316881359093722285639 :=
  ECPP.compact_sound 61934847484008222775980671554243782127586260998414935746123538830763566101300017644080428811879924704775033832303885471403896316881359093722285639 61934847484008222775980671554243782127586260998414935746123538830763566101300017644080428811879924704775033832303885471403896316881359090331190855 2375781151711175916056150290233381546693465475675332131110722221553130896238258190004028937288084667907845970154624505834427879901109965702586178 3601858206101386042948351278016201210491422527030273658249565667231235291830126210276572835542286615195074832434654701703305896094995348195984536 46112222307104525594993698728453386319587308925039393527017457564339172739873605496657631920343226807949416953145531191899251982045898846753 prime_46112222307104525594993698728453386319587308925039393527017457564339172739873605496657631920343226807949416953145531191899251982045898846753 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15400533370831032650807025846663596132499216901082862677823840795041176056048462426277373735444598055408284846081652474633261611305258242224519820892833 : Nat.Prime 15400533370831032650807025846663596132499216901082862677823840795041176056048462426277373735444598055408284846081652474633261611305258242224519820892833 :=
  ECPP.compact_sound 15400533370831032650807025846663596132499216901082862677823840795041176056048462426277373735444598055408284846081652474633261611305258242224519820892833 15400533370831032650807025846663596132499216901082862677823840795041176056048462426277373735444598055408284846081652474633261611305258242222166961052321 8069394751894163780620737341228185360451744816788016873459211752843464751106871531925632231296665564447518324942032669988996555697841860125483121690585 4779242859899631134781390211986773382227240196987500072595132600121263516582276212756076950681375674400259882875927329125357792671869654112499339143267 61934847484008222775980671554243782127586260998414935746123538830763566101300017644080428811879924704775033832303885471403896316881359093722285639 prime_61934847484008222775980671554243782127586260998414935746123538830763566101300017644080428811879924704775033832303885471403896316881359093722285639 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_292610134045789620365333491086608326517485121120574390878652975105782345064953221642150585904395498051103670434742660470290736011504463224094695455927581 : Nat.Prime 292610134045789620365333491086608326517485121120574390878652975105782345064953221642150585904395498051103670434742660470290736011504463224094695455927581 :=
  ECPP.compact_sound 292610134045789620365333491086608326517485121120574390878652975105782345064953221642150585904395498051103670434742660470290736011504463224094695455927581 2352859840512 261953823124599601702623033455130170619410382305827261741700798349928568922358159722932612416056988843796434339281166266339406532084428750084732835337726 269595833776320234224860729243188421027266541666721130803651302408800507908096067119728780782816284174592391202872514727563841212145276446717615614129648 15400533370831032650807025846663596132499216901082862677823840795041176056048462426277373735444598055408284846081652474633261611305258242224519820892833 prime_15400533370831032650807025846663596132499216901082862677823840795041176056048462426277373735444598055408284846081652474633261611305258242224519820892833 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37050384101486770256810999971714289890213519597777714732421043593713089805965777349925953359483787092059948026098635843340961824729587411706449993298242171708008577 : Nat.Prime 37050384101486770256810999971714289890213519597777714732421043593713089805965777349925953359483787092059948026098635843340961824729587411706449993298242171708008577 :=
  ECPP.compact_sound 37050384101486770256810999971714289890213519597777714732421043593713089805965777349925953359483787092059948026098635843340961824729587411706449993298242171708008577 28992242856880315906355297242409740117008493666488271714110298672908155822888943928243702377215306676240323605219631612029920563153772114253310014711985400892236516 5076972164892022992651424683038384690165872432798077617180964055351755749711306544828310902406664857804873884326880390682248105837753827948485252435366156989011728 4676000066963118877917067010614115698269881050870746410508471553323625357096260895503340494620678400658710509003549588684086613858838211596621177824106458634161339 292610134045789620365333491086608326517485121120574390878652975105782345064953221642150585904395498051103670434742660470290736011504463224094695455927581 prime_292610134045789620365333491086608326517485121120574390878652975105782345064953221642150585904395498051103670434742660470290736011504463224094695455927581 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2018733897222746431831250370438819707530354067238044164899344817034898279524016418527917033336831244602979478986613716951370571237913244403264329288144764011574062050256459 : Nat.Prime 2018733897222746431831250370438819707530354067238044164899344817034898279524016418527917033336831244602979478986613716951370571237913244403264329288144764011574062050256459 :=
  ECPP.compact_sound 2018733897222746431831250370438819707530354067238044164899344817034898279524016418527917033336831244602979478986613716951370571237913244403264329288144764011574062050256459 765327854646709297617715241695327944629726689100783203563822790828964988396685763177943987359196589220830360409502343580920753062003710716608716957414965110972987250391805 1434177111349623724686658165399511152899079737840326166749363413874406658601345656926648431034254987127829685677765848971968049053529224803384233720801940373471252473812028 1991778714318119703631247998770173980709554483226882567291942389711810763141298977136843107792163373335424201825549067348834584342695087226672231223039605001578598663743622 37050384101486770256810999971714289890213519597777714732421043593713089805965777349925953359483787092059948026098635843340961824729587411706449993298242171708008577 prime_37050384101486770256810999971714289890213519597777714732421043593713089805965777349925953359483787092059948026098635843340961824729587411706449993298242171708008577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_768572371369377918749540072864717809489776108009222241698522723640871290015281810385964992044595857066126242590152787633073088980942012563566516299407578019900309940068396845512411 : Nat.Prime 768572371369377918749540072864717809489776108009222241698522723640871290015281810385964992044595857066126242590152787633073088980942012563566516299407578019900309940068396845512411 :=
  ECPP.compact_sound 768572371369377918749540072864717809489776108009222241698522723640871290015281810385964992044595857066126242590152787633073088980942012563566516299407578019900309940068396845512411 694137103454666070171441259400828108786238150376895408711712861336060515086972478710765168434559056761503165683163131705055968186935808495373072260375148674910075934478182154760530 288883988053660004840236036597864717726102092792645293916981001018122932151512959958608722078199563594196462121800171275208999865654590515105690019478002600087761282758520226732999 376996313065469243031928018169701969456987347215643672475643517765098152902221344735936373495901917080623600083137121456033302544162900870916720050279329655723483676785747864337573 2018733897222746431831250370438819707530354067238044164899344817034898279524016418527917033336831244602979478986613716951370571237913244403264329288144764011574062050256459 prime_2018733897222746431831250370438819707530354067238044164899344817034898279524016418527917033336831244602979478986613716951370571237913244403264329288144764011574062050256459 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_32798149483574031496292370137341480367003204967672441831862943152015906820717688656711874577800680094505365020745829604147530129264321916098010826391744014564019874835310405591173088231425816815551181 : Nat.Prime 32798149483574031496292370137341480367003204967672441831862943152015906820717688656711874577800680094505365020745829604147530129264321916098010826391744014564019874835310405591173088231425816815551181 :=
  ECPP.compact_sound 32798149483574031496292370137341480367003204967672441831862943152015906820717688656711874577800680094505365020745829604147530129264321916098010826391744014564019874835310405591173088231425816815551181 2875784140885642692728368330268642504449188368477598294637616132099675249260679165328747599473747602261574216206331144695363142374160208174324316680099126835620181530400648880804756153613569480470612 5014061712309815043427515954125597462924437895621677866886849623455698489295512717037381404193693396059973878579268324321240211528285910854283695991888570393733434474781046654704390010719852846885593 8676456749326982211498002269250512826487097568100372821809654077998138792819386211258250294395041567983083954592528094402857154245547635177254728575255557520140553418328188404387329491026705066552854 768572371369377918749540072864717809489776108009222241698522723640871290015281810385964992044595857066126242590152787633073088980942012563566516299407578019900309940068396845512411 prime_768572371369377918749540072864717809489776108009222241698522723640871290015281810385964992044595857066126242590152787633073088980942012563566516299407578019900309940068396845512411 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_852751886572924818903601623570878489542083329159483487628436521952413577338659905074508739022817682399232053331424956716374865831821976524277054470678139816768266630490827607543247565453295510790122317 : Nat.Prime 852751886572924818903601623570878489542083329159483487628436521952413577338659905074508739022817682399232053331424956716374865831821976524277054470678139816768266630490827607543247565453295510790122317 :=
  ECPP.compact_sound 852751886572924818903601623570878489542083329159483487628436521952413577338659905074508739022817682399232053331424956716374865831821976524277054470678139816768266630490827607543247565453295510790122317 440078920418184947141536162817958463767266186665297024012156929543328775443674693258102752025510640431460712906517015492201374010227566990299296593719824352369409339274715033338886077464014457778286420 187877600968053652145088337521220556717196756429607443720791411657671326171828272643597388361520462834008034776530685587104062009212728062756174300390318509676124831137140387497069871656944158230992063 639541263033795255003024515455691513420195718934595713700439922555925356331215735548223149813273525008446567559250707570088886517004349172702803345879039289441159770334453287177949348087440382480015250 32798149483574031496292370137341480367003204967672441831862943152015906820717688656711874577800680094505365020745829604147530129264321916098010826391744014564019874835310405591173088231425816815551181 prime_32798149483574031496292370137341480367003204967672441831862943152015906820717688656711874577800680094505365020745829604147530129264321916098010826391744014564019874835310405591173088231425816815551181 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2825320553542811338453922512627473596800776933366283884385660474535981108931024483323634409022213342523091267406883132075555727004564633258635938656738042030892580522304633023825392843759162375812611328621954057 : Nat.Prime 2825320553542811338453922512627473596800776933366283884385660474535981108931024483323634409022213342523091267406883132075555727004564633258635938656738042030892580522304633023825392843759162375812611328621954057 :=
  ECPP.compact_sound 2825320553542811338453922512627473596800776933366283884385660474535981108931024483323634409022213342523091267406883132075555727004564633258635938656738042030892580522304633023825392843759162375812611328621954057 2825320553542811338453922512627473596800776933366283884385660474535981108931024483323634409022213342523091267406883132075555727004564633258635938656738042030892580522304633023825392843759162375812611325230859273 995142918385619251655719226283454175614620630820948397232206933529642557707754659556441031798370709414328214745777717755452433846548347123014509735419249182658976545602495116202431188832076902823132913444153021 1364374520798344159911788809376195088734453600511597727532830693815841115766658315077488231820344962865252135174303209815895940459441664875313636114356956320891571024007215559506452652910156431191225683585601778 852751886572924818903601623570878489542083329159483487628436521952413577338659905074508739022817682399232053331424956716374865831821976524277054470678139816768266630490827607543247565453295510790122317 prime_852751886572924818903601623570878489542083329159483487628436521952413577338659905074508739022817682399232053331424956716374865831821976524277054470678139816768266630490827607543247565453295510790122317 (by decide +kernel)

private theorem case_763_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 763 ∣ p - 1 → 4 * 763 ∣ q - 1 →
      p * q ∣ 2 ^ 763 - 2 ^ ((763 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (167861, 1), (74323515777853, 1), (1746518852140345553, 1), (81100940490524995434296633553178345665740792232320957, 1), (189340478259936307556926821084538798956773594080872930492012919670535867070173114738309353256564597114834763985330229063415837545856579093, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_167861
    · exact prime_74323515777853
    · exact prime_1746518852140345553
    · exact prime_81100940490524995434296633553178345665740792232320957
    · exact prime_189340478259936307556926821084538798956773594080872930492012919670535867070173114738309353256564597114834763985330229063415837545856579093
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

private theorem case_763_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 763 ∣ p - 1 → 4 * 763 ∣ q - 1 →
      p * q ∣ 2 ^ 763 + 2 ^ ((763 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (5669, 1), (228901, 1), (89585357, 1), (666184021, 1), (171857646012809566969, 1), (1193769557014682568929, 1), (26949677948560956418555434041273937193, 1), (58023940775396337496088317549973016234295004562061, 1), (17281152459916209273394846857403126828013443123767909708845521882854324109, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_5669
    · exact prime_228901
    · exact prime_89585357
    · exact prime_666184021
    · exact prime_171857646012809566969
    · exact prime_1193769557014682568929
    · exact prime_26949677948560956418555434041273937193
    · exact prime_58023940775396337496088317549973016234295004562061
    · exact prime_17281152459916209273394846857403126828013443123767909708845521882854324109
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

private theorem case_769_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 769 ∣ p - 1 → 4 * 769 ∣ q - 1 →
      p * q ∣ 2 ^ 769 - 2 ^ ((769 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(1508116661, 1), (728725553653, 1), (2825320553542811338453922512627473596800776933366283884385660474535981108931024483323634409022213342523091267406883132075555727004564633258635938656738042030892580522304633023825392843759162375812611328621954057, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_1508116661
    · exact prime_728725553653
    · exact prime_2825320553542811338453922512627473596800776933366283884385660474535981108931024483323634409022213342523091267406883132075555727004564633258635938656738042030892580522304633023825392843759162375812611328621954057
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_769_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 769 ∣ p - 1 → 4 * 769 ∣ q - 1 →
      p * q ∣ 2 ^ 769 + 2 ^ ((769 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (487854440461236965376721, 1), (43125229216737082272194634000839865996208236725833746045943422097093188432757397, 1), (29517188077834052170953044106221116308570020923227835420631391002672442490073878433983443401456573718420033869129668081257763337, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_487854440461236965376721
    · exact prime_43125229216737082272194634000839865996208236725833746045943422097093188432757397
    · exact prime_29517188077834052170953044106221116308570020923227835420631391002672442490073878433983443401456573718420033869129668081257763337
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_777_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 777 ∣ p - 1 → 4 * 777 ∣ q - 1 →
      p * q ∣ 2 ^ 777 - 2 ^ ((777 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (113, 1), (593, 1), (1429, 1), (6217, 1), (15541, 1), (231769777, 1), (1453030298001690873541, 1), (9593963676285821579895400611891812054374771943664575363659273, 1), (2045542665137096778364207476490643456949245852908375087727719195067463259500883058813451080439090860318365666443084194143701481, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_113
    · exact prime_593
    · exact prime_1429
    · exact prime_6217
    · exact prime_15541
    · exact prime_231769777
    · exact prime_1453030298001690873541
    · exact prime_9593963676285821579895400611891812054374771943664575363659273
    · exact prime_2045542665137096778364207476490643456949245852908375087727719195067463259500883058813451080439090860318365666443084194143701481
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

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_763_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_763_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_769_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_769_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_777_L p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1.window
