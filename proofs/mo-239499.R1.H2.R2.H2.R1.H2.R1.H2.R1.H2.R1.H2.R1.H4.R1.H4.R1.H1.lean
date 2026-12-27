import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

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

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_79 : Nat.Prime 79 := by
  norm_num

private theorem prime_107 : Nat.Prime 107 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_151 : Nat.Prime 151 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_193 : Nat.Prime 193 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_257 : Nat.Prime 257 := by
  norm_num

private theorem prime_337 : Nat.Prime 337 := by
  norm_num

private theorem prime_431 : Nat.Prime 431 := by
  norm_num

private theorem prime_439 : Nat.Prime 439 := by
  norm_num

private theorem prime_449 : Nat.Prime 449 := by
  norm_num

private theorem prime_457 : Nat.Prime 457 := by
  norm_num

private theorem prime_467 : Nat.Prime 467 := by
  norm_num

private theorem prime_479 : Nat.Prime 479 := by
  norm_num

private theorem prime_773 : Nat.Prime 773 := by
  norm_num

private theorem prime_1181 : Nat.Prime 1181 := by
  norm_num

private theorem prime_2357 : Nat.Prime 2357 := by
  norm_num

private theorem prime_2423 : Nat.Prime 2423 := by
  norm_num

private theorem prime_2953 : Nat.Prime 2953 := by
  norm_num

private theorem prime_3089 : Nat.Prime 3089 := by
  norm_num

private theorem prime_3319 : Nat.Prime 3319 := by
  norm_num

private theorem prime_4111 : Nat.Prime 4111 := by
  norm_num

private theorem prime_4127 : Nat.Prime 4127 := by
  norm_num

private theorem prime_4603 : Nat.Prime 4603 := by
  norm_num

private theorem prime_5581 : Nat.Prime 5581 := by
  norm_num

private theorem prime_6199 : Nat.Prime 6199 := by
  norm_num

private theorem prime_7573 : Nat.Prime 7573 := by
  norm_num

private theorem prime_8681 : Nat.Prime 8681 := by
  norm_num

private theorem prime_8941 : Nat.Prime 8941 := by
  norm_num

private theorem prime_9631 : Nat.Prime 9631 := by
  norm_num

private theorem prime_13171 : Nat.Prime 13171 := by
  apply pocklington_prime 14 13171 2 30 [(439, 1)]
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

private theorem prime_15901 : Nat.Prime 15901 := by
  apply pocklington_prime 14 15901 2 12 [(53, 1), (5, 2)]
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

private theorem prime_18013 : Nat.Prime 18013 := by
  apply pocklington_prime 15 18013 2 12 [(79, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_79
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_18413 : Nat.Prime 18413 := by
  apply pocklington_prime 15 18413 2 4 [(4603, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4603
  · decide +kernel
  · decide +kernel

private theorem prime_18859 : Nat.Prime 18859 := by
  apply pocklington_prime 15 18859 2 42 [(449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_449
  · decide +kernel
  · decide +kernel

private theorem prime_30707 : Nat.Prime 30707 := by
  apply pocklington_prime 15 30707 2 26 [(1181, 1)]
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

private theorem prime_35437 : Nat.Prime 35437 := by
  apply pocklington_prime 16 35437 2 12 [(2953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2953
  · decide +kernel
  · decide +kernel

private theorem prime_38959 : Nat.Prime 38959 := by
  apply pocklington_prime 16 38959 2 6 [(151, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_151
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_47681 : Nat.Prime 47681 := by
  apply pocklington_prime 16 47681 3 5 [(149, 1), (2, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_149
    · exact prime_2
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

private theorem prime_75731 : Nat.Prime 75731 := by
  apply pocklington_prime 17 75731 2 10 [(7573, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7573
  · decide +kernel
  · decide +kernel

private theorem prime_98227 : Nat.Prime 98227 := by
  apply pocklington_prime 17 98227 3 34 [(107, 1), (3, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_107
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_108079 : Nat.Prime 108079 := by
  apply pocklington_prime 17 108079 2 6 [(18013, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18013
  · decide +kernel
  · decide +kernel

private theorem prime_131711 : Nat.Prime 131711 := by
  apply pocklington_prime 18 131711 2 10 [(13171, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13171
  · decide +kernel
  · decide +kernel

private theorem prime_148997 : Nat.Prime 148997 := by
  apply pocklington_prime 18 148997 3 4 [(193, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_193
  · decide +kernel
  · decide +kernel

private theorem prime_183329 : Nat.Prime 183329 := by
  apply pocklington_prime 18 183329 3 17 [(337, 1), (2, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_337
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_198097 : Nat.Prime 198097 := by
  apply pocklington_prime 18 198097 2 48 [(4127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4127
  · decide +kernel
  · decide +kernel

private theorem prime_222337 : Nat.Prime 222337 := by
  apply pocklington_prime 18 222337 5 9 [(193, 1), (2, 7)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_193
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_258173 : Nat.Prime 258173 := by
  apply pocklington_prime 18 258173 3 76 [(79, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_79
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_349717 : Nat.Prime 349717 := by
  apply pocklington_prime 19 349717 3 12 [(193, 1), (151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_193
    · exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_384773 : Nat.Prime 384773 := by
  apply pocklington_prime 19 384773 3 116 [(107, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_107
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_389989 : Nat.Prime 389989 := by
  apply pocklington_prime 19 389989 2 92 [(157, 1), (3, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_513761 : Nat.Prime 513761 := by
  apply pocklington_prime 19 513761 3 95 [(13, 2), (2, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_2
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

private theorem prime_534431 : Nat.Prime 534431 := by
  apply pocklington_prime 20 534431 2 130 [(4111, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4111
  · decide +kernel
  · decide +kernel

private theorem prime_1894787 : Nat.Prime 1894787 := by
  apply pocklington_prime 21 1894787 2 782 [(2423, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2423
  · decide +kernel
  · decide +kernel

private theorem prime_2396189 : Nat.Prime 2396189 := by
  apply pocklington_prime 22 2396189 2 268 [(8941, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8941
  · decide +kernel
  · decide +kernel

private theorem prime_2593897 : Nat.Prime 2593897 := by
  apply pocklington_prime 22 2593897 2 24 [(108079, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_108079
  · decide +kernel
  · decide +kernel

private theorem prime_3007481 : Nat.Prime 3007481 := by
  apply pocklington_prime 22 3007481 2 280 [(467, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_467
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_4684597 : Nat.Prime 4684597 := by
  apply pocklington_prime 23 4684597 2 372 [(257, 1), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_257
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_4813309 : Nat.Prime 4813309 := by
  apply pocklington_prime 23 4813309 3 684 [(227, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_227
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_5024717 : Nat.Prime 5024717 := by
  apply pocklington_prime 23 5024717 2 316 [(15901, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_15901
  · decide +kernel
  · decide +kernel

private theorem prime_8751887 : Nat.Prime 8751887 := by
  apply pocklington_prime 24 8751887 2 286 [(431, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_431
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_11699671 : Nat.Prime 11699671 := by
  apply pocklington_prime 24 11699671 2 30 [(389989, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_389989
  · decide +kernel
  · decide +kernel

private theorem prime_13074403 : Nat.Prime 13074403 := by
  apply pocklington_prime 24 13074403 2 66 [(198097, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_198097
  · decide +kernel
  · decide +kernel

private theorem prime_13357787 : Nat.Prime 13357787 := by
  apply pocklington_prime 24 13357787 2 26 [(513761, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_513761
  · decide +kernel
  · decide +kernel

private theorem prime_17345047 : Nat.Prime 17345047 := by
  apply pocklington_prime 25 17345047 2 942 [(18413, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18413
  · decide +kernel
  · decide +kernel

private theorem prime_46845971 : Nat.Prime 46845971 := by
  apply pocklington_prime 26 46845971 2 10 [(4684597, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4684597
  · decide +kernel
  · decide +kernel

private theorem prime_59918471 : Nat.Prime 59918471 := by
  apply pocklington_prime 26 59918471 2 610 [(98227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_98227
  · decide +kernel
  · decide +kernel

private theorem prime_83489573 : Nat.Prime 83489573 := by
  apply pocklington_prime 27 83489573 3 2356 [(35437, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_35437
  · decide +kernel
  · decide +kernel

private theorem prime_119836943 : Nat.Prime 119836943 := by
  apply pocklington_prime 27 119836943 2 2 [(59918471, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_59918471
  · decide +kernel
  · decide +kernel

private theorem prime_352436993 : Nat.Prime 352436993 := by
  apply pocklington_prime 29 352436993 2 18688 [(18859, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18859
  · decide +kernel
  · decide +kernel

private theorem prime_1661353283 : Nat.Prime 1661353283 := by
  apply pocklington_prime 31 1661353283 2 142 [(11699671, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11699671
  · decide +kernel
  · decide +kernel

private theorem prime_4008364247 : Nat.Prime 4008364247 := by
  apply pocklington_prime 32 4008364247 2 458 [(8751887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8751887
  · decide +kernel
  · decide +kernel

private theorem prime_89713077283 : Nat.Prime 89713077283 := by
  apply pocklington_prime 37 89713077283 2 54 [(1661353283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1661353283
  · decide +kernel
  · decide +kernel

private theorem prime_120250927411 : Nat.Prime 120250927411 := by
  apply pocklington_prime 37 120250927411 2 30 [(4008364247, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4008364247
  · decide +kernel
  · decide +kernel

private theorem prime_194187680273 : Nat.Prime 194187680273 := by
  apply pocklington_prime 38 194187680273 2 257744 [(3319, 1), (227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3319
    · exact prime_227
  · decide +kernel
  · decide +kernel

private theorem prime_230972582749 : Nat.Prime 230972582749 := by
  apply pocklington_prime 38 230972582749 2 492 [(75731, 1), (6199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_75731
    · exact prime_6199
  · decide +kernel
  · decide +kernel

private theorem prime_635300595019 : Nat.Prime 635300595019 := by
  apply pocklington_prime 40 635300595019 2 342 [(47681, 1), (38959, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_47681
    · exact prime_38959
  · decide +kernel
  · decide +kernel

private theorem prime_2541202380077 : Nat.Prime 2541202380077 := by
  apply pocklington_prime 42 2541202380077 2 4 [(635300595019, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_635300595019
  · decide +kernel
  · decide +kernel

private theorem prime_4899579076687 : Nat.Prime 4899579076687 := by
  apply pocklington_prime 43 4899579076687 2 13902 [(352436993, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_352436993
  · decide +kernel
  · decide +kernel

private theorem prime_6467232316973 : Nat.Prime 6467232316973 := by
  apply pocklington_prime 43 6467232316973 2 28 [(230972582749, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_230972582749
  · decide +kernel
  · decide +kernel

private theorem prime_56407488743987 : Nat.Prime 56407488743987 := by
  apply pocklington_prime 46 56407488743987 2 470702 [(119836943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_119836943
  · decide +kernel
  · decide +kernel

private theorem prime_178072257763391 : Nat.Prime 178072257763391 := by
  apply pocklington_prime 48 178072257763391 2 13330970 [(13357787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13357787
  · decide +kernel
  · decide +kernel

private theorem prime_257756820993233 : Nat.Prime 257756820993233 := by
  apply pocklington_prime 48 257756820993233 3 103664 [(258173, 1), (9631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_258173
    · exact prime_9631
  · decide +kernel
  · decide +kernel

private theorem prime_460112373979847 : Nat.Prime 460112373979847 := by
  apply pocklington_prime 49 460112373979847 2 14 [(17345047, 1), (1894787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17345047
    · exact prime_1894787
  · decide +kernel
  · decide +kernel

private theorem prime_12261358584235567 : Nat.Prime 12261358584235567 := by
  apply pocklington_prime 54 12261358584235567 2 9868482 [(2593897, 1), (479, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2593897
    · exact prime_479
  · decide +kernel
  · decide +kernel

private theorem prime_5144071962257382313 : Nat.Prime 5144071962257382313 := by
  apply pocklington_prime 63 5144071962257382313 2 598968 [(46845971, 1), (183329, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_46845971
    · exact prime_183329
  · decide +kernel
  · decide +kernel

private theorem prime_5874431319663223997 : Nat.Prime 5874431319663223997 := by
  apply pocklington_prime 63 5874431319663223997 2 65480212 [(89713077283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_89713077283
  · decide +kernel
  · decide +kernel

private theorem prime_14402030644704405877 : Nat.Prime 14402030644704405877 := by
  apply pocklington_prime 64 14402030644704405877 3 196348164 [(3007481, 1), (29, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3007481
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_61728863547088587757 : Nat.Prime 61728863547088587757 := by
  apply pocklington_prime 66 61728863547088587757 2 12 [(5144071962257382313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5144071962257382313
  · decide +kernel
  · decide +kernel

private theorem prime_132483649389707187697 : Nat.Prime 132483649389707187697 := by
  apply pocklington_prime 67 132483649389707187697 2 103454544 [(2396189, 1), (534431, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2396189
    · exact prime_534431
  · decide +kernel
  · decide +kernel

private theorem prime_223228390147202511887 : Nat.Prime 223228390147202511887 := by
  apply pocklington_prime 68 223228390147202511887 2 38 [(5874431319663223997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5874431319663223997
  · decide +kernel
  · decide +kernel

private theorem prime_422476522225569289589 : Nat.Prime 422476522225569289589 := by
  apply pocklington_prime 69 422476522225569289589 3 7489724 [(56407488743987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_56407488743987
  · decide +kernel
  · decide +kernel

private theorem prime_635283689603233836449 : Nat.Prime 635283689603233836449 := by
  apply pocklington_prime 70 635283689603233836449 3 1582371488 [(13074403, 1), (30707, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13074403
    · exact prime_30707
  · decide +kernel
  · decide +kernel

private theorem prime_1085703842277760035377 : Nat.Prime 1085703842277760035377 := by
  apply pocklington_prime 70 1085703842277760035377 2 221591248 [(4899579076687, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4899579076687
  · decide +kernel
  · decide +kernel

private theorem prime_7969196443672401358249 : Nat.Prime 7969196443672401358249 := by
  apply pocklington_prime 73 7969196443672401358249 2 649944 [(12261358584235567, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12261358584235567
  · decide +kernel
  · decide +kernel

private theorem prime_340218011632768058005897 : Nat.Prime 340218011632768058005897 := by
  apply pocklington_prime 79 340218011632768058005897 2 2568 [(132483649389707187697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_132483649389707187697
  · decide +kernel
  · decide +kernel

private theorem prime_4863770008586469148804717 : Nat.Prime 4863770008586469148804717 := by
  apply pocklington_prime 83 4863770008586469148804717 2 752063598492 [(6467232316973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6467232316973
  · decide +kernel
  · decide +kernel

private theorem prime_32452943359600301178132061 : Nat.Prime 32452943359600301178132061 := by
  apply pocklington_prime 85 32452943359600301178132061 2 145380 [(223228390147202511887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_223228390147202511887
  · decide +kernel
  · decide +kernel

private theorem prime_60152816508538543132410929 : Nat.Prime 60152816508538543132410929 := by
  apply pocklington_prime 86 60152816508538543132410929 2 2576 [(194187680273, 1), (120250927411, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_194187680273
    · exact prime_120250927411
  · decide +kernel
  · decide +kernel

private theorem prime_126977228475728058118298989 : Nat.Prime 126977228475728058118298989 := by
  apply pocklington_prime 87 126977228475728058118298989 2 713065752468 [(178072257763391, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_178072257763391
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1078194849524312993921613457 : Nat.Prime 1078194849524312993921613457 :=
  ECPP.compact_sound 1078194849524312993921613457 0 133244268937552362289796772 999949720138271332475889635 61728863547088587757 prime_61728863547088587757 (by decide +kernel)

private theorem prime_378791300027089635677652285973 : Nat.Prime 378791300027089635677652285973 := by
  apply pocklington_prime 99 378791300027089635677652285973 3 29665326708 [(2541202380077, 1), (5024717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2541202380077
    · exact prime_5024717
  · decide +kernel
  · decide +kernel

private theorem prime_1229709024627968243622601365757 : Nat.Prime 1229709024627968243622601365757 := by
  apply pocklington_prime 100 1229709024627968243622601365757 2 1132637628 [(1085703842277760035377, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1085703842277760035377
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_51444854179496455184796787795369 : Nat.Prime 51444854179496455184796787795369 :=
  ECPP.compact_sound 51444854179496455184796787795369 50248707551202253871673967956892 40676903531584132349085125801212 3328119650847315975904098516754 60152816508538543132410929 prime_60152816508538543132410929 (by decide +kernel)

private theorem prime_80053417704764542865180196315461 : Nat.Prime 80053417704764542865180196315461 := by
  apply pocklington_prime 106 80053417704764542865180196315461 3 1320972929380 [(460112373979847, 1), (131711, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_460112373979847
    · exact prime_131711
  · decide +kernel
  · decide +kernel

private theorem prime_96735070453503140598695277318613 : Nat.Prime 96735070453503140598695277318613 := by
  apply pocklington_prime 107 96735070453503140598695277318613 2 284332596 [(340218011632768058005897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_340218011632768058005897
  · decide +kernel
  · decide +kernel

private theorem prime_9449555061101170077427022368939913 : Nat.Prime 9449555061101170077427022368939913 := by
  apply pocklington_prime 113 9449555061101170077427022368939913 2 1185760086088 [(7969196443672401358249, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7969196443672401358249
  · decide +kernel
  · decide +kernel

private theorem prime_25564774360363212740382247547878573 : Nat.Prime 25564774360363212740382247547878573 := by
  apply pocklington_prime 115 25564774360363212740382247547878573 3 5256164316 [(4863770008586469148804717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4863770008586469148804717
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13566089703953538889607584607041328953 : Nat.Prime 13566089703953538889607584607041328953 :=
  ECPP.compact_sound 13566089703953538889607584607041328953 0 8584722627191637664403734992588463833 2435236479185442641168049826355618582 1229709024627968243622601365757 prime_1229709024627968243622601365757 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7191118778349824508254412371028945175897 : Nat.Prime 7191118778349824508254412371028945175897 :=
  ECPP.compact_sound 7191118778349824508254412371028945175897 0 4225715775987420325295053518767429708183 2491865580560632663349254329101405459804 51444854179496455184796787795369 prime_51444854179496455184796787795369 (by decide +kernel)

private theorem prime_58789629528482972976195862506127739755393 : Nat.Prime 58789629528482972976195862506127739755393 := by
  apply pocklington_prime 136 58789629528482972976195862506127739755393 3 1811534592627072 [(32452943359600301178132061, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_32452943359600301178132061
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5254853403670332966083700180773009922195583 : Nat.Prime 5254853403670332966083700180773009922195583 :=
  ECPP.compact_sound 5254853403670332966083700180773009922195583 0 3430312815256725231177179998921194557602461 3573532729748602693180328754847711685349945 126977228475728058118298989 prime_126977228475728058118298989 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15764560211010998898245816829199927767991717 : Nat.Prime 15764560211010998898245816829199927767991717 :=
  ECPP.compact_sound 15764560211010998898245816829199927767991717 0 4396542720349757714949143694247404516745609 8195492856156379104083045918426724769395107 5254853403670332966083700180773009922195583 prime_5254853403670332966083700180773009922195583 (by decide +kernel)

private theorem prime_75826030662710374565563785692460133863297401 : Nat.Prime 75826030662710374565563785692460133863297401 := by
  apply pocklington_prime 146 75826030662710374565563785692460133863297401 2 783852539800 [(96735070453503140598695277318613, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_96735070453503140598695277318613
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_84469846649112104078568465034032858721490925961 : Nat.Prime 84469846649112104078568465034032858721490925961 :=
  ECPP.compact_sound 84469846649112104078568465034032858721490925961 0 73813846225043160128153635338179497824892631396 52413188802686471108448890258923257788525626741 13566089703953538889607584607041328953 prime_13566089703953538889607584607041328953 (by decide +kernel)

private theorem prime_509247621930762875582326384710562259025905345117 : Nat.Prime 509247621930762875582326384710562259025905345117 := by
  apply pocklington_prime 159 509247621930762875582326384710562259025905345117 2 6716 [(75826030662710374565563785692460133863297401, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_75826030662710374565563785692460133863297401
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_63426816261777432747224238800220784927264388997413 : Nat.Prime 63426816261777432747224238800220784927264388997413 :=
  ECPP.compact_sound 63426816261777432747224238800220784927264388997413 1 29784582434310415719801433874979393111226564201527 52571405560699488757997686364570883626849042017204 15764560211010998898245816829199927767991717 prime_15764560211010998898245816829199927767991717 (by decide +kernel)

private theorem prime_577604328152374586516377134797712142371222569427313 : Nat.Prime 577604328152374586516377134797712142371222569427313 := by
  apply pocklington_prime 169 577604328152374586516377134797712142371222569427313 3 61125029106403824 [(9449555061101170077427022368939913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9449555061101170077427022368939913
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_25309869091166757969269626399229645582418226003804957 : Nat.Prime 25309869091166757969269626399229645582418226003804957 :=
  ECPP.compact_sound 25309869091166757969269626399229645582418226003804957 0 8826883724565751056995508950568049655179205965210826 11183755249102039092203975492704805394504642229935567 84469846649112104078568465034032858721490925961 prime_84469846649112104078568465034032858721490925961 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_624642623812651812426405960963172563742148087736041839 : Nat.Prime 624642623812651812426405960963172563742148087736041839 :=
  ECPP.compact_sound 624642623812651812426405960963172563742148087736041839 624642623812651812426405960963172561393870132176617839 47248312438690685557964382960910868865583478062150897 428474812227228004451624548296777328557708304123872162 509247621930762875582326384710562259025905345117 prime_509247621930762875582326384710562259025905345117 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1309946716179913818236315000412464994029924954563815067 : Nat.Prime 1309946716179913818236315000412464994029924954563815067 :=
  ECPP.compact_sound 1309946716179913818236315000412464994029924954563815067 0 955569168172549660797224042509115199747213333653385867 102037859258819444225558181558139233206726779299200809 7191118778349824508254412371028945175897 prime_7191118778349824508254412371028945175897 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29258208669388772212475688116793282285059051030234219821 : Nat.Prime 29258208669388772212475688116793282285059051030234219821 :=
  ECPP.compact_sound 29258208669388772212475688116793282285059051030234219821 1 10360531129088217666625669258447033685568457059858380338 26764746535126149214075572192221077318151244625189832965 25309869091166757969269626399229645582418226003804957 prime_25309869091166757969269626399229645582418226003804957 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_718465738961693586785796631631504201466443547687807378613 : Nat.Prime 718465738961693586785796631631504201466443547687807378613 :=
  ECPP.compact_sound 718465738961693586785796631631504201466443547687807378613 1 161133863829673934259327114514257914491069318179160182502 680794244085174585679438003014115097565508242390843646682 63426816261777432747224238800220784927264388997413 prime_63426816261777432747224238800220784927264388997413 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26332387802449894991228119304977366833803305762363980487679 : Nat.Prime 26332387802449894991228119304977366833803305762363980487679 :=
  ECPP.compact_sound 26332387802449894991228119304977366833803305762363980487679 26332387802449894991228119304977366833803305762360589392895 19626417589195276892640634667859832267048573306666356730836 24193337706987366253688204667886335259694183293745670426602 29258208669388772212475688116793282285059051030234219821 prime_29258208669388772212475688116793282285059051030234219821 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2102877371366980959163348161122160958649555939914851902868948521 : Nat.Prime 2102877371366980959163348161122160958649555939914851902868948521 :=
  ECPP.compact_sound 2102877371366980959163348161122160958649555939914851902868948521 677013798718734583993560210706317285206873158542027390458185695 414581247483290097854266338744147473505075831312301420158183567 691751236084114307895317038974011225996872614846991581286588478 718465738961693586785796631631504201466443547687807378613 prime_718465738961693586785796631631504201466443547687807378613 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8619639961752063166966276278908227778314714735910763235950081763 : Nat.Prime 8619639961752063166966276278908227778314714735910763235950081763 :=
  ECPP.compact_sound 8619639961752063166966276278908227778314714735910763235950081763 0 6064260704894959339938178663198492552050031193938365481720193098 4847043723709118815126326566657672962709944684484751998942956243 624642623812651812426405960963172563742148087736041839 prime_624642623812651812426405960963172563742148087736041839 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20989618019408157907994274197973390265429038950846690852797503637 : Nat.Prime 20989618019408157907994274197973390265429038950846690852797503637 :=
  ECPP.compact_sound 20989618019408157907994274197973390265429038950846690852797503637 0 14856098678323092972625007052420133584444811630924797342595122135 6469471068267014567954224503734261318381279281674833111425821494 1309946716179913818236315000412464994029924954563815067 prime_1309946716179913818236315000412464994029924954563815067 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_34478559847008252667865105115632594885274778766245257481539946813 : Nat.Prime 34478559847008252667865105115632594885274778766245257481539946813 :=
  ECPP.compact_sound 34478559847008252667865105115632594885274778766245257481539946813 0 18033219945099350543123464614161041398219324018653680898334850545 8560487898832942946254703088480473596395691172200884069907098829 8619639961752063166966276278908227778314714735910763235950081763 prime_8619639961752063166966276278908227778314714735910763235950081763 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_41090223836510807942051823068327024136274119670138789591486731168713 : Nat.Prime 41090223836510807942051823068327024136274119670138789591486731168713 :=
  ECPP.compact_sound 41090223836510807942051823068327024136274119670138789591486731168713 39377605032404123011514619324762152804395886123234312571699995850408 32291223308111250506654556246451759550974836200562190411888090107039 32367477466055780110382522408522738065485061316032651752107565673901 2102877371366980959163348161122160958649555939914851902868948521 prime_2102877371366980959163348161122160958649555939914851902868948521 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_64429470975648946853137258571136773944845170899041892057632397156710343 : Nat.Prime 64429470975648946853137258571136773944845170899041892057632397156710343 :=
  ECPP.compact_sound 64429470975648946853137258571136773944845170899041892057632397156710343 64429470975648946853137258571136773944845170899041892057632397105042468 48334850404924920698482086543632097288775103717659711402632413981111249 3518110158409615182459676072414252096272984469997414162402766656448999 41090223836510807942051823068327024136274119670138789591486731168713 prime_41090223836510807942051823068327024136274119670138789591486731168713 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_98007489361984277094478121876734912314168060183388066327138432102538219597 : Nat.Prime 98007489361984277094478121876734912314168060183388066327138432102538219597 :=
  ECPP.compact_sound 98007489361984277094478121876734912314168060183388066327138432102538219597 98007489361984277094478121876734912314168060183388066327138429749678379085 36736511029155987757920658641528740026702364719255123164626777326455967875 83259463591515283721393017532732497203361756107994319130925847952391298611 26332387802449894991228119304977366833803305762363980487679 prime_26332387802449894991228119304977366833803305762363980487679 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1091803431492504846832486277706826923179735412515419565500865043600869499097193 : Nat.Prime 1091803431492504846832486277706826923179735412515419565500865043600869499097193 :=
  ECPP.compact_sound 1091803431492504846832486277706826923179735412515419565500865043600869499097193 565029708498678228486519888111160908511974296621234607204017715819876192855396 825296017956081520949959174823918534129955441146990939986690599923721432327868 576354958027890052552343014252127584067700083513404311721416359135677656382403 98007489361984277094478121876734912314168060183388066327138432102538219597 prime_98007489361984277094478121876734912314168060183388066327138432102538219597 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_45931035738581404427494679705524736207211506950303345563055661589678859015046679937 : Nat.Prime 45931035738581404427494679705524736207211506950303345563055661589678859015046679937 :=
  ECPP.compact_sound 45931035738581404427494679705524736207211506950303345563055661589678859015046679937 37533740763490752457786002595253035981455484328956164490315329514902716229031107030 32379776552554994916089739506829626213353656584298401835354193513605402048567990966 35592702574947058130918081451062836041066382238687235028948116536363929402260886167 64429470975648946853137258571136773944845170899041892057632397156710343 prime_64429470975648946853137258571136773944845170899041892057632397156710343 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10197417526905103186329796580290275819175391409873828204562281430354300641481277620655101649353 : Nat.Prime 10197417526905103186329796580290275819175391409873828204562281430354300641481277620655101649353 :=
  ECPP.compact_sound 10197417526905103186329796580290275819175391409873828204562281430354300641481277620655101649353 0 6159275019161254085667665577904255204900325242582335844265522536407531666953647362386185634517 7620614180785315916032372983278865777216696302240935980366416855045492632245228617142718960213 45931035738581404427494679705524736207211506950303345563055661589678859015046679937 prime_45931035738581404427494679705524736207211506950303345563055661589678859015046679937 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_132566427849766341422287355543773585649280088327912200643136532929208931578599391960021597807787 : Nat.Prime 132566427849766341422287355543773585649280088327912200643136532929208931578599391960021597807787 :=
  ECPP.compact_sound 132566427849766341422287355543773585649280088327912200643136532929208931578599391960021597807787 0 4068647078139501150721350295292344916231884407612904286829190825461958600985286480610664873806 97228654243840325408057659095775254653329520037241146196367902663033546175245120233995979416118 10197417526905103186329796580290275819175391409873828204562281430354300641481277620655101649353 prime_10197417526905103186329796580290275819175391409873828204562281430354300641481277620655101649353 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1477180149243558905787086932445003069795546015272891166574911224908820017796323516622204512118344064303 : Nat.Prime 1477180149243558905787086932445003069795546015272891166574911224908820017796323516622204512118344064303 :=
  ECPP.compact_sound 1477180149243558905787086932445003069795546015272891166574911224908820017796323516622204512118344064303 0 584207077860899170903715565666565304199088224087130035467278135398387594423808503937307331217702950853 1060928513999123673600970456049272435393218965364363339765850876068499108643749766578465900168834280320 132566427849766341422287355543773585649280088327912200643136532929208931578599391960021597807787 prime_132566427849766341422287355543773585649280088327912200643136532929208931578599391960021597807787 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_25117971257737475634003626199294832198803464443700241092902268154764098677376387258853987482550724100378999 : Nat.Prime 25117971257737475634003626199294832198803464443700241092902268154764098677376387258853987482550724100378999 :=
  ECPP.compact_sound 25117971257737475634003626199294832198803464443700241092902268154764098677376387258853987482550724100378999 0 20492854873803093481607176375662414824863634990986922448702373932383978047125208253187727620937869090688555 6259849148341079032378904974583527488421787673698134225133169329609423384902735311659361699365899381027956 1477180149243558905787086932445003069795546015272891166574911224908820017796323516622204512118344064303 prime_1477180149243558905787086932445003069795546015272891166574911224908820017796323516622204512118344064303 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278127257667 : Nat.Prime 200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278127257667 :=
  ECPP.compact_sound 200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278127257667 200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278075589792 93773723254002172980584906942593446057702151229320332246132202155466157140719377947331150693656423357385695 14596388486739264801064297855231000218403750610746201603806378074685270452602186336950791533145328309311928 25117971257737475634003626199294832198803464443700241092902268154764098677376387258853987482550724100378999 prime_25117971257737475634003626199294832198803464443700241092902268154764098677376387258853987482550724100378999 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_329030151749836226420262029006033130546348511706091387191261713747620304357235718421836022687920334485045807497881 : Nat.Prime 329030151749836226420262029006033130546348511706091387191261713747620304357235718421836022687920334485045807497881 :=
  ECPP.compact_sound 329030151749836226420262029006033130546348511706091387191261713747620304357235718421836022687920334485045807497881 56915202120405565532626419402751206864894000710476272843791175501712189761537797086739569815573505255893348480621 290290943692551060576716265603240905019394810504591188355209072044268685411320572738407474958318261053748313704276 34094368363395584082808231570927186125670650426282742307146388343765351586598789617709724545824988388271414959422 200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278127257667 prime_200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278127257667 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_342261112212000640757073605716423734791878278058816734052997206148242448093983898148072780574787196669044058482387963449 : Nat.Prime 342261112212000640757073605716423734791878278058816734052997206148242448093983898148072780574787196669044058482387963449 :=
  ECPP.compact_sound 342261112212000640757073605716423734791878278058816734052997206148242448093983898148072780574787196669044058482387963449 0 313874413545331394793844456234970012316966998236317821828856563500852006947519476240798873727384664876185437653400473697 190926453972935503194764412372928688395094868742760112609938920390671383541714958514221526059267840693652625982930386387 329030151749836226420262029006033130546348511706091387191261713747620304357235718421836022687920334485045807497881 prime_329030151749836226420262029006033130546348511706091387191261713747620304357235718421836022687920334485045807497881 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572408059847 : Nat.Prime 150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572408059847 :=
  ECPP.compact_sound 150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572408059847 150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572356391972 138733984408330933300867277561968538619893652196870055369213332014102284975481680290200587282700634041451921958181439716892403178 43852489147168685958457587815663531115606346958103498683696268050069168160454615297291281638367679260274614405217766068845487768 342261112212000640757073605716423734791878278058816734052997206148242448093983898148072780574787196669044058482387963449 prime_342261112212000640757073605716423734791878278058816734052997206148242448093983898148072780574787196669044058482387963449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2865038927298209034059465273345282149481834684464106308153827498280177785604477576276393940015077186255112841704294065391009149897 : Nat.Prime 2865038927298209034059465273345282149481834684464106308153827498280177785604477576276393940015077186255112841704294065391009149897 :=
  ECPP.compact_sound 2865038927298209034059465273345282149481834684464106308153827498280177785604477576276393940015077186255112841704294065391009149897 0 857465748212270184190266447928043533774641929904519079653381048684829551571973348210123073066457594342084685141620305368656688565 2042272796620079149320260835206864302381413481621658190826326365917353484376101608246114240708902415911045601853835583008383959852 150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572408059847 prime_150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572408059847 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457 : Nat.Prime 1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457 :=
  ECPP.compact_sound 1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457 352185059782134840908115313784246525509075806874999096000764600642755281663922279525749555790280054514931678644342471421340497824487830 174256272678877341778225032699873542694270459555501040402892915076852039549368790858521881566020990351864983009186964484302482201508563 492637854176137282684766107289518487310602816268656525059427916462251499858210111565778648161329495385462611920226781294598882576980570 2865038927298209034059465273345282149481834684464106308153827498280177785604477576276393940015077186255112841704294065391009149897 prime_2865038927298209034059465273345282149481834684464106308153827498280177785604477576276393940015077186255112841704294065391009149897 (by decide +kernel)

private theorem case_579_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 579 ∣ p - 1 → 4 * 579 ∣ q - 1 →
      p * q ∣ 2 ^ 579 - 2 ^ ((579 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (3089, 1), (148997, 1), (222337, 1), (349717, 1), (14402030644704405877, 1), (378791300027089635677652285973, 1), (58789629528482972976195862506127739755393, 1), (34478559847008252667865105115632594885274778766245257481539946813, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_3089
    · exact prime_148997
    · exact prime_222337
    · exact prime_349717
    · exact prime_14402030644704405877
    · exact prime_378791300027089635677652285973
    · exact prime_58789629528482972976195862506127739755393
    · exact prime_34478559847008252667865105115632594885274778766245257481539946813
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

private theorem case_579_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 579 ∣ p - 1 → 4 * 579 ∣ q - 1 →
      p * q ∣ 2 ^ 579 + 2 ^ ((579 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (773, 1), (635283689603233836449, 1), (25564774360363212740382247547878573, 1), (577604328152374586516377134797712142371222569427313, 1), (20989618019408157907994274197973390265429038950846690852797503637, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_773
    · exact prime_635283689603233836449
    · exact prime_25564774360363212740382247547878573
    · exact prime_577604328152374586516377134797712142371222569427313
    · exact prime_20989618019408157907994274197973390265429038950846690852797503637
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_589_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 589 ∣ p - 1 → 4 * 589 ∣ q - 1 →
      p * q ∣ 2 ^ 589 - 2 ^ ((589 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (229, 1), (457, 1), (2357, 1), (8681, 1), (49477, 1), (4813309, 1), (83489573, 1), (257756820993233, 1), (422476522225569289589, 1), (80053417704764542865180196315461, 1), (1091803431492504846832486277706826923179735412515419565500865043600869499097193, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_229
    · exact prime_457
    · exact prime_2357
    · exact prime_8681
    · exact prime_49477
    · exact prime_4813309
    · exact prime_83489573
    · exact prime_257756820993233
    · exact prime_422476522225569289589
    · exact prime_80053417704764542865180196315461
    · exact prime_1091803431492504846832486277706826923179735412515419565500865043600869499097193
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

private theorem case_589_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 589 ∣ p - 1 → 4 * 589 ∣ q - 1 →
      p * q ∣ 2 ^ 589 + 2 ^ ((589 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5581, 1), (384773, 1), (525313, 1), (1078194849524312993921613457, 1), (1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5581
    · exact prime_384773
    · exact prime_525313
    · exact prime_1078194849524312993921613457
    · exact prime_1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def badPrimes : List ℕ := [11, 83, 587]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem valid_block_579 : ∀ k : Fin 12,
    let m := k.val + 579
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [579, 589] := by
  decide +kernel

private theorem valid_m_mem (m : ℕ) (hlo : 578 < m)
    (hhi : m ≤ 590) (hodd : m % 2 = 1) (h9 : ¬ 9 ∣ m)
    (hbad : ∀ r ∈ badPrimes, ¬ r ∣ m) :
    m ∈ [579, 589] := by
  have hmEq : m - 579 + 579 = m := by omega
  have hmem := valid_block_579 ⟨m - 579, by omega⟩
  change (m - 579 + 579) % 2 = 1 → ¬ 9 ∣ m - 579 + 579 →
    (∀ r ∈ badPrimes, ¬ r ∣ m - 579 + 579) →
    m - 579 + 579 ∈ [579, 589] at hmem
  rw [hmEq] at hmem
  specialize hmem hodd h9 hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  rcases hmem with rfl | rfl <;> decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro m p q n hm_odd hm9 hmr3 hm495 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := valid_m_mem m hm495 hm_le hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · rcases hbranch with hL | hM
    · exact case_579_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_579_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_589_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_589_M p q n hp hq hlt hmod8 h4p h4q hM

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.window
