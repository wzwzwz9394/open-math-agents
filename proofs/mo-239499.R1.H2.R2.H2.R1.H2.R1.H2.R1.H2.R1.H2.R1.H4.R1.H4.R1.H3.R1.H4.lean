import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4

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

private theorem prime_31 : Nat.Prime 31 := by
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

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_79 : Nat.Prime 79 := by
  norm_num

private theorem prime_83 : Nat.Prime 83 := by
  norm_num

private theorem prime_101 : Nat.Prime 101 := by
  norm_num

private theorem prime_107 : Nat.Prime 107 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_127 : Nat.Prime 127 := by
  norm_num

private theorem prime_131 : Nat.Prime 131 := by
  norm_num

private theorem prime_139 : Nat.Prime 139 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_167 : Nat.Prime 167 := by
  norm_num

private theorem prime_179 : Nat.Prime 179 := by
  norm_num

private theorem prime_191 : Nat.Prime 191 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_199 : Nat.Prime 199 := by
  norm_num

private theorem prime_223 : Nat.Prime 223 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_251 : Nat.Prime 251 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_269 : Nat.Prime 269 := by
  norm_num

private theorem prime_283 : Nat.Prime 283 := by
  norm_num

private theorem prime_313 : Nat.Prime 313 := by
  norm_num

private theorem prime_337 : Nat.Prime 337 := by
  norm_num

private theorem prime_373 : Nat.Prime 373 := by
  norm_num

private theorem prime_389 : Nat.Prime 389 := by
  norm_num

private theorem prime_409 : Nat.Prime 409 := by
  norm_num

private theorem prime_421 : Nat.Prime 421 := by
  norm_num

private theorem prime_587 : Nat.Prime 587 := by
  norm_num

private theorem prime_643 : Nat.Prime 643 := by
  norm_num

private theorem prime_659 : Nat.Prime 659 := by
  norm_num

private theorem prime_673 : Nat.Prime 673 := by
  norm_num

private theorem prime_691 : Nat.Prime 691 := by
  norm_num

private theorem prime_727 : Nat.Prime 727 := by
  norm_num

private theorem prime_887 : Nat.Prime 887 := by
  norm_num

private theorem prime_937 : Nat.Prime 937 := by
  norm_num

private theorem prime_953 : Nat.Prime 953 := by
  norm_num

private theorem prime_1093 : Nat.Prime 1093 := by
  norm_num

private theorem prime_1153 : Nat.Prime 1153 := by
  norm_num

private theorem prime_1223 : Nat.Prime 1223 := by
  norm_num

private theorem prime_1399 : Nat.Prime 1399 := by
  norm_num

private theorem prime_1429 : Nat.Prime 1429 := by
  norm_num

private theorem prime_1447 : Nat.Prime 1447 := by
  norm_num

private theorem prime_1459 : Nat.Prime 1459 := by
  norm_num

private theorem prime_1511 : Nat.Prime 1511 := by
  norm_num

private theorem prime_1613 : Nat.Prime 1613 := by
  norm_num

private theorem prime_1657 : Nat.Prime 1657 := by
  norm_num

private theorem prime_2539 : Nat.Prime 2539 := by
  norm_num

private theorem prime_2549 : Nat.Prime 2549 := by
  norm_num

private theorem prime_2693 : Nat.Prime 2693 := by
  norm_num

private theorem prime_2953 : Nat.Prime 2953 := by
  norm_num

private theorem prime_3019 : Nat.Prime 3019 := by
  norm_num

private theorem prime_3361 : Nat.Prime 3361 := by
  norm_num

private theorem prime_3557 : Nat.Prime 3557 := by
  norm_num

private theorem prime_3559 : Nat.Prime 3559 := by
  norm_num

private theorem prime_3793 : Nat.Prime 3793 := by
  norm_num

private theorem prime_3797 : Nat.Prime 3797 := by
  norm_num

private theorem prime_4001 : Nat.Prime 4001 := by
  norm_num

private theorem prime_4129 : Nat.Prime 4129 := by
  norm_num

private theorem prime_4139 : Nat.Prime 4139 := by
  norm_num

private theorem prime_4259 : Nat.Prime 4259 := by
  norm_num

private theorem prime_4337 : Nat.Prime 4337 := by
  norm_num

private theorem prime_4733 : Nat.Prime 4733 := by
  norm_num

private theorem prime_5189 : Nat.Prime 5189 := by
  norm_num

private theorem prime_5581 : Nat.Prime 5581 := by
  norm_num

private theorem prime_5927 : Nat.Prime 5927 := by
  norm_num

private theorem prime_6269 : Nat.Prime 6269 := by
  norm_num

private theorem prime_9187 : Nat.Prime 9187 := by
  norm_num

private theorem prime_10993 : Nat.Prime 10993 := by
  apply pocklington_prime 14 10993 2 48 [(229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_11057 : Nat.Prime 11057 := by
  apply pocklington_prime 14 11057 2 16 [(691, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_691
  · decide +kernel
  · decide +kernel

private theorem prime_11467 : Nat.Prime 11467 := by
  apply pocklington_prime 14 11467 3 18 [(7, 2), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_11527 : Nat.Prime 11527 := by
  apply pocklington_prime 14 11527 2 102 [(113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_113
  · decide +kernel
  · decide +kernel

private theorem prime_13907 : Nat.Prime 13907 := by
  apply pocklington_prime 14 13907 2 34 [(409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_409
  · decide +kernel
  · decide +kernel

private theorem prime_15173 : Nat.Prime 15173 := by
  apply pocklington_prime 14 15173 2 4 [(3793, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3793
  · decide +kernel
  · decide +kernel

private theorem prime_19717 : Nat.Prime 19717 := by
  apply pocklington_prime 15 19717 2 12 [(53, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_20533 : Nat.Prime 20533 := by
  apply pocklington_prime 15 20533 2 12 [(59, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_59
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_25391 : Nat.Prime 25391 := by
  apply pocklington_prime 15 25391 2 10 [(2539, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2539
  · decide +kernel
  · decide +kernel

private theorem prime_26861 : Nat.Prime 26861 := by
  apply pocklington_prime 15 26861 2 20 [(79, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_79
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_26921 : Nat.Prime 26921 := by
  apply pocklington_prime 15 26921 2 40 [(673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_673
  · decide +kernel
  · decide +kernel

private theorem prime_32009 : Nat.Prime 32009 := by
  apply pocklington_prime 15 32009 2 8 [(4001, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4001
  · decide +kernel
  · decide +kernel

private theorem prime_33113 : Nat.Prime 33113 := by
  apply pocklington_prime 16 33113 2 8 [(4139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4139
  · decide +kernel
  · decide +kernel

private theorem prime_36749 : Nat.Prime 36749 := by
  apply pocklington_prime 16 36749 2 4 [(9187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9187
  · decide +kernel
  · decide +kernel

private theorem prime_37423 : Nat.Prime 37423 := by
  apply pocklington_prime 16 37423 3 154 [(3, 5)]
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

private theorem prime_37561 : Nat.Prime 37561 := by
  apply pocklington_prime 16 37561 2 120 [(313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_313
  · decide +kernel
  · decide +kernel

private theorem prime_43969 : Nat.Prime 43969 := by
  apply pocklington_prime 16 43969 2 192 [(229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_45869 : Nat.Prime 45869 := by
  apply pocklington_prime 16 45869 2 4 [(11467, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11467
  · decide +kernel
  · decide +kernel

private theorem prime_52453 : Nat.Prime 52453 := by
  apply pocklington_prime 16 52453 2 36 [(47, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_47
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_60719 : Nat.Prime 60719 := by
  apply pocklington_prime 16 60719 2 14 [(4337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4337
  · decide +kernel
  · decide +kernel

private theorem prime_60737 : Nat.Prime 60737 := by
  apply pocklington_prime 16 60737 3 13 [(73, 1), (2, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_73
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_69001 : Nat.Prime 69001 := by
  apply pocklington_prime 17 69001 3 24 [(5, 3), (23, 1)]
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

private theorem prime_70841 : Nat.Prime 70841 := by
  apply pocklington_prime 17 70841 3 35 [(23, 1), (11, 1), (2, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_23
    · exact prime_11
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_73943 : Nat.Prime 73943 := by
  apply pocklington_prime 17 73943 2 22 [(3361, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3361
  · decide +kernel
  · decide +kernel

private theorem prime_77543 : Nat.Prime 77543 := by
  apply pocklington_prime 17 77543 2 274 [(283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_283
  · decide +kernel
  · decide +kernel

private theorem prime_94547 : Nat.Prime 94547 := by
  apply pocklington_prime 17 94547 2 82 [(1153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1153
  · decide +kernel
  · decide +kernel

private theorem prime_108107 : Nat.Prime 108107 := by
  apply pocklington_prime 17 108107 2 2 [(283, 1), (191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_283
    · exact prime_191
  · decide +kernel
  · decide +kernel

private theorem prime_109717 : Nat.Prime 109717 := by
  apply pocklington_prime 17 109717 2 12 [(223, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_223
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_143141 : Nat.Prime 143141 := by
  apply pocklington_prime 18 143141 2 340 [(421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_421
  · decide +kernel
  · decide +kernel

private theorem prime_148471 : Nat.Prime 148471 := by
  apply pocklington_prime 18 148471 2 30 [(101, 1), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_101
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_164113 : Nat.Prime 164113 := by
  apply pocklington_prime 18 164113 5 39 [(263, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_263
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_179671 : Nat.Prime 179671 := by
  apply pocklington_prime 18 179671 2 30 [(113, 1), (53, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_113
    · exact prime_53
  · decide +kernel
  · decide +kernel

private theorem prime_198593 : Nat.Prime 198593 := by
  apply pocklington_prime 18 198593 3 29 [(107, 1), (2, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_107
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_281651 : Nat.Prime 281651 := by
  apply pocklington_prime 19 281651 2 50 [(131, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131
    · exact prime_43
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

private theorem prime_417383 : Nat.Prime 417383 := by
  apply pocklington_prime 19 417383 2 98 [(4259, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4259
  · decide +kernel
  · decide +kernel

private theorem prime_419953 : Nat.Prime 419953 := by
  apply pocklington_prime 19 419953 2 624 [(673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_673
  · decide +kernel
  · decide +kernel

private theorem prime_450479 : Nat.Prime 450479 := by
  apply pocklington_prime 19 450479 2 322 [(1399, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1399
  · decide +kernel
  · decide +kernel

private theorem prime_457403 : Nat.Prime 457403 := by
  apply pocklington_prime 19 457403 2 374 [(1223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1223
  · decide +kernel
  · decide +kernel

private theorem prime_472249 : Nat.Prime 472249 := by
  apply pocklington_prime 19 472249 2 504 [(937, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_937
  · decide +kernel
  · decide +kernel

private theorem prime_593627 : Nat.Prime 593627 := by
  apply pocklington_prime 20 593627 2 446 [(11, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_658303 : Nat.Prime 658303 := by
  apply pocklington_prime 20 658303 2 6 [(109717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_109717
  · decide +kernel
  · decide +kernel

private theorem prime_665029 : Nat.Prime 665029 := by
  apply pocklington_prime 20 665029 6 468 [(7, 2), (29, 1)]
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

private theorem prime_850093 : Nat.Prime 850093 := by
  apply pocklington_prime 20 850093 2 12 [(70841, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_70841
  · decide +kernel
  · decide +kernel

private theorem prime_900959 : Nat.Prime 900959 := by
  apply pocklington_prime 20 900959 2 2 [(450479, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_450479
  · decide +kernel
  · decide +kernel

private theorem prime_967319 : Nat.Prime 967319 := by
  apply pocklington_prime 20 967319 2 22 [(43969, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_43969
  · decide +kernel
  · decide +kernel

private theorem prime_1128209 : Nat.Prime 1128209 := by
  apply pocklington_prime 21 1128209 2 16 [(659, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_659
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_1685869 : Nat.Prime 1685869 := by
  apply pocklington_prime 21 1685869 2 444 [(3797, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3797
  · decide +kernel
  · decide +kernel

private theorem prime_2120051 : Nat.Prime 2120051 := by
  apply pocklington_prime 22 2120051 2 50 [(389, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_389
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_2190131 : Nat.Prime 2190131 := by
  apply pocklington_prime 22 2190131 2 190 [(11527, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11527
  · decide +kernel
  · decide +kernel

private theorem prime_2364191 : Nat.Prime 2364191 := by
  apply pocklington_prime 22 2364191 2 170 [(13907, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13907
  · decide +kernel
  · decide +kernel

private theorem prime_2852249 : Nat.Prime 2852249 := by
  apply pocklington_prime 22 2852249 2 56 [(31, 2), (53, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_53
  · decide +kernel
  · decide +kernel

private theorem prime_3941629 : Nat.Prime 3941629 := by
  apply pocklington_prime 22 3941629 2 12 [(1447, 1), (227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1447
    · exact prime_227
  · decide +kernel
  · decide +kernel

private theorem prime_4118761 : Nat.Prime 4118761 := by
  apply pocklington_prime 22 4118761 3 360 [(673, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_673
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_4981441 : Nat.Prime 4981441 := by
  apply pocklington_prime 23 4981441 2 960 [(5189, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5189
  · decide +kernel
  · decide +kernel

private theorem prime_5704499 : Nat.Prime 5704499 := by
  apply pocklington_prime 23 5704499 2 2 [(2852249, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2852249
  · decide +kernel
  · decide +kernel

private theorem prime_7221449 : Nat.Prime 7221449 := by
  apply pocklington_prime 23 7221449 2 2392 [(3019, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3019
  · decide +kernel
  · decide +kernel

private theorem prime_7938233 : Nat.Prime 7938233 := by
  apply pocklington_prime 23 7938233 2 248 [(32009, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_32009
  · decide +kernel
  · decide +kernel

private theorem prime_9963739 : Nat.Prime 9963739 := by
  apply pocklington_prime 24 9963739 2 414 [(587, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_587
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_11306569 : Nat.Prime 11306569 := by
  apply pocklington_prime 24 11306569 2 2184 [(167, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_167
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_18913529 : Nat.Prime 18913529 := by
  apply pocklington_prime 25 18913529 2 8 [(2364191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2364191
  · decide +kernel
  · decide +kernel

private theorem prime_21978377 : Nat.Prime 21978377 := by
  apply pocklington_prime 25 21978377 2 56 [(1459, 1), (269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1459
    · exact prime_269
  · decide +kernel
  · decide +kernel

private theorem prime_24049699 : Nat.Prime 24049699 := by
  apply pocklington_prime 25 24049699 2 246 [(1657, 1), (59, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1657
    · exact prime_59
  · decide +kernel
  · decide +kernel

private theorem prime_25173179 : Nat.Prime 25173179 := by
  apply pocklington_prime 25 25173179 2 1426 [(139, 1), (127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_30635873 : Nat.Prime 30635873 := by
  apply pocklington_prime 25 30635873 2 32 [(3559, 1), (269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3559
    · exact prime_269
  · decide +kernel
  · decide +kernel

private theorem prime_38160919 : Nat.Prime 38160919 := by
  apply pocklington_prime 26 38160919 2 18 [(2120051, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2120051
  · decide +kernel
  · decide +kernel

private theorem prime_52881971 : Nat.Prime 52881971 := by
  apply pocklington_prime 26 52881971 2 310 [(953, 1), (179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_953
    · exact prime_179
  · decide +kernel
  · decide +kernel

private theorem prime_54057541 : Nat.Prime 54057541 := by
  apply pocklington_prime 26 54057541 2 60 [(900959, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_900959
  · decide +kernel
  · decide +kernel

private theorem prime_76416449 : Nat.Prime 76416449 := by
  apply pocklington_prime 27 76416449 2 4288 [(251, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_251
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_152832899 : Nat.Prime 152832899 := by
  apply pocklington_prime 28 152832899 2 2 [(76416449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_76416449
  · decide +kernel
  · decide +kernel

private theorem prime_153429377 : Nat.Prime 153429377 := by
  apply pocklington_prime 28 153429377 2 10112 [(15173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_15173
  · decide +kernel
  · decide +kernel

private theorem prime_175827017 : Nat.Prime 175827017 := by
  apply pocklington_prime 28 175827017 2 8 [(21978377, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_21978377
  · decide +kernel
  · decide +kernel

private theorem prime_184673803 : Nat.Prime 184673803 := by
  apply pocklington_prime 28 184673803 2 8994 [(20533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_20533
  · decide +kernel
  · decide +kernel

private theorem prime_284926051 : Nat.Prime 284926051 := by
  apply pocklington_prime 29 284926051 2 450 [(6269, 1), (101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6269
    · exact prime_101
  · decide +kernel
  · decide +kernel

private theorem prime_349923979 : Nat.Prime 349923979 := by
  apply pocklington_prime 29 349923979 2 9522 [(36749, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36749
  · decide +kernel
  · decide +kernel

private theorem prime_457931029 : Nat.Prime 457931029 := by
  apply pocklington_prime 29 457931029 2 12 [(38160919, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_38160919
  · decide +kernel
  · decide +kernel

private theorem prime_602633653 : Nat.Prime 602633653 := by
  apply pocklington_prime 30 602633653 3 444 [(5927, 1), (229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5927
    · exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_934250183 : Nat.Prime 934250183 := by
  apply pocklington_prime 30 934250183 2 28214 [(33113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_33113
  · decide +kernel
  · decide +kernel

private theorem prime_1222663193 : Nat.Prime 1222663193 := by
  apply pocklington_prime 31 1222663193 2 8 [(152832899, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_152832899
  · decide +kernel
  · decide +kernel

private theorem prime_1600910501 : Nat.Prime 1600910501 := by
  apply pocklington_prime 31 1600910501 2 3500 [(457403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_457403
  · decide +kernel
  · decide +kernel

private theorem prime_1807320569 : Nat.Prime 1807320569 := by
  apply pocklington_prime 31 1807320569 2 34456 [(52453, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_52453
  · decide +kernel
  · decide +kernel

private theorem prime_3683352173 : Nat.Prime 3683352173 := by
  apply pocklington_prime 32 3683352173 2 22444 [(164113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_164113
  · decide +kernel
  · decide +kernel

private theorem prime_7981661881 : Nat.Prime 7981661881 := by
  apply pocklington_prime 33 7981661881 3 14760 [(29, 2), (643, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29
    · exact prime_643
  · decide +kernel
  · decide +kernel

private theorem prime_8488644517 : Nat.Prime 8488644517 := by
  apply pocklington_prime 33 8488644517 2 7524 [(1128209, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1128209
  · decide +kernel
  · decide +kernel

private theorem prime_16280233943 : Nat.Prime 16280233943 := by
  apply pocklington_prime 34 16280233943 2 266 [(69001, 1), (887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_69001
    · exact prime_887
  · decide +kernel
  · decide +kernel

private theorem prime_19707683773 : Nat.Prime 19707683773 := by
  apply pocklington_prime 35 19707683773 3 69972 [(281651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_281651
  · decide +kernel
  · decide +kernel

private theorem prime_24264128347 : Nat.Prime 24264128347 := by
  apply pocklington_prime 35 24264128347 2 138 [(175827017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_175827017
  · decide +kernel
  · decide +kernel

private theorem prime_33074236421 : Nat.Prime 33074236421 := by
  apply pocklington_prime 35 33074236421 3 4580 [(7221449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7221449
  · decide +kernel
  · decide +kernel

private theorem prime_41202153721 : Nat.Prime 41202153721 := by
  apply pocklington_prime 36 41202153721 3 4680 [(179671, 1), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_179671
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_68678181623 : Nat.Prime 68678181623 := by
  apply pocklington_prime 36 68678181623 2 38 [(1807320569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1807320569
  · decide +kernel
  · decide +kernel

private theorem prime_142710913867 : Nat.Prime 142710913867 := by
  apply pocklington_prime 38 142710913867 2 5934 [(24049699, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_24049699
  · decide +kernel
  · decide +kernel

private theorem prime_497124817351 : Nat.Prime 497124817351 := by
  apply pocklington_prime 39 497124817351 2 452550 [(1511, 1), (727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1511
    · exact prime_727
  · decide +kernel
  · decide +kernel

private theorem prime_730134391757 : Nat.Prime 730134391757 := by
  apply pocklington_prime 40 730134391757 2 5236 [(3557, 1), (199, 1), (197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_3557
    · exact prime_199
    · exact prime_197
  · decide +kernel
  · decide +kernel

private theorem prime_835388091287 : Nat.Prime 835388091287 := by
  apply pocklington_prime 40 835388091287 2 238 [(850093, 1), (4129, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_850093
    · exact prime_4129
  · decide +kernel
  · decide +kernel

private theorem prime_4981857697937 : Nat.Prime 4981857697937 := by
  apply pocklington_prime 43 4981857697937 3 99568 [(148471, 1), (337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_148471
    · exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_13160870262329 : Nat.Prime 13160870262329 := by
  apply pocklington_prime 44 13160870262329 2 184 [(967319, 1), (73943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_967319
    · exact prime_73943
  · decide +kernel
  · decide +kernel

private theorem prime_21530647083941 : Nat.Prime 21530647083941 := by
  apply pocklington_prime 45 21530647083941 2 1904260 [(11306569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11306569
  · decide +kernel
  · decide +kernel

private theorem prime_22725574006237 : Nat.Prime 22725574006237 := by
  apply pocklington_prime 45 22725574006237 3 420396 [(54057541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_54057541
  · decide +kernel
  · decide +kernel

private theorem prime_175431499170271 : Nat.Prime 175431499170271 := by
  apply pocklington_prime 48 175431499170271 2 210 [(835388091287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_835388091287
  · decide +kernel
  · decide +kernel

private theorem prime_949133700281161 : Nat.Prime 949133700281161 := by
  apply pocklington_prime 50 949133700281161 2 3668040 [(37561, 1), (83, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37561
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_951088215727633 : Nat.Prime 951088215727633 := by
  apply pocklington_prime 50 951088215727633 3 1488 [(25173179, 1), (25391, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_25173179
    · exact prime_25391
  · decide +kernel
  · decide +kernel

private theorem prime_2173672205698997 : Nat.Prime 2173672205698997 := by
  apply pocklington_prime 51 2173672205698997 2 4746724 [(457931029, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_457931029
  · decide +kernel
  · decide +kernel

private theorem prime_2347377800752541 : Nat.Prime 2347377800752541 := by
  apply pocklington_prime 52 2347377800752541 2 473380 [(108107, 1), (45869, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_108107
    · exact prime_45869
  · decide +kernel
  · decide +kernel

private theorem prime_2435789877881957 : Nat.Prime 2435789877881957 := by
  apply pocklington_prime 52 2435789877881957 2 17068 [(142710913867, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_142710913867
  · decide +kernel
  · decide +kernel

private theorem prime_8861085190774909 : Nat.Prime 8861085190774909 := by
  apply pocklington_prime 53 8861085190774909 3 5054868 [(593627, 1), (2953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_593627
    · exact prime_2953
  · decide +kernel
  · decide +kernel

private theorem prime_47015641777632629 : Nat.Prime 47015641777632629 := by
  apply pocklington_prime 56 47015641777632629 2 268 [(175431499170271, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_175431499170271
  · decide +kernel
  · decide +kernel

private theorem prime_58486928755860497 : Nat.Prime 58486928755860497 := by
  apply pocklington_prime 56 58486928755860497 2 35860144 [(60719, 1), (26861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_60719
    · exact prime_26861
  · decide +kernel
  · decide +kernel

private theorem prime_70875941522114957 : Nat.Prime 70875941522114957 := by
  apply pocklington_prime 56 70875941522114957 2 57968492 [(1222663193, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1222663193
  · decide +kernel
  · decide +kernel

private theorem prime_110945619899040211 : Nat.Prime 110945619899040211 := by
  apply pocklington_prime 57 110945619899040211 2 77790 [(9963739, 1), (143141, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9963739
    · exact prime_143141
  · decide +kernel
  · decide +kernel

private theorem prime_127579141601218693 : Nat.Prime 127579141601218693 := by
  apply pocklington_prime 57 127579141601218693 2 7836444 [(16280233943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16280233943
  · decide +kernel
  · decide +kernel

private theorem prime_529616604756887839 : Nat.Prime 529616604756887839 := by
  apply pocklington_prime 59 529616604756887839 2 558 [(949133700281161, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_949133700281161
  · decide +kernel
  · decide +kernel

private theorem prime_556338525912325157 : Nat.Prime 556338525912325157 := by
  apply pocklington_prime 59 556338525912325157 3 148148 [(5704499, 1), (658303, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5704499
    · exact prime_658303
  · decide +kernel
  · decide +kernel

private theorem prime_758260802584066297 : Nat.Prime 758260802584066297 := by
  apply pocklington_prime 60 758260802584066297 3 89326488 [(8488644517, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8488644517
  · decide +kernel
  · decide +kernel

private theorem prime_874818694179239867 : Nat.Prime 874818694179239867 := by
  apply pocklington_prime 60 874818694179239867 2 12737942 [(68678181623, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_68678181623
  · decide +kernel
  · decide +kernel

private theorem prime_1215941700789816239 : Nat.Prime 1215941700789816239 := by
  apply pocklington_prime 61 1215941700789816239 2 518 [(2347377800752541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2347377800752541
  · decide +kernel
  · decide +kernel

private theorem prime_2358010766255181659 : Nat.Prime 2358010766255181659 := by
  apply pocklington_prime 62 2358010766255181659 2 1433294 [(3941629, 1), (417383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3941629
    · exact prime_417383
  · decide +kernel
  · decide +kernel

private theorem prime_3328368596971206331 : Nat.Prime 3328368596971206331 := by
  apply pocklington_prime 62 3328368596971206331 2 30 [(110945619899040211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_110945619899040211
  · decide +kernel
  · decide +kernel

private theorem prime_8654017027215965233 : Nat.Prime 8654017027215965233 := by
  apply pocklington_prime 63 8654017027215965233 2 407184 [(349923979, 1), (60737, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_349923979
    · exact prime_60737
  · decide +kernel
  · decide +kernel

private theorem prime_146969540622112297657 : Nat.Prime 146969540622112297657 := by
  apply pocklington_prime 67 146969540622112297657 2 168 [(874818694179239867, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_874818694179239867
  · decide +kernel
  · decide +kernel

private theorem prime_169996085277139523141 : Nat.Prime 169996085277139523141 := by
  apply pocklington_prime 68 169996085277139523141 2 7895540 [(21530647083941, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_21530647083941
  · decide +kernel
  · decide +kernel

private theorem prime_519502264600162517897 : Nat.Prime 519502264600162517897 := by
  apply pocklington_prime 69 519502264600162517897 2 4072 [(127579141601218693, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_127579141601218693
  · decide +kernel
  · decide +kernel

private theorem prime_652060859321269767107 : Nat.Prime 652060859321269767107 := by
  apply pocklington_prime 70 652060859321269767107 2 20657618 [(1600910501, 1), (19717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1600910501
    · exact prime_19717
  · decide +kernel
  · decide +kernel

private theorem prime_1172553039063131123401 : Nat.Prime 1172553039063131123401 := by
  apply pocklington_prime 70 1172553039063131123401 2 3766200 [(184673803, 1), (1685869, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_184673803
    · exact prime_1685869
  · decide +kernel
  · decide +kernel

private theorem prime_1378407495740208192793 : Nat.Prime 1378407495740208192793 := by
  apply pocklington_prime 71 1378407495740208192793 2 850824 [(52881971, 1), (30635873, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_52881971
    · exact prime_30635873
  · decide +kernel
  · decide +kernel

private theorem prime_4246998329735259278357 : Nat.Prime 4246998329735259278357 := by
  apply pocklington_prime 72 4246998329735259278357 2 1276 [(3328368596971206331, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3328368596971206331
  · decide +kernel
  · decide +kernel

private theorem prime_19895620966728234618229 : Nat.Prime 19895620966728234618229 := by
  apply pocklington_prime 75 19895620966728234618229 2 1511725332 [(13160870262329, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13160870262329
  · decide +kernel
  · decide +kernel

private theorem prime_22427350087722323378563 : Nat.Prime 22427350087722323378563 := by
  apply pocklington_prime 75 22427350087722323378563 2 45114122862 [(497124817351, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_497124817351
  · decide +kernel
  · decide +kernel

private theorem prime_44185520789894155033573 : Nat.Prime 44185520789894155033573 := by
  apply pocklington_prime 76 44185520789894155033573 3 62882484 [(198593, 1), (94547, 1), (37423, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_198593
    · exact prime_94547
    · exact prime_37423
  · decide +kernel
  · decide +kernel

private theorem prime_59721686818805700276997 : Nat.Prime 59721686818805700276997 := by
  apply pocklington_prime 76 59721686818805700276997 2 112764 [(529616604756887839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_529616604756887839
  · decide +kernel
  · decide +kernel

private theorem prime_188496018199490595752269 : Nat.Prime 188496018199490595752269 := by
  apply pocklington_prime 78 188496018199490595752269 3 83338596 [(284926051, 1), (7938233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_284926051
    · exact prime_7938233
  · decide +kernel
  · decide +kernel

private theorem prime_437699213599520760003871 : Nat.Prime 437699213599520760003871 := by
  apply pocklington_prime 79 437699213599520760003871 2 7483710 [(58486928755860497, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_58486928755860497
  · decide +kernel
  · decide +kernel

private theorem prime_60610810647695095186609057 : Nat.Prime 60610810647695095186609057 := by
  apply pocklington_prime 86 60610810647695095186609057 3 137377577568 [(934250183, 1), (472249, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_934250183
    · exact prime_472249
  · decide +kernel
  · decide +kernel

private theorem prime_416591436777528383100778409 : Nat.Prime 416591436777528383100778409 := by
  apply pocklington_prime 89 416591436777528383100778409 2 1458560657272 [(3683352173, 1), (77543, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3683352173
    · exact prime_77543
  · decide +kernel
  · decide +kernel

private theorem prime_979593335915791354913977669 : Nat.Prime 979593335915791354913977669 := by
  apply pocklington_prime 90 979593335915791354913977669 3 13821239124 [(70875941522114957, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_70875941522114957
  · decide +kernel
  · decide +kernel

private theorem prime_5926025872693688636842717229 : Nat.Prime 5926025872693688636842717229 := by
  apply pocklington_prime 93 5926025872693688636842717229 3 111513836204 [(24264128347, 1), (2190131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_24264128347
    · exact prime_2190131
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11121290712709547402217347941 : Nat.Prime 11121290712709547402217347941 :=
  ECPP.compact_sound 11121290712709547402217347941 0 4283099049239307283593049114 10599565367768567136701605760 8654017027215965233 prime_8654017027215965233 (by decide +kernel)

private theorem prime_17732331930978002485174750309 : Nat.Prime 17732331930978002485174750309 := by
  apply pocklington_prime 94 17732331930978002485174750309 2 377158138452 [(47015641777632629, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_47015641777632629
  · decide +kernel
  · decide +kernel

private theorem prime_60754614874835563361004995977 : Nat.Prime 60754614874835563361004995977 := by
  apply pocklington_prime 96 60754614874835563361004995977 2 2708952 [(22427350087722323378563, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_22427350087722323378563
  · decide +kernel
  · decide +kernel

private theorem prime_793784709354397902664709783011 : Nat.Prime 793784709354397902664709783011 := by
  apply pocklington_prime 100 793784709354397902664709783011 2 57481402170 [(730134391757, 1), (18913529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_730134391757
    · exact prime_18913529
  · decide +kernel
  · decide +kernel

private theorem prime_1640554935389384844663780638581 : Nat.Prime 1640554935389384844663780638581 := by
  apply pocklington_prime 101 1640554935389384844663780638581 2 9650545380 [(169996085277139523141, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_169996085277139523141
  · decide +kernel
  · decide +kernel

private theorem prime_2814737719448826923560973464219 : Nat.Prime 2814737719448826923560973464219 := by
  apply pocklington_prime 102 2814737719448826923560973464219 2 6430758 [(437699213599520760003871, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_437699213599520760003871
  · decide +kernel
  · decide +kernel

private theorem prime_3426099998704918543571587408207 : Nat.Prime 3426099998704918543571587408207 := by
  apply pocklington_prime 102 3426099998704918543571587408207 2 1406566317487158 [(2435789877881957, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2435789877881957
  · decide +kernel
  · decide +kernel

private theorem prime_3954196054746381209991384516913 : Nat.Prime 3954196054746381209991384516913 := by
  apply pocklington_prime 102 3954196054746381209991384516913 2 3372296112 [(1172553039063131123401, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1172553039063131123401
  · decide +kernel
  · decide +kernel

private theorem prime_6608806553038710269510748680377 : Nat.Prime 6608806553038710269510748680377 := by
  apply pocklington_prime 103 6608806553038710269510748680377 3 15864 [(416591436777528383100778409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_416591436777528383100778409
  · decide +kernel
  · decide +kernel

private theorem prime_67975930709870814340875976698143 : Nat.Prime 67975930709870814340875976698143 := by
  apply pocklington_prime 106 67975930709870814340875976698143 2 28827659178938 [(2358010766255181659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2358010766255181659
  · decide +kernel
  · decide +kernel

private theorem prime_118224566525297542841279813092349 : Nat.Prime 118224566525297542841279813092349 := by
  apply pocklington_prime 107 118224566525297542841279813092349 3 1979591884 [(59721686818805700276997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_59721686818805700276997
  · decide +kernel
  · decide +kernel

private theorem prime_145907465522510894726269329310477 : Nat.Prime 145907465522510894726269329310477 := by
  apply pocklington_prime 107 145907465522510894726269329310477 3 223763569668 [(652060859321269767107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_652060859321269767107
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_211627784379168190430139459424021 : Nat.Prime 211627784379168190430139459424021 :=
  ECPP.compact_sound 211627784379168190430139459424021 0 131694500406588382984911828242808 122912433666701513322834902710036 19895620966728234618229 prime_19895620966728234618229 (by decide +kernel)

private theorem prime_231502300725909584213682219976961 : Nat.Prime 231502300725909584213682219976961 := by
  apply pocklington_prime 108 231502300725909584213682219976961 3 1575171969280 [(146969540622112297657, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_146969540622112297657
  · decide +kernel
  · decide +kernel

private theorem prime_9788534022221397265086140644532593 : Nat.Prime 9788534022221397265086140644532593 := by
  apply pocklington_prime 113 9788534022221397265086140644532593 2 144 [(67975930709870814340875976698143, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_67975930709870814340875976698143
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_47252251193067451734918461972613649 : Nat.Prime 47252251193067451734918461972613649 :=
  ECPP.compact_sound 47252251193067451734918461972613649 18779034062099710595089613455809373 44788846290363264725500139997062239 24722497483008844406867618102589494 11121290712709547402217347941 prime_11121290712709547402217347941 (by decide +kernel)

private theorem prime_47748732422699617432289123590899169 : Nat.Prime 47748732422699617432289123590899169 := by
  apply pocklington_prime 116 47748732422699617432289123590899169 2 143172389472 [(2173672205698997, 1), (153429377, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2173672205698997
    · exact prime_153429377
  · decide +kernel
  · decide +kernel

private theorem prime_95893663745856297334324146094473317 : Nat.Prime 95893663745856297334324146094473317 := by
  apply pocklington_prime 117 95893663745856297334324146094473317 2 22579162104788 [(4246998329735259278357, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4246998329735259278357
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_310920977816255460039419913999757093 : Nat.Prime 310920977816255460039419913999757093 :=
  ECPP.compact_sound 310920977816255460039419913999757093 0 21966602041784524417787688620364159 279579631408509984626533938404197123 17732331930978002485174750309 prime_17732331930978002485174750309 (by decide +kernel)

private theorem prime_3904558412002350377644918739335472321 : Nat.Prime 3904558412002350377644918739335472321 := by
  apply pocklington_prime 122 3904558412002350377644918739335472321 3 7515960329850560 [(519502264600162517897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_519502264600162517897
  · decide +kernel
  · decide +kernel

private theorem prime_28553741988774371224508895907357703063 : Nat.Prime 28553741988774371224508895907357703063 := by
  apply pocklington_prime 125 28553741988774371224508895907357703063 2 598 [(47748732422699617432289123590899169, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_47748732422699617432289123590899169
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29276550221727861459940126314463396567 : Nat.Prime 29276550221727861459940126314463396567 :=
  ECPP.compact_sound 29276550221727861459940126314463396567 0 22252841940580052512495861275813844047 23433978394152334255519120692732581016 60754614874835563361004995977 prime_60754614874835563361004995977 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_80770882737055918667612062746535170793 : Nat.Prime 80770882737055918667612062746535170793 :=
  ECPP.compact_sound 80770882737055918667612062746535170793 0 37569198480201599693618510052719458962 72741501287443444453239861775985364306 1378407495740208192793 prime_1378407495740208192793 (by decide +kernel)

private theorem prime_160313436419513291800771225812011196757 : Nat.Prime 160313436419513291800771225812011196757 := by
  apply pocklington_prime 127 160313436419513291800771225812011196757 2 40542612 [(3954196054746381209991384516913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3954196054746381209991384516913
  · decide +kernel
  · decide +kernel

private theorem prime_160424431077002264062096989541127529709 : Nat.Prime 160424431077002264062096989541127529709 := by
  apply pocklington_prime 127 160424431077002264062096989541127529709 2 26485169947092 [(1215941700789816239, 1), (4981441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1215941700789816239
    · exact prime_4981441
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_325865359346792367133545452072703725977 : Nat.Prime 325865359346792367133545452072703725977 :=
  ECPP.compact_sound 325865359346792367133545452072703725977 0 52915786363996601586565936997115231803 244867684643970702946457697300948504031 793784709354397902664709783011 prime_793784709354397902664709783011 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19663786854849498707475109364904571325657 : Nat.Prime 19663786854849498707475109364904571325657 :=
  ECPP.compact_sound 19663786854849498707475109364904571325657 19663786854849498707475109362551711485145 19555295717100553884736668669703236078537 1724454527737059491990113678319022381180 3426099998704918543571587408207 prime_3426099998704918543571587408207 (by decide +kernel)

private theorem prime_50964354773920504830972534366822148627849 : Nat.Prime 50964354773920504830972534366822148627849 := by
  apply pocklington_prime 136 50964354773920504830972534366822148627849 2 5206536 [(9788534022221397265086140644532593, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9788534022221397265086140644532593
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_55420509569730841743562672119964675042093 : Nat.Prime 55420509569730841743562672119964675042093 :=
  ECPP.compact_sound 55420509569730841743562672119964675042093 0 51743262714655023787181302776280963842159 15786599015763654670371974107598868210254 29276550221727861459940126314463396567 prime_29276550221727861459940126314463396567 (by decide +kernel)

private theorem prime_67913897408038608775501137183120705525647 : Nat.Prime 67913897408038608775501137183120705525647 := by
  apply pocklington_prime 136 67913897408038608775501137183120705525647 2 41396905366 [(1640554935389384844663780638581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1640554935389384844663780638581
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_215191435458566632240051583381390824093303 : Nat.Prime 215191435458566632240051583381390824093303 :=
  ECPP.compact_sound 215191435458566632240051583381390824093303 0 213279862695364177560448972685059539397628 58771826311274483851049621200522333724433 2814737719448826923560973464219 prime_2814737719448826923560973464219 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2841600425572364274641929371318039825261307 : Nat.Prime 2841600425572364274641929371318039825261307 :=
  ECPP.compact_sound 2841600425572364274641929371318039825261307 0 2588558830442631104408344865387268882903433 1049323336255892174644295288366979337143109 80770882737055918667612062746535170793 prime_80770882737055918667612062746535170793 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_63589040357573715730057085970702959888211649 : Nat.Prime 63589040357573715730057085970702959888211649 :=
  ECPP.compact_sound 63589040357573715730057085970702959888211649 0 36553450567482515144850673856926041690573965 39404479248815192333408480464518054726869003 325865359346792367133545452072703725977 prime_325865359346792367133545452072703725977 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_226526824567866225110097465308143321401352513 : Nat.Prime 226526824567866225110097465308143321401352513 :=
  ECPP.compact_sound 226526824567866225110097465308143321401352513 1 118514531825977162491236764239666747380438618 42718073190290047265170977392339640206520719 19663786854849498707475109364904571325657 prime_19663786854849498707475109364904571325657 (by decide +kernel)

private theorem prime_257041969786299801620663646656146078006601759 : Nat.Prime 257041969786299801620663646656146078006601759 := by
  apply pocklington_prime 148 257041969786299801620663646656146078006601759 2 1602262 [(160424431077002264062096989541127529709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_160424431077002264062096989541127529709
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5462126032610838322416094048101253805830098277 : Nat.Prime 5462126032610838322416094048101253805830098277 :=
  ECPP.compact_sound 5462126032610838322416094048101253805830098277 1 1691302069717058618343531845231997617382332327 1152517073664230499833167121951210830918806559 211627784379168190430139459424021 prime_211627784379168190430139459424021 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_100484699357185220552189578902217194323446193131 : Nat.Prime 100484699357185220552189578902217194323446193131 :=
  ECPP.compact_sound 100484699357185220552189578902217194323446193131 0 13279935870114797836697709424582678423863138568 88988898094361015921752463742793237196474779927 55420509569730841743562672119964675042093 prime_55420509569730841743562672119964675042093 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_119392378583983810147806636590501132476590273301 : Nat.Prime 119392378583983810147806636590501132476590273301 :=
  ECPP.compact_sound 119392378583983810147806636590501132476590273301 3391094784 84793822787575668361906481535351605841206879308 96252326917005419356839739550057973108305678674 95893663745856297334324146094473317 prime_95893663745856297334324146094473317 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_138363422565756698561336944054248398833321949861 : Nat.Prime 138363422565756698561336944054248398833321949861 :=
  ECPP.compact_sound 138363422565756698561336944054248398833321949861 1 109838929754232162470933845480721550318989772657 27512737854236105713175763575368653847834104866 47252251193067451734918461972613649 prime_47252251193067451734918461972613649 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1805864358442987325436850381082232676107503804909 : Nat.Prime 1805864358442987325436850381082232676107503804909 :=
  ECPP.compact_sound 1805864358442987325436850381082232676107503804909 1714719915419235306058460072411706103320509537098 7986180678186155701655933267071033081359349405 882100330393973916170603786261790580108617732891 160313436419513291800771225812011196757 prime_160313436419513291800771225812011196757 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2213814761052107176981393905492979170717264489929 : Nat.Prime 2213814761052107176981393905492979170717264489929 :=
  ECPP.compact_sound 2213814761052107176981393905492979170717264489929 1 587388041503957327880781485947128577134336321475 323670066535661642460303392090373221362703822840 138363422565756698561336944054248398833321949861 prime_138363422565756698561336944054248398833321949861 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2481601363140974496081120379258939112701697563531 : Nat.Prime 2481601363140974496081120379258939112701697563531 :=
  ECPP.compact_sound 2481601363140974496081120379258939112701697563531 598402059058053910629766715710107530673011285247 1672674935789165129845920901966606986050616832626 1433570636586145993712215910441224104698480812645 226526824567866225110097465308143321401352513 prime_226526824567866225110097465308143321401352513 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3608352310004980899232838729456993619207439693213 : Nat.Prime 3608352310004980899232838729456993619207439693213 :=
  ECPP.compact_sound 3608352310004980899232838729456993619207439693213 0 380226075799183336936765762566881596394295878038 1330766605900761798096858188558496124714635252905 2841600425572364274641929371318039825261307 prime_2841600425572364274641929371318039825261307 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_61399388187061569064852898861850408421765954345217 : Nat.Prime 61399388187061569064852898861850408421765954345217 :=
  ECPP.compact_sound 61399388187061569064852898861850408421765954345217 58642173018553962262136712688958118421375977489615 61112176309349436316432116903101870888446881918266 51889751164727956919035370915322606914425175177282 1805864358442987325436850381082232676107503804909 prime_1805864358442987325436850381082232676107503804909 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_491195105496492552518823176406016455400489061391797 : Nat.Prime 491195105496492552518823176406016455400489061391797 :=
  ECPP.compact_sound 491195105496492552518823176406016455400489061391797 491195105496492552518823176406016455400489061391796 182221625588562895884925848904985495701058176641087 364486478576027177668177979629848656712014655553828 61399388187061569064852898861850408421765954345217 prime_61399388187061569064852898861850408421765954345217 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1828732136390861007107341430206741295203663745501269 : Nat.Prime 1828732136390861007107341430206741295203663745501269 :=
  ECPP.compact_sound 1828732136390861007107341430206741295203663745501269 0 357097655651245370488274178113208760411243183881743 525257284566493660253236715041465072850233342999929 215191435458566632240051583381390824093303 prime_215191435458566632240051583381390824093303 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1964780421985970210075292676646492197654679098827313 : Nat.Prime 1964780421985970210075292676646492197654679098827313 :=
  ECPP.compact_sound 1964780421985970210075292676646492197654679098827313 419403922748360242864132536863075523129455454961970 1792465648884210883791023299032318299154350835392267 117521171772610280134130895561462638116969461210870 491195105496492552518823176406016455400489061391797 prime_491195105496492552518823176406016455400489061391797 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2785647983323845254207751394120225693446598248656299 : Nat.Prime 2785647983323845254207751394120225693446598248656299 :=
  ECPP.compact_sound 2785647983323845254207751394120225693446598248656299 0 1039962184498486823102379568749902575633859157371055 2628681812414916813120832375543742094009416158390325 3608352310004980899232838729456993619207439693213 prime_3608352310004980899232838729456993619207439693213 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3640813906439734681251807085558579888708560396695821 : Nat.Prime 3640813906439734681251807085558579888708560396695821 :=
  ECPP.compact_sound 3640813906439734681251807085558579888708560396695821 3640813906439734681251807085558579888708560396695820 2869570384162353130144984924407448179168570796298285 242678249160583533696434953953869894458509689417758 63589040357573715730057085970702959888211649 prime_63589040357573715730057085970702959888211649 (by decide +kernel)

private theorem prime_60473710844106725109678035263456697527999785193816781 : Nat.Prime 60473710844106725109678035263456697527999785193816781 := by
  apply pocklington_prime 176 60473710844106725109678035263456697527999785193816781 2 2117890918391060 [(28553741988774371224508895907357703063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_28553741988774371224508895907357703063
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_170811464852423386265059135789685820733497677003709229 : Nat.Prime 170811464852423386265059135789685820733497677003709229 :=
  ECPP.compact_sound 170811464852423386265059135789685820733497677003709229 1 14941670301584698054049947238105387439591912082312719 95817995134474579632764937119774758970655611039106141 50964354773920504830972534366822148627849 prime_50964354773920504830972534366822148627849 (by decide +kernel)

private theorem prime_867988564747274927163124868127898657976489313137639569 : Nat.Prime 867988564747274927163124868127898657976489313137639569 := by
  apply pocklington_prime 180 867988564747274927163124868127898657976489313137639569 3 3376835952 [(257041969786299801620663646656146078006601759, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_257041969786299801620663646656146078006601759
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2133412839081390646484970542670673911031353294395351587 : Nat.Prime 2133412839081390646484970542670673911031353294395351587 :=
  ECPP.compact_sound 2133412839081390646484970542670673911031353294395351587 0 1452148522629395695947221306523946852961116689179120258 505761285432917408942239626711558903294195674287274975 2481601363140974496081120379258939112701697563531 prime_2481601363140974496081120379258939112701697563531 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11151811127237992999259124929208511774035798938474391943 : Nat.Prime 11151811127237992999259124929208511774035798938474391943 :=
  ECPP.compact_sound 11151811127237992999259124929208511774035798938474391943 0 5489337167122822959735019290537664717633672795534554785 1088347718274042569093873793198217796462681332129416514 100484699357185220552189578902217194323446193131 prime_100484699357185220552189578902217194323446193131 (by decide +kernel)

private theorem prime_202958275263781955243273843384799292574480688545648464909 : Nat.Prime 202958275263781955243273843384799292574480688545648464909 := by
  apply pocklington_prime 188 202958275263781955243273843384799292574480688545648464909 2 2988464556000564 [(67913897408038608775501137183120705525647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_67913897408038608775501137183120705525647
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_501660466540518162260323994675860546292520886638794901919 : Nat.Prime 501660466540518162260323994675860546292520886638794901919 :=
  ECPP.compact_sound 501660466540518162260323994675860546292520886638794901919 0 174656112676603345542260302407921678732167136838845694366 373176943021578786926947502653008683659779189226529613321 3640813906439734681251807085558579888708560396695821 prime_3640813906439734681251807085558579888708560396695821 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_84872949971638848807617710402819021880300494298822055878413 : Nat.Prime 84872949971638848807617710402819021880300494298822055878413 :=
  ECPP.compact_sound 84872949971638848807617710402819021880300494298822055878413 0 21966852733096451332134423266145498899135097169735119100447 23507833031239349520208294406455333385391751606742726706185 1964780421985970210075292676646492197654679098827313 prime_1964780421985970210075292676646492197654679098827313 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_108778453839081946282975678030002146144211161615156030368231 : Nat.Prime 108778453839081946282975678030002146144211161615156030368231 :=
  ECPP.compact_sound 108778453839081946282975678030002146144211161615156030368231 0 57798597919183241864072305088013570304386012114959839656440 44989331677715659468619969039107934882524116089593479047849 2133412839081390646484970542670673911031353294395351587 prime_2133412839081390646484970542670673911031353294395351587 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_249735414621880169158988504658041221092146384320885262469877 : Nat.Prime 249735414621880169158988504658041221092146384320885262469877 :=
  ECPP.compact_sound 249735414621880169158988504658041221092146384320885262469877 0 155345080146204843011645299346674979313636426219281124755133 184418458023018635356222215148789470267956390001959167280677 170811464852423386265059135789685820733497677003709229 prime_170811464852423386265059135789685820733497677003709229 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15279985422721911380521434671125709130460215339599500126381211 : Nat.Prime 15279985422721911380521434671125709130460215339599500126381211 :=
  ECPP.compact_sound 15279985422721911380521434671125709130460215339599500126381211 15279985422721911380521434671125709130460215339599499975853211 866825375580347116202786025263006595648757176928102433242874 12912545014987305529980503598736961563340413166856127206226999 2785647983323845254207751394120225693446598248656299 prime_2785647983323845254207751394120225693446598248656299 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_33949179988655539523047084161131444235517551096212283683708321 : Nat.Prime 33949179988655539523047084161131444235517551096212283683708321 :=
  ECPP.compact_sound 33949179988655539523047084161131444235517551096212283683708321 1 16752499016717715005863871879923328101840706143523744000097952 6322245511940466788295774504035602678512396712203679756620518 84872949971638848807617710402819021880300494298822055878413 prime_84872949971638848807617710402819021880300494298822055878413 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_372207297755335022302479258028071907222998649293380690618131783 : Nat.Prime 372207297755335022302479258028071907222998649293380690618131783 :=
  ECPP.compact_sound 372207297755335022302479258028071907222998649293380690618131783 0 53963599044142712420153764768555964067234072959143950069486674 65702329336146666794453041399928963777231710146277544457407544 11151811127237992999259124929208511774035798938474391943 prime_11151811127237992999259124929208511774035798938474391943 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3236946720780937879253669576286469019512378777531925906703484337 : Nat.Prime 3236946720780937879253669576286469019512378777531925906703484337 :=
  ECPP.compact_sound 3236946720780937879253669576286469019512378777531925906703484337 470557472611893385475804017393804959362938633115830254296940605 3044315237816348425170584464872286182035790631850258268136618681 1562597024498563478609122691182941849145022483936990471831891048 2213814761052107176981393905492979170717264489929 prime_2213814761052107176981393905492979170717264489929 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_878329500573164212162291749617797834975959705376698384063977256833 : Nat.Prime 878329500573164212162291749617797834975959705376698384063977256833 :=
  ECPP.compact_sound 878329500573164212162291749617797834975959705376698384063977256833 335195062441296024754730432748453296548621775752717053836628062451 286348966817568814508922862977965649809184613740205472040018386185 697730329696492633183379280930348427953243682416087645007877775163 60473710844106725109678035263456697527999785193816781 prime_60473710844106725109678035263456697527999785193816781 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4851337820378876597843428326625679316367450157754623016065718912721 : Nat.Prime 4851337820378876597843428326625679316367450157754623016065718912721 :=
  ECPP.compact_sound 4851337820378876597843428326625679316367450157754623016065718912721 1299692402911332730294733762189155232417331598684153880922190086732 2511058030084705806877298613428151251450322458779656942497813473686 1426581662141732196937141854048172032748919553714561626869460422802 33949179988655539523047084161131444235517551096212283683708321 prime_33949179988655539523047084161131444235517551096212283683708321 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_945428262894066508069847724430853077519128529077327814818315003212269 : Nat.Prime 945428262894066508069847724430853077519128529077327814818315003212269 :=
  ECPP.compact_sound 945428262894066508069847724430853077519128529077327814818315003212269 0 832899506284947014630730860912000790184243142518505992387468466539549 831213800019542828059909327646941728431946265834585865869483166035275 202958275263781955243273843384799292574480688545648464909 prime_202958275263781955243273843384799292574480688545648464909 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1578212239574337313519152120722986016146758368312421691290296896053979 : Nat.Prime 1578212239574337313519152120722986016146758368312421691290296896053979 :=
  ECPP.compact_sound 1578212239574337313519152120722986016146758368312421691290296896053979 0 215056839837820044870022006060056890829593355691892306317076670956735 102084027363907768360868920939752815862358906025386882679609467537924 501660466540518162260323994675860546292520886638794901919 prime_501660466540518162260323994675860546292520886638794901919 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5319685638492854396088220430747742937444753237940335314229835670849161 : Nat.Prime 5319685638492854396088220430747742937444753237940335314229835670849161 :=
  ECPP.compact_sound 5319685638492854396088220430747742937444753237940335314229835670849161 1325089183533574359012831376471934909237883429914568536625164658034340 3001341019913425015864427565250061451137027873856354017512057141046415 3442609504625769774353003101555842964526680535249200646611732947382701 3236946720780937879253669576286469019512378777531925906703484337 prime_3236946720780937879253669576286469019512378777531925906703484337 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8555410892761706457629077410650559350113240457748526245923447924338799 : Nat.Prime 8555410892761706457629077410650559350113240457748526245923447924338799 :=
  ECPP.compact_sound 8555410892761706457629077410650559350113240457748526245923447924338799 8555410892761706457629077410650559350113240457748526245923447872670924 7477308037196497965897898151818612466284239821718025670428370116993858 400069072979560830692455093867166300767966290186309120637295701819176 15279985422721911380521434671125709130460215339599500126381211 prime_15279985422721911380521434671125709130460215339599500126381211 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_82967178405479603688294974880007109913634880379401711815482415208889229 : Nat.Prime 82967178405479603688294974880007109913634880379401711815482415208889229 :=
  ECPP.compact_sound 82967178405479603688294974880007109913634880379401711815482415208889229 0 82694239727471715366445462237434815500533197840522269554483984968050316 14605981880488066759837035181770277733898756484753281232062802203965232 108778453839081946282975678030002146144211161615156030368231 prime_108778453839081946282975678030002146144211161615156030368231 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_345345106353358997594818519281724222850561372495259876811052867376351613 : Nat.Prime 345345106353358997594818519281724222850561372495259876811052867376351613 :=
  ECPP.compact_sound 345345106353358997594818519281724222850561372495259876811052867376351613 345345106353358997594818519281724222850561372495259876811052867324683738 126412145221062836590791313385315552423625985641282597859169461600509555 173326380155905438853267649739288739519465613192190395777168388353756727 878329500573164212162291749617797834975959705376698384063977256833 prime_878329500573164212162291749617797834975959705376698384063977256833 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15398711604884385281708228811237674391049553351451559978302425543936949577 : Nat.Prime 15398711604884385281708228811237674391049553351451559978302425543936949577 :=
  ECPP.compact_sound 15398711604884385281708228811237674391049553351451559978302425543936949577 0 12505974180439487740877084505895535509569178977966582840391396800247904327 15000210178448995217758912465687114401404427132431660910346840797772726589 372207297755335022302479258028071907222998649293380690618131783 prime_372207297755335022302479258028071907222998649293380690618131783 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3900672976261189877833475175287075097099207007267182662344818859066920699457 : Nat.Prime 3900672976261189877833475175287075097099207007267182662344818859066920699457 :=
  ECPP.compact_sound 3900672976261189877833475175287075097099207007267182662344818859066920699457 3900672976261189877833475175287075097099207007267182662344818859063529604673 2106976719941210952395910789809187082717581244453665355272106722016639298095 585235455398730063809366425107688669455131058876103421391823908560470079926 345345106353358997594818519281724222850561372495259876811052867376351613 prime_345345106353358997594818519281724222850561372495259876811052867376351613 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12483394643142182903739242125414906810202015562701267095825577058202864929589 : Nat.Prime 12483394643142182903739242125414906810202015562701267095825577058202864929589 :=
  ECPP.compact_sound 12483394643142182903739242125414906810202015562701267095825577058202864929589 0 5647557364480165502623486770385352185146107394698624442832620049238608532408 10429054505888973654943971186303856284633352602287667641327579568460614765364 4851337820378876597843428326625679316367450157754623016065718912721 prime_4851337820378876597843428326625679316367450157754623016065718912721 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_399468628580549852919655748013277017925646568971317456324096155715875901171501 : Nat.Prime 399468628580549852919655748013277017925646568971317456324096155715875901171501 :=
  ECPP.compact_sound 399468628580549852919655748013277017925646568971317456324096155715875901171501 51667875 173448262763428341466862173438559402232526340160647398706434395609609781459729 386390367275867934424294335101936514121194543561217187781477953220124368781284 12483394643142182903739242125414906810202015562701267095825577058202864929589 prime_12483394643142182903739242125414906810202015562701267095825577058202864929589 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_416231649934245913781293088447705842139694096727736193043684377068555557035061 : Nat.Prime 416231649934245913781293088447705842139694096727736193043684377068555557035061 :=
  ECPP.compact_sound 416231649934245913781293088447705842139694096727736193043684377068555557035061 0 115277792839565750706997908488539572713242185401151508511914116960069899327178 159352625526230218486957617836129625128153229206497709166440759822450620985376 1578212239574337313519152120722986016146758368312421691290296896053979 prime_1578212239574337313519152120722986016146758368312421691290296896053979 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1239452537550808288249079720930413534943035207894657500153070319066681282243033 : Nat.Prime 1239452537550808288249079720930413534943035207894657500153070319066681282243033 :=
  ECPP.compact_sound 1239452537550808288249079720930413534943035207894657500153070319066681282243033 1 940859742777680849715175328774439196183412069895962564716069255625255869594924 23917349192716863939943466559237462708262580558950004276490159477708978120211 5319685638492854396088220430747742937444753237940335314229835670849161 prime_5319685638492854396088220430747742937444753237940335314229835670849161 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6391498057288797646714491968212432286808214414863357086166984009492413866866181 : Nat.Prime 6391498057288797646714491968212432286808214414863357086166984009492413866866181 :=
  ECPP.compact_sound 6391498057288797646714491968212432286808214414863357086166984009492413866866181 0 5157210366827876611858973664256023286720101184661027548979094125291039826697249 3708406884870512790000009109112002411918249125569152166938902198080663669446939 399468628580549852919655748013277017925646568971317456324096155715875901171501 prime_399468628580549852919655748013277017925646568971317456324096155715875901171501 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_16468105929708791186367020177491697164481769271186906336213462729603479602141137 : Nat.Prime 16468105929708791186367020177491697164481769271186906336213462729603479602141137 :=
  ECPP.compact_sound 16468105929708791186367020177491697164481769271186906336213462729603479602141137 0 7736974291395588563931839078133089995825845600451515712185337387953142951242184 3928154947747072694024558059881510226595375955532788546053839977894659825949080 15398711604884385281708228811237674391049553351451559978302425543936949577 prime_15398711604884385281708228811237674391049553351451559978302425543936949577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1137686654197405981115179570341812947051859184353525527527173135509597044771756239 : Nat.Prime 1137686654197405981115179570341812947051859184353525527527173135509597044771756239 :=
  ECPP.compact_sound 1137686654197405981115179570341812947051859184353525527527173135509597044771756239 411796486095064968901604951606253397900492098777408191976184478846221146444483681 874401318640287610515317519662601534930806153030629449402721256141431353337711049 515300797338728621777191258820101635673113370357090705800845158023579864139898374 6391498057288797646714491968212432286808214414863357086166984009492413866866181 prime_6391498057288797646714491968212432286808214414863357086166984009492413866866181 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_77323353608284863403150817040930314294291149972109317262405018115863298721488023177 : Nat.Prime 77323353608284863403150817040930314294291149972109317262405018115863298721488023177 :=
  ECPP.compact_sound 77323353608284863403150817040930314294291149972109317262405018115863298721488023177 57166957537304164975952596568725692331424232814881304367719524817844315744709127144 70145788722390115362645079925966639193847293504528009389385787963412885576124614172 73403310755246117737789293050450282888012986237767090325722410796580999785832959230 416231649934245913781293088447705842139694096727736193043684377068555557035061 prime_416231649934245913781293088447705842139694096727736193043684377068555557035061 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3073198072006781657306423232253456974109678694152526964971065219233524077028104641199 : Nat.Prime 3073198072006781657306423232253456974109678694152526964971065219233524077028104641199 :=
  ECPP.compact_sound 3073198072006781657306423232253456974109678694152526964971065219233524077028104641199 0 1256933507424253563491388064408383856411607100794894349867405947113725769676232381508 290830393889481498414537037074262393549670896787060786260404502504133049021027903453 945428262894066508069847724430853077519128529077327814818315003212269 prime_945428262894066508069847724430853077519128529077327814818315003212269 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5068937651523967341777166205033275299533521084549804895497707584432255841537701669917 : Nat.Prime 5068937651523967341777166205033275299533521084549804895497707584432255841537701669917 :=
  ECPP.compact_sound 5068937651523967341777166205033275299533521084549804895497707584432255841537701669917 5068937651523967341777166205033275299533521084549804895497707584432255841537650002042 308737457447159041609004008952108263313670672628806960671388094249616537372561409247 2858534070000337131205070356304469675030747238751476344463004747837318431790862916040 8555410892761706457629077410650559350113240457748526245923447924338799 prime_8555410892761706457629077410650559350113240457748526245923447924338799 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20598954560898232694071441300608865219320970491248705594430582336199493212346336530183 : Nat.Prime 20598954560898232694071441300608865219320970491248705594430582336199493212346336530183 :=
  ECPP.compact_sound 20598954560898232694071441300608865219320970491248705594430582336199493212346336530183 1419356234545510457121748302544035755560262198118344408219779538265087048628243775834 833878194475641885832097074811372731068291492729312131590052313798147947561999910794 8962229442613907669133427981565253720235343195310385317697809564463328683445980433844 1137686654197405981115179570341812947051859184353525527527173135509597044771756239 prime_1137686654197405981115179570341812947051859184353525527527173135509597044771756239 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_240739006533447963957906284464662374998976756832437206308450431707508423995797637504481 : Nat.Prime 240739006533447963957906284464662374998976756832437206308450431707508423995797637504481 :=
  ECPP.compact_sound 240739006533447963957906284464662374998976756832437206308450431707508423995797637504481 178001683987471291379677896483527809860836057072630903996261734206449267056239884083739 151720033946195357612973359571289429922505191435889190183336090902113487651287952616923 229085094930464221127163587886098574727169095243575980968344553925329043210490967746365 16468105929708791186367020177491697164481769271186906336213462729603479602141137 prime_16468105929708791186367020177491697164481769271186906336213462729603479602141137 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_454833314657003685281350638373511632168232425341716834261992887744499471618414701161551 : Nat.Prime 454833314657003685281350638373511632168232425341716834261992887744499471618414701161551 :=
  ECPP.compact_sound 454833314657003685281350638373511632168232425341716834261992887744499471618414701161551 454833314657003685281350638373511632168232425341716834261992887744499471618411310066767 366345908234584134646256329489904008803222413795848642803540789070260410186676743397792 114954673928149495603832022986051468058515999532455874210264495366810739349652062274444 3073198072006781657306423232253456974109678694152526964971065219233524077028104641199 prime_3073198072006781657306423232253456974109678694152526964971065219233524077028104641199 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1341861300192763097396671419778288022325511401284024810965623227290047149042604247603546569241 : Nat.Prime 1341861300192763097396671419778288022325511401284024810965623227290047149042604247603546569241 :=
  ECPP.compact_sound 1341861300192763097396671419778288022325511401284024810965623227290047149042604247603546569241 408512123250292724635395745050324203199909999309728418338962985564217177446206939252816541437 856285129739463432403101888259608373562074998019709706799785103504570929230401981293619185370 693942391633411061772220955656472210671135623107241806311519353985822139613231752133876131931 20598954560898232694071441300608865219320970491248705594430582336199493212346336530183 prime_20598954560898232694071441300608865219320970491248705594430582336199493212346336530183 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1595691979172161609162719322770167138345332213666057414503578508616854257707646030531789249329 : Nat.Prime 1595691979172161609162719322770167138345332213666057414503578508616854257707646030531789249329 :=
  ECPP.compact_sound 1595691979172161609162719322770167138345332213666057414503578508616854257707646030531789249329 0 354786023978290430639582702120456023597903914671261239003601726872952650637401270716697819433 910352903994227255426810441434284328873687267051130521841962657183786305935085863093073580432 3900672976261189877833475175287075097099207007267182662344818859066920699457 prime_3900672976261189877833475175287075097099207007267182662344818859066920699457 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_62250349884917964724813744246096791699183698928167908162434360888965948441094090955631134749697 : Nat.Prime 62250349884917964724813744246096791699183698928167908162434360888965948441094090955631134749697 :=
  ECPP.compact_sound 62250349884917964724813744246096791699183698928167908162434360888965948441094090955631134749697 0 16094709768658142199081231905142945847341814227789547541256859707376985500196826714711018459528 57044882503122465401468021889500485748827592784341635823957911809412296660349244360120244393542 5068937651523967341777166205033275299533521084549804895497707584432255841537701669917 prime_5068937651523967341777166205033275299533521084549804895497707584432255841537701669917 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_952950253603865274766735941461463081861214295918429267490803202767625046758831420092448101625487 : Nat.Prime 952950253603865274766735941461463081861214295918429267490803202767625046758831420092448101625487 :=
  ECPP.compact_sound 952950253603865274766735941461463081861214295918429267490803202767625046758831420092448101625487 0 900280858711308049478555024731847469976910780840656716312209284250205665454843814577519588734811 274826506905046977324737615016823627528719954187890078543697344183355770674405967384146316823921 454833314657003685281350638373511632168232425341716834261992887744499471618414701161551 prime_454833314657003685281350638373511632168232425341716834261992887744499471618414701161551 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2197733797377984807006940021496769038305919295224557502547852481753320974546651604683435891427055507 : Nat.Prime 2197733797377984807006940021496769038305919295224557502547852481753320974546651604683435891427055507 :=
  ECPP.compact_sound 2197733797377984807006940021496769038305919295224557502547852481753320974546651604683435891427055507 0 1499203985604156568912372892849658238595377507703233255151661812121100984199346210593394797399905493 913537201997967884242846333030631284946293471791517914763156983552621315491133645372153729287117148 1595691979172161609162719322770167138345332213666057414503578508616854257707646030531789249329 prime_1595691979172161609162719322770167138345332213666057414503578508616854257707646030531789249329 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_303182678282212279825961876704811139041221960653567789285063407825832207181446954704721514794438515625951337 : Nat.Prime 303182678282212279825961876704811139041221960653567789285063407825832207181446954704721514794438515625951337 :=
  ECPP.compact_sound 303182678282212279825961876704811139041221960653567789285063407825832207181446954704721514794438515625951337 0 263968976456220850191559087676071818679478692530306526132845745923965564637892995102895567748549580535259338 235127129191131984496285141766658077958635042020721059180687519498370570944282988922356985241685745724407920 2197733797377984807006940021496769038305919295224557502547852481753320974546651604683435891427055507 prime_2197733797377984807006940021496769038305919295224557502547852481753320974546651604683435891427055507 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_336575817204273161568891597108965660405815739531154184538419609965137886093710144253922126501165204162522427 : Nat.Prime 336575817204273161568891597108965660405815739531154184538419609965137886093710144253922126501165204162522427 :=
  ECPP.compact_sound 336575817204273161568891597108965660405815739531154184538419609965137886093710144253922126501165204162522427 336575817204273161568891597108965660405815739531154184538419609965137886093710144253922126501165200771427643 202938562363433410418437473881642790499688105113554773709210517468076650290652402015114189478200079151666502 269964330846118609467648057008511715206438051381631146212679564361033173828488930577254123309093424194473297 1341861300192763097396671419778288022325511401284024810965623227290047149042604247603546569241 prime_1341861300192763097396671419778288022325511401284024810965623227290047149042604247603546569241 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4525456102533552398712046438163340487062930996857625366215634396485068371513148270965288171000967071053582171 : Nat.Prime 4525456102533552398712046438163340487062930996857625366215634396485068371513148270965288171000967071053582171 :=
  ECPP.compact_sound 4525456102533552398712046438163340487062930996857625366215634396485068371513148270965288171000967071053582171 4525456102533552398712046438163340487062930996857625366215634396485068371513148270965288171000967071001914296 1523745612843692888145800838996903722152556831245616028030509484553073617222262311229262213611270503965991563 1649065628934102804122792968522964276230063394958614397460434452928359109093168469604226166995122195252467866 62250349884917964724813744246096791699183698928167908162434360888965948441094090955631134749697 prime_62250349884917964724813744246096791699183698928167908162434360888965948441094090955631134749697 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6731516344085463231377831942179313208116314790623083685990812032214212777679380815788095578281535691988213181 : Nat.Prime 6731516344085463231377831942179313208116314790623083685990812032214212777679380815788095578281535691988213181 :=
  ECPP.compact_sound 6731516344085463231377831942179313208116314790623083685990812032214212777679380815788095578281535691988213181 3397176945663020568036077447484274569515215075900360847685652136199780014252013095629281906119622373285951126 6689435629275544731838456949338140721241191367977031121795404809062100296635505568089370551423368688835929509 64780071118913834912433375062963830255150870754667332896406471586590790472056132477034890484399535508577188 336575817204273161568891597108965660405815739531154184538419609965137886093710144253922126501165204162522427 prime_336575817204273161568891597108965660405815739531154184538419609965137886093710144253922126501165204162522427 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7897098607616824610419066807439209917025119496391653517488834715891610476355802574044647409258861430902366177 : Nat.Prime 7897098607616824610419066807439209917025119496391653517488834715891610476355802574044647409258861430902366177 :=
  ECPP.compact_sound 7897098607616824610419066807439209917025119496391653517488834715891610476355802574044647409258861430902366177 0 6891009636471085891225368715504983870647045119591774060533641068413170808142912966154510291410408610014050192 1977148167975949397938034905377211987858603349024535932543783821726926626759778168946591078064095155400573526 952950253603865274766735941461463081861214295918429267490803202767625046758831420092448101625487 prime_952950253603865274766735941461463081861214295918429267490803202767625046758831420092448101625487 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3766916035833225339169894867148503130420981999778818727918035303138558823658264533370613649962816881580380185601 : Nat.Prime 3766916035833225339169894867148503130420981999778818727918035303138558823658264533370613649962816881580380185601 :=
  ECPP.compact_sound 3766916035833225339169894867148503130420981999778818727918035303138558823658264533370613649962816881580380185601 3766916035833225339169894867148503130420981999778818727918035303138558823658264533370613649962816881576989090817 2893957479670154161033572427025147590203745321125266033583784896664490317716880184972778594464385663255535055904 17343418544746243449700131600027280369226578531482732555483987408341695820691529399785974609323548867839641516 7897098607616824610419066807439209917025119496391653517488834715891610476355802574044647409258861430902366177 prime_7897098607616824610419066807439209917025119496391653517488834715891610476355802574044647409258861430902366177 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1991192259731962399777941652226572190723578667891112727077405883147535079678863024000173272106926414362108531589143 : Nat.Prime 1991192259731962399777941652226572190723578667891112727077405883147535079678863024000173272106926414362108531589143 :=
  ECPP.compact_sound 1991192259731962399777941652226572190723578667891112727077405883147535079678863024000173272106926414362108531589143 1991192259731962399777941652226572190723578667891112727077405883147535079678863024000173272106926414362108479921268 836003916977210772327826875250004192520761295187342364881788154907496842060761572679248660594457997085689681490789 669337768075546470490844209818475630342495063530689873640270076373261194159694029465045965658967905851308690103908 303182678282212279825961876704811139041221960653567789285063407825832207181446954704721514794438515625951337 prime_303182678282212279825961876704811139041221960653567789285063407825832207181446954704721514794438515625951337 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_333792451990407231761093272400669225744640690029231425922973367799783562296501648989569435524674143293924829963142148311 : Nat.Prime 333792451990407231761093272400669225744640690029231425922973367799783562296501648989569435524674143293924829963142148311 :=
  ECPP.compact_sound 333792451990407231761093272400669225744640690029231425922973367799783562296501648989569435524674143293924829963142148311 333792451990407231761093272400669225744640690029231425922973367799783562296501648989569435524674143293924829959751053527 29403017432789653875314524973953848355802512814247905142835115420039868032246284625017393697826830414903328014346340594 254253740879216158748437770516324099093702000549022084660892464441369619872678366226772794752674098752504382259779831746 4525456102533552398712046438163340487062930996857625366215634396485068371513148270965288171000967071053582171 prime_4525456102533552398712046438163340487062930996857625366215634396485068371513148270965288171000967071053582171 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12016528271654660343399357806424092126807064841052331333227040016811008206162916708584196936458270068410362210849269617417 : Nat.Prime 12016528271654660343399357806424092126807064841052331333227040016811008206162916708584196936458270068410362210849269617417 :=
  ECPP.compact_sound 12016528271654660343399357806424092126807064841052331333227040016811008206162916708584196936458270068410362210849269617417 7998239355677110174717240624665535668483028868590613578770315927569734784553751541207076926472481099756515585978670331193 4703962439414497164467927804416031412621099706934266244794335041045470626313400446029114445172621522394069931287839368475 681625351388126780450775123977666357676296853320804958864294579958958085486117138029056049996256902903330849763937118383 333792451990407231761093272400669225744640690029231425922973367799783562296501648989569435524674143293924829963142148311 prime_333792451990407231761093272400669225744640690029231425922973367799783562296501648989569435524674143293924829963142148311 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_107773378626413191754138681045904178924951040854961203017588211491247552655545558337263015187071949868548958480669349450861 : Nat.Prime 107773378626413191754138681045904178924951040854961203017588211491247552655545558337263015187071949868548958480669349450861 :=
  ECPP.compact_sound 107773378626413191754138681045904178924951040854961203017588211491247552655545558337263015187071949868548958480669349450861 90025856119844951546542500582413444924859635751508463359102266818058936555784028659308089813424667999702310156857970506465 101919236354296463049456371019933377230707294490144244811103883403316230891780338813507152938248522122384890151247107583452 68028821277141885281661933451670842412097376871824150317460270001740288028598015464685116623949446006322009422669427213288 1991192259731962399777941652226572190723578667891112727077405883147535079678863024000173272106926414362108531589143 prime_1991192259731962399777941652226572190723578667891112727077405883147535079678863024000173272106926414362108531589143 (by decide +kernel)

private theorem case_637_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 637 ∣ p - 1 → 4 * 637 ∣ q - 1 →
      p * q ∣ 2 ^ 637 - 2 ^ ((637 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (197, 1), (1093, 2), (1613, 1), (665029, 1), (19707683773, 1), (8861085190774909, 1), (231502300725909584213682219976961, 1), (310920977816255460039419913999757093, 1), (1239452537550808288249079720930413534943035207894657500153070319066681282243033, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_197
    · exact prime_1093
    · exact prime_1613
    · exact prime_665029
    · exact prime_19707683773
    · exact prime_8861085190774909
    · exact prime_231502300725909584213682219976961
    · exact prime_310920977816255460039419913999757093
    · exact prime_1239452537550808288249079720930413534943035207894657500153070319066681282243033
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

private theorem case_637_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 637 ∣ p - 1 → 4 * 637 ∣ q - 1 →
      p * q ∣ 2 ^ 637 + 2 ^ ((637 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(53, 1), (113, 1), (157, 1), (2549, 1), (4733, 1), (41202153721, 1), (4981857697937, 1), (556338525912325157, 1), (1828732136390861007107341430206741295203663745501269, 1), (240739006533447963957906284464662374998976756832437206308450431707508423995797637504481, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_53
    · exact prime_113
    · exact prime_157
    · exact prime_2549
    · exact prime_4733
    · exact prime_41202153721
    · exact prime_4981857697937
    · exact prime_556338525912325157
    · exact prime_1828732136390861007107341430206741295203663745501269
    · exact prime_240739006533447963957906284464662374998976756832437206308450431707508423995797637504481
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

private theorem case_643_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 643 ∣ p - 1 → 4 * 643 ∣ q - 1 →
      p * q ∣ 2 ^ 643 - 2 ^ ((643 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (7981661881, 1), (60610810647695095186609057, 1), (5926025872693688636842717229, 1), (3904558412002350377644918739335472321, 1), (5462126032610838322416094048101253805830098277, 1), (119392378583983810147806636590501132476590273301, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_7981661881
    · exact prime_60610810647695095186609057
    · exact prime_5926025872693688636842717229
    · exact prime_3904558412002350377644918739335472321
    · exact prime_5462126032610838322416094048101253805830098277
    · exact prime_119392378583983810147806636590501132476590273301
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

private theorem case_651_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 651 ∣ p - 1 → 4 * 651 ∣ q - 1 →
      p * q ∣ 2 ^ 651 + 2 ^ ((651 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (113, 1), (373, 1), (1429, 1), (5581, 1), (384773, 1), (951088215727633, 1), (867988564747274927163124868127898657976489313137639569, 1), (6731516344085463231377831942179313208116314790623083685990812032214212777679380815788095578281535691988213181, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_113
    · exact prime_373
    · exact prime_1429
    · exact prime_5581
    · exact prime_384773
    · exact prime_951088215727633
    · exact prime_867988564747274927163124868127898657976489313137639569
    · exact prime_6731516344085463231377831942179313208116314790623083685990812032214212777679380815788095578281535691988213181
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

private theorem case_661_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 661 ∣ p - 1 → 4 * 661 ∣ q - 1 →
      p * q ∣ 2 ^ 661 - 2 ^ ((661 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (22725574006237, 1), (6608806553038710269510748680377, 1), (118224566525297542841279813092349, 1), (107773378626413191754138681045904178924951040854961203017588211491247552655545558337263015187071949868548958480669349450861, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_22725574006237
    · exact prime_6608806553038710269510748680377
    · exact prime_118224566525297542841279813092349
    · exact prime_107773378626413191754138681045904178924951040854961203017588211491247552655545558337263015187071949868548958480669349450861
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_673_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 673 ∣ p - 1 → 4 * 673 ∣ q - 1 →
      p * q ∣ 2 ^ 673 - 2 ^ ((673 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(2693, 1), (26921, 1), (419953, 1), (4118761, 1), (82967178405479603688294974880007109913634880379401711815482415208889229, 1), (3766916035833225339169894867148503130420981999778818727918035303138558823658264533370613649962816881580380185601, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2693
    · exact prime_26921
    · exact prime_419953
    · exact prime_4118761
    · exact prime_82967178405479603688294974880007109913634880379401711815482415208889229
    · exact prime_3766916035833225339169894867148503130420981999778818727918035303138558823658264533370613649962816881580380185601
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_687_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 687 ∣ p - 1 → 4 * 687 ∣ q - 1 →
      p * q ∣ 2 ^ 687 - 2 ^ ((687 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (10993, 1), (602633653, 1), (33074236421, 1), (758260802584066297, 1), (44185520789894155033573, 1), (188496018199490595752269, 1), (979593335915791354913977669, 1), (145907465522510894726269329310477, 1), (249735414621880169158988504658041221092146384320885262469877, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_10993
    · exact prime_602633653
    · exact prime_33074236421
    · exact prime_758260802584066297
    · exact prime_44185520789894155033573
    · exact prime_188496018199490595752269
    · exact prime_979593335915791354913977669
    · exact prime_145907465522510894726269329310477
    · exact prime_249735414621880169158988504658041221092146384320885262469877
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

private theorem case_691_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 691 ∣ p - 1 → 4 * 691 ∣ q - 1 →
      p * q ∣ 2 ^ 691 + 2 ^ ((691 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(11057, 1), (77323353608284863403150817040930314294291149972109317262405018115863298721488023177, 1), (12016528271654660343399357806424092126807064841052331333227040016811008206162916708584196936458270068410362210849269617417, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_11057
    · exact prime_77323353608284863403150817040930314294291149972109317262405018115863298721488023177
    · exact prime_12016528271654660343399357806424092126807064841052331333227040016811008206162916708584196936458270068410362210849269617417
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H4 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_637_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_637_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_643_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_651_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_661_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_673_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_687_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_691_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H4 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4.window
