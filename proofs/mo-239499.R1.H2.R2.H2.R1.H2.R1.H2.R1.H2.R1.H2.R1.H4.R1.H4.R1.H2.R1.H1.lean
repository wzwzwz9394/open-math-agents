import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1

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

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_139 : Nat.Prime 139 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_757 : Nat.Prime 757 := by
  norm_num

private theorem prime_1907 : Nat.Prime 1907 := by
  norm_num

private theorem prime_2287 : Nat.Prime 2287 := by
  norm_num

private theorem prime_3533 : Nat.Prime 3533 := by
  norm_num

private theorem prime_5581 : Nat.Prime 5581 := by
  norm_num

private theorem prime_7213 : Nat.Prime 7213 := by
  norm_num

private theorem prime_13627 : Nat.Prime 13627 := by
  apply pocklington_prime 14 13627 2 18 [(757, 1)]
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

private theorem prime_13723 : Nat.Prime 13723 := by
  apply pocklington_prime 14 13723 2 6 [(2287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2287
  · decide +kernel
  · decide +kernel

private theorem prime_66973 : Nat.Prime 66973 := by
  apply pocklington_prime 17 66973 2 12 [(5581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5581
  · decide +kernel
  · decide +kernel

private theorem prime_86287 : Nat.Prime 86287 := by
  apply pocklington_prime 17 86287 2 6 [(197, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_197
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_155453 : Nat.Prime 155453 := by
  apply pocklington_prime 18 155453 2 44 [(3533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3533
  · decide +kernel
  · decide +kernel

private theorem prime_267893 : Nat.Prime 267893 := by
  apply pocklington_prime 19 267893 2 4 [(66973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_66973
  · decide +kernel
  · decide +kernel

private theorem prime_1701653 : Nat.Prime 1701653 := by
  apply pocklington_prime 21 1701653 2 124 [(13723, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13723
  · decide +kernel
  · decide +kernel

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

private theorem prime_13394651 : Nat.Prime 13394651 := by
  apply pocklington_prime 24 13394651 2 50 [(267893, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_267893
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

private theorem prime_26789303 : Nat.Prime 26789303 := by
  apply pocklington_prime 25 26789303 2 2 [(13394651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13394651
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

private theorem prime_321471637 : Nat.Prime 321471637 := by
  apply pocklington_prime 29 321471637 2 12 [(26789303, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_26789303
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

private theorem prime_80481438067 : Nat.Prime 80481438067 := by
  apply pocklington_prime 37 80481438067 2 6 [(155453, 1), (86287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_155453
    · exact prime_86287
  · decide +kernel
  · decide +kernel

private theorem prime_24203632222821298133 : Nat.Prime 24203632222821298133 := by
  apply pocklington_prime 65 24203632222821298133 2 5525068 [(321471637, 1), (13627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_321471637
    · exact prime_13627
  · decide +kernel
  · decide +kernel

private theorem prime_997088960470190546479366721 : Nat.Prime 997088960470190546479366721 := by
  apply pocklington_prime 90 997088960470190546479366721 2 41195840 [(24203632222821298133, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_24203632222821298133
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

private theorem prime_2783424098364629950297622161 : Nat.Prime 2783424098364629950297622161 := by
  apply pocklington_prime 92 2783424098364629950297622161 2 20324162160 [(80481438067, 1), (1701653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_80481438067
    · exact prime_1701653
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10901033623501432835926148323491405449 : Nat.Prime 10901033623501432835926148323491405449 :=
  ECPP.compact_sound 10901033623501432835926148323491405449 2449436236569921506549394521701663476 8841234075169986696426446053067191719 85671174830062048754281217889582471 997088960470190546479366721 prime_997088960470190546479366721 (by decide +kernel)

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
private theorem prime_1049134299209783739393125345696125438684291 : Nat.Prime 1049134299209783739393125345696125438684291 :=
  ECPP.compact_sound 1049134299209783739393125345696125438684291 0 1038307936423802669081578121719770383245389 786692763218961145912697758948847902968397 2783424098364629950297622161 prime_2783424098364629950297622161 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2482946578645904486924520421264369845498408053 : Nat.Prime 2482946578645904486924520421264369845498408053 :=
  ECPP.compact_sound 2482946578645904486924520421264369845498408053 2352859840512 152938705136685493211252864518325716688512344 277927484276880902783873530446664510499656585 10901033623501432835926148323491405449 prime_10901033623501432835926148323491405449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_984026490369472990831004323496163062339612668014301 : Nat.Prime 984026490369472990831004323496163062339612668014301 :=
  ECPP.compact_sound 984026490369472990831004323496163062339612668014301 337980322523548182022768971012398696139034531285844 907652408142651324307935725532117373985768741615770 616777146018986303790041490953567898133777510598790 2482946578645904486924520421264369845498408053 prime_2482946578645904486924520421264369845498408053 (by decide +kernel)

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
private theorem prime_220688964065880117877271107861759879687268017459499119 : Nat.Prime 220688964065880117877271107861759879687268017459499119 :=
  ECPP.compact_sound 220688964065880117877271107861759879687268017459499119 0 176891228809233768810823927461557075364623731173588124 50060504984110476880189038643994592510247544133190287 1049134299209783739393125345696125438684291 prime_1049134299209783739393125345696125438684291 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_456588291531435467745586007360527496670478646337025681 : Nat.Prime 456588291531435467745586007360527496670478646337025681 :=
  ECPP.compact_sound 456588291531435467745586007360527496670478646337025681 1 127823055978707717280513571038403190882725733102487340 304732897447034135958415887537641787397672974091660414 984026490369472990831004323496163062339612668014301 prime_984026490369472990831004323496163062339612668014301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_312306391407501859937980829034905089843452250528164556813 : Nat.Prime 312306391407501859937980829034905089843452250528164556813 :=
  ECPP.compact_sound 312306391407501859937980829034905089843452250528164556813 0 75230939210767473395892654486016386002116752442251339507 236017438342122516172479745649340303880031845978546792650 456588291531435467745586007360527496670478646337025681 prime_456588291531435467745586007360527496670478646337025681 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1088658659736986621488578375106513073243667700413117549859 : Nat.Prime 1088658659736986621488578375106513073243667700413117549859 :=
  ECPP.compact_sound 1088658659736986621488578375106513073243667700413117549859 0 148685162616444243673196990159983577029511205443530213324 93012490109017299173014329479165876424154111078798384610 220688964065880117877271107861759879687268017459499119 prime_220688964065880117877271107861759879687268017459499119 (by decide +kernel)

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
private theorem prime_322224456084932511188053893199164772207086649337676601206164779 : Nat.Prime 322224456084932511188053893199164772207086649337676601206164779 :=
  ECPP.compact_sound 322224456084932511188053893199164772207086649337676601206164779 0 89232688662594997433778902911030790635805252246792813054122506 227292060931720034323315184201732279416228122965384951156032099 1088658659736986621488578375106513073243667700413117549859 prime_1088658659736986621488578375106513073243667700413117549859 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_107634331342157106525618329492849713020909205173002853712912340572733 : Nat.Prime 107634331342157106525618329492849713020909205173002853712912340572733 :=
  ECPP.compact_sound 107634331342157106525618329492849713020909205173002853712912340572733 107634331342157106525618329492849713020909205173002853712912340572732 70846925276878643957036150277562507912071274853982472292906698223876 81568388294298429620254458693643156071327057863106927042370718243163 312306391407501859937980829034905089843452250528164556813 prime_312306391407501859937980829034905089843452250528164556813 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2569918056012015222977079810084151579002051545261989421857329663052348427 : Nat.Prime 2569918056012015222977079810084151579002051545261989421857329663052348427 :=
  ECPP.compact_sound 2569918056012015222977079810084151579002051545261989421857329663052348427 1856346177087578533245031540116633413353287289054349381791477028218802061 956869884539713306415552434726715150568385850474019036626762559258605592 549737229967826969638662095657440194542030750230991587532870025424467865 9625516908595869075200298787888325236866659874396492917910241 prime_9625516908595869075200298787888325236866659874396492917910241 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19063409619928021172710438120808151195513393897180776864163991347191637257161 : Nat.Prime 19063409619928021172710438120808151195513393897180776864163991347191637257161 :=
  ECPP.compact_sound 19063409619928021172710438120808151195513393897180776864163991347191637257161 10989603838653065245654512986578000680680922886573167721572013319774926247400 16846999795342310176156951845571768403800012259772905541638663670575312520331 6884875105911514576994091929521814159679162217449155758427139612917907695692 107634331342157106525618329492849713020909205173002853712912340572733 prime_107634331342157106525618329492849713020909205173002853712912340572733 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23520366482233853853643321383299238336864325951130953393809683397518044471541 : Nat.Prime 23520366482233853853643321383299238336864325951130953393809683397518044471541 :=
  ECPP.compact_sound 23520366482233853853643321383299238336864325951130953393809683397518044471541 23520366482233853853643321383299238336864325951130953393807335119562485047541 22242730256069386036370931407359396059283350278300076118778905911449911191371 865772277527885402430148387715554088190458562327628852917017047339947022584 322224456084932511188053893199164772207086649337676601206164779 prime_322224456084932511188053893199164772207086649337676601206164779 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_343386967064837913805555914748857092931091818185141942345345111551068975845534524111 : Nat.Prime 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 :=
  ECPP.compact_sound 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 0 53648891355330193182544104261419702873964587722108437960537469076156768463868190482 269769022642988636902408267107753835756361709009365295458738232202070392466332188482 19063409619928021172710438120808151195513393897180776864163991347191637257161 prime_19063409619928021172710438120808151195513393897180776864163991347191637257161 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 : Nat.Prime 3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 :=
  ECPP.compact_sound 3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 2887086309150280441409245582789487805996344363042246703044134456636528969088841796188 3159522756330138184760253251942215580765326415108599138730283516151556150083320669848 2833776058959274326888513956731873572224069347692385950611035462155436865396301037296 2569918056012015222977079810084151579002051545261989421857329663052348427 prime_2569918056012015222977079810084151579002051545261989421857329663052348427 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 : Nat.Prime 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 :=
  ECPP.compact_sound 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 232579491403001046388153786983333822740696783696737646389007601232315304990929150816700 296632484845344342997142288448869453226667356241014492580050198849859658834469350961785 114713359124710359374368724530557685393464943209645864350577256315315104785433790359416 23520366482233853853643321383299238336864325951130953393809683397518044471541 prime_23520366482233853853643321383299238336864325951130953393809683397518044471541 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 : Nat.Prime 3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 :=
  ECPP.compact_sound 3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 3571063752373727959434120513220011301363863161567383982128636656862221714627065489892396353 986984700608416291267872164681430528104912505362473102307480611677099581853248209091701256 3038417159265115641433396876517653796187390834202207417385225076848010745026534248869527715 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 prime_343386967064837913805555914748857092931091818185141942345345111551068975845534524111 (by decide +kernel)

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

private theorem case_601_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 601 ∣ p - 1 → 4 * 601 ∣ q - 1 →
      p * q ∣ 2 ^ 601 - 2 ^ ((601 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(7213, 1), (322191336498946329196503049475322564558677154558189688098324958943433876457693205092709, 1), (3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_7213
    · exact prime_322191336498946329196503049475322564558677154558189688098324958943433876457693205092709
    · exact prime_3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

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

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_601_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_613_L p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1.window
