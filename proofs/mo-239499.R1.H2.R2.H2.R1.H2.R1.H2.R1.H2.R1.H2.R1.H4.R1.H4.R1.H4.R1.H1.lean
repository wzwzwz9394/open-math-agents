import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1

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

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_79 : Nat.Prime 79 := by
  norm_num

private theorem prime_83 : Nat.Prime 83 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_107 : Nat.Prime 107 := by
  norm_num

private theorem prime_131 : Nat.Prime 131 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_173 : Nat.Prime 173 := by
  norm_num

private theorem prime_211 : Nat.Prime 211 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_241 : Nat.Prime 241 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_367 : Nat.Prime 367 := by
  norm_num

private theorem prime_383 : Nat.Prime 383 := by
  norm_num

private theorem prime_397 : Nat.Prime 397 := by
  norm_num

private theorem prime_421 : Nat.Prime 421 := by
  norm_num

private theorem prime_467 : Nat.Prime 467 := by
  norm_num

private theorem prime_491 : Nat.Prime 491 := by
  norm_num

private theorem prime_547 : Nat.Prime 547 := by
  norm_num

private theorem prime_571 : Nat.Prime 571 := by
  norm_num

private theorem prime_601 : Nat.Prime 601 := by
  norm_num

private theorem prime_643 : Nat.Prime 643 := by
  norm_num

private theorem prime_661 : Nat.Prime 661 := by
  norm_num

private theorem prime_673 : Nat.Prime 673 := by
  norm_num

private theorem prime_727 : Nat.Prime 727 := by
  norm_num

private theorem prime_733 : Nat.Prime 733 := by
  norm_num

private theorem prime_739 : Nat.Prime 739 := by
  norm_num

private theorem prime_809 : Nat.Prime 809 := by
  norm_num

private theorem prime_881 : Nat.Prime 881 := by
  norm_num

private theorem prime_1109 : Nat.Prime 1109 := by
  norm_num

private theorem prime_1163 : Nat.Prime 1163 := by
  norm_num

private theorem prime_1237 : Nat.Prime 1237 := by
  norm_num

private theorem prime_1699 : Nat.Prime 1699 := by
  norm_num

private theorem prime_1997 : Nat.Prime 1997 := by
  norm_num

private theorem prime_2113 : Nat.Prime 2113 := by
  norm_num

private theorem prime_2251 : Nat.Prime 2251 := by
  norm_num

private theorem prime_2311 : Nat.Prime 2311 := by
  norm_num

private theorem prime_2689 : Nat.Prime 2689 := by
  norm_num

private theorem prime_4591 : Nat.Prime 4591 := by
  norm_num

private theorem prime_6043 : Nat.Prime 6043 := by
  norm_num

private theorem prime_6827 : Nat.Prime 6827 := by
  norm_num

private theorem prime_7459 : Nat.Prime 7459 := by
  norm_num

private theorem prime_7649 : Nat.Prime 7649 := by
  norm_num

private theorem prime_7823 : Nat.Prime 7823 := by
  norm_num

private theorem prime_8513 : Nat.Prime 8513 := by
  norm_num

private theorem prime_10369 : Nat.Prime 10369 := by
  apply pocklington_prime 14 10369 11 81 [(2, 7)]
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

private theorem prime_12289 : Nat.Prime 12289 := by
  apply pocklington_prime 14 12289 11 3 [(2, 12)]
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

private theorem prime_15299 : Nat.Prime 15299 := by
  apply pocklington_prime 14 15299 2 2 [(7649, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7649
  · decide +kernel
  · decide +kernel

private theorem prime_17027 : Nat.Prime 17027 := by
  apply pocklington_prime 15 17027 2 2 [(8513, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8513
  · decide +kernel
  · decide +kernel

private theorem prime_18041 : Nat.Prime 18041 := by
  apply pocklington_prime 15 18041 2 40 [(41, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_41
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_19963 : Nat.Prime 19963 := by
  apply pocklington_prime 15 19963 2 18 [(1109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1109
  · decide +kernel
  · decide +kernel

private theorem prime_27031 : Nat.Prime 27031 := by
  apply pocklington_prime 15 27031 2 30 [(53, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_36083 : Nat.Prime 36083 := by
  apply pocklington_prime 16 36083 2 2 [(18041, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18041
  · decide +kernel
  · decide +kernel

private theorem prime_36943 : Nat.Prime 36943 := by
  apply pocklington_prime 16 36943 2 6 [(131, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_54617 : Nat.Prime 54617 := by
  apply pocklington_prime 16 54617 2 8 [(6827, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6827
  · decide +kernel
  · decide +kernel

private theorem prime_63029 : Nat.Prime 63029 := by
  apply pocklington_prime 16 63029 2 28 [(2251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2251
  · decide +kernel
  · decide +kernel

private theorem prime_71389 : Nat.Prime 71389 := by
  apply pocklington_prime 17 71389 2 108 [(661, 1)]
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

private theorem prime_72167 : Nat.Prime 72167 := by
  apply pocklington_prime 17 72167 2 2 [(36083, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36083
  · decide +kernel
  · decide +kernel

private theorem prime_83869 : Nat.Prime 83869 := by
  apply pocklington_prime 17 83869 3 12 [(241, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_241
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_87869 : Nat.Prime 87869 := by
  apply pocklington_prime 17 87869 2 44 [(1997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1997
  · decide +kernel
  · decide +kernel

private theorem prime_94529 : Nat.Prime 94529 := by
  apply pocklington_prime 17 94529 3 7 [(211, 1), (2, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_211
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_97171 : Nat.Prime 97171 := by
  apply pocklington_prime 17 97171 2 30 [(79, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_79
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_115757 : Nat.Prime 115757 := by
  apply pocklington_prime 17 115757 2 172 [(673, 1)]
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

private theorem prime_123341 : Nat.Prime 123341 := by
  apply pocklington_prime 17 123341 2 140 [(881, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_881
  · decide +kernel
  · decide +kernel

private theorem prime_131447 : Nat.Prime 131447 := by
  apply pocklington_prime 18 131447 2 14 [(229, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_229
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_169373 : Nat.Prime 169373 := by
  apply pocklington_prime 18 169373 3 28 [(263, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_263
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_209659 : Nat.Prime 209659 := by
  apply pocklington_prime 18 209659 2 6 [(421, 1), (83, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_421
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_323009 : Nat.Prime 323009 := by
  apply pocklington_prime 19 323009 3 49 [(103, 1), (2, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_103
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_329629 : Nat.Prime 329629 := by
  apply pocklington_prime 19 329629 2 156 [(2113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2113
  · decide +kernel
  · decide +kernel

private theorem prime_338747 : Nat.Prime 338747 := by
  apply pocklington_prime 19 338747 2 2 [(169373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_169373
  · decide +kernel
  · decide +kernel

private theorem prime_523213 : Nat.Prime 523213 := by
  apply pocklington_prime 19 523213 2 708 [(739, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_739
  · decide +kernel
  · decide +kernel

private theorem prime_627449 : Nat.Prime 627449 := by
  apply pocklington_prime 20 627449 3 8 [(733, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_733
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_865819 : Nat.Prime 865819 := by
  apply pocklington_prime 20 865819 2 18 [(467, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_467
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_1243427 : Nat.Prime 1243427 := by
  apply pocklington_prime 21 1243427 2 46 [(27031, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_27031
  · decide +kernel
  · decide +kernel

private theorem prime_1840259 : Nat.Prime 1840259 := by
  apply pocklington_prime 21 1840259 2 14 [(131447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_131447
  · decide +kernel
  · decide +kernel

private theorem prime_2640397 : Nat.Prime 2640397 := by
  apply pocklington_prime 22 2640397 3 132 [(241, 1), (83, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_241
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_3463277 : Nat.Prime 3463277 := by
  apply pocklington_prime 22 3463277 2 4 [(865819, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_865819
  · decide +kernel
  · decide +kernel

private theorem prime_8477701 : Nat.Prime 8477701 := by
  apply pocklington_prime 24 8477701 2 924 [(367, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_367
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_9974611 : Nat.Prime 9974611 := by
  apply pocklington_prime 24 9974611 2 270 [(36943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36943
  · decide +kernel
  · decide +kernel

private theorem prime_12111989 : Nat.Prime 12111989 := by
  apply pocklington_prime 24 12111989 2 28 [(881, 1), (491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_881
    · exact prime_491
  · decide +kernel
  · decide +kernel

private theorem prime_12670919 : Nat.Prime 12670919 := by
  apply pocklington_prime 24 12670919 2 1222 [(10369, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_10369
  · decide +kernel
  · decide +kernel

private theorem prime_15594629 : Nat.Prime 15594629 := by
  apply pocklington_prime 24 15594629 3 28 [(2311, 1), (241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2311
    · exact prime_241
  · decide +kernel
  · decide +kernel

private theorem prime_16187851 : Nat.Prime 16187851 := by
  apply pocklington_prime 24 16187851 2 350 [(571, 1), (3, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_571
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_17325013 : Nat.Prime 17325013 := by
  apply pocklington_prime 25 17325013 3 1236 [(131, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_18829813 : Nat.Prime 18829813 := by
  apply pocklington_prime 25 18829813 3 204 [(383, 1), (241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_383
    · exact prime_241
  · decide +kernel
  · decide +kernel

private theorem prime_27029903 : Nat.Prime 27029903 := by
  apply pocklington_prime 25 27029903 2 1354 [(19963, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_19963
  · decide +kernel
  · decide +kernel

private theorem prime_35599933 : Nat.Prime 35599933 := by
  apply pocklington_prime 26 35599933 2 108 [(329629, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_329629
  · decide +kernel
  · decide +kernel

private theorem prime_46697327 : Nat.Prime 46697327 := by
  apply pocklington_prime 26 46697327 2 494 [(94529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_94529
  · decide +kernel
  · decide +kernel

private theorem prime_96703781 : Nat.Prime 96703781 := by
  apply pocklington_prime 27 96703781 2 1340 [(72167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_72167
  · decide +kernel
  · decide +kernel

private theorem prime_170756297 : Nat.Prime 170756297 := by
  apply pocklington_prime 28 170756297 3 136 [(1699, 1), (739, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1699
    · exact prime_739
  · decide +kernel
  · decide +kernel

private theorem prime_206104831 : Nat.Prime 206104831 := by
  apply pocklington_prime 28 206104831 2 3270 [(63029, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_63029
  · decide +kernel
  · decide +kernel

private theorem prime_311570027 : Nat.Prime 311570027 := by
  apply pocklington_prime 29 311570027 2 1798 [(1163, 1), (149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1163
    · exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_440074501 : Nat.Prime 440074501 := by
  apply pocklington_prime 29 440074501 3 1500 [(739, 1), (397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_739
    · exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_985352491 : Nat.Prime 985352491 := by
  apply pocklington_prime 30 985352491 2 90 [(17027, 1), (643, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17027
    · exact prime_643
  · decide +kernel
  · decide +kernel

private theorem prime_1234895677 : Nat.Prime 1234895677 := by
  apply pocklington_prime 31 1234895677 2 10668 [(115757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_115757
  · decide +kernel
  · decide +kernel

private theorem prime_1906468117 : Nat.Prime 1906468117 := by
  apply pocklington_prime 31 1906468117 2 5628 [(338747, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_338747
  · decide +kernel
  · decide +kernel

private theorem prime_6407781839 : Nat.Prime 6407781839 := by
  apply pocklington_prime 33 6407781839 2 3482 [(1840259, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1840259
  · decide +kernel
  · decide +kernel

private theorem prime_23182346947 : Nat.Prime 23182346947 := by
  apply pocklington_prime 35 23182346947 2 1914 [(12111989, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12111989
  · decide +kernel
  · decide +kernel

private theorem prime_46354659937 : Nat.Prime 46354659937 := by
  apply pocklington_prime 36 46354659937 3 23712 [(2689, 1), (727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2689
    · exact prime_727
  · decide +kernel
  · decide +kernel

private theorem prime_119801704597 : Nat.Prime 119801704597 := by
  apply pocklington_prime 37 119801704597 2 96348 [(1243427, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1243427
  · decide +kernel
  · decide +kernel

private theorem prime_209247556367 : Nat.Prime 209247556367 := by
  apply pocklington_prime 38 209247556367 2 16514 [(12670919, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12670919
  · decide +kernel
  · decide +kernel

private theorem prime_244109259937 : Nat.Prime 244109259937 := by
  apply pocklington_prime 38 244109259937 2 8928 [(71389, 1), (383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71389
    · exact prime_383
  · decide +kernel
  · decide +kernel

private theorem prime_319006915207 : Nat.Prime 319006915207 := by
  apply pocklington_prime 39 319006915207 2 11802 [(27029903, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_27029903
  · decide +kernel
  · decide +kernel

private theorem prime_601477290529 : Nat.Prime 601477290529 := by
  apply pocklington_prime 40 601477290529 2 13344 [(7459, 1), (6043, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7459
    · exact prime_6043
  · decide +kernel
  · decide +kernel

private theorem prime_1002802229543 : Nat.Prime 1002802229543 := by
  apply pocklington_prime 40 1002802229543 2 526 [(1906468117, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1906468117
  · decide +kernel
  · decide +kernel

private theorem prime_1707513758647 : Nat.Prime 1707513758647 := by
  apply pocklington_prime 41 1707513758647 2 171186 [(9974611, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9974611
  · decide +kernel
  · decide +kernel

private theorem prime_2023856748013 : Nat.Prime 2023856748013 := by
  apply pocklington_prime 41 2023856748013 2 45804 [(54617, 1), (809, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_54617
    · exact prime_809
  · decide +kernel
  · decide +kernel

private theorem prime_7390441040441 : Nat.Prime 7390441040441 := by
  apply pocklington_prime 43 7390441040441 2 23720 [(311570027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_311570027
  · decide +kernel
  · decide +kernel

private theorem prime_10073440266499 : Nat.Prime 10073440266499 := by
  apply pocklington_prime 44 10073440266499 2 2354058 [(7823, 1), (547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7823
    · exact prime_547
  · decide +kernel
  · decide +kernel

private theorem prime_12143140488079 : Nat.Prime 12143140488079 := by
  apply pocklington_prime 44 12143140488079 2 6 [(2023856748013, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2023856748013
  · decide +kernel
  · decide +kernel

private theorem prime_14780882080883 : Nat.Prime 14780882080883 := by
  apply pocklington_prime 44 14780882080883 2 2 [(7390441040441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7390441040441
  · decide +kernel
  · decide +kernel

private theorem prime_34170779399879 : Nat.Prime 34170779399879 := by
  apply pocklington_prime 45 34170779399879 2 1474 [(23182346947, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_23182346947
  · decide +kernel
  · decide +kernel

private theorem prime_41393862478049 : Nat.Prime 41393862478049 := by
  apply pocklington_prime 46 41393862478049 2 69088 [(3463277, 1), (173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3463277
    · exact prime_173
  · decide +kernel
  · decide +kernel

private theorem prime_76119208744309 : Nat.Prime 76119208744309 := by
  apply pocklington_prime 47 76119208744309 3 170628 [(97171, 1), (4591, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_97171
    · exact prime_4591
  · decide +kernel
  · decide +kernel

private theorem prime_131083412582713 : Nat.Prime 131083412582713 := by
  apply pocklington_prime 47 131083412582713 3 133032 [(985352491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_985352491
  · decide +kernel
  · decide +kernel

private theorem prime_159968368256311 : Nat.Prime 159968368256311 := by
  apply pocklington_prime 48 159968368256311 2 90 [(8477701, 1), (209659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_8477701
    · exact prime_209659
  · decide +kernel
  · decide +kernel

private theorem prime_3098009588792383 : Nat.Prime 3098009588792383 := by
  apply pocklington_prime 52 3098009588792383 2 2178 [(16187851, 1), (87869, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_16187851
    · exact prime_87869
  · decide +kernel
  · decide +kernel

private theorem prime_4723787933960527 : Nat.Prime 4723787933960527 := by
  apply pocklington_prime 53 4723787933960527 2 22919346 [(206104831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_206104831
  · decide +kernel
  · decide +kernel

private theorem prime_5818975398240421 : Nat.Prime 5818975398240421 := by
  apply pocklington_prime 53 5818975398240421 2 10140 [(46697327, 1), (12289, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_46697327
    · exact prime_12289
  · decide +kernel
  · decide +kernel

private theorem prime_196937452435665223 : Nat.Prime 196937452435665223 := by
  apply pocklington_prime 58 196937452435665223 2 16218 [(12143140488079, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12143140488079
  · decide +kernel
  · decide +kernel

private theorem prime_414628735957216423 : Nat.Prime 414628735957216423 := by
  apply pocklington_prime 59 414628735957216423 2 242826 [(1707513758647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1707513758647
  · decide +kernel
  · decide +kernel

private theorem prime_521232735718053781 : Nat.Prime 521232735718053781 := by
  apply pocklington_prime 59 521232735718053781 2 5684340 [(123341, 1), (1237, 1), (601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_123341
    · exact prime_1237
    · exact prime_601
  · decide +kernel
  · decide +kernel

private theorem prime_1185227999932544389 : Nat.Prime 1185227999932544389 := by
  apply pocklington_prime 61 1185227999932544389 2 1181916 [(1002802229543, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1002802229543
  · decide +kernel
  · decide +kernel

private theorem prime_2500180239811210129 : Nat.Prime 2500180239811210129 := by
  apply pocklington_prime 62 2500180239811210129 2 132336 [(1234895677, 1), (15299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1234895677
    · exact prime_15299
  · decide +kernel
  · decide +kernel

private theorem prime_3820156780374186113 : Nat.Prime 3820156780374186113 := by
  apply pocklington_prime 62 3820156780374186113 3 92288 [(41393862478049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_41393862478049
  · decide +kernel
  · decide +kernel

private theorem prime_7548812751020328331 : Nat.Prime 7548812751020328331 := by
  apply pocklington_prime 63 7548812751020328331 2 36075990 [(209247556367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_209247556367
  · decide +kernel
  · decide +kernel

private theorem prime_8239227464743911829 : Nat.Prime 8239227464743911829 := by
  apply pocklington_prime 63 8239227464743911829 2 1285815852 [(6407781839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6407781839
  · decide +kernel
  · decide +kernel

private theorem prime_14222735999190532669 : Nat.Prime 14222735999190532669 := by
  apply pocklington_prime 64 14222735999190532669 2 12 [(1185227999932544389, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1185227999932544389
  · decide +kernel
  · decide +kernel

private theorem prime_17061764104757711389 : Nat.Prime 17061764104757711389 := by
  apply pocklington_prime 64 17061764104757711389 2 4956 [(96703781, 1), (35599933, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_96703781
    · exact prime_35599933
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37392715531340806159 : Nat.Prime 37392715531340806159 :=
  ECPP.compact_sound 37392715531340806159 0 27484019297749491589 3272165321759861204 119801704597 prime_119801704597 (by decide +kernel)

private theorem prime_151444053004792583729 : Nat.Prime 151444053004792583729 := by
  apply pocklington_prime 68 151444053004792583729 3 620394544 [(244109259937, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_244109259937
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_175991663071385314591 : Nat.Prime 175991663071385314591 :=
  ECPP.compact_sound 175991663071385314591 0 163232303259157346285 45220951682074286244 319006915207 prime_319006915207 (by decide +kernel)

private theorem prime_183259486682053098817 : Nat.Prime 183259486682053098817 := by
  apply pocklington_prime 68 183259486682053098817 2 304682304 [(601477290529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_601477290529
  · decide +kernel
  · decide +kernel

private theorem prime_7130691407122243556677 : Nat.Prime 7130691407122243556677 := by
  apply pocklington_prime 73 7130691407122243556677 3 208678044 [(34170779399879, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_34170779399879
  · decide +kernel
  · decide +kernel

private theorem prime_117070097457656623005977 : Nat.Prime 117070097457656623005977 := by
  apply pocklington_prime 77 117070097457656623005977 3 7920372872 [(14780882080883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_14780882080883
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_147589281576616397761849 : Nat.Prime 147589281576616397761849 :=
  ECPP.compact_sound 147589281576616397761849 0 136278282860564545611979 72759181055330535878201 8239227464743911829 prime_8239227464743911829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_278343689811331101933709 : Nat.Prime 278343689811331101933709 :=
  ECPP.compact_sound 278343689811331101933709 0 223578693884772123264386 161818546624907419790277 10073440266499 prime_10073440266499 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_290671168632191718391753 : Nat.Prime 290671168632191718391753 :=
  ECPP.compact_sound 290671168632191718391753 0 27685346418080097703637 11243713789686663666880 521232735718053781 prime_521232735718053781 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1087013647528771404013879 : Nat.Prime 1087013647528771404013879 :=
  ECPP.compact_sound 1087013647528771404013879 0 116341809681746353190899 824858633030997650900501 159968368256311 prime_159968368256311 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3785795525234497940459869 : Nat.Prime 3785795525234497940459869 :=
  ECPP.compact_sound 3785795525234497940459869 0 1779078641431635564955119 735825819943703551437012 3098009588792383 prime_3098009588792383 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19209396599686766124848237 : Nat.Prime 19209396599686766124848237 :=
  ECPP.compact_sound 19209396599686766124848237 3208878829823639159056248 2908855928840612527899139 2902750235139597830141858 17061764104757711389 prime_17061764104757711389 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_40715903005361636102363227 : Nat.Prime 40715903005361636102363227 :=
  ECPP.compact_sound 40715903005361636102363227 0 30704390832383644074886534 39713153150322349379375343 7548812751020328331 prime_7548812751020328331 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_59757564882870414428935861 : Nat.Prime 59757564882870414428935861 :=
  ECPP.compact_sound 59757564882870414428935861 0 46666567264813380421493869 21182338921315198938730536 14222735999190532669 prime_14222735999190532669 (by decide +kernel)

private theorem prime_99745569271452821175379807 : Nat.Prime 99745569271452821175379807 := by
  apply pocklington_prime 87 99745569271452821175379807 2 17141431686 [(5818975398240421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5818975398240421
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_149493719610909712905418021 : Nat.Prime 149493719610909712905418021 :=
  ECPP.compact_sound 149493719610909712905418021 0 82354653200362786457146690 25697589487275234884396368 2500180239811210129 prime_2500180239811210129 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_773541612439226932263702319 : Nat.Prime 773541612439226932263702319 :=
  ECPP.compact_sound 773541612439226932263702319 0 256352255704763955891144273 675322203052690386333059294 175991663071385314591 prime_175991663071385314591 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_787799674305573925593149221 : Nat.Prime 787799674305573925593149221 :=
  ECPP.compact_sound 787799674305573925593149221 0 134916088754875272621708133 349142017713113057597595485 196937452435665223 prime_196937452435665223 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3433207093569244285562232007 : Nat.Prime 3433207093569244285562232007 :=
  ECPP.compact_sound 3433207093569244285562232007 0 1009014022293361843497378483 2182726636973870219487680246 414628735957216423 prime_414628735957216423 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6813041521569790078087866967 : Nat.Prime 6813041521569790078087866967 :=
  ECPP.compact_sound 6813041521569790078087866967 0 699910321146603013869809704 1445244042062303597042412198 290671168632191718391753 prime_290671168632191718391753 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_788092030022183820493369752421 : Nat.Prime 788092030022183820493369752421 :=
  ECPP.compact_sound 788092030022183820493369752421 0 636119193526216340539736201489 195076516194843468925239192134 4723787933960527 prime_4723787933960527 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1734155398409049439031785479583 : Nat.Prime 1734155398409049439031785479583 :=
  ECPP.compact_sound 1734155398409049439031785479583 0 1217248098412969550257504765258 1554251373089128696489156572576 37392715531340806159 prime_37392715531340806159 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2418269135679999588911528855239 : Nat.Prime 2418269135679999588911528855239 :=
  ECPP.compact_sound 2418269135679999588911528855239 0 2407966911584782753577639598636 984177484914765814136236867337 59757564882870414428935861 prime_59757564882870414428935861 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11547885126283673844401469110797 : Nat.Prime 11547885126283673844401469110797 :=
  ECPP.compact_sound 11547885126283673844401469110797 0 9819413420851771079092972797511 9435678403486866261374984119917 40715903005361636102363227 prime_40715903005361636102363227 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13841008870806252041853231810199 : Nat.Prime 13841008870806252041853231810199 :=
  ECPP.compact_sound 13841008870806252041853231810199 0 13102456338943067834213085933677 9489374426293599480758323708877 147589281576616397761849 prime_147589281576616397761849 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18713986261380838253424547636937 : Nat.Prime 18713986261380838253424547636937 :=
  ECPP.compact_sound 18713986261380838253424547636937 13885961980359927803271989098370 8794046260326341306341556790500 10446106339762973663082244863281 19209396599686766124848237 prime_19209396599686766124848237 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19780217535816991654384355306983 : Nat.Prime 19780217535816991654384355306983 :=
  ECPP.compact_sound 19780217535816991654384355306983 0 6667116263021243972102266120917 11086226129357056146981909948314 3785795525234497940459869 prime_3785795525234497940459869 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_676413842117856548310514104197839 : Nat.Prime 676413842117856548310514104197839 :=
  ECPP.compact_sound 676413842117856548310514104197839 0 274279115657167658371317637478504 234270655650965795508494994967275 1087013647528771404013879 prime_1087013647528771404013879 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_44768078739717868267741016423533603 : Nat.Prime 44768078739717868267741016423533603 :=
  ECPP.compact_sound 44768078739717868267741016423533603 0 32588333485365466268151940965024690 2184581497258746728069458171850934 149493719610909712905418021 prime_149493719610909712905418021 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_772700492732414810197732829142481997 : Nat.Prime 772700492732414810197732829142481997 :=
  ECPP.compact_sound 772700492732414810197732829142481997 394301791020114791620016985823174580 647636939913076829066879456413285593 719240294072943630826731910678192386 18713986261380838253424547636937 prime_18713986261380838253424547636937 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_824477539963683679278540210865911121 : Nat.Prime 824477539963683679278540210865911121 :=
  ECPP.compact_sound 824477539963683679278540210865911121 0 665394132951959603021990193577011546 361914788896200945122770245955649795 773541612439226932263702319 prime_773541612439226932263702319 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_872354316307386467347210241174667319 : Nat.Prime 872354316307386467347210241174667319 :=
  ECPP.compact_sound 872354316307386467347210241174667319 0 313545778776711710302381620538736549 864868355243652659606217519668888847 278343689811331101933709 prime_278343689811331101933709 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1373204558799994153101013858186718021 : Nat.Prime 1373204558799994153101013858186718021 :=
  ECPP.compact_sound 1373204558799994153101013858186718021 1 820422320720941887937357520930142228 1134092959111574058706898815374321889 183259486682053098817 prime_183259486682053098817 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2760215512042795202538371380112280349 : Nat.Prime 2760215512042795202538371380112280349 :=
  ECPP.compact_sound 2760215512042795202538371380112280349 0 1847531206065485366229986423796595992 2429043106751496256731235777530086787 13841008870806252041853231810199 prime_13841008870806252041853231810199 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29536702612856418057793400979743889427 : Nat.Prime 29536702612856418057793400979743889427 :=
  ECPP.compact_sound 29536702612856418057793400979743889427 0 3070228668651542571136611404165495068 20963926353302492604160488022172454307 6813041521569790078087866967 prime_6813041521569790078087866967 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_69005387801069880071438656166941834591 : Nat.Prime 69005387801069880071438656166941834591 :=
  ECPP.compact_sound 69005387801069880071438656166941834591 0 57447333389012291294912435789540085619 57772623111427685024829670544487590783 2760215512042795202538371380112280349 prime_2760215512042795202538371380112280349 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_72871884039135126799908341332065005773 : Nat.Prime 72871884039135126799908341332065005773 :=
  ECPP.compact_sound 72871884039135126799908341332065005773 0 33278694672105561111034877490792736765 55472831001974739220778934337843249842 19780217535816991654384355306983 prime_19780217535816991654384355306983 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_144860930114079942219217388952498124339 : Nat.Prime 144860930114079942219217388952498124339 :=
  ECPP.compact_sound 144860930114079942219217388952498124339 0 124682972168430786021862263721333826095 143259899702337232546856318185215487068 1734155398409049439031785479583 prime_1734155398409049439031785479583 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_150754399094117311589108143963910164531 : Nat.Prime 150754399094117311589108143963910164531 :=
  ECPP.compact_sound 150754399094117311589108143963910164531 0 60738154763430980508058133336259490834 25708917504334092574039989187912392324 3433207093569244285562232007 prime_3433207093569244285562232007 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_194448010779778104059979658703995578223 : Nat.Prime 194448010779778104059979658703995578223 :=
  ECPP.compact_sound 194448010779778104059979658703995578223 0 84469904430555319590824686113046185100 179411867428707266548825195563838459154 676413842117856548310514104197839 prime_676413842117856548310514104197839 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1356789591847055804348047234808230425517 : Nat.Prime 1356789591847055804348047234808230425517 :=
  ECPP.compact_sound 1356789591847055804348047234808230425517 0 841065504653189613029306248028457409454 888637765410995306726233372740578205672 150754399094117311589108143963910164531 prime_150754399094117311589108143963910164531 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5798344497464040735818871488556764662681 : Nat.Prime 5798344497464040735818871488556764662681 :=
  ECPP.compact_sound 5798344497464040735818871488556764662681 5798344497464040735818871488556712994806 518656249716369105956319042661524263159 325037970429188837380208170478678825193 772700492732414810197732829142481997 prime_772700492732414810197732829142481997 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6238700380852123250387956042989445521427 : Nat.Prime 6238700380852123250387956042989445521427 :=
  ECPP.compact_sound 6238700380852123250387956042989445521427 0 3099143066052924196911326951965708599639 852587595552001030740731909300001356142 44768078739717868267741016423533603 prime_44768078739717868267741016423533603 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9333504517429348994689062736526047787209 : Nat.Prime 9333504517429348994689062736526047787209 :=
  ECPP.compact_sound 9333504517429348994689062736526047787209 0 5640717005627716579783595143673868018101 7873473605118398766886569076774747033473 194448010779778104059979658703995578223 prime_194448010779778104059979658703995578223 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_72111424848917487550599297339161223971947 : Nat.Prime 72111424848917487550599297339161223971947 :=
  ECPP.compact_sound 72111424848917487550599297339161223971947 0 38215784129921755431386389143197818109889 16225074475127896624406246228036208400005 872354316307386467347210241174667319 prime_872354316307386467347210241174667319 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_83175354557803673250401059382275984532299 : Nat.Prime 83175354557803673250401059382275984532299 :=
  ECPP.compact_sound 83175354557803673250401059382275984532299 83175354557803673250401059382275932864424 20994998005271447150967753017060445478631 25761316039516241681683377857705380705519 29536702612856418057793400979743889427 prime_29536702612856418057793400979743889427 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_226391996382002236056626872527668365279769 : Nat.Prime 226391996382002236056626872527668365279769 :=
  ECPP.compact_sound 226391996382002236056626872527668365279769 158118478436274830789924746420378435408099 52941658500114266004483422854959509200656 48056040523192024386954988340917133812797 1373204558799994153101013858186718021 prime_1373204558799994153101013858186718021 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_255473537581749362509255813726599488837317 : Nat.Prime 255473537581749362509255813726599488837317 :=
  ECPP.compact_sound 255473537581749362509255813726599488837317 0 136079437528622005507904298332243422411127 117901138786774938880915166947616638249885 2418269135679999588911528855239 prime_2418269135679999588911528855239 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_313746702462194358506611995759593899050877 : Nat.Prime 313746702462194358506611995759593899050877 :=
  ECPP.compact_sound 313746702462194358506611995759593899050877 0 143173420309592888392885477963692115135939 60593436880037426398506267792961440830205 11547885126283673844401469110797 prime_11547885126283673844401469110797 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_373079598916977924282341849491382512076143 : Nat.Prime 373079598916977924282341849491382512076143 :=
  ECPP.compact_sound 373079598916977924282341849491382512076143 0 364917548064231408332196347602874637321499 241539805650538609501364604446320574311176 787799674305573925593149221 prime_787799674305573925593149221 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_832625994706742074254461193926587402785289 : Nat.Prime 832625994706742074254461193926587402785289 :=
  ECPP.compact_sound 832625994706742074254461193926587402785289 0 382700366951767362293667397598180011892378 154230891190512747085136210411733402895910 99745569271452821175379807 prime_99745569271452821175379807 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3174887644922110582176245023669117417290589 : Nat.Prime 3174887644922110582176245023669117417290589 :=
  ECPP.compact_sound 3174887644922110582176245023669117417290589 1 1689118357702962809111184777442973514757140 2936236519094619991812901999138896447501759 1356789591847055804348047234808230425517 prime_1356789591847055804348047234808230425517 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9524662934766331746534028519262403085466863 : Nat.Prime 9524662934766331746534028519262403085466863 :=
  ECPP.compact_sound 9524662934766331746534028519262403085466863 0 3009599657485128954276275533068320920838505 4655834051617463241884830370859139520023254 3174887644922110582176245023669117417290589 prime_3174887644922110582176245023669117417290589 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22020879097883091420967559009133864067361047 : Nat.Prime 22020879097883091420967559009133864067361047 :=
  ECPP.compact_sound 22020879097883091420967559009133864067361047 0 19840558736315099722475522840235068012519840 1397975580624717295963589892525083502321801 824477539963683679278540210865911121 prime_824477539963683679278540210865911121 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_80706813562211580757059090755364435755706589 : Nat.Prime 80706813562211580757059090755364435755706589 :=
  ECPP.compact_sound 80706813562211580757059090755364435755706589 0 24201052812189770491105920519013845984254586 32390663879089841088385983904406941375308246 9333504517429348994689062736526047787209 prime_9333504517429348994689062736526047787209 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_225486428396474227112409054380791819318562873 : Nat.Prime 225486428396474227112409054380791819318562873 :=
  ECPP.compact_sound 225486428396474227112409054380791819318562873 50800793293924821191889570421824221814341746 205541344835230061318965926522967293910216567 206878996465567720534736384714331804335458376 226391996382002236056626872527668365279769 prime_226391996382002236056626872527668365279769 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_948062297965871884271892187291244474775924649 : Nat.Prime 948062297965871884271892187291244474775924649 :=
  ECPP.compact_sound 948062297965871884271892187291244474775924649 0 132701767925796452102128511433200042172693738 467547293047805141537220930689854460088639605 255473537581749362509255813726599488837317 prime_255473537581749362509255813726599488837317 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2009766092180210156749446625800664559814858883 : Nat.Prime 2009766092180210156749446625800664559814858883 :=
  ECPP.compact_sound 2009766092180210156749446625800664559814858883 0 1717302681440371110724783065724545671794525718 757737693646371083911254808022945392450535413 83175354557803673250401059382275984532299 prime_83175354557803673250401059382275984532299 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5328838530196092433842457283949381814376175737 : Nat.Prime 5328838530196092433842457283949381814376175737 :=
  ECPP.compact_sound 5328838530196092433842457283949381814376175737 5040164547283638052902160589028545868803912900 4948267124555759039731758749898333660978124699 4928017456262638508773687203743031098015275213 144860930114079942219217388952498124339 prime_144860930114079942219217388952498124339 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6653458157551864995630081229409043443058559501 : Nat.Prime 6653458157551864995630081229409043443058559501 :=
  ECPP.compact_sound 6653458157551864995630081229409043443058559501 0 5749042729235260754620558602860473765925762117 4122741074962212185414259616366257858834933856 69005387801069880071438656166941834591 prime_69005387801069880071438656166941834591 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18401153492184240412609566230913845306724635233 : Nat.Prime 18401153492184240412609566230913845306724635233 :=
  ECPP.compact_sound 18401153492184240412609566230913845306724635233 0 14481663229455829458344797959047595197038535084 5526200134766581363626233250358400728081376944 80706813562211580757059090755364435755706589 prime_80706813562211580757059090755364435755706589 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_34130242726771387833788474681024442468076522981 : Nat.Prime 34130242726771387833788474681024442468076522981 :=
  ECPP.compact_sound 34130242726771387833788474681024442468076522981 1 24493688961733426869893381235255127450731990896 5171548253544426671700181566582473284952932862 948062297965871884271892187291244474775924649 prime_948062297965871884271892187291244474775924649 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_911100739070329262226505003374332934864571614569 : Nat.Prime 911100739070329262226505003374332934864571614569 :=
  ECPP.compact_sound 911100739070329262226505003374332934864571614569 911100739070329262226505003374332934864519946694 774813869022830116195051608670069903306079320851 552672385349611737968860142553539446178926426511 72111424848917487550599297339161223971947 prime_72111424848917487550599297339161223971947 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1021195880335233094932332582959867817616969331607 : Nat.Prime 1021195880335233094932332582959867817616969331607 :=
  ECPP.compact_sound 1021195880335233094932332582959867817616969331607 1021195880335233094932332582959867817613578236823 294662054699231826707193994879517677388869279099 757403825973284398503908035406622912730248136512 5798344497464040735818871488556764662681 prime_5798344497464040735818871488556764662681 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1781608793623323383352984151081610223244284817591 : Nat.Prime 1781608793623323383352984151081610223244284817591 :=
  ECPP.compact_sound 1781608793623323383352984151081610223244284817591 0 505956268271735660427552364641894273059795418252 1395684859263951543030635481727146218174542098239 373079598916977924282341849491382512076143 prime_373079598916977924282341849491382512076143 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3298266953691428721512027386190981216667518079481 : Nat.Prime 3298266953691428721512027386190981216667518079481 :=
  ECPP.compact_sound 3298266953691428721512027386190981216667518079481 0 1321392727739562583312847053692751904899121946128 933096089561724376655746065735896194928952953054 9524662934766331746534028519262403085466863 prime_9524662934766331746534028519262403085466863 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3475510791561115669701704427403232730762600346843 : Nat.Prime 3475510791561115669701704427403232730762600346843 :=
  ECPP.compact_sound 3475510791561115669701704427403232730762600346843 0 2731275037222193806213718884299625090752533154844 1681781589729120176407865711007199513792347023689 832625994706742074254461193926587402785289 prime_832625994706742074254461193926587402785289 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3715781981288559271676816822950194037874654727829 : Nat.Prime 3715781981288559271676816822950194037874654727829 :=
  ECPP.compact_sound 3715781981288559271676816822950194037874654727829 0 260716908052366677669949496251792167332773038409 1374426795370983190869047245158994165668069012479 6238700380852123250387956042989445521427 prime_6238700380852123250387956042989445521427 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_57011481395946348267295504097795871769599803512579 : Nat.Prime 57011481395946348267295504097795871769599803512579 :=
  ECPP.compact_sound 57011481395946348267295504097795871769599803512579 57011481395946348267295504097795871769599751844704 35176008154418988130523666955936106531644180906241 1955148255252990549137026111548065386694078822359 1781608793623323383352984151081610223244284817591 prime_1781608793623323383352984151081610223244284817591 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_66034705039661197724332373441395348211008818771397 : Nat.Prime 66034705039661197724332373441395348211008818771397 :=
  ECPP.compact_sound 66034705039661197724332373441395348211008818771397 0 9313566929951217981361084399688217240047871659338 51371471273050487334745234972303349997045202746750 3475510791561115669701704427403232730762600346843 prime_3475510791561115669701704427403232730762600346843 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_857549407959771467593127178673816649389585714165937 : Nat.Prime 857549407959771467593127178673816649389585714165937 :=
  ECPP.compact_sound 857549407959771467593127178673816649389585714165937 381456010726154149218448077395858495003508512315886 331059410714886330379439217728215282589780354138822 621663551266304882359319124202834381153516260801895 3298266953691428721512027386190981216667518079481 prime_3298266953691428721512027386190981216667518079481 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1271404156872399287891737671484856348156505553205833 : Nat.Prime 1271404156872399287891737671484856348156505553205833 :=
  ECPP.compact_sound 1271404156872399287891737671484856348156505553205833 0 1061976516184888560729122511272206142676156753484786 1070690361940139761646207045500010263260334011199768 2009766092180210156749446625800664559814858883 prime_2009766092180210156749446625800664559814858883 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_39162765609676761487325272837099942273223710041757951 : Nat.Prime 39162765609676761487325272837099942273223710041757951 :=
  ECPP.compact_sound 39162765609676761487325272837099942273223710041757951 0 2743490711826188177586279950236988843528950961671221 13149148415234981040739574860596074417092575174505042 72871884039135126799908341332065005773 prime_72871884039135126799908341332065005773 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_60453381724506684342196125919968755251178292795089233 : Nat.Prime 60453381724506684342196125919968755251178292795089233 :=
  ECPP.compact_sound 60453381724506684342196125919968755251178292795089233 20531615091381022411310347136683286703608844621223884 48031577020591423273819850238504125426039775495058586 29818297167051587088950892370310573000584104370924061 5328838530196092433842457283949381814376175737 prime_5328838530196092433842457283949381814376175737 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3326917114154226280619267212241615232568327587322090513 : Nat.Prime 3326917114154226280619267212241615232568327587322090513 :=
  ECPP.compact_sound 3326917114154226280619267212241615232568327587322090513 0 412632019093860635118363924007458349865959799127706334 2771558185082426223125463073999114965707974955635062938 22020879097883091420967559009133864067361047 prime_22020879097883091420967559009133864067361047 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8186243873293958554580081554327364214906069310478107453 : Nat.Prime 8186243873293958554580081554327364214906069310478107453 :=
  ECPP.compact_sound 8186243873293958554580081554327364214906069310478107453 0 7216575984372558445662270532492053142393767144196314069 678862540213361128619394639306082981791265324912067832 34130242726771387833788474681024442468076522981 prime_34130242726771387833788474681024442468076522981 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_60030208052435137551800753023729558631686312076783343247 : Nat.Prime 60030208052435137551800753023729558631686312076783343247 :=
  ECPP.compact_sound 60030208052435137551800753023729558631686312076783343247 0 4254354068755633577679996480858271086420995686399866503 15993685104978497994029896068616772134077833997923027806 60453381724506684342196125919968755251178292795089233 prime_60453381724506684342196125919968755251178292795089233 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_205726455772006440377818607135775827053674474181634602781 : Nat.Prime 205726455772006440377818607135775827053674474181634602781 :=
  ECPP.compact_sound 205726455772006440377818607135775827053674474181634602781 205726455772006440377818607135775827053674474181582934906 62558713654893325918868843747105399528196712148547701386 121926330454403276636742521389354748002804464128666154474 911100739070329262226505003374332934864571614569 prime_911100739070329262226505003374332934864571614569 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2084226915250105479632815245669949343542138095765727916209 : Nat.Prime 2084226915250105479632815245669949343542138095765727916209 :=
  ECPP.compact_sound 2084226915250105479632815245669949343542138095765727916209 1561208537524136322906098923227000590786900738560029538947 86504209881335941161121793745074400808550972308247534798 2042189934342804025313672371352797037282236452340352978172 66034705039661197724332373441395348211008818771397 prime_66034705039661197724332373441395348211008818771397 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2289856044377962482068518087073179171876058085817582808929 : Nat.Prime 2289856044377962482068518087073179171876058085817582808929 :=
  ECPP.compact_sound 2289856044377962482068518087073179171876058085817582808929 262330159256201094150874585505224024250098755774772595289 2235059273628268969036904848191497300268886751237086032947 1959727352248515523731188521793919827825680902160303483358 18401153492184240412609566230913845306724635233 prime_18401153492184240412609566230913845306724635233 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7279247064282552144701831737429098596504580983893158309432607 : Nat.Prime 7279247064282552144701831737429098596504580983893158309432607 :=
  ECPP.compact_sound 7279247064282552144701831737429098596504580983893158309432607 0 6759726893150284604689950829145436926031980036217207488711171 593667710626505128064740507689944378216222218548226620653090 3715781981288559271676816822950194037874654727829 prime_3715781981288559271676816822950194037874654727829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19207312500242349299590729714378592101685187696753525733858537 : Nat.Prime 19207312500242349299590729714378592101685187696753525733858537 :=
  ECPP.compact_sound 19207312500242349299590729714378592101685187696753525733858537 19207312500242349299590729714378592101685187696753525682190662 3255566269567039471602271722819913844993753214475935221071439 14516946416196397292755134190086103915933990450133726483271815 2289856044377962482068518087073179171876058085817582808929 prime_2289856044377962482068518087073179171876058085817582808929 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43188887814601973890838762924994635629903506315034134944971597 : Nat.Prime 43188887814601973890838762924994635629903506315034134944971597 :=
  ECPP.compact_sound 43188887814601973890838762924994635629903506315034134944971597 0 23479298504510625870996785684903555152443017891091199189069271 23613558223032524457623384845912549034145538821807903866742949 39162765609676761487325272837099942273223710041757951 prime_39162765609676761487325272837099942273223710041757951 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_212039728787685673547196128607143664412025249263066619189583433 : Nat.Prime 212039728787685673547196128607143664412025249263066619189583433 :=
  ECPP.compact_sound 212039728787685673547196128607143664412025249263066619189583433 0 202273798313356156597796439678992066181373425106194870090982666 159456287470853198716772263096797511304261514679639999485705513 57011481395946348267295504097795871769599803512579 prime_57011481395946348267295504097795871769599803512579 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_655508122888395424293837090100458803695251709819018889594604343 : Nat.Prime 655508122888395424293837090100458803695251709819018889594604343 :=
  ECPP.compact_sound 655508122888395424293837090100458803695251709819018889594604343 0 580642683887060562318458788663185940716792741474841570088689777 107636101093754890810733583702558766541840224394787900999673903 2084226915250105479632815245669949343542138095765727916209 prime_2084226915250105479632815245669949343542138095765727916209 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_71365738218226141226656758353755133224178094876619937015485028401 : Nat.Prime 71365738218226141226656758353755133224178094876619937015485028401 :=
  ECPP.compact_sound 71365738218226141226656758353755133224178094876619937015485028401 0 52934460583543992351461424922170671391623928315894833412996725081 42879552095909864776652971099116728994591596314813713000723265112 7279247064282552144701831737429098596504580983893158309432607 prime_7279247064282552144701831737429098596504580983893158309432607 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2114460175470801536612639794470437724154536686770811666456991784003 : Nat.Prime 2114460175470801536612639794470437724154536686770811666456991784003 :=
  ECPP.compact_sound 2114460175470801536612639794470437724154536686770811666456991784003 2114460175470801536612639794470437724154536621769099684399896616003 1878433419567643169980804605513077072062067269376388072559213713950 1521172543891529045100036592207961117058425425850695935731639269948 212039728787685673547196128607143664412025249263066619189583433 prime_212039728787685673547196128607143664412025249263066619189583433 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6172343439075596286116853818211020818074818894698190769460157323021 : Nat.Prime 6172343439075596286116853818211020818074818894698190769460157323021 :=
  ECPP.compact_sound 6172343439075596286116853818211020818074818894698190769460157323021 4172463542361502537646248204389837976914812816377166002552131668291 4051421102803489621163068334446412555890136586220355845451473486465 2320393715756944037493799773452353550265166138570442381179836371395 1021195880335233094932332582959867817616969331607 prime_1021195880335233094932332582959867817616969331607 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14928403458000859934374404902257894044614688471247403596226998586641 : Nat.Prime 14928403458000859934374404902257894044614688471247403596226998586641 :=
  ECPP.compact_sound 14928403458000859934374404902257894044614688471247403596226998586641 0 8546653338718463393891933044811231136424017766548227505800897587488 1439172952993664799018015441527788329457261840987764789155674487836 19207312500242349299590729714378592101685187696753525733858537 prime_19207312500242349299590729714378592101685187696753525733858537 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_174246169063215377748871577781127135926617084688662545322996490945733 : Nat.Prime 174246169063215377748871577781127135926617084688662545322996490945733 :=
  ECPP.compact_sound 174246169063215377748871577781127135926617084688662545322996490945733 0 15711662680745112616420549436704507392759039849291757142901216305445 173944377040555197572670098054716515418498807097853502096196009149274 8186243873293958554580081554327364214906069310478107453 prime_8186243873293958554580081554327364214906069310478107453 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_304721227853651513079585761239157161333380493558343180967295599725741 : Nat.Prime 304721227853651513079585761239157161333380493558343180967295599725741 :=
  ECPP.compact_sound 304721227853651513079585761239157161333380493558343180967295599725741 3391094784 255486250800966076990363862103323361413553140366152791432543811093884 193424209155174811069501392536002142751455334348624171775763124828073 43188887814601973890838762924994635629903506315034134944971597 prime_43188887814601973890838762924994635629903506315034134944971597 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2450420345313011725588390965829775326446543512448645924538647675169723 : Nat.Prime 2450420345313011725588390965829775326446543512448645924538647675169723 :=
  ECPP.compact_sound 2450420345313011725588390965829775326446543512448645924538647675169723 0 274487542655414632503169360677498600099343696221471174727368340054276 2023821617482797923749393241305459739944324050580281969153226229081951 6172343439075596286116853818211020818074818894698190769460157323021 prime_6172343439075596286116853818211020818074818894698190769460157323021 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_16563211929330365597047235684265586355446343006190746013019169041208641 : Nat.Prime 16563211929330365597047235684265586355446343006190746013019169041208641 :=
  ECPP.compact_sound 16563211929330365597047235684265586355446343006190746013019169041208641 0 7095597839024422396122318204125227231026596390994009311000861471472548 10448478025686590483217804995744256350910171001758243039049245982088847 60030208052435137551800753023729558631686312076783343247 prime_60030208052435137551800753023729558631686312076783343247 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_493813643125152380540302051431714302333994463628799983338058770848371761 : Nat.Prime 493813643125152380540302051431714302333994463628799983338058770848371761 :=
  ECPP.compact_sound 493813643125152380540302051431714302333994463628799983338058770848371761 369854210897196441233947061910786022634897254068284304890497854833467920 218498015799223777153354193456093127761828944220466349624823249996705336 76892151313374002696255036050781246401156959537195938629946487765808935 174246169063215377748871577781127135926617084688662545322996490945733 prime_174246169063215377748871577781127135926617084688662545322996490945733 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3559113665184444493879038196812123400239319027025815736145012970984459993 : Nat.Prime 3559113665184444493879038196812123400239319027025815736145012970984459993 :=
  ECPP.compact_sound 3559113665184444493879038196812123400239319027025815736145012970984459993 0 1124957725700808057170074516225335630302932811340715460195329819052126063 2991957527201150458255101254154641160827452483184041474494063163906349751 655508122888395424293837090100458803695251709819018889594604343 prime_655508122888395424293837090100458803695251709819018889594604343 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26298009887245436868133361045461626462272763875880491505023723019225013597 : Nat.Prime 26298009887245436868133361045461626462272763875880491505023723019225013597 :=
  ECPP.compact_sound 26298009887245436868133361045461626462272763875880491505023723019225013597 0 4274360675661826039394749564164742520775470230569103532152194094128744853 5790057258705304356612117695436655760160362080909430424054135117417671621 14928403458000859934374404902257894044614688471247403596226998586641 prime_14928403458000859934374404902257894044614688471247403596226998586641 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_117184724400012336599109192466179023447179134022294104757785522763184298991 : Nat.Prime 117184724400012336599109192466179023447179134022294104757785522763184298991 :=
  ECPP.compact_sound 117184724400012336599109192466179023447179134022294104757785522763184298991 0 21131535551871755751195286030432645142830122092594132881311150165582271483 109311074351298313364100166414252742840332680514929279471319200529074025872 16563211929330365597047235684265586355446343006190746013019169041208641 prime_16563211929330365597047235684265586355446343006190746013019169041208641 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_282665659506014638976362095067069593026491188250261549484210391013909204759 : Nat.Prime 282665659506014638976362095067069593026491188250261549484210391013909204759 :=
  ECPP.compact_sound 282665659506014638976362095067069593026491188250261549484210391013909204759 0 115337487611591102801865989412725387869944435418094392074168711480401238150 133154581795452512529957542227575764412051050066478611633984064120363563371 71365738218226141226656758353755133224178094876619937015485028401 prime_71365738218226141226656758353755133224178094876619937015485028401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_320320229866600004449113437713091106024229394414652781651931641338387269509 : Nat.Prime 320320229866600004449113437713091106024229394414652781651931641338387269509 :=
  ECPP.compact_sound 320320229866600004449113437713091106024229394414652781651931641338387269509 191010746002614993450946658395455392315372517347181903388145929510935825597 111842055509702670416424653097349586097864994340425664424456470660333851361 313936665991723266087574179129683374569707938847758511311463240915716239187 3559113665184444493879038196812123400239319027025815736145012970984459993 prime_3559113665184444493879038196812123400239319027025815736145012970984459993 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9491962676400999264527844589760500899044058784742492980975893806888107036441 : Nat.Prime 9491962676400999264527844589760500899044058784742492980975893806888107036441 :=
  ECPP.compact_sound 9491962676400999264527844589760500899044058784742492980975893806888107036441 0 8846243305707711054746529077731154339309341877635017997777204483483960345189 6681418751844693243386251662903532305485828551979565163055430494808339344684 117184724400012336599109192466179023447179134022294104757785522763184298991 prime_117184724400012336599109192466179023447179134022294104757785522763184298991 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29183398681410255385170770635511451839112410125730220345869159439149991723733 : Nat.Prime 29183398681410255385170770635511451839112410125730220345869159439149991723733 :=
  ECPP.compact_sound 29183398681410255385170770635511451839112410125730220345869159439149991723733 11305240023187939174652300157534486374736632974071310979618142587806567095344 8487978929324366823850137025985856724023433277365345506331033958199198539296 12415782499260160910570903362499232482521341178412123402526608372319842160808 493813643125152380540302051431714302333994463628799983338058770848371761 prime_493813643125152380540302051431714302333994463628799983338058770848371761 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2690689930879440037372552876789965290601761240871891720842427997721986219162721 : Nat.Prime 2690689930879440037372552876789965290601761240871891720842427997721986219162721 :=
  ECPP.compact_sound 2690689930879440037372552876789965290601761240871891720842427997721986219162721 2282992576036939806726393004148400537922011020623402359635168726360947857760642 759194226236889442640257408288835051076248204658273158711230906113700759260793 1003131304375761837191683686772266480657008161516948948744363692929539929246627 320320229866600004449113437713091106024229394414652781651931641338387269509 prime_320320229866600004449113437713091106024229394414652781651931641338387269509 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8921743574134028227746962688162120763831007152696227998425243815912871109204179 : Nat.Prime 8921743574134028227746962688162120763831007152696227998425243815912871109204179 :=
  ECPP.compact_sound 8921743574134028227746962688162120763831007152696227998425243815912871109204179 0 592185543276607441053758326699547559651154604876954217881584945095741253231949 4698744883426898298805876806283405775543866853380586472535197098145136030488927 2114460175470801536612639794470437724154536686770811666456991784003 prime_2114460175470801536612639794470437724154536686770811666456991784003 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_648145290605803916806823874936413900069905789853460921698255396405362813379106541 : Nat.Prime 648145290605803916806823874936413900069905789853460921698255396405362813379106541 :=
  ECPP.compact_sound 648145290605803916806823874936413900069905789853460921698255396405362813379106541 0 80037384652227950869823259613339925183201108986711309569460283922118075952199567 179917678859992006844728949996303259444846419055371034877189042547997824502370878 282665659506014638976362095067069593026491188250261549484210391013909204759 prime_282665659506014638976362095067069593026491188250261549484210391013909204759 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4892619482100920579300408903309476069579006864252741790027120281232425012134346831 : Nat.Prime 4892619482100920579300408903309476069579006864252741790027120281232425012134346831 :=
  ECPP.compact_sound 4892619482100920579300408903309476069579006864252741790027120281232425012134346831 1569155015760187441442081124710798820410991868182723842743155586191069894407990366 529252183885107772839011246751468626063238233825537829499732561068678213920929811 1599083567885087932988213978637269741672783791744323355768569684035679212476153541 26298009887245436868133361045461626462272763875880491505023723019225013597 prime_26298009887245436868133361045461626462272763875880491505023723019225013597 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6029290167579358762576281213296665949960597410135575076761169267839430815290427661 : Nat.Prime 6029290167579358762576281213296665949960597410135575076761169267839430815290427661 :=
  ECPP.compact_sound 6029290167579358762576281213296665949960597410135575076761169267839430815290427661 6029290167579358762576281213296665949960597410135575076761169267839430815290427660 2688145195351811560803776757991639794325434608862728512145673430587215135254500351 5889310950875834280130736625509487448538802089915870684779085922490108856574732849 29183398681410255385170770635511451839112410125730220345869159439149991723733 prime_29183398681410255385170770635511451839112410125730220345869159439149991723733 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_16203632265145097920170596873410347501747708958959935816107894534782848561493470941 : Nat.Prime 16203632265145097920170596873410347501747708958959935816107894534782848561493470941 :=
  ECPP.compact_sound 16203632265145097920170596873410347501747708958959935816107894534782848561493470941 0 7700084528662246444580431403312410101418375326202083130529087329286802482175796822 2582910846057772582549203406789319175404020513658677845684379711072690210024650830 648145290605803916806823874936413900069905789853460921698255396405362813379106541 prime_648145290605803916806823874936413900069905789853460921698255396405362813379106541 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_38234840650043395108791993792558104011300432459860806889723974133303954770931667531 : Nat.Prime 38234840650043395108791993792558104011300432459860806889723974133303954770931667531 :=
  ECPP.compact_sound 38234840650043395108791993792558104011300432459860806889723974133303954770931667531 38234840650043395108791993792558104011300432459860806889723974133303952418071827019 10512970606095414747054891018006352595245266907538508405840455555539572519319809790 1350315945296205192239041629440727890810154949629302647800553478309886016256048121 2450420345313011725588390965829775326446543512448645924538647675169723 prime_2450420345313011725588390965829775326446543512448645924538647675169723 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_110426633837251350981411523209677178628141576360592897041740454379386403590179826577 : Nat.Prime 110426633837251350981411523209677178628141576360592897041740454379386403590179826577 :=
  ECPP.compact_sound 110426633837251350981411523209677178628141576360592897041740454379386403590179826577 5954837268414847944910333527988359821073370369877562831483691525421588889295358713 78412953396877637851178658408770994407051010332945573709091034451734952625174741498 45748326394493949898789254897407327507473248658219360066402325429788638961524938634 304721227853651513079585761239157161333380493558343180967295599725741 prime_304721227853651513079585761239157161333380493558343180967295599725741 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_182619258561954300006988638502920821295528837337785697831993109165630748763511365129 : Nat.Prime 182619258561954300006988638502920821295528837337785697831993109165630748763511365129 :=
  ECPP.compact_sound 182619258561954300006988638502920821295528837337785697831993109165630748763511365129 0 63190204369121262283006655278037207177192826796816980295532918018894771176835665904 164875240882198583595780144682297139995844300299360755785324592305556709562309882435 9491962676400999264527844589760500899044058784742492980975893806888107036441 prime_9491962676400999264527844589760500899044058784742492980975893806888107036441 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_771749141450157921609763995301973241594955756452053421480632779553204646335789858809 : Nat.Prime 771749141450157921609763995301973241594955756452053421480632779553204646335789858809 :=
  ECPP.compact_sound 771749141450157921609763995301973241594955756452053421480632779553204646335789858809 458071779739684544370334957189243026473906393705760682440965684818210628662913024072 18703794272784613241109903616910268824092187526195433420814876213278693716615245030 98338359013588931179912230216909702842369061437703372274182702627746309567123782480 6029290167579358762576281213296665949960597410135575076761169267839430815290427661 prime_6029290167579358762576281213296665949960597410135575076761169267839430815290427661 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_854533521274131357681831833234856088880495915890638049809915637862125751140902684853 : Nat.Prime 854533521274131357681831833234856088880495915890638049809915637862125751140902684853 :=
  ECPP.compact_sound 854533521274131357681831833234856088880495915890638049809915637862125751140902684853 0 478242694936628900628752713844809291936510432505129600863016912326141910957172123869 632702377639407868013077351898623434323580047712631231342583471478946641118236007404 8921743574134028227746962688162120763831007152696227998425243815912871109204179 prime_8921743574134028227746962688162120763831007152696227998425243815912871109204179 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5915176953860012980374194364101156568121017583247380824453897529950641443136816121397 : Nat.Prime 5915176953860012980374194364101156568121017583247380824453897529950641443136816121397 :=
  ECPP.compact_sound 5915176953860012980374194364101156568121017583247380824453897529950641443136816121397 0 4361077334736345671294381958184803387670745756946403668960964889873894958597960896628 2025101942981891617803664164801516876292971519005365534917199380314155697046365544499 4892619482100920579300408903309476069579006864252741790027120281232425012134346831 prime_4892619482100920579300408903309476069579006864252741790027120281232425012134346831 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43668788954566038894859758573840886517210080490611884596374145229497376964219000194727 : Nat.Prime 43668788954566038894859758573840886517210080490611884596374145229497376964219000194727 :=
  ECPP.compact_sound 43668788954566038894859758573840886517210080490611884596374145229497376964219000194727 43668788954566038894859758573840886517210080490611884596374145229497376961866140354215 13554853236847373868858537944732765054955222830982724861160662779685437468304948358419 7382464869468737860750348895781317136179262732531319184929356292737878270311035501515 16203632265145097920170596873410347501747708958959935816107894534782848561493470941 prime_16203632265145097920170596873410347501747708958959935816107894534782848561493470941 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_137371347178128110046537991163751237003902101208012656671071589079895583582797408629123 : Nat.Prime 137371347178128110046537991163751237003902101208012656671071589079895583582797408629123 :=
  ECPP.compact_sound 137371347178128110046537991163751237003902101208012656671071589079895583582797408629123 137371347178128110046537991163751237003902101208012656671071589079895583582797258101123 14734183242367329923955887849267940292806306696429379085193340685228222059517450784440 65129460327018619753614445515279461978586447466336313455734894731000275994083199542701 771749141450157921609763995301973241594955756452053421480632779553204646335789858809 prime_771749141450157921609763995301973241594955756452053421480632779553204646335789858809 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11037154960776680615818539958061401243980485084430209651607574128551825540759411630978401 : Nat.Prime 11037154960776680615818539958061401243980485084430209651607574128551825540759411630978401 :=
  ECPP.compact_sound 11037154960776680615818539958061401243980485084430209651607574128551825540759411630978401 11037154960776680615818539958061401243980485084430209651607574128551825540759411579310526 2133378687766741233562886382001286541958555755936987186326330767838570119815394748107204 2123319300627323763241887550177303797423985275972330745644678068020202341610926464714406 854533521274131357681831833234856088880495915890638049809915637862125751140902684853 prime_854533521274131357681831833234856088880495915890638049809915637862125751140902684853 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2323741775262182939262120010770954750846933029238816960671573503858213418360270115188907151 : Nat.Prime 2323741775262182939262120010770954750846933029238816960671573503858213418360270115188907151 :=
  ECPP.compact_sound 2323741775262182939262120010770954750846933029238816960671573503858213418360270115188907151 0 1788608609740612281182683825296452682707912084303561079884418137669888771210720249520911495 1848314007263778525965052519355602133545179497684021050181421816364314526697241372037061618 5915176953860012980374194364101156568121017583247380824453897529950641443136816121397 prime_5915176953860012980374194364101156568121017583247380824453897529950641443136816121397 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3197180783517064643445894091728458417340082264418739637291566427774699602400923996983788843 : Nat.Prime 3197180783517064643445894091728458417340082264418739637291566427774699602400923996983788843 :=
  ECPP.compact_sound 3197180783517064643445894091728458417340082264418739637291566427774699602400923996983788843 477529329602376867969519210225171380185573368702678782274821961747682190159460029055775120 409837166722264436010195881447509559232032632711286241947463085894593422469188271491918273 1184764891938028366033754514660998725580149730575378982094571479578549854051362706729393498 110426633837251350981411523209677178628141576360592897041740454379386403590179826577 prime_110426633837251350981411523209677178628141576360592897041740454379386403590179826577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6937048690874139689845540385319329845094491476162930986918366899037948020063916983099509793 : Nat.Prime 6937048690874139689845540385319329845094491476162930986918366899037948020063916983099509793 :=
  ECPP.compact_sound 6937048690874139689845540385319329845094491476162930986918366899037948020063916983099509793 0 579953085930127588535354093784313979202100748994377891951396047944554240476383568414525657 2028723726335403562324392711372659489596397139846725044069495658220935225608039450088993541 38234840650043395108791993792558104011300432459860806889723974133303954770931667531 prime_38234840650043395108791993792558104011300432459860806889723974133303954770931667531 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2353630430283977532052469393818494446656438112165009628641238339314361914255928185890501044179 : Nat.Prime 2353630430283977532052469393818494446656438112165009628641238339314361914255928185890501044179 :=
  ECPP.compact_sound 2353630430283977532052469393818494446656438112165009628641238339314361914255928185890501044179 1966694556904524855510391039437018094407642406339612704331840274397824412394626746705865768737 615176852053837493110721495269094810349711130418211263247547009502546432729105172650646007723 180294599066813435379081954370614458330098440883153684671171401347369845245901328109361757076 43668788954566038894859758573840886517210080490611884596374145229497376964219000194727 prime_43668788954566038894859758573840886517210080490611884596374145229497376964219000194727 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37658086884543640512839510301095911146503009794267669778898928063909155078644117268982512169637 : Nat.Prime 37658086884543640512839510301095911146503009794267669778898928063909155078644117268982512169637 :=
  ECPP.compact_sound 37658086884543640512839510301095911146503009794267669778898928063909155078644117268982512169637 37658086884543640512839510301095911146503009794267669778898721286230046750615417074963298857637 28230910479988985768014666688146434310883383498561672693189524777707774325048955716704077325014 12291729476235505024601289384270983321104671407816776124900895499052798836409278437217704246958 2353630430283977532052469393818494446656438112165009628641238339314361914255928185890501044179 prime_2353630430283977532052469393818494446656438112165009628641238339314361914255928185890501044179 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11111762828202197704553969158434448856030821213429322962764719727309874526810540813500955261343529 : Nat.Prime 11111762828202197704553969158434448856030821213429322962764719727309874526810540813500955261343529 :=
  ECPP.compact_sound 11111762828202197704553969158434448856030821213429322962764719727309874526810540813500955261343529 0 10184424153676170436647628553580288764185219485527505392235614891533271795960236229612410844068971 4282329274275626637775938739287714954844769366838734113608632078000027951868450131379883945358171 11037154960776680615818539958061401243980485084430209651607574128551825540759411630978401 prime_11037154960776680615818539958061401243980485084430209651607574128551825540759411630978401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_639752686780404509475145257755739914572327832064874669976274583809101325281825650667236369938164009 : Nat.Prime 639752686780404509475145257755739914572327832064874669976274583809101325281825650667236369938164009 :=
  ECPP.compact_sound 639752686780404509475145257755739914572327832064874669976274583809101325281825650667236369938164009 639752686780404509475145257755739914572327832064874669976274583809101325281825650667236369787636009 91908306696214300598150314512966123810036114332925368816108147613518480842898665867869744028155971 80032394869702222049306327393766973253571784212335211375732485594543113215415027953259293924806657 137371347178128110046537991163751237003902101208012656671071589079895583582797408629123 prime_137371347178128110046537991163751237003902101208012656671071589079895583582797408629123 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_132711593851832698034996673743894195744576867024182033524144133446991201302019350994000733608760165633 : Nat.Prime 132711593851832698034996673743894195744576867024182033524144133446991201302019350994000733608760165633 :=
  ECPP.compact_sound 132711593851832698034996673743894195744576867024182033524144133446991201302019350994000733608760165633 52365361344420596417301060273178012686788916085651576177475846732450049118108121665805869163446554621 12594712436482929287502199061286877997744516892024051984080711638630866761090170348619670607182474227 29079651462427268495154558317445381544832972092066647074010928236648780783987801085693453786520693112 3197180783517064643445894091728458417340082264418739637291566427774699602400923996983788843 prime_3197180783517064643445894091728458417340082264418739637291566427774699602400923996983788843 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1067682959760725153595968025778861125501953574327259657011050182845079421484766898120133013644861797677 : Nat.Prime 1067682959760725153595968025778861125501953574327259657011050182845079421484766898120133013644861797677 :=
  ECPP.compact_sound 1067682959760725153595968025778861125501953574327259657011050182845079421484766898120133013644861797677 0 345307724513242259391044382143984793043901700207826028076659222011428359661148640399619021734592155066 417558538569642117148342759025801043576119378566147462466107631564442773619827782318460777118391660811 2323741775262182939262120010770954750846933029238816960671573503858213418360270115188907151 prime_2323741775262182939262120010770954750846933029238816960671573503858213418360270115188907151 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35050785480395301722222790885888565864826121674664155081270489701269143677721231941145285275013987349029 : Nat.Prime 35050785480395301722222790885888565864826121674664155081270489701269143677721231941145285275013987349029 :=
  ECPP.compact_sound 35050785480395301722222790885888565864826121674664155081270489701269143677721231941145285275013987349029 23378981650808606618205301491298416476613429371255282150497377807358772487999646612582129768008636839893 16295616940888172418164967075052802550713208975778775392703985885525481390808391300475701261813847437268 13077163192091664683739122270190930002209949385888025982538039071374635178117087946570972089164059652766 37658086884543640512839510301095911146503009794267669778898928063909155078644117268982512169637 prime_37658086884543640512839510301095911146503009794267669778898928063909155078644117268982512169637 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_968418152037841791283293489386215186279280915749295939100865895721468531215169416379943624058981044202716999 : Nat.Prime 968418152037841791283293489386215186279280915749295939100865895721468531215169416379943624058981044202716999 :=
  ECPP.compact_sound 968418152037841791283293489386215186279280915749295939100865895721468531215169416379943624058981044202716999 634962472777288236337257966854040940417339313674600517286148959952725563003771126336487623305064105534603940 678839012790927609262359072812859186559900139364308229225275974819603690140475629104320001967486906946956434 359829224859966319216517303030875193553722078441964953707072860023544434542017228669579277273982475130296538 35050785480395301722222790885888565864826121674664155081270489701269143677721231941145285275013987349029 prime_35050785480395301722222790885888565864826121674664155081270489701269143677721231941145285275013987349029 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_74115015708564020270160294421975710231550593722207433450809623568876555448682268703485711770106400503113902233 : Nat.Prime 74115015708564020270160294421975710231550593722207433450809623568876555448682268703485711770106400503113902233 :=
  ECPP.compact_sound 74115015708564020270160294421975710231550593722207433450809623568876555448682268703485711770106400503113902233 1551879664346971858332442111794011725778370355767467356441107693762743615055865672263000005883692121779105190 39345747505353878633733310570697438045598452686141877786150937059288920863488306657538584749373537050696051858 66347461603392951559429847150028828560607022961596788226676347883106671009183861301408334161608706497593131446 11111762828202197704553969158434448856030821213429322962764719727309874526810540813500955261343529 prime_11111762828202197704553969158434448856030821213429322962764719727309874526810540813500955261343529 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3279719604997233017720772085262056421928288985782244647936667814958257347759962182540046600337306173396131786861 : Nat.Prime 3279719604997233017720772085262056421928288985782244647936667814958257347759962182540046600337306173396131786861 :=
  ECPP.compact_sound 3279719604997233017720772085262056421928288985782244647936667814958257347759962182540046600337306173396131786861 3279719604997233017720772085262056421928288985782244647936667814958257347759962182540046600337306173396131786860 2945998332701102156418812385100601117372243027331982351595624048657741920774575216163185821545913687083188348257 454180642649079899886206038327821207318026240647976711765784834381378859054291218219632077320869818137722905583 132711593851832698034996673743894195744576867024182033524144133446991201302019350994000733608760165633 prime_132711593851832698034996673743894195744576867024182033524144133446991201302019350994000733608760165633 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19184454002419901986193836441737798447856130788380565992107940178276187652843287090706766598496639125390877393491146501 : Nat.Prime 19184454002419901986193836441737798447856130788380565992107940178276187652843287090706766598496639125390877393491146501 :=
  ECPP.compact_sound 19184454002419901986193836441737798447856130788380565992107940178276187652843287090706766598496639125390877393491146501 0 7985282206810475447889453441971460911631574708691633122701437492297907058227071449982851037324096101247976354659027848 9181524288158560469735002515230247667828104315734415431127636263947449464983778699145806866878019538213668998753551994 968418152037841791283293489386215186279280915749295939100865895721468531215169416379943624058981044202716999 prime_968418152037841791283293489386215186279280915749295939100865895721468531215169416379943624058981044202716999 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37757811309165905083306601280844447702126490088285920896307029992860799092272209263074662376222750258088458604992711339 : Nat.Prime 37757811309165905083306601280844447702126490088285920896307029992860799092272209263074662376222750258088458604992711339 :=
  ECPP.compact_sound 37757811309165905083306601280844447702126490088285920896307029992860799092272209263074662376222750258088458604992711339 37757811309165905083306601280844447702126490088285920896307029992860799092272209263074662376222750258088458604941043464 1334805820552127845346832452828388701386964368843016681731843013771632598618604250443633609304745775440447896396291392 8586018482401711688122303968944402878021781844294464124200204184907224330073685437245348548427979964745063795184733083 3279719604997233017720772085262056421928288985782244647936667814958257347759962182540046600337306173396131786861 prime_3279719604997233017720772085262056421928288985782244647936667814958257347759962182540046600337306173396131786861 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11864473740638610560410791477080790170544330081601311063132662457089631997769474424522097539395488809747914131311201420049 : Nat.Prime 11864473740638610560410791477080790170544330081601311063132662457089631997769474424522097539395488809747914131311201420049 :=
  ECPP.compact_sound 11864473740638610560410791477080790170544330081601311063132662457089631997769474424522097539395488809747914131311201420049 4243033381183937594269607992250707529963662044499342311568307198847924230908827242330272275977086076881975626100556625191 9847329613405802527288564559943773955387356908128974776883821036582120908746556783094841226915399094413873206926134825107 9485016288205296786958835991595759635149687814323276962459556496855078363069260037049811987933576216032807211701236093196 74115015708564020270160294421975710231550593722207433450809623568876555448682268703485711770106400503113902233 prime_74115015708564020270160294421975710231550593722207433450809623568876555448682268703485711770106400503113902233 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_170588164989517768461235593639932503798336714970279992801823830125357772725116847850014009469158681969165958991743862733949 : Nat.Prime 170588164989517768461235593639932503798336714970279992801823830125357772725116847850014009469158681969165958991743862733949 :=
  ECPP.compact_sound 170588164989517768461235593639932503798336714970279992801823830125357772725116847850014009469158681969165958991743862733949 0 16373211977960416668013786886753596163247247059855293940175716096632537204641211727462642444175893543078999679658684042597 77486242124970102585283566046561738827456404785088492545310992702761050751001686876190936873982610586039906344386753742510 19184454002419901986193836441737798447856130788380565992107940178276187652843287090706766598496639125390877393491146501 prime_19184454002419901986193836441737798447856130788380565992107940178276187652843287090706766598496639125390877393491146501 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4264704124737944211530889840998312594958417874256999820045595810511111325399782499169644686522684324430304362956519264666281 : Nat.Prime 4264704124737944211530889840998312594958417874256999820045595810511111325399782499169644686522684324430304362956519264666281 :=
  ECPP.compact_sound 4264704124737944211530889840998312594958417874256999820045595810511111325399782499169644686522684324430304362956519264666281 0 3496033893775173542481324603836738909766221721946132613828734275380226843280734901823973817730202745609113414190249330716659 2763711615280900148181791063451570694392326968984290663917604581925128826328423766718845719621998089793648928064890931979798 170588164989517768461235593639932503798336714970279992801823830125357772725116847850014009469158681969165958991743862733949 prime_170588164989517768461235593639932503798336714970279992801823830125357772725116847850014009469158681969165958991743862733949 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7211523751403663463881689329556631285411107431849316896948610556222358594289446610319951773007285033880253074358161662089059901 : Nat.Prime 7211523751403663463881689329556631285411107431849316896948610556222358594289446610319951773007285033880253074358161662089059901 :=
  ECPP.compact_sound 7211523751403663463881689329556631285411107431849316896948610556222358594289446610319951773007285033880253074358161662089059901 1940691220735899493134120785662155057244327285154808501808460928709445508134251186534247159073170576861669402074888036392950023 942911354184372724409251526467659190890229753730104103667319179568477151137669174011923697954920820594677836874600900621180098 1811923500112065235102667767937402440917626201005786241472494493319763560565401770922341814879964277733953121866727462436974912 11864473740638610560410791477080790170544330081601311063132662457089631997769474424522097539395488809747914131311201420049 prime_11864473740638610560410791477080790170544330081601311063132662457089631997769474424522097539395488809747914131311201420049 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2949513214324098356727610935788662195733142939626370610851981717386811177601769604154635572109595842675696751982181349994158336421 : Nat.Prime 2949513214324098356727610935788662195733142939626370610851981717386811177601769604154635572109595842675696751982181349994158336421 :=
  ECPP.compact_sound 2949513214324098356727610935788662195733142939626370610851981717386811177601769604154635572109595842675696751982181349994158336421 2907440501908963756242608723192526405704728683593793546816244062501792113716088958335824843587197725534557248601327838647374249864 1047937589998054750781331270731152368638560742563400176771674495101605016916243985471160048334295648892543676183173995204881461226 1265460445873751997029358975158515085056489419639820733612532676747017354710413880936435304420625283499267015940209781459639471295 7211523751403663463881689329556631285411107431849316896948610556222358594289446610319951773007285033880253074358161662089059901 prime_7211523751403663463881689329556631285411107431849316896948610556222358594289446610319951773007285033880253074358161662089059901 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4242169428142828914317160619078477511206657594209425832996474882233947784512872076284098011338708853572554429317676637291976214221 : Nat.Prime 4242169428142828914317160619078477511206657594209425832996474882233947784512872076284098011338708853572554429317676637291976214221 :=
  ECPP.compact_sound 4242169428142828914317160619078477511206657594209425832996474882233947784512872076284098011338708853572554429317676637291976214221 51667875 4222118133672354436966073374945278039019973960881884672536387240833243285924932529723347680018393712749675271258674811343832142580 4050993665100343530805079345140915122893712095504025627194303783598575561483704369388210125863076005750880261165470457335679435161 4264704124737944211530889840998312594958417874256999820045595810511111325399782499169644686522684324430304362956519264666281 prime_4264704124737944211530889840998312594958417874256999820045595810511111325399782499169644686522684324430304362956519264666281 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11771677963518195169043443311251377528712938519399144569485392052396755373043394515065651644610075356682945018292290233050778637923 : Nat.Prime 11771677963518195169043443311251377528712938519399144569485392052396755373043394515065651644610075356682945018292290233050778637923 :=
  ECPP.compact_sound 11771677963518195169043443311251377528712938519399144569485392052396755373043394515065651644610075356682945018292290233050778637923 11318978364640120229466001770716272639097664124852550790492468204790823283059289902717525787284433993373527165206523984558639538100 9807140603550178854086871067385906102083139818127958132924540247313232239889641315304514790857186004467389937235556556022810749144 10764297495163296969588952592926378212507964285750996950070171736989917357556875475912660991951443012158530607206241987339256336645 37757811309165905083306601280844447702126490088285920896307029992860799092272209263074662376222750258088458604992711339 prime_37757811309165905083306601280844447702126490088285920896307029992860799092272209263074662376222750258088458604992711339 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_988820948935528394199649238145115712411886835629528143836772932403059740282427929040179609035630009710492742446723978564176726873253 : Nat.Prime 988820948935528394199649238145115712411886835629528143836772932403059740282427929040179609035630009710492742446723978564176726873253 :=
  ECPP.compact_sound 988820948935528394199649238145115712411886835629528143836772932403059740282427929040179609035630009710492742446723978564176726873253 0 509027007073009198699286573336412513541651425469139346281966764093028650146598514447140132258794488204438663706678448096674580323241 900147375286710928936296677765425271755515729119609821077409694759651458930755934774800951990110273721496181264592985173277093626642 11771677963518195169043443311251377528712938519399144569485392052396755373043394515065651644610075356682945018292290233050778637923 prime_11771677963518195169043443311251377528712938519399144569485392052396755373043394515065651644610075356682945018292290233050778637923 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17322165383452586409589455353826137050031433586558074023732588229837061136416522132668449090583150647368439994111614853765628277010627263 : Nat.Prime 17322165383452586409589455353826137050031433586558074023732588229837061136416522132668449090583150647368439994111614853765628277010627263 :=
  ECPP.compact_sound 17322165383452586409589455353826137050031433586558074023732588229837061136416522132668449090583150647368439994111614853765628277010627263 2136850332134713125250672380032498964536347342892973168690733706197217369044422061630073857416597633428367295906836451130214689194810835 16085539922913002680809744094640225961226411956191920831078823228855753570330648450146257973496054085884871087197071326766639355231905164 14680975885568948176842060868227168597011929525809571913444102586779336702578553082586465242474171364445844032025132646924760733159645228 988820948935528394199649238145115712411886835629528143836772932403059740282427929040179609035630009710492742446723978564176726873253 prime_988820948935528394199649238145115712411886835629528143836772932403059740282427929040179609035630009710492742446723978564176726873253 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_107473164275855142633852587989649436756336300639496924009734678193024978282202047578840256850219277270476311683011637414767478077362336368199 : Nat.Prime 107473164275855142633852587989649436756336300639496924009734678193024978282202047578840256850219277270476311683011637414767478077362336368199 :=
  ECPP.compact_sound 107473164275855142633852587989649436756336300639496924009734678193024978282202047578840256850219277270476311683011637414767478077362336368199 107473164275855142633852587989649436756336300639496924009734678193024978282202047578840256850219277270476311683011637414767478077358945273415 61904570433779019547184547857596303452950527365082916565900919409068803835797906634097274793816843383384383227385531072331869818416709093268 58158370640806220861301975273188323944452082521489085871842677031296890076203709550837042124888912721336926716914427423498741574856054758918 4242169428142828914317160619078477511206657594209425832996474882233947784512872076284098011338708853572554429317676637291976214221 prime_4242169428142828914317160619078477511206657594209425832996474882233947784512872076284098011338708853572554429317676637291976214221 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_378662535282273538913625494034639355913687138202159498158794378704238130283930171779855515661911886911318545911116080189851791665419355041503 : Nat.Prime 378662535282273538913625494034639355913687138202159498158794378704238130283930171779855515661911886911318545911116080189851791665419355041503 :=
  ECPP.compact_sound 378662535282273538913625494034639355913687138202159498158794378704238130283930171779855515661911886911318545911116080189851791665419355041503 378662535282273538913625494034639355913687138202159498158794378704238130283930171779855515661911886911318545911116080189851791665415963946719 60533534689855986794608253962356134900150237425406208160337747194054147804830147890117958241161857551373573350240737568664018164458286008937 74721038999923574428587116486417389807104069551441244638660693221464541239999882520869808662095493556139875971192670398865323593065891948749 17322165383452586409589455353826137050031433586558074023732588229837061136416522132668449090583150647368439994111614853765628277010627263 prime_17322165383452586409589455353826137050031433586558074023732588229837061136416522132668449090583150647368439994111614853765628277010627263 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_62865782604175810552816268229017500133998381041269888717950241600940802884243581269906832383750858438624647245120211370764180676021903634703758581 : Nat.Prime 62865782604175810552816268229017500133998381041269888717950241600940802884243581269906832383750858438624647245120211370764180676021903634703758581 :=
  ECPP.compact_sound 62865782604175810552816268229017500133998381041269888717950241600940802884243581269906832383750858438624647245120211370764180676021903634703758581 0 2121952691503450057001157605277948786198131696976268433699845958843882988691472186149520472848756491952147280779505776983458373053583318443760724 47837779931897236114599619050633412650305673255972924261165733883861542553332557559250777127563212870059622427684185917191684368410332302312414952 107473164275855142633852587989649436756336300639496924009734678193024978282202047578840256850219277270476311683011637414767478077362336368199 prime_107473164275855142633852587989649436756336300639496924009734678193024978282202047578840256850219277270476311683011637414767478077362336368199 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8842260920625140281685266575215998446347274288597733657845855331897126748074619417818955391417243345125001848292566976194366822485317781957352082557689 : Nat.Prime 8842260920625140281685266575215998446347274288597733657845855331897126748074619417818955391417243345125001848292566976194366822485317781957352082557689 :=
  ECPP.compact_sound 8842260920625140281685266575215998446347274288597733657845855331897126748074619417818955391417243345125001848292566976194366822485317781957352082557689 0 8032065065210106787890247547152336923686389747036514926542300766852691497761962827119995129782708899204303829227008290717934342370963519299351643652724 1623605580006157666300846419046259081487907275508963054576329244789332437984263346266188113868058246438312056964591475042620200871555600971046791045459 62865782604175810552816268229017500133998381041269888717950241600940802884243581269906832383750858438624647245120211370764180676021903634703758581 prime_62865782604175810552816268229017500133998381041269888717950241600940802884243581269906832383750858438624647245120211370764180676021903634703758581 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_16060769054397687724388091092111312021763517693530398726442037121655412407590312979781735589441084639835704061639540155816726599685608061627541152678963 : Nat.Prime 16060769054397687724388091092111312021763517693530398726442037121655412407590312979781735589441084639835704061639540155816726599685608061627541152678963 :=
  ECPP.compact_sound 16060769054397687724388091092111312021763517693530398726442037121655412407590312979781735589441084639835704061639540155816726599685608061627541152678963 13255813102923254206021464319858188324361807928069615233563162836546522318699015045146788128021557740815195954166883787028390975658988987641491417631973 13781784113715431753842531695209457129337936417576930603390564172432204958718754995527268052321672332715334920630788221402177528592270957080993693165540 14514590560109669173119970468543312374867137212235117020662967350146498557317064166819650084149953216592915302640637261166610063612125557710163224751224 378662535282273538913625494034639355913687138202159498158794378704238130283930171779855515661911886911318545911116080189851791665419355041503 prime_378662535282273538913625494034639355913687138202159498158794378704238130283930171779855515661911886911318545911116080189851791665419355041503 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_95841266118655895513186604408766207159958106014110835117391225942432956822380426381216842722531170134157359095162249195849370992946335364417353127529159753 : Nat.Prime 95841266118655895513186604408766207159958106014110835117391225942432956822380426381216842722531170134157359095162249195849370992946335364417353127529159753 :=
  ECPP.compact_sound 95841266118655895513186604408766207159958106014110835117391225942432956822380426381216842722531170134157359095162249195849370992946335364417353127529159753 0 29609896218978357445101180424214883566687987683728899668879759073278918397480186638711879031127232507396291762135213328076253485487417479193481564746761102 32216445374096551844501146112896367594610949605287447153220734001689617062548895540966958496851242306400414639710232585766979353413377859171905492360337338 8842260920625140281685266575215998446347274288597733657845855331897126748074619417818955391417243345125001848292566976194366822485317781957352082557689 prime_8842260920625140281685266575215998446347274288597733657845855331897126748074619417818955391417243345125001848292566976194366822485317781957352082557689 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_509634013647079796997934373492871702198110208956748142777346279943941116295918293372752601767049035516128462265268510897637172912670602451198782167594901316485677 : Nat.Prime 509634013647079796997934373492871702198110208956748142777346279943941116295918293372752601767049035516128462265268510897637172912670602451198782167594901316485677 :=
  ECPP.compact_sound 509634013647079796997934373492871702198110208956748142777346279943941116295918293372752601767049035516128462265268510897637172912670602451198782167594901316485677 155805977106397398310680863063686629803608002513644400311519304580812246414140116397003091305926052046790723104808789463976077929438269991408497223484747487470277 35858064503531877901093704741106782535752956504361298029428487948726788718807141081136147553274226103636170287047716497704266748212066954111785814315250720651572 429368869503768955747546994459444886157311663251046398341402040844864760851550488356343823294621142773717330872552227848017445944096239984984349255760937597898079 16060769054397687724388091092111312021763517693530398726442037121655412407590312979781735589441084639835704061639540155816726599685608061627541152678963 prime_16060769054397687724388091092111312021763517693530398726442037121655412407590312979781735589441084639835704061639540155816726599685608061627541152678963 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43926507332052892403112886588596087696571409473110653197452765943060765474318911511750485661585916482946608373564850420928269422425215398120738660921399996918631793 : Nat.Prime 43926507332052892403112886588596087696571409473110653197452765943060765474318911511750485661585916482946608373564850420928269422425215398120738660921399996918631793 :=
  ECPP.compact_sound 43926507332052892403112886588596087696571409473110653197452765943060765474318911511750485661585916482946608373564850420928269422425215398120738660921399996918631793 40898112769618210735780663667544414000863554514374404038096526205573842012841379797598652400309065351975322232109952483133562713968289317338758154383849447025549169 7806050801445038721114929299129704013421244302580317776675166044107564748237145472068757909077718141105641234198588050414618705707840319639370302180137753577101665 19897029125059587632358536015643916199129991593363269328762011636190550727927955904414224216920362173810658741898739199662127842777446043265373203819036900939558100 95841266118655895513186604408766207159958106014110835117391225942432956822380426381216842722531170134157359095162249195849370992946335364417353127529159753 prime_95841266118655895513186604408766207159958106014110835117391225942432956822380426381216842722531170134157359095162249195849370992946335364417353127529159753 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23342257093063548862099390174720509704077843790636978435488014313992391008585649673361546929898438926540915044761203480187185520913409195406811956949426314083428913509 : Nat.Prime 23342257093063548862099390174720509704077843790636978435488014313992391008585649673361546929898438926540915044761203480187185520913409195406811956949426314083428913509 :=
  ECPP.compact_sound 23342257093063548862099390174720509704077843790636978435488014313992391008585649673361546929898438926540915044761203480187185520913409195406811956949426314083428913509 1084724017477295346022776567695901585157930216083479424955808424521119203335911172571818504312276411556354204334145472504039833097738042848347493001333093129115335346 16178068232201300839052039353233284266533287515298542386056779124767990990264558764704941381279241751150798310424814733752302492640828681405263210162853102464444448677 3932646143533519366551599142619932906341738978750758200172361620669084603804090998079523568940543586546535117937824491302734567394671925274220967521483447700164911149 509634013647079796997934373492871702198110208956748142777346279943941116295918293372752601767049035516128462265268510897637172912670602451198782167594901316485677 prime_509634013647079796997934373492871702198110208956748142777346279943941116295918293372752601767049035516128462265268510897637172912670602451198782167594901316485677 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_128682595438066315979913244118609709127222581919650972937864454591036092695591484658287220209964598374549138530281180291176555325501963637716799276051938428414780860406566759 : Nat.Prime 128682595438066315979913244118609709127222581919650972937864454591036092695591484658287220209964598374549138530281180291176555325501963637716799276051938428414780860406566759 :=
  ECPP.compact_sound 128682595438066315979913244118609709127222581919650972937864454591036092695591484658287220209964598374549138530281180291176555325501963637716799276051938428414780860406566759 116263308885797234832910757195613969646735275168788030754346464968894597570596300888827848165752336396934383206843445040945840797528418253288358999148090064241981533273357655 24658038528365302110184268369492420516991194936349753450393414727722342520538907027740729223006013533165335225932880366905611413600305360107275362487058142738756512858638166 118275552279391222716560684848485409056028105628638113361316571899377186722698285667273284469226212969042231751652560731245228363627592567795368498837674899968941535558892552 23342257093063548862099390174720509704077843790636978435488014313992391008585649673361546929898438926540915044761203480187185520913409195406811956949426314083428913509 prime_23342257093063548862099390174720509704077843790636978435488014313992391008585649673361546929898438926540915044761203480187185520913409195406811956949426314083428913509 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_30984741329830051277022213690773641024648480080028646343057178735310500165385825070691801984237835200793499033338492172532811423877647814189871043544494555704365825332277950567146739 : Nat.Prime 30984741329830051277022213690773641024648480080028646343057178735310500165385825070691801984237835200793499033338492172532811423877647814189871043544494555704365825332277950567146739 :=
  ECPP.compact_sound 30984741329830051277022213690773641024648480080028646343057178735310500165385825070691801984237835200793499033338492172532811423877647814189871043544494555704365825332277950567146739 6085890633300347135535053324979359847102075424142880561872076504998101403969531645043051283542716180042297195855872710423136652906331189082490295827333977760608348932813850304310758 7637971016568733661050984686313250468050581887263189620539638606893062720647295546148618018240976074339872352648805836720346090247642186591345800727145967940473650095066899016371015 10386915028166415395607337727895126870964754319079574119269667026993936433605314128113937452268213011765983026988698673757360314849078258352172676668018820786738601465083156282974759 128682595438066315979913244118609709127222581919650972937864454591036092695591484658287220209964598374549138530281180291176555325501963637716799276051938428414780860406566759 prime_128682595438066315979913244118609709127222581919650972937864454591036092695591484658287220209964598374549138530281180291176555325501963637716799276051938428414780860406566759 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1983023445109123281729421676209513025577502725121833365955659439059872010584692804524275326903985117000174970285146968932362351681426709355009518864138386198702423485108151636464313141 : Nat.Prime 1983023445109123281729421676209513025577502725121833365955659439059872010584692804524275326903985117000174970285146968932362351681426709355009518864138386198702423485108151636464313141 :=
  ECPP.compact_sound 1983023445109123281729421676209513025577502725121833365955659439059872010584692804524275326903985117000174970285146968932362351681426709355009518864138386198702423485108151636464313141 51667875 14428634202058554028201133599218115588597995861215995634344732065565788862672644715781138451898940062145797035875899298386186383033752366375554918600966608005463715841259623011271537 1333370428981272919597626948602604388366656519517528471102619075468415029932125891549806530014750704700825342697480551589672900593752117721979655328528707572655144172546330748711839110 30984741329830051277022213690773641024648480080028646343057178735310500165385825070691801984237835200793499033338492172532811423877647814189871043544494555704365825332277950567146739 prime_30984741329830051277022213690773641024648480080028646343057178735310500165385825070691801984237835200793499033338492172532811423877647814189871043544494555704365825332277950567146739 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3617278170091810785211681015269798095329689481194219138939627044263053951296418893570569528447867016343474710354473525909555658213903484460197471539025567344817177524940499298715279144001441849 : Nat.Prime 3617278170091810785211681015269798095329689481194219138939627044263053951296418893570569528447867016343474710354473525909555658213903484460197471539025567344817177524940499298715279144001441849 :=
  ECPP.compact_sound 3617278170091810785211681015269798095329689481194219138939627044263053951296418893570569528447867016343474710354473525909555658213903484460197471539025567344817177524940499298715279144001441849 1220198432855339268875506038432281176684755124307676918025216479128292376661370693989450590432488164715554795621752199022237507268878832763402316440429305021392743343179512515551374571662514969 1154180016586221924813354632218835695401195686575629576635361461794125517693279138220650209218097329178549182963809671804375639019811847473081450462168951023905494517543278900904992785646190768 1739135282877310585982386550421676864392173568295736270241745546296803486430988510676237169769866841773114242455778291917808364682992597487869439842675634366740120172224072241959888727572606932 1983023445109123281729421676209513025577502725121833365955659439059872010584692804524275326903985117000174970285146968932362351681426709355009518864138386198702423485108151636464313141 prime_1983023445109123281729421676209513025577502725121833365955659439059872010584692804524275326903985117000174970285146968932362351681426709355009518864138386198702423485108151636464313141 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_342352995715513426661397250183008148329557849554663049969187785583058201906732291906515207337662670221838027445222919612632021419662574144512104761738091926964105329119183923635412674853479099768144355720315381 : Nat.Prime 342352995715513426661397250183008148329557849554663049969187785583058201906732291906515207337662670221838027445222919612632021419662574144512104761738091926964105329119183923635412674853479099768144355720315381 :=
  ECPP.compact_sound 342352995715513426661397250183008148329557849554663049969187785583058201906732291906515207337662670221838027445222919612632021419662574144512104761738091926964105329119183923635412674853479099768144355720315381 21961485409266549924283131572528698798295915539338578991516290546922586415512217982411270107125466964085141701307565404367105409635323347216323753399424310508938557883495269190226422432019894228898267128530341 188514134461331735909610641210243227596012284210939377381614687725353327524767532633492929025195467297065613392114615511046148645457958406205771632706852412411237518813855005263108918568511166914623733370637249 152980657345231461647963687427796302237919386262234048439686581621391884182840910097549024813915803482244353799365720967450554541189260949224191762134572532833948751947333337155800171282448182124454386396839294 3617278170091810785211681015269798095329689481194219138939627044263053951296418893570569528447867016343474710354473525909555658213903484460197471539025567344817177524940499298715279144001441849 prime_3617278170091810785211681015269798095329689481194219138939627044263053951296418893570569528447867016343474710354473525909555658213903484460197471539025567344817177524940499298715279144001441849 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_72012583236775387244518265986995031968529175422425153908818773946253960538273510673367847802647992030482741781839093529266957797404901070128504450433228045567301375752063836718657402234369864653435720743696693235529 : Nat.Prime 72012583236775387244518265986995031968529175422425153908818773946253960538273510673367847802647992030482741781839093529266957797404901070128504450433228045567301375752063836718657402234369864653435720743696693235529 :=
  ECPP.compact_sound 72012583236775387244518265986995031968529175422425153908818773946253960538273510673367847802647992030482741781839093529266957797404901070128504450433228045567301375752063836718657402234369864653435720743696693235529 31084554501474063288390633746230849824197534336267920988924761242766551387415666008041867410468367966717676818471559335073198266807416749888165783666173038983331085126853600261224245025474884655906480039124019019393 44730242129426030776612134871304092790942293326823172237296376419082296861784513982188392233743095453992819746662577282106393050605828780008666403537827801895605558646535728262894067786311579024354241303772707964553 68246495651985002480393214980214413067088532640636145326477113527125741570943109824174008415254598736798964879255188256466364345789639328144228265855790663063638603193092338671999028781034240961249656646766660539245 342352995715513426661397250183008148329557849554663049969187785583058201906732291906515207337662670221838027445222919612632021419662574144512104761738091926964105329119183923635412674853479099768144355720315381 prime_342352995715513426661397250183008148329557849554663049969187785583058201906732291906515207337662670221838027445222919612632021419662574144512104761738091926964105329119183923635412674853479099768144355720315381 (by decide +kernel)

private theorem case_709_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 709 ∣ p - 1 → 4 * 709 ∣ q - 1 →
      p * q ∣ 2 ^ 709 - 2 ^ ((709 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (182619258561954300006988638502920821295528837337785697831993109165630748763511365129, 1), (2949513214324098356727610935788662195733142939626370610851981717386811177601769604154635572109595842675696751982181349994158336421, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_182619258561954300006988638502920821295528837337785697831993109165630748763511365129
    · exact prime_2949513214324098356727610935788662195733142939626370610851981717386811177601769604154635572109595842675696751982181349994158336421
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_721_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 721 ∣ p - 1 → 4 * 721 ∣ q - 1 →
      p * q ∣ 2 ^ 721 + 2 ^ ((721 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (323009, 1), (17325013, 1), (3820156780374186113, 1), (151444053004792583729, 1), (117070097457656623005977, 1), (313746702462194358506611995759593899050877, 1), (639752686780404509475145257755739914572327832064874669976274583809101325281825650667236369938164009, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_323009
    · exact prime_17325013
    · exact prime_3820156780374186113
    · exact prime_151444053004792583729
    · exact prime_117070097457656623005977
    · exact prime_313746702462194358506611995759593899050877
    · exact prime_639752686780404509475145257755739914572327832064874669976274583809101325281825650667236369938164009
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

private theorem case_723_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 723 ∣ p - 1 → 4 * 723 ∣ q - 1 →
      p * q ∣ 2 ^ 723 - 2 ^ ((723 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (83869, 1), (2640397, 1), (15594629, 1), (18829813, 1), (76119208744309, 1), (131083412582713, 1), (7130691407122243556677, 1), (225486428396474227112409054380791819318562873, 1), (6653458157551864995630081229409043443058559501, 1), (1271404156872399287891737671484856348156505553205833, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_83869
    · exact prime_2640397
    · exact prime_15594629
    · exact prime_18829813
    · exact prime_76119208744309
    · exact prime_131083412582713
    · exact prime_7130691407122243556677
    · exact prime_225486428396474227112409054380791819318562873
    · exact prime_6653458157551864995630081229409043443058559501
    · exact prime_1271404156872399287891737671484856348156505553205833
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

private theorem case_727_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 727 ∣ p - 1 → 4 * 727 ∣ q - 1 →
      p * q ∣ 2 ^ 727 + 2 ^ ((727 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (46354659937, 1), (857549407959771467593127178673816649389585714165937, 1), (3326917114154226280619267212241615232568327587322090513, 1), (1067682959760725153595968025778861125501953574327259657011050182845079421484766898120133013644861797677, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_46354659937
    · exact prime_857549407959771467593127178673816649389585714165937
    · exact prime_3326917114154226280619267212241615232568327587322090513
    · exact prime_1067682959760725153595968025778861125501953574327259657011050182845079421484766898120133013644861797677
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_733_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 733 ∣ p - 1 → 4 * 733 ∣ q - 1 →
      p * q ∣ 2 ^ 733 - 2 ^ ((733 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (205726455772006440377818607135775827053674474181634602781, 1), (43926507332052892403112886588596087696571409473110653197452765943060765474318911511750485661585916482946608373564850420928269422425215398120738660921399996918631793, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_205726455772006440377818607135775827053674474181634602781
    · exact prime_43926507332052892403112886588596087696571409473110653197452765943060765474318911511750485661585916482946608373564850420928269422425215398120738660921399996918631793
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_733_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 733 ∣ p - 1 → 4 * 733 ∣ q - 1 →
      p * q ∣ 2 ^ 733 + 2 ^ ((733 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(627449, 1), (72012583236775387244518265986995031968529175422425153908818773946253960538273510673367847802647992030482741781839093529266957797404901070128504450433228045567301375752063836718657402234369864653435720743696693235529, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_627449
    · exact prime_72012583236775387244518265986995031968529175422425153908818773946253960538273510673367847802647992030482741781839093529266957797404901070128504450433228045567301375752063836718657402234369864653435720743696693235529
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel

private theorem case_739_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 739 ∣ p - 1 → 4 * 739 ∣ q - 1 →
      p * q ∣ 2 ^ 739 - 2 ^ ((739 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (523213, 1), (170756297, 1), (440074501, 1), (788092030022183820493369752421, 1), (2690689930879440037372552876789965290601761240871891720842427997721986219162721, 1), (6937048690874139689845540385319329845094491476162930986918366899037948020063916983099509793, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_523213
    · exact prime_170756297
    · exact prime_440074501
    · exact prime_788092030022183820493369752421
    · exact prime_2690689930879440037372552876789965290601761240871891720842427997721986219162721
    · exact prime_6937048690874139689845540385319329845094491476162930986918366899037948020063916983099509793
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

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_709_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_721_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_723_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_727_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_733_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_733_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_739_L p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.window
