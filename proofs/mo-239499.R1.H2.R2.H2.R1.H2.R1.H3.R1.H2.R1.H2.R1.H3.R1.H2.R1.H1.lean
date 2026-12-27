import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Factors from FactorDB and the Cunningham Project. Lean checks each certificate.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

private def Window (lo hi : ℕ) : Prop := ∀ m p q n : ℕ,
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  lo < m → m ≤ hi → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  p * q ≠ 4 + n ^ 2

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


namespace Lower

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

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_59 : Nat.Prime 59 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_79 : Nat.Prime 79 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_101 : Nat.Prime 101 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_151 : Nat.Prime 151 := by
  norm_num

private theorem prime_173 : Nat.Prime 173 := by
  norm_num

private theorem prime_181 : Nat.Prime 181 := by
  norm_num

private theorem prime_193 : Nat.Prime 193 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_211 : Nat.Prime 211 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_233 : Nat.Prime 233 := by
  norm_num

private theorem prime_251 : Nat.Prime 251 := by
  norm_num

private theorem prime_317 : Nat.Prime 317 := by
  norm_num

private theorem prime_359 : Nat.Prime 359 := by
  norm_num

private theorem prime_439 : Nat.Prime 439 := by
  norm_num

private theorem prime_523 : Nat.Prime 523 := by
  norm_num

private theorem prime_541 : Nat.Prime 541 := by
  norm_num

private theorem prime_547 : Nat.Prime 547 := by
  norm_num

private theorem prime_563 : Nat.Prime 563 := by
  norm_num

private theorem prime_587 : Nat.Prime 587 := by
  norm_num

private theorem prime_661 : Nat.Prime 661 := by
  norm_num

private theorem prime_691 : Nat.Prime 691 := by
  norm_num

private theorem prime_719 : Nat.Prime 719 := by
  norm_num

private theorem prime_769 : Nat.Prime 769 := by
  norm_num

private theorem prime_773 : Nat.Prime 773 := by
  norm_num

private theorem prime_857 : Nat.Prime 857 := by
  norm_num

private theorem prime_929 : Nat.Prime 929 := by
  norm_num

private theorem prime_1091 : Nat.Prime 1091 := by
  norm_num

private theorem prime_1097 : Nat.Prime 1097 := by
  norm_num

private theorem prime_1237 : Nat.Prime 1237 := by
  norm_num

private theorem prime_1279 : Nat.Prime 1279 := by
  norm_num

private theorem prime_1549 : Nat.Prime 1549 := by
  norm_num

private theorem prime_1699 : Nat.Prime 1699 := by
  norm_num

private theorem prime_2003 : Nat.Prime 2003 := by
  norm_num

private theorem prime_2213 : Nat.Prime 2213 := by
  norm_num

private theorem prime_2683 : Nat.Prime 2683 := by
  norm_num

private theorem prime_2713 : Nat.Prime 2713 := by
  norm_num

private theorem prime_4337 : Nat.Prime 4337 := by
  norm_num

private theorem prime_4549 : Nat.Prime 4549 := by
  norm_num

private theorem prime_5171 : Nat.Prime 5171 := by
  norm_num

private theorem prime_6883 : Nat.Prime 6883 := by
  norm_num

private theorem prime_8273 : Nat.Prime 8273 := by
  norm_num

private theorem prime_8647 : Nat.Prime 8647 := by
  norm_num

private theorem prime_8867 : Nat.Prime 8867 := by
  norm_num

private theorem prime_9011 : Nat.Prime 9011 := by
  norm_num

private theorem prime_9413 : Nat.Prime 9413 := by
  norm_num

private theorem prime_10343 : Nat.Prime 10343 := by
  apply pocklington_prime 14 10343 2 2 [(5171, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5171
  · decide +kernel
  · decide +kernel

private theorem prime_11489 : Nat.Prime 11489 := by
  apply pocklington_prime 14 11489 2 32 [(359, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_359
  · decide +kernel
  · decide +kernel

private theorem prime_12049 : Nat.Prime 12049 := by
  apply pocklington_prime 14 12049 2 48 [(251, 1)]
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

private theorem prime_16633 : Nat.Prime 16633 := by
  apply pocklington_prime 15 16633 2 56 [(3, 3), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_16759 : Nat.Prime 16759 := by
  apply pocklington_prime 15 16759 2 18 [(7, 2), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_19477 : Nat.Prime 19477 := by
  apply pocklington_prime 15 19477 2 36 [(541, 1)]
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

private theorem prime_21821 : Nat.Prime 21821 := by
  apply pocklington_prime 15 21821 2 20 [(1091, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1091
  · decide +kernel
  · decide +kernel

private theorem prime_23689 : Nat.Prime 23689 := by
  apply pocklington_prime 15 23689 2 56 [(47, 1), (3, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_47
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_23893 : Nat.Prime 23893 := by
  apply pocklington_prime 15 23893 2 132 [(181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_27197 : Nat.Prime 27197 := by
  apply pocklington_prime 15 27197 2 52 [(523, 1)]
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

private theorem prime_30071 : Nat.Prime 30071 := by
  apply pocklington_prime 15 30071 2 10 [(97, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_97
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_65831 : Nat.Prime 65831 := by
  apply pocklington_prime 17 65831 2 10 [(227, 1), (29, 1)]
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

private theorem prime_70937 : Nat.Prime 70937 := by
  apply pocklington_prime 17 70937 2 8 [(8867, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8867
  · decide +kernel
  · decide +kernel

private theorem prime_86269 : Nat.Prime 86269 := by
  apply pocklington_prime 17 86269 3 84 [(79, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_79
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_96487 : Nat.Prime 96487 := by
  apply pocklington_prime 17 96487 2 78 [(1237, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1237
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

private theorem prime_190369 : Nat.Prime 190369 := by
  apply pocklington_prime 18 190369 2 288 [(661, 1)]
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

private theorem prime_217577 : Nat.Prime 217577 := by
  apply pocklington_prime 18 217577 2 8 [(27197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_27197
  · decide +kernel
  · decide +kernel

private theorem prime_578923 : Nat.Prime 578923 := by
  apply pocklington_prime 20 578923 2 6 [(96487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_96487
  · decide +kernel
  · decide +kernel

private theorem prime_743143 : Nat.Prime 743143 := by
  apply pocklington_prime 20 743143 2 6 [(587, 1), (211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_587
    · exact prime_211
  · decide +kernel
  · decide +kernel

private theorem prime_898421 : Nat.Prime 898421 := by
  apply pocklington_prime 20 898421 2 580 [(1549, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1549
  · decide +kernel
  · decide +kernel

private theorem prime_1086251 : Nat.Prime 1086251 := by
  apply pocklington_prime 21 1086251 2 22 [(5, 4), (79, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_79
  · decide +kernel
  · decide +kernel

private theorem prime_1316621 : Nat.Prime 1316621 := by
  apply pocklington_prime 21 1316621 2 20 [(65831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_65831
  · decide +kernel
  · decide +kernel

private theorem prime_2226767 : Nat.Prime 2226767 := by
  apply pocklington_prime 22 2226767 2 94 [(23689, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_23689
  · decide +kernel
  · decide +kernel

private theorem prime_2556011 : Nat.Prime 2556011 := by
  apply pocklington_prime 22 2556011 2 10 [(1097, 1), (233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1097
    · exact prime_233
  · decide +kernel
  · decide +kernel

private theorem prime_3089591 : Nat.Prime 3089591 := by
  apply pocklington_prime 22 3089591 2 1330 [(101, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_101
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_6947077 : Nat.Prime 6947077 := by
  apply pocklington_prime 23 6947077 2 12 [(578923, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_578923
  · decide +kernel
  · decide +kernel

private theorem prime_8571347 : Nat.Prime 8571347 := by
  apply pocklington_prime 24 8571347 2 518 [(16547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16547
  · decide +kernel
  · decide +kernel

private theorem prime_10299427 : Nat.Prime 10299427 := by
  apply pocklington_prime 24 10299427 2 6 [(2003, 1), (857, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2003
    · exact prime_857
  · decide +kernel
  · decide +kernel

private theorem prime_11123719 : Nat.Prime 11123719 := by
  apply pocklington_prime 24 11123719 2 6 [(2683, 1), (691, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2683
    · exact prime_691
  · decide +kernel
  · decide +kernel

private theorem prime_13360603 : Nat.Prime 13360603 := by
  apply pocklington_prime 24 13360603 2 6 [(2226767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2226767
  · decide +kernel
  · decide +kernel

private theorem prime_15336067 : Nat.Prime 15336067 := by
  apply pocklington_prime 24 15336067 2 6 [(2556011, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2556011
  · decide +kernel
  · decide +kernel

private theorem prime_20468099 : Nat.Prime 20468099 := by
  apply pocklington_prime 25 20468099 2 938 [(21821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_21821
  · decide +kernel
  · decide +kernel

private theorem prime_20887393 : Nat.Prime 20887393 := by
  apply pocklington_prime 25 20887393 2 96 [(217577, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_217577
  · decide +kernel
  · decide +kernel

private theorem prime_21702067 : Nat.Prime 21702067 := by
  apply pocklington_prime 25 21702067 2 114 [(190369, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_190369
  · decide +kernel
  · decide +kernel

private theorem prime_22022093 : Nat.Prime 22022093 := by
  apply pocklington_prime 25 22022093 2 1324 [(16633, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16633
  · decide +kernel
  · decide +kernel

private theorem prime_24908153 : Nat.Prime 24908153 := by
  apply pocklington_prime 25 24908153 2 2168 [(11489, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11489
  · decide +kernel
  · decide +kernel

private theorem prime_30299089 : Nat.Prime 30299089 := by
  apply pocklington_prime 25 30299089 2 3504 [(8647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8647
  · decide +kernel
  · decide +kernel

private theorem prime_39750661 : Nat.Prime 39750661 := by
  apply pocklington_prime 26 39750661 2 3420 [(197, 1), (59, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_197
    · exact prime_59
  · decide +kernel
  · decide +kernel

private theorem prime_48262157 : Nat.Prime 48262157 := by
  apply pocklington_prime 26 48262157 2 388 [(719, 1), (173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_719
    · exact prime_173
  · decide +kernel
  · decide +kernel

private theorem prime_51200353 : Nat.Prime 51200353 := by
  apply pocklington_prime 26 51200353 2 2016 [(233, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_233
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_57521927 : Nat.Prime 57521927 := by
  apply pocklington_prime 26 57521927 2 4774 [(12049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12049
  · decide +kernel
  · decide +kernel

private theorem prime_67887077 : Nat.Prime 67887077 := by
  apply pocklington_prime 27 67887077 3 1748 [(547, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_547
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_86896987 : Nat.Prime 86896987 := by
  apply pocklington_prime 27 86896987 2 66 [(1316621, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1316621
  · decide +kernel
  · decide +kernel

private theorem prime_347587949 : Nat.Prime 347587949 := by
  apply pocklington_prime 29 347587949 2 4 [(86896987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_86896987
  · decide +kernel
  · decide +kernel

private theorem prime_376280929 : Nat.Prime 376280929 := by
  apply pocklington_prime 29 376280929 2 288 [(1699, 1), (769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1699
    · exact prime_769
  · decide +kernel
  · decide +kernel

private theorem prime_540893293 : Nat.Prime 540893293 := by
  apply pocklington_prime 30 540893293 3 228 [(4337, 1), (547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4337
    · exact prime_547
  · decide +kernel
  · decide +kernel

private theorem prime_626642087 : Nat.Prime 626642087 := by
  apply pocklington_prime 30 626642087 3 98 [(6883, 1), (929, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6883
    · exact prime_929
  · decide +kernel
  · decide +kernel

private theorem prime_771138721 : Nat.Prime 771138721 := by
  apply pocklington_prime 30 771138721 3 15840 [(547, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_547
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_900596357 : Nat.Prime 900596357 := by
  apply pocklington_prime 30 900596357 2 44 [(20468099, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_20468099
  · decide +kernel
  · decide +kernel

private theorem prime_1316239499 : Nat.Prime 1316239499 := by
  apply pocklington_prime 31 1316239499 2 8834 [(148997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_148997
  · decide +kernel
  · decide +kernel

private theorem prime_1470213697 : Nat.Prime 1470213697 := by
  apply pocklington_prime 31 1470213697 5 609 [(563, 1), (67, 1), (2, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_563
    · exact prime_67
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_1942255061 : Nat.Prime 1942255061 := by
  apply pocklington_prime 31 1942255061 2 27380 [(70937, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_70937
  · decide +kernel
  · decide +kernel

private theorem prime_2228550221 : Nat.Prime 2228550221 := by
  apply pocklington_prime 32 2228550221 2 260 [(8571347, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8571347
  · decide +kernel
  · decide +kernel

private theorem prime_5272041487 : Nat.Prime 5272041487 := by
  apply pocklington_prime 33 5272041487 2 174 [(30299089, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_30299089
  · decide +kernel
  · decide +kernel

private theorem prime_6012271351 : Nat.Prime 6012271351 := by
  apply pocklington_prime 33 6012271351 2 450 [(13360603, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13360603
  · decide +kernel
  · decide +kernel

private theorem prime_6230637929 : Nat.Prime 6230637929 := by
  apply pocklington_prime 33 6230637929 2 152 [(9011, 1), (4549, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9011
    · exact prime_4549
  · decide +kernel
  · decide +kernel

private theorem prime_18087011573 : Nat.Prime 18087011573 := by
  apply pocklington_prime 35 18087011573 2 20132 [(898421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_898421
  · decide +kernel
  · decide +kernel

private theorem prime_20011532971 : Nat.Prime 20011532971 := by
  apply pocklington_prime 35 20011532971 2 15990 [(10343, 1), (11, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10343
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_267426026521 : Nat.Prime 267426026521 := by
  apply pocklington_prime 38 267426026521 2 120 [(2228550221, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2228550221
  · decide +kernel
  · decide +kernel

private theorem prime_422741525251 : Nat.Prime 422741525251 := by
  apply pocklington_prime 39 422741525251 2 8250 [(773, 1), (439, 1), (151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_773
    · exact prime_439
    · exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_457675016873 : Nat.Prime 457675016873 := by
  apply pocklington_prime 39 457675016873 2 21352 [(16759, 1), (1279, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_16759
    · exact prime_1279
  · decide +kernel
  · decide +kernel

private theorem prime_539815671209 : Nat.Prime 539815671209 := by
  apply pocklington_prime 39 539815671209 2 77704 [(6947077, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6947077
  · decide +kernel
  · decide +kernel

private theorem prime_1555482995279 : Nat.Prime 1555482995279 := by
  apply pocklington_prime 41 1555482995279 2 86 [(18087011573, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18087011573
  · decide +kernel
  · decide +kernel

private theorem prime_1740260534657 : Nat.Prime 1740260534657 := by
  apply pocklington_prime 41 1740260534657 2 896 [(1942255061, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1942255061
  · decide +kernel
  · decide +kernel

private theorem prime_2454574823653 : Nat.Prime 2454574823653 := by
  apply pocklington_prime 42 2454574823653 3 46452 [(19477, 1), (2713, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19477
    · exact prime_2713
  · decide +kernel
  · decide +kernel

private theorem prime_3984238283369 : Nat.Prime 3984238283369 := by
  apply pocklington_prime 42 3984238283369 3 4424 [(900596357, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_900596357
  · decide +kernel
  · decide +kernel

private theorem prime_7966868786057 : Nat.Prime 7966868786057 := by
  apply pocklington_prime 43 7966868786057 2 2578616 [(3089591, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3089591
  · decide +kernel
  · decide +kernel

private theorem prime_27737993550233 : Nat.Prime 27737993550233 := by
  apply pocklington_prime 45 27737993550233 3 482216 [(57521927, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_57521927
  · decide +kernel
  · decide +kernel

private theorem prime_28739737348957 : Nat.Prime 28739737348957 := by
  apply pocklington_prime 45 28739737348957 3 19548 [(1470213697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1470213697
  · decide +kernel
  · decide +kernel

private theorem prime_45232564075409 : Nat.Prime 45232564075409 := by
  apply pocklington_prime 46 45232564075409 3 2949424 [(15336067, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_15336067
  · decide +kernel
  · decide +kernel

private theorem prime_178925762979037 : Nat.Prime 178925762979037 := by
  apply pocklington_prime 48 178925762979037 3 514764 [(347587949, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_347587949
  · decide +kernel
  · decide +kernel

private theorem prime_202915932120481 : Nat.Prime 202915932120481 := by
  apply pocklington_prime 48 202915932120481 2 480 [(422741525251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_422741525251
  · decide +kernel
  · decide +kernel

private theorem prime_797823442560593 : Nat.Prime 797823442560593 := by
  apply pocklington_prime 50 797823442560593 2 2576 [(10299427, 1), (30071, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10299427
    · exact prime_30071
  · decide +kernel
  · decide +kernel

private theorem prime_2386147065182149 : Nat.Prime 2386147065182149 := by
  apply pocklington_prime 52 2386147065182149 2 452604 [(5272041487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5272041487
  · decide +kernel
  · decide +kernel

private theorem prime_3830538323149121 : Nat.Prime 3830538323149121 := by
  apply pocklington_prime 52 3830538323149121 3 637120 [(6012271351, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6012271351
  · decide +kernel
  · decide +kernel

private theorem prime_51037808799578803 : Nat.Prime 51037808799578803 := by
  apply pocklington_prime 56 51037808799578803 2 1182 [(39750661, 1), (1086251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_39750661
    · exact prime_1086251
  · decide +kernel
  · decide +kernel

private theorem prime_505922441837393407 : Nat.Prime 505922441837393407 := by
  apply pocklington_prime 59 505922441837393407 2 384369594 [(1316239499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1316239499
  · decide +kernel
  · decide +kernel

private theorem prime_32870757676060958153 : Nat.Prime 32870757676060958153 := by
  apply pocklington_prime 65 32870757676060958153 2 161992 [(202915932120481, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_202915932120481
  · decide +kernel
  · decide +kernel

private theorem prime_37996084889381217127 : Nat.Prime 37996084889381217127 := by
  apply pocklington_prime 66 37996084889381217127 2 24427194 [(1555482995279, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1555482995279
  · decide +kernel
  · decide +kernel

private theorem prime_40483662805819316389 : Nat.Prime 40483662805819316389 := by
  apply pocklington_prime 66 40483662805819316389 2 38652 [(48262157, 1), (21702067, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_48262157
    · exact prime_21702067
  · decide +kernel
  · decide +kernel

private theorem prime_54669044605171143533 : Nat.Prime 54669044605171143533 := by
  apply pocklington_prime 66 54669044605171143533 3 119449484 [(457675016873, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_457675016873
  · decide +kernel
  · decide +kernel

private theorem prime_95016376135553173181 : Nat.Prime 95016376135553173181 := by
  apply pocklington_prime 67 95016376135553173181 3 39820 [(2386147065182149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2386147065182149
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_381364611866507317969 : Nat.Prime 381364611866507317969 :=
  ECPP.compact_sound 381364611866507317969 0 90216305068572125274 117421059063508698537 267426026521 prime_267426026521 (by decide +kernel)

private theorem prime_929731798601457857977 : Nat.Prime 929731798601457857977 := by
  apply pocklington_prime 70 929731798601457857977 3 1722313464 [(539815671209, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_539815671209
  · decide +kernel
  · decide +kernel

private theorem prime_54408535031785137952531 : Nat.Prime 54408535031785137952531 := by
  apply pocklington_prime 76 54408535031785137952531 2 68196210 [(797823442560593, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_797823442560593
  · decide +kernel
  · decide +kernel

private theorem prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply pocklington_prime 79 604462909806215075725313 3 549755813887 [(2, 40)]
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

private theorem prime_120771065575459932660474319 : Nat.Prime 120771065575459932660474319 := by
  apply pocklington_prime 87 120771065575459932660474319 2 7780477814082 [(20887393, 1), (743143, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_20887393
    · exact prime_743143
  · decide +kernel
  · decide +kernel

private theorem prime_151878932339656740319930861 : Nat.Prime 151878932339656740319930861 := by
  apply pocklington_prime 87 151878932339656740319930861 3 134699501340 [(51200353, 1), (22022093, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_51200353
    · exact prime_22022093
  · decide +kernel
  · decide +kernel

private theorem prime_819205386565695760019010961 : Nat.Prime 819205386565695760019010961 := by
  apply pocklington_prime 90 819205386565695760019010961 2 5278600080 [(6230637929, 1), (24908153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6230637929
    · exact prime_24908153
  · decide +kernel
  · decide +kernel

private theorem prime_3940110259657736019867352093 : Nat.Prime 3940110259657736019867352093 := by
  apply pocklington_prime 92 3940110259657736019867352093 3 103697796 [(37996084889381217127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_37996084889381217127
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21516934075551735045460207369 : Nat.Prime 21516934075551735045460207369 :=
  ECPP.compact_sound 21516934075551735045460207369 0 16051980495758188541656550141 20967539634242709268416797242 51037808799578803 prime_51037808799578803 (by decide +kernel)

private theorem prime_36180429006588205259329036009 : Nat.Prime 36180429006588205259329036009 := by
  apply pocklington_prime 95 36180429006588205259329036009 2 162533670792 [(20011532971, 1), (11123719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_20011532971
    · exact prime_11123719
  · decide +kernel
  · decide +kernel

private theorem prime_706682198676491225695128331117 : Nat.Prime 706682198676491225695128331117 := by
  apply pocklington_prime 100 706682198676491225695128331117 3 1396819235988 [(505922441837393407, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_505922441837393407
  · decide +kernel
  · decide +kernel

private theorem prime_713554397925426922965404664449 : Nat.Prime 713554397925426922965404664449 := by
  apply pocklington_prime 100 713554397925426922965404664449 2 21707878016 [(32870757676060958153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_32870757676060958153
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_428267468810360672765312634926489 : Nat.Prime 428267468810360672765312634926489 :=
  ECPP.compact_sound 428267468810360672765312634926489 1 222810915918480576704166031198074 151697230820975002873439702798212 819205386565695760019010961 prime_819205386565695760019010961 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4071295034412362342024626608206353 : Nat.Prime 4071295034412362342024626608206353 :=
  ECPP.compact_sound 4071295034412362342024626608206353 0 829893669520112623549095774469238 482172919437990724916317674449875 120771065575459932660474319 prime_120771065575459932660474319 (by decide +kernel)

private theorem prime_22438580670681903691770959591323211 : Nat.Prime 22438580670681903691770959591323211 := by
  apply pocklington_prime 115 22438580670681903691770959591323211 2 4494570099190 [(7966868786057, 1), (626642087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7966868786057
    · exact prime_626642087
  · decide +kernel
  · decide +kernel

private theorem prime_37642148996129466650377325145611897 : Nat.Prime 37642148996129466650377325145611897 := by
  apply pocklington_prime 115 37642148996129466650377325145611897 2 929810851767064 [(40483662805819316389, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_40483662805819316389
  · decide +kernel
  · decide +kernel

private theorem prime_29828214298795211736168057503181875257 : Nat.Prime 29828214298795211736168057503181875257 := by
  apply pocklington_prime 125 29828214298795211736168057503181875257 3 45551299962263352 [(1740260534657, 1), (376280929, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1740260534657
    · exact prime_376280929
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35343578806597350581095462079236795999 : Nat.Prime 35343578806597350581095462079236795999 :=
  ECPP.compact_sound 35343578806597350581095462079236795999 0 24400141426404596057040513118547742452 21167726741378366211212451515070767869 21516934075551735045460207369 prime_21516934075551735045460207369 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_339826925227365472301469886196096888989 : Nat.Prime 339826925227365472301469886196096888989 :=
  ECPP.compact_sound 339826925227365472301469886196096888989 0 146668233298900287580850287489108344249 226663284421830831122371815186054954264 4071295034412362342024626608206353 prime_4071295034412362342024626608206353 (by decide +kernel)

private theorem prime_9423335579691050681255459576952482294981 : Nat.Prime 9423335579691050681255459576952482294981 := by
  apply pocklington_prime 133 9423335579691050681255459576952482294981 2 250340 [(37642148996129466650377325145611897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_37642148996129466650377325145611897
  · decide +kernel
  · decide +kernel

private theorem prime_18709109054569205842969091939568562746113 : Nat.Prime 18709109054569205842969091939568562746113 := by
  apply pocklington_prime 134 18709109054569205842969091939568562746113 2 833792 [(22438580670681903691770959591323211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_22438580670681903691770959591323211
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_106646454159157789533685339377679881781493 : Nat.Prime 106646454159157789533685339377679881781493 :=
  ECPP.compact_sound 106646454159157789533685339377679881781493 1 95061124379185003452341154578155814610209 76548851719761507245695212117487283222633 428267468810360672765312634926489 prime_428267468810360672765312634926489 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_108928238459122840551446406819322573830281 : Nat.Prime 108928238459122840551446406819322573830281 :=
  ECPP.compact_sound 108928238459122840551446406819322573830281 1 87126980815778797618172183725223262322275 16439850009325435790222491401732829690945 36180429006588205259329036009 prime_36180429006588205259329036009 (by decide +kernel)

private theorem prime_1477492550263226680018568511307626381525383629 : Nat.Prime 1477492550263226680018568511307626381525383629 := by
  apply pocklington_prime 151 1477492550263226680018568511307626381525383629 2 27155528988238415993988 [(54408535031785137952531, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_54408535031785137952531
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1562539812482051259762979327552424790736542469 : Nat.Prime 1562539812482051259762979327552424790736542469 :=
  ECPP.compact_sound 1562539812482051259762979327552424790736542469 853457808139835534192154497645535822833364881 1152642110366135262383217052459548814216486588 1374787887172598012946666103548326360262829974 9423335579691050681255459576952482294981 prime_9423335579691050681255459576952482294981 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6250159249928205039051856197581647807719688397 : Nat.Prime 6250159249928205039051856197581647807719688397 :=
  ECPP.compact_sound 6250159249928205039051856197581647807719688397 1 3428809087595874780217866619861789292372967314 2625375283461554957790955742421541507275753470 1562539812482051259762979327552424790736542469 prime_1562539812482051259762979327552424790736542469 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6342350303827029126065349992944871799732086269 : Nat.Prime 6342350303827029126065349992944871799732086269 :=
  ECPP.compact_sound 6342350303827029126065349992944871799732086269 0 5560743686455329470770621932557745944352776953 230294323808099687379512456409127397315194080 339826925227365472301469886196096888989 prime_339826925227365472301469886196096888989 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_192074031534219468402414638899947100386009517697 : Nat.Prime 192074031534219468402414638899947100386009517697 :=
  ECPP.compact_sound 192074031534219468402414638899947100386009517697 154413751433527451213223520550601453717139648344 173825590908494006543960256124686774136104772247 104575730352636509925419046514428097892519769892 1477492550263226680018568511307626381525383629 prime_1477492550263226680018568511307626381525383629 (by decide +kernel)

private theorem prime_282360484471058779761468440154058171631108390449 : Nat.Prime 282360484471058779761468440154058171631108390449 := by
  apply pocklington_prime 158 282360484471058779761468440154058171631108390449 2 395709822953915952 [(713554397925426922965404664449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_713554397925426922965404664449
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_57391927899330786561765341947634472071726676896341 : Nat.Prime 57391927899330786561765341947634472071726676896341 :=
  ECPP.compact_sound 57391927899330786561765341947634472071726676896341 0 37867627855551224488629811143513499281073832968182 2814870325944921623704477974182190264917188463610 6342350303827029126065349992944871799732086269 prime_6342350303827029126065349992944871799732086269 (by decide +kernel)

private theorem prime_200951571818212369572578324303026064991285932742517 : Nat.Prime 200951571818212369572578324303026064991285932742517 := by
  apply pocklington_prime 168 200951571818212369572578324303026064991285932742517 2 10740841332 [(18709109054569205842969091939568562746113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18709109054569205842969091939568562746113
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_950382308031317929655147627612859886386747112327073 : Nat.Prime 950382308031317929655147627612859886386747112327073 :=
  ECPP.compact_sound 950382308031317929655147627612859886386747112327073 230805714860382511152809787824952758317028281482658 312640864472979406699015918591122404927452662368734 475302686890968670629647892725879319317847061620644 192074031534219468402414638899947100386009517697 prime_192074031534219468402414638899947100386009517697 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1900764616062635859310295270842876366114322092780097 : Nat.Prime 1900764616062635859310295270842876366114322092780097 :=
  ECPP.compact_sound 1900764616062635859310295270842876366114322092780097 381163174881775317760481698359848630083854137850436 818011794617745015113595073061398607975064063133062 1049376564849294546985505398123206506967954095576818 950382308031317929655147627612859886386747112327073 prime_950382308031317929655147627612859886386747112327073 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_150256274092865574269123347432499358884997609304944169 : Nat.Prime 150256274092865574269123347432499358884997609304944169 :=
  ECPP.compact_sound 150256274092865574269123347432499358884997609304944169 28667227797108051385805835499804642522545815824238203 104062290387687961723470171436125551378574047912081496 57965801494484239866633209998898799871648911399789067 108928238459122840551446406819322573830281 prime_108928238459122840551446406819322573830281 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_42626048365651026046104886722451884387051860581892250649 : Nat.Prime 42626048365651026046104886722451884387051860581892250649 :=
  ECPP.compact_sound 42626048365651026046104886722451884387051860581892250649 0 41868327514020451362735370287107616742268507504130483649 9110693399912649323482547645063276786668516388608575582 200951571818212369572578324303026064991285932742517 prime_200951571818212369572578324303026064991285932742517 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_347356466399540088017438688699723323834707106721781028329 : Nat.Prime 347356466399540088017438688699723323834707106721781028329 :=
  ECPP.compact_sound 347356466399540088017438688699723323834707106721781028329 0 3125605973382646294577974584914528222938053974296110006 156637414244752095627104481978082170716928969904484747314 282360484471058779761468440154058171631108390449 prime_282360484471058779761468440154058171631108390449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1674476296472607229621384235719985957488487059069278224053 : Nat.Prime 1674476296472607229621384235719985957488487059069278224053 :=
  ECPP.compact_sound 1674476296472607229621384235719985957488487059069278224053 0 1433170205407213625283108014972457433866000759356257581889 1100897193870814527556955273670860564983644349395867037245 35343578806597350581095462079236795999 prime_35343578806597350581095462079236795999 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2046050321551249250213034562681754745672147399293979991153 : Nat.Prime 2046050321551249250213034562681754745672147399293979991153 :=
  ECPP.compact_sound 2046050321551249250213034562681754745672147399293979991153 0 500193199128684122622223415170102233013040686866577148356 1379031469877661984234962834250651489802158359154543641104 42626048365651026046104886722451884387051860581892250649 prime_42626048365651026046104886722451884387051860581892250649 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7447001456590603591926291345278267276964494319738107517013 : Nat.Prime 7447001456590603591926291345278267276964494319738107517013 :=
  ECPP.compact_sound 7447001456590603591926291345278267276964494319738107517013 5319943156932287116751924044559782388674732771924760150756 3601407575862193851776608267754967029776269496421293936608 1531538786470176618851064527976938101854223403943092831826 150256274092865574269123347432499358884997609304944169 prime_150256274092865574269123347432499358884997609304944169 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8586999205863030515879101823350638932487158164363206465172091 : Nat.Prime 8586999205863030515879101823350638932487158164363206465172091 :=
  ECPP.compact_sound 8586999205863030515879101823350638932487158164363206465172091 8586999205863030515879101823350638932422156452381149370004091 5630689365853507003800945893949477755366229328866998952215180 8421413074652709307080639903784495992960047644468193594127136 347356466399540088017438688699723323834707106721781028329 prime_347356466399540088017438688699723323834707106721781028329 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8650700759518681829900710131020741935147928669485240303461991 : Nat.Prime 8650700759518681829900710131020741935147928669485240303461991 :=
  ECPP.compact_sound 8650700759518681829900710131020741935147928669485240303461991 0 2466781922443396786101564948497014448964128354140186870191654 1865729252951752205937428432981753680455865145375648456304240 2046050321551249250213034562681754745672147399293979991153 prime_2046050321551249250213034562681754745672147399293979991153 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_890777540212651317993054318214049885037339049558804917301749274531 : Nat.Prime 890777540212651317993054318214049885037339049558804917301749274531 :=
  ECPP.compact_sound 890777540212651317993054318214049885037339049558804917301749274531 0 799040098585754446154018951940522788505379785780867403794118813904 383627352477212076010214625081841587037602875099068590931792411557 1674476296472607229621384235719985957488487059069278224053 prime_1674476296472607229621384235719985957488487059069278224053 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2115848946668395832729924988815969859309723014286591949685925020809 : Nat.Prime 2115848946668395832729924988815969859309723014286591949685925020809 :=
  ECPP.compact_sound 2115848946668395832729924988815969859309723014286591949685925020809 0 1978334532558404316089965600529455328977613967594910363666420956972 1472651452380166250926061194017288867952367900112914082453840836367 8650700759518681829900710131020741935147928669485240303461991 prime_8650700759518681829900710131020741935147928669485240303461991 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22505484754919693209930019426080469997813929818226412216216999194973816547 : Nat.Prime 22505484754919693209930019426080469997813929818226412216216999194973816547 :=
  ECPP.compact_sound 22505484754919693209930019426080469997813929818226412216216999194973816547 0 21837510857719363549487352430150921352039402344599560261488367044458563142 439708923382387311136063540397330882190954430154867545143542716342836997 890777540212651317993054318214049885037339049558804917301749274531 prime_890777540212651317993054318214049885037339049558804917301749274531 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24118843550982950993934168027536752959925708964969331032950418444933277169 : Nat.Prime 24118843550982950993934168027536752959925708964969331032950418444933277169 :=
  ECPP.compact_sound 24118843550982950993934168027536752959925708964969331032950418444933277169 0 22306188171266377467278723984012914645242367771653581489452143042205081206 671913608535343947047882901201507688488828060074126379411974423970812982 2115848946668395832729924988815969859309723014286591949685925020809 prime_2115848946668395832729924988815969859309723014286591949685925020809 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_59077331148508453475383311265042917620451452577087484839870325379674138134637 : Nat.Prime 59077331148508453475383311265042917620451452577087484839870325379674138134637 :=
  ECPP.compact_sound 59077331148508453475383311265042917620451452577087484839870325379674138134637 35663156624651867797936381691510559152063050349427716892348345861993312215381 44424315995471364398930491059867286845520679902906563924100730241967356061519 56117824925369440267074750196178212438478314235550450133345728036411470822087 7447001456590603591926291345278267276964494319738107517013 prime_7447001456590603591926291345278267276964494319738107517013 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2343243262674439298647603658016662284497655289599328061355584250456183246024254109 : Nat.Prime 2343243262674439298647603658016662284497655289599328061355584250456183246024254109 :=
  ECPP.compact_sound 2343243262674439298647603658016662284497655289599328061355584250456183246024254109 0 2341471207719198987985571747424210343725264822065388643538518408157606003065544612 248095411153257738233776893438318942983875943691199438317074138359771097497425296 59077331148508453475383311265042917620451452577087484839870325379674138134637 prime_59077331148508453475383311265042917620451452577087484839870325379674138134637 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8063100066862745626646404187235334920956436817952800553106746893740659563487440734043 : Nat.Prime 8063100066862745626646404187235334920956436817952800553106746893740659563487440734043 :=
  ECPP.compact_sound 8063100066862745626646404187235334920956436817952800553106746893740659563487440734043 0 5082998195464964300110862951844991618874691539051321280269032353684381569639355223022 1658349855545033741287442891426248076576574610711270594373870559779427919779911146020 2343243262674439298647603658016662284497655289599328061355584250456183246024254109 prime_2343243262674439298647603658016662284497655289599328061355584250456183246024254109 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13185047262126771466867789420496386929237309613496602770204580205293804582494810370921 : Nat.Prime 13185047262126771466867789420496386929237309613496602770204580205293804582494810370921 :=
  ECPP.compact_sound 13185047262126771466867789420496386929237309613496602770204580205293804582494810370921 974760597805637779427988543381838476213986032231348886941041005766844382785755417782 186759278921053871351038802299756121314674007090590509887783975856081925006039862378 3733034780106882097702802234108926365669112637210563303374882291573515402630309271043 24118843550982950993934168027536752959925708964969331032950418444933277169 prime_24118843550982950993934168027536752959925708964969331032950418444933277169 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29807383406768099186499485398942739714123694345274554418576122066947900173041797486057 : Nat.Prime 29807383406768099186499485398942739714123694345274554418576122066947900173041797486057 :=
  ECPP.compact_sound 29807383406768099186499485398942739714123694345274554418576122066947900173041797486057 29807383406768099186499485398942739714123694345274554418576122066947900173041646958057 16516756759937005941794647559906248112796783106266852910923230915776489340346736431668 15008544756228019633742600327679155333242222069693340781574484066394409309117747100302 8586999205863030515879101823350638932487158164363206465172091 prime_8586999205863030515879101823350638932487158164363206465172091 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_341215655245385743340694689990944551233572745255265849264723544786085825146692415653829 : Nat.Prime 341215655245385743340694689990944551233572745255265849264723544786085825146692415653829 :=
  ECPP.compact_sound 341215655245385743340694689990944551233572745255265849264723544786085825146692415653829 0 47918736139373894344564234251747870270485798041153816951837582049177608425914171112169 97665929773383734951433193137721672543383225347774943546397287653280618870169144294635 22505484754919693209930019426080469997813929818226412216216999194973816547 prime_22505484754919693209930019426080469997813929818226412216216999194973816547 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3019076117611173057078466617039877389314651650299326182806813456439468385707800639378307717 : Nat.Prime 3019076117611173057078466617039877389314651650299326182806813456439468385707800639378307717 :=
  ECPP.compact_sound 3019076117611173057078466617039877389314651650299326182806813456439468385707800639378307717 0 45581542777774847333120003583262044772246430062391686982088089467103499989363932578980245 728717189801885924685296110065088931806016189907105136393385161959560841264378916890217658 341215655245385743340694689990944551233572745255265849264723544786085825146692415653829 prime_341215655245385743340694689990944551233572745255265849264723544786085825146692415653829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_93411089089350354049915278887605374255774016149584981021130851475560981190421405059601178959 : Nat.Prime 93411089089350354049915278887605374255774016149584981021130851475560981190421405059601178959 :=
  ECPP.compact_sound 93411089089350354049915278887605374255774016149584981021130851475560981190421405059601178959 0 92441456743420406669227685002003273306389009609692899223871362401346780018406182614328086787 37889477434672492712883617396733782537044747847265956307063969104845342601176512894674124574 13185047262126771466867789420496386929237309613496602770204580205293804582494810370921 prime_13185047262126771466867789420496386929237309613496602770204580205293804582494810370921 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6550552852979432016577347666790379809021175293333990869913536051127952202402438114956260097541451 : Nat.Prime 6550552852979432016577347666790379809021175293333990869913536051127952202402438114956260097541451 :=
  ECPP.compact_sound 6550552852979432016577347666790379809021175293333990869913536051127952202402438114956260097541451 6550552852979432016577347666790379809021175293333990869913536051127952202402438114956256706446667 951330797405292394695266877342067039715064603514194639421508942279539785868258460476700221716410 3458481656691101271904707101951346919292609232726652536666609424458231490386325288333337365068704 3019076117611173057078466617039877389314651650299326182806813456439468385707800639378307717 prime_3019076117611173057078466617039877389314651650299326182806813456439468385707800639378307717 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_70315009259393011149863915343358384509375435855888582310529047716586885832772499625941221539546051 : Nat.Prime 70315009259393011149863915343358384509375435855888582310529047716586885832772499625941221539546051 :=
  ECPP.compact_sound 70315009259393011149863915343358384509375435855888582310529047716586885832772499625941221539546051 24002702725812094139236618800128505731945735353773341672433267576892211732165983811951090456058725 69341267782851200883038027606643699139167819879720831045598396938704372149455972193878377073188027 30910931732777501730202260132204866422554106211779559867177351676006531075266367218498904242592622 8063100066862745626646404187235334920956436817952800553106746893740659563487440734043 prime_8063100066862745626646404187235334920956436817952800553106746893740659563487440734043 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_242370455560238984613361863671244052933783485853326525842384130355729052363294753058635509177055473 : Nat.Prime 242370455560238984613361863671244052933783485853326525842384130355729052363294753058635509177055473 :=
  ECPP.compact_sound 242370455560238984613361863671244052933783485853326525842384130355729052363294753058635509177055473 0 179682132850704596021361448397600826733784097126577979753477021514046730482858577115418261831465280 114026247948459123872928347598834955755760774510611402669796716219730316218464146414630148103643042 6550552852979432016577347666790379809021175293333990869913536051127952202402438114956260097541451 prime_6550552852979432016577347666790379809021175293333990869913536051127952202402438114956260097541451 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_96705811768535354860731383604826377120579610855476676222018736461443164977187785120713219152813104417 : Nat.Prime 96705811768535354860731383604826377120579610855476676222018736461443164977187785120713219152813104417 :=
  ECPP.compact_sound 96705811768535354860731383604826377120579610855476676222018736461443164977187785120713219152813104417 0 39110677221881738703270062895607813478728905065467047657513670529988741152686088979326759507533043054 1412702678781925840644048060387140811211678149448395408917348542542583448406036256386937890623026442 242370455560238984613361863671244052933783485853326525842384130355729052363294753058635509177055473 prime_242370455560238984613361863671244052933783485853326525842384130355729052363294753058635509177055473 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_597898985868374161860803211842436664000926682859044045879594492724130727062985927592542932333430449127 : Nat.Prime 597898985868374161860803211842436664000926682859044045879594492724130727062985927592542932333430449127 :=
  ECPP.compact_sound 597898985868374161860803211842436664000926682859044045879594492724130727062985927592542932333430449127 0 64949825022700248628607820530887399723493114823866005921642196967813405606599736328338801041710866472 164538702716407792754519524588158980893185963950361394700977961925195369901462440810021268119989918773 93411089089350354049915278887605374255774016149584981021130851475560981190421405059601178959 prime_93411089089350354049915278887605374255774016149584981021130851475560981190421405059601178959 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064107408368361717 : Nat.Prime 745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064107408368361717 :=
  ECPP.compact_sound 745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064107408368361717 745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064105055508521205 325707613440870260160931951572750824060071457207710350264103009859107344254248090391838114335666453958246 232736844544184827908054180563891946461208257961220393330196192193153534567715667741379877433268825232456 70315009259393011149863915343358384509375435855888582310529047716586885832772499625941221539546051 prime_70315009259393011149863915343358384509375435855888582310529047716586885832772499625941221539546051 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_69360055141865407617031665770647430103890924764617708367514561180590404062420777880486221813137933732858189 : Nat.Prime 69360055141865407617031665770647430103890924764617708367514561180590404062420777880486221813137933732858189 :=
  ECPP.compact_sound 69360055141865407617031665770647430103890924764617708367514561180590404062420777880486221813137933732858189 0 33486270121835439248997291148068598705638185164738986738814138187916568481659287679834128424825327013297186 23861869938063708427149522577906721219198298710107424148424933713356968801834314378481097948811420365254451 745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064107408368361717 prime_745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064107408368361717 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_722628487007333300889070952274522903788152000950317800951137249137593238625208293906895542820245972508757701 : Nat.Prime 722628487007333300889070952274522903788152000950317800951137249137593238625208293906895542820245972508757701 :=
  ECPP.compact_sound 722628487007333300889070952274522903788152000950317800951137249137593238625208293906895542820245972508757701 0 24000010806409185516493916100149595622402078576851007129601848768143976043003467950782655586122397333483300 628954986820905082309088267399423331485304609198007886532579247500322632057206402464272592330833696274924839 597898985868374161860803211842436664000926682859044045879594492724130727062985927592542932333430449127 prime_597898985868374161860803211842436664000926682859044045879594492724130727062985927592542932333430449127 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177904358327792267 : Nat.Prime 18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177904358327792267 :=
  ECPP.compact_sound 18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177904358327792267 18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177902005467951755 17883610937218095608286430929685325657243561828784675586185956090560147630144238876908108078241485949971287007 1889955765022654456299635867829876346907713467807996775460239059225985027406487980127054825275185880259798262 96705811768535354860731383604826377120579610855476676222018736461443164977187785120713219152813104417 prime_96705811768535354860731383604826377120579610855476676222018736461443164977187785120713219152813104417 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3244088305021419998312573888477421012506304630249763417936119119616373078332810899105299799062144861826280389441 : Nat.Prime 3244088305021419998312573888477421012506304630249763417936119119616373078332810899105299799062144861826280389441 :=
  ECPP.compact_sound 3244088305021419998312573888477421012506304630249763417936119119616373078332810899105299799062144861826280389441 2548595859709689341309971077882526709122215989590284129233590383730612392455682952468116327094522228146707295983 3187630983489780837392511628726626684239770746618970610098882429429835834928359732587207917095849306322466260656 1587971317641283248481268555163402888735799988934335103524588354699155052299497474466066436847289602723694537024 18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177904358327792267 prime_18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177904358327792267 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_95966572294284977978925012760267784291743483504325061297525653733447196067486019538753890275125947803678451994981 : Nat.Prime 95966572294284977978925012760267784291743483504325061297525653733447196067486019538753890275125947803678451994981 :=
  ECPP.compact_sound 95966572294284977978925012760267784291743483504325061297525653733447196067486019538753890275125947803678451994981 0 72755011181094659584412600376490194728101049337989050940747631428902316933260368109638195778726323235308934265296 33939363617983656412312183933576944047821417876770213912033074454119583554115195997456240323369833310288955259650 69360055141865407617031665770647430103890924764617708367514561180590404062420777880486221813137933732858189 prime_69360055141865407617031665770647430103890924764617708367514561180590404062420777880486221813137933732858189 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3905882319245789677968338961726814899057590774820715155192889264170639572458833909055070113577826696814298234936017 : Nat.Prime 3905882319245789677968338961726814899057590774820715155192889264170639572458833909055070113577826696814298234936017 :=
  ECPP.compact_sound 3905882319245789677968338961726814899057590774820715155192889264170639572458833909055070113577826696814298234936017 1382586583360011418472175768871359227045713545544155686109013563996887412871144650249696736221667494615878043347423 423962933529469693249500622512959758543189870506858773385182533784134119418200343882970728879034092373750761432015 1972052690543462781595621880667358121399021614802260417707133873483547272411038163256931310666565916490503390936029 3244088305021419998312573888477421012506304630249763417936119119616373078332810899105299799062144861826280389441 prime_3244088305021419998312573888477421012506304630249763417936119119616373078332810899105299799062144861826280389441 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3589281278010301346831626604501496699375685971634158217861440183129388930817982442382454620779876408285132972483851240449 : Nat.Prime 3589281278010301346831626604501496699375685971634158217861440183129388930817982442382454620779876408285132972483851240449 :=
  ECPP.compact_sound 3589281278010301346831626604501496699375685971634158217861440183129388930817982442382454620779876408285132972483851240449 3553227420222145162904587129457904746386711147447389293569027767194171433335335271002583251559562302465640284145769059551 1995307442770054695929427568303660973367228599782371089698978353795503270922582597954479395865264057910813107357186102540 731391312270007860467686935773581169211991671710188224317348175890942220546535805613767912590892627679228096166245296100 95966572294284977978925012760267784291743483504325061297525653733447196067486019538753890275125947803678451994981 prime_95966572294284977978925012760267784291743483504325061297525653733447196067486019538753890275125947803678451994981 (by decide +kernel)

private theorem case_543_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 543 ∣ p - 1 → 4 * 543 ∣ q - 1 →
      p * q ∣ 2 ^ 543 - 2 ^ ((543 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (28739737348957, 1), (106646454159157789533685339377679881781493, 1), (722628487007333300889070952274522903788152000950317800951137249137593238625208293906895542820245972508757701, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_28739737348957
    · exact prime_106646454159157789533685339377679881781493
    · exact prime_722628487007333300889070952274522903788152000950317800951137249137593238625208293906895542820245972508757701
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_543_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 543 ∣ p - 1 → 4 * 543 ∣ q - 1 →
      p * q ∣ 2 ^ 543 + 2 ^ ((543 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (9413, 1), (23893, 1), (178925762979037, 1), (3830538323149121, 1), (95016376135553173181, 1), (929731798601457857977, 1), (151878932339656740319930861, 1), (3940110259657736019867352093, 1), (706682198676491225695128331117, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_9413
    · exact prime_23893
    · exact prime_178925762979037
    · exact prime_3830538323149121
    · exact prime_95016376135553173181
    · exact prime_929731798601457857977
    · exact prime_151878932339656740319930861
    · exact prime_3940110259657736019867352093
    · exact prime_706682198676491225695128331117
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

private theorem case_547_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 547 ∣ p - 1 → 4 * 547 ∣ q - 1 →
      p * q ∣ 2 ^ 547 - 2 ^ ((547 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (67887077, 1), (540893293, 1), (771138721, 1), (29828214298795211736168057503181875257, 1), (57391927899330786561765341947634472071726676896341, 1), (1900764616062635859310295270842876366114322092780097, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_67887077
    · exact prime_540893293
    · exact prime_771138721
    · exact prime_29828214298795211736168057503181875257
    · exact prime_57391927899330786561765341947634472071726676896341
    · exact prime_1900764616062635859310295270842876366114322092780097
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

private theorem case_547_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 547 ∣ p - 1 → 4 * 547 ∣ q - 1 →
      p * q ∣ 2 ^ 547 + 2 ^ ((547 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(45232564075409, 1), (54669044605171143533, 1), (6250159249928205039051856197581647807719688397, 1), (29807383406768099186499485398942739714123694345274554418576122066947900173041797486057, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_45232564075409
    · exact prime_54669044605171143533
    · exact prime_6250159249928205039051856197581647807719688397
    · exact prime_29807383406768099186499485398942739714123694345274554418576122066947900173041797486057
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_553_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 553 ∣ p - 1 → 4 * 553 ∣ q - 1 →
      p * q ∣ 2 ^ 553 - 2 ^ ((553 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (3984238283369, 1), (27737993550233, 1), (604462909806215075725313, 1), (3905882319245789677968338961726814899057590774820715155192889264170639572458833909055070113577826696814298234936017, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_3984238283369
    · exact prime_27737993550233
    · exact prime_604462909806215075725313
    · exact prime_3905882319245789677968338961726814899057590774820715155192889264170639572458833909055070113577826696814298234936017
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_553_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 553 ∣ p - 1 → 4 * 553 ∣ q - 1 →
      p * q ∣ 2 ^ 553 + 2 ^ ((553 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (317, 1), (2213, 1), (86269, 1), (2454574823653, 1), (381364611866507317969, 1), (3589281278010301346831626604501496699375685971634158217861440183129388930817982442382454620779876408285132972483851240449, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_317
    · exact prime_2213
    · exact prime_86269
    · exact prime_2454574823653
    · exact prime_381364611866507317969
    · exact prime_3589281278010301346831626604501496699375685971634158217861440183129388930817982442382454620779876408285132972483851240449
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

private def badPrimes : List ℕ := [5, 29, 557]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem valid_block_542 : ∀ k : Fin 17,
    let m := k.val + 542
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [543, 547, 553] := by
  decide +kernel

private theorem valid_m_mem (m : ℕ) (hlo : 541 < m)
    (hhi : m ≤ 558) (hodd : m % 2 = 1) (h9 : ¬ 9 ∣ m)
    (hbad : ∀ r ∈ badPrimes, ¬ r ∣ m) :
    m ∈ [543, 547, 553] := by
  have hmEq : m - 542 + 542 = m := by omega
  have hmem := valid_block_542 ⟨m - 542, by omega⟩
  change (m - 542 + 542) % 2 = 1 → ¬ 9 ∣ m - 542 + 542 →
    (∀ r ∈ badPrimes, ¬ r ∣ m - 542 + 542) →
    m - 542 + 542 ∈ [543, 547, 553] at hmem
  rw [hmEq] at hmem
  specialize hmem hodd h9 hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  rcases hmem with rfl | rfl | rfl <;> decide +kernel

theorem window : Window 541 558 := by
  intro m p q n hm_odd hm9 hmr3 hm495 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := valid_m_mem m hm495 hm_le hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact case_543_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_543_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_547_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_547_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_553_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_553_M p q n hp hq hlt hmod8 h4p h4q hM
end Lower

namespace Upper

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

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_61 : Nat.Prime 61 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_101 : Nat.Prime 101 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_137 : Nat.Prime 137 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_167 : Nat.Prime 167 := by
  norm_num

private theorem prime_173 : Nat.Prime 173 := by
  norm_num

private theorem prime_179 : Nat.Prime 179 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_233 : Nat.Prime 233 := by
  norm_num

private theorem prime_293 : Nat.Prime 293 := by
  norm_num

private theorem prime_331 : Nat.Prime 331 := by
  norm_num

private theorem prime_337 : Nat.Prime 337 := by
  norm_num

private theorem prime_349 : Nat.Prime 349 := by
  norm_num

private theorem prime_379 : Nat.Prime 379 := by
  norm_num

private theorem prime_383 : Nat.Prime 383 := by
  norm_num

private theorem prime_443 : Nat.Prime 443 := by
  norm_num

private theorem prime_523 : Nat.Prime 523 := by
  norm_num

private theorem prime_571 : Nat.Prime 571 := by
  norm_num

private theorem prime_577 : Nat.Prime 577 := by
  norm_num

private theorem prime_601 : Nat.Prime 601 := by
  norm_num

private theorem prime_701 : Nat.Prime 701 := by
  norm_num

private theorem prime_709 : Nat.Prime 709 := by
  norm_num

private theorem prime_727 : Nat.Prime 727 := by
  norm_num

private theorem prime_761 : Nat.Prime 761 := by
  norm_num

private theorem prime_827 : Nat.Prime 827 := by
  norm_num

private theorem prime_839 : Nat.Prime 839 := by
  norm_num

private theorem prime_883 : Nat.Prime 883 := by
  norm_num

private theorem prime_1181 : Nat.Prime 1181 := by
  norm_num

private theorem prime_1423 : Nat.Prime 1423 := by
  norm_num

private theorem prime_1549 : Nat.Prime 1549 := by
  norm_num

private theorem prime_1613 : Nat.Prime 1613 := by
  norm_num

private theorem prime_1693 : Nat.Prime 1693 := by
  norm_num

private theorem prime_2237 : Nat.Prime 2237 := by
  norm_num

private theorem prime_2309 : Nat.Prime 2309 := by
  norm_num

private theorem prime_2383 : Nat.Prime 2383 := by
  norm_num

private theorem prime_4021 : Nat.Prime 4021 := by
  norm_num

private theorem prime_4129 : Nat.Prime 4129 := by
  norm_num

private theorem prime_5419 : Nat.Prime 5419 := by
  norm_num

private theorem prime_6011 : Nat.Prime 6011 := by
  norm_num

private theorem prime_6353 : Nat.Prime 6353 := by
  norm_num

private theorem prime_10159 : Nat.Prime 10159 := by
  apply pocklington_prime 14 10159 2 6 [(1693, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1693
  · decide +kernel
  · decide +kernel

private theorem prime_11519 : Nat.Prime 11519 := by
  apply pocklington_prime 14 11519 2 26 [(443, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_443
  · decide +kernel
  · decide +kernel

private theorem prime_13177 : Nat.Prime 13177 := by
  apply pocklington_prime 14 13177 3 8 [(61, 1), (3, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_61
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_16033 : Nat.Prime 16033 := by
  apply pocklington_prime 14 16033 2 96 [(167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_167
  · decide +kernel
  · decide +kernel

private theorem prime_19937 : Nat.Prime 19937 := by
  apply pocklington_prime 15 19937 3 7 [(89, 1), (2, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_89
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_20441 : Nat.Prime 20441 := by
  apply pocklington_prime 15 20441 3 35 [(73, 1), (2, 3)]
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

private theorem prime_21569 : Nat.Prime 21569 := by
  apply pocklington_prime 15 21569 2 64 [(337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_23039 : Nat.Prime 23039 := by
  apply pocklington_prime 15 23039 2 2 [(11519, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11519
  · decide +kernel
  · decide +kernel

private theorem prime_23297 : Nat.Prime 23297 := by
  apply pocklington_prime 15 23297 3 91 [(2, 8)]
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

private theorem prime_23857 : Nat.Prime 23857 := by
  apply pocklington_prime 15 23857 5 21 [(71, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_41113 : Nat.Prime 41113 := by
  apply pocklington_prime 16 41113 2 72 [(571, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_571
  · decide +kernel
  · decide +kernel

private theorem prime_60343 : Nat.Prime 60343 := by
  apply pocklington_prime 16 60343 2 6 [(113, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_113
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_79063 : Nat.Prime 79063 := by
  apply pocklington_prime 17 79063 2 6 [(13177, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13177
  · decide +kernel
  · decide +kernel

private theorem prime_96199 : Nat.Prime 96199 := by
  apply pocklington_prime 17 96199 2 6 [(16033, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16033
  · decide +kernel
  · decide +kernel

private theorem prime_101653 : Nat.Prime 101653 := by
  apply pocklington_prime 17 101653 3 12 [(197, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_197
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_164449 : Nat.Prime 164449 := by
  apply pocklington_prime 18 164449 2 288 [(571, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_571
  · decide +kernel
  · decide +kernel

private theorem prime_204821 : Nat.Prime 204821 := by
  apply pocklington_prime 18 204821 2 220 [(7, 2), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_232597 : Nat.Prime 232597 := by
  apply pocklington_prime 18 232597 2 252 [(71, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_238001 : Nat.Prime 238001 := by
  apply pocklington_prime 18 238001 2 112 [(5, 3), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_326159 : Nat.Prime 326159 := by
  apply pocklington_prime 19 326159 2 14 [(23297, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_23297
  · decide +kernel
  · decide +kernel

private theorem prime_467209 : Nat.Prime 467209 := by
  apply pocklington_prime 19 467209 2 56 [(103, 1), (3, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_103
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_483709 : Nat.Prime 483709 := by
  apply pocklington_prime 19 483709 2 12 [(233, 1), (173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_233
    · exact prime_173
  · decide +kernel
  · decide +kernel

private theorem prime_500177 : Nat.Prime 500177 := by
  apply pocklington_prime 19 500177 3 688 [(727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_727
  · decide +kernel
  · decide +kernel

private theorem prime_561529 : Nat.Prime 561529 := by
  apply pocklington_prime 20 561529 2 72 [(709, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_709
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_561703 : Nat.Prime 561703 := by
  apply pocklington_prime 20 561703 2 6 [(523, 1), (179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_523
    · exact prime_179
  · decide +kernel
  · decide +kernel

private theorem prime_667487 : Nat.Prime 667487 := by
  apply pocklington_prime 20 667487 2 166 [(4021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4021
  · decide +kernel
  · decide +kernel

private theorem prime_1260887 : Nat.Prime 1260887 := by
  apply pocklington_prime 21 1260887 2 814 [(1549, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1549
  · decide +kernel
  · decide +kernel

private theorem prime_1321351 : Nat.Prime 1321351 := by
  apply pocklington_prime 21 1321351 2 138 [(383, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_383
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_2145853 : Nat.Prime 2145853 := by
  apply pocklington_prime 22 2145853 2 148 [(179, 1), (3, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_179
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_2384497 : Nat.Prime 2384497 := by
  apply pocklington_prime 22 2384497 3 144 [(571, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_571
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_3258523 : Nat.Prime 3258523 := by
  apply pocklington_prime 22 3258523 2 54 [(60343, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_60343
  · decide +kernel
  · decide +kernel

private theorem prime_4231099 : Nat.Prime 4231099 := by
  apply pocklington_prime 23 4231099 2 666 [(6353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6353
  · decide +kernel
  · decide +kernel

private theorem prime_5536417 : Nat.Prime 5536417 := by
  apply pocklington_prime 23 5536417 3 96 [(571, 1), (101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_571
    · exact prime_101
  · decide +kernel
  · decide +kernel

private theorem prime_5606509 : Nat.Prime 5606509 := by
  apply pocklington_prime 23 5606509 2 12 [(467209, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_467209
  · decide +kernel
  · decide +kernel

private theorem prime_6713803 : Nat.Prime 6713803 := by
  apply pocklington_prime 23 6713803 2 342 [(293, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_293
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_13034093 : Nat.Prime 13034093 := by
  apply pocklington_prime 24 13034093 2 4 [(3258523, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3258523
  · decide +kernel
  · decide +kernel

private theorem prime_17393861 : Nat.Prime 17393861 := by
  apply pocklington_prime 25 17393861 2 220 [(79063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_79063
  · decide +kernel
  · decide +kernel

private theorem prime_20024611 : Nat.Prime 20024611 := by
  apply pocklington_prime 25 20024611 2 30 [(667487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_667487
  · decide +kernel
  · decide +kernel

private theorem prime_23424881 : Nat.Prime 23424881 := by
  apply pocklington_prime 25 23424881 2 80 [(839, 1), (349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_839
    · exact prime_349
  · decide +kernel
  · decide +kernel

private theorem prime_25838339 : Nat.Prime 25838339 := by
  apply pocklington_prime 25 25838339 2 46 [(561703, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_561703
  · decide +kernel
  · decide +kernel

private theorem prime_29199509 : Nat.Prime 29199509 := by
  apply pocklington_prime 25 29199509 2 52 [(561529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_561529
  · decide +kernel
  · decide +kernel

private theorem prime_33156677 : Nat.Prime 33156677 := by
  apply pocklington_prime 25 33156677 2 5516 [(6011, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6011
  · decide +kernel
  · decide +kernel

private theorem prime_59398091 : Nat.Prime 59398091 := by
  apply pocklington_prime 26 59398091 2 290 [(204821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_204821
  · decide +kernel
  · decide +kernel

private theorem prime_92936237 : Nat.Prime 92936237 := by
  apply pocklington_prime 27 92936237 3 268 [(601, 1), (577, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_601
    · exact prime_577
  · decide +kernel
  · decide +kernel

private theorem prime_94600997 : Nat.Prime 94600997 := by
  apply pocklington_prime 27 94600997 3 1708 [(571, 1), (97, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_571
    · exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_119591749 : Nat.Prime 119591749 := by
  apply pocklington_prime 27 119591749 2 108 [(10159, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10159
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_131860189 : Nat.Prime 131860189 := by
  apply pocklington_prime 27 131860189 2 1548 [(827, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_827
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_374950561 : Nat.Prime 374950561 := by
  apply pocklington_prime 29 374950561 2 9120 [(41113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_41113
  · decide +kernel
  · decide +kernel

private theorem prime_517411511 : Nat.Prime 517411511 := by
  apply pocklington_prime 29 517411511 2 770 [(883, 1), (761, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_883
    · exact prime_761
  · decide +kernel
  · decide +kernel

private theorem prime_830182081 : Nat.Prime 830182081 := by
  apply pocklington_prime 30 830182081 19 1785 [(13, 2), (2, 6), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_13
    · exact prime_2
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_2312364251 : Nat.Prime 2312364251 := by
  apply pocklington_prime 32 2312364251 2 1750 [(1321351, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1321351
  · decide +kernel
  · decide +kernel

private theorem prime_5921973877 : Nat.Prime 5921973877 := by
  apply pocklington_prime 33 5921973877 2 40404 [(1423, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1423
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_5999208977 : Nat.Prime 5999208977 := by
  apply pocklington_prime 33 5999208977 2 16 [(374950561, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_374950561
  · decide +kernel
  · decide +kernel

private theorem prime_17473219453 : Nat.Prime 17473219453 := by
  apply pocklington_prime 35 17473219453 3 1404 [(21569, 1), (577, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_21569
    · exact prime_577
  · decide +kernel
  · decide +kernel

private theorem prime_40661194661 : Nat.Prime 40661194661 := by
  apply pocklington_prime 36 40661194661 2 340 [(119591749, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_119591749
  · decide +kernel
  · decide +kernel

private theorem prime_54087695353 : Nat.Prime 54087695353 := by
  apply pocklington_prime 36 54087695353 2 4104 [(96199, 1), (137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_96199
    · exact prime_137
  · decide +kernel
  · decide +kernel

private theorem prime_61904544497 : Nat.Prime 61904544497 := by
  apply pocklington_prime 36 61904544497 2 752 [(19937, 1), (4129, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19937
    · exact prime_4129
  · decide +kernel
  · decide +kernel

private theorem prime_144721369063 : Nat.Prime 144721369063 := by
  apply pocklington_prime 38 144721369063 2 2322 [(164449, 1), (379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_164449
    · exact prime_379
  · decide +kernel
  · decide +kernel

private theorem prime_367032005101 : Nat.Prime 367032005101 := by
  apply pocklington_prime 39 367032005101 3 27900 [(23039, 1), (571, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_23039
    · exact prime_571
  · decide +kernel
  · decide +kernel

private theorem prime_386111803369 : Nat.Prime 386111803369 := by
  apply pocklington_prime 39 386111803369 3 13704 [(23857, 1), (1181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_23857
    · exact prime_1181
  · decide +kernel
  · decide +kernel

private theorem prime_1057191061187 : Nat.Prime 1057191061187 := by
  apply pocklington_prime 40 1057191061187 2 26 [(40661194661, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_40661194661
  · decide +kernel
  · decide +kernel

private theorem prime_1384249393661 : Nat.Prime 1384249393661 := by
  apply pocklington_prime 41 1384249393661 2 140 [(483709, 1), (20441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_483709
    · exact prime_20441
  · decide +kernel
  · decide +kernel

private theorem prime_1593398523877 : Nat.Prime 1593398523877 := by
  apply pocklington_prime 41 1593398523877 2 12084 [(131860189, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_131860189
  · decide +kernel
  · decide +kernel

private theorem prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply pocklington_prime 41 1759217765581 3 184140 [(5419, 1), (43, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5419
    · exact prime_43
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_2768498787323 : Nat.Prime 2768498787323 := by
  apply pocklington_prime 42 2768498787323 2 2 [(1384249393661, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1384249393661
  · decide +kernel
  · decide +kernel

private theorem prime_3498551352389 : Nat.Prime 3498551352389 := by
  apply pocklington_prime 42 3498551352389 2 34036 [(701, 1), (443, 1), (331, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_701
    · exact prime_443
    · exact prime_331
  · decide +kernel
  · decide +kernel

private theorem prime_97826882002807 : Nat.Prime 97826882002807 := by
  apply pocklington_prime 47 97826882002807 2 42306 [(2312364251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2312364251
  · decide +kernel
  · decide +kernel

private theorem prime_102766621170701 : Nat.Prime 102766621170701 := by
  apply pocklington_prime 47 102766621170701 2 1900 [(54087695353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_54087695353
  · decide +kernel
  · decide +kernel

private theorem prime_307465524354077 : Nat.Prime 307465524354077 := by
  apply pocklington_prime 49 307465524354077 3 13125596 [(23424881, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_23424881
  · decide +kernel
  · decide +kernel

private theorem prime_331510438796651 : Nat.Prime 331510438796651 := by
  apply pocklington_prime 49 331510438796651 2 16555150 [(20024611, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_20024611
  · decide +kernel
  · decide +kernel

private theorem prime_344271093902473 : Nat.Prime 344271093902473 := by
  apply pocklington_prime 49 344271093902473 2 264 [(5606509, 1), (232597, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5606509
    · exact prime_232597
  · decide +kernel
  · decide +kernel

private theorem prime_13287439049014069 : Nat.Prime 13287439049014069 := by
  apply pocklington_prime 54 13287439049014069 3 214644 [(61904544497, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_61904544497
  · decide +kernel
  · decide +kernel

private theorem prime_13637500450283729 : Nat.Prime 13637500450283729 := by
  apply pocklington_prime 54 13637500450283729 2 2302864 [(5921973877, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5921973877
  · decide +kernel
  · decide +kernel

private theorem prime_54949940753445371 : Nat.Prime 54949940753445371 := by
  apply pocklington_prime 56 54949940753445371 2 789710 [(29199509, 1), (2383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29199509
    · exact prime_2383
  · decide +kernel
  · decide +kernel

private theorem prime_109899881506890743 : Nat.Prime 109899881506890743 := by
  apply pocklington_prime 57 109899881506890743 2 2 [(54949940753445371, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_54949940753445371
  · decide +kernel
  · decide +kernel

private theorem prime_164138357610720001 : Nat.Prime 164138357610720001 := by
  apply pocklington_prime 58 164138357610720001 2 27360000 [(5999208977, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5999208977
  · decide +kernel
  · decide +kernel

private theorem prime_307332560148255011 : Nat.Prime 307332560148255011 := by
  apply pocklington_prime 59 307332560148255011 2 10 [(517411511, 1), (59398091, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_517411511
    · exact prime_59398091
  · decide +kernel
  · decide +kernel

private theorem prime_507359917123452781 : Nat.Prime 507359917123452781 := by
  apply pocklington_prime 59 507359917123452781 2 145020 [(3498551352389, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3498551352389
  · decide +kernel
  · decide +kernel

private theorem prime_1317532446813804677 : Nat.Prime 1317532446813804677 := by
  apply pocklington_prime 61 1317532446813804677 2 13468 [(97826882002807, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_97826882002807
  · decide +kernel
  · decide +kernel

private theorem prime_6062588285476949477 : Nat.Prime 6062588285476949477 := by
  apply pocklington_prime 63 6062588285476949477 2 41891452 [(144721369063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_144721369063
  · decide +kernel
  · decide +kernel

private theorem prime_38464958527411760051 : Nat.Prime 38464958527411760051 := by
  apply pocklington_prime 66 38464958527411760051 2 350 [(109899881506890743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_109899881506890743
  · decide +kernel
  · decide +kernel

private theorem prime_56895628984182809549 : Nat.Prime 56895628984182809549 := by
  apply pocklington_prime 66 56895628984182809549 3 20551076 [(2768498787323, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2768498787323
  · decide +kernel
  · decide +kernel

private theorem prime_70544167512958150927 : Nat.Prime 70544167512958150927 := by
  apply pocklington_prime 66 70544167512958150927 2 2483358 [(6713803, 1), (4231099, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6713803
    · exact prime_4231099
  · decide +kernel
  · decide +kernel

private theorem prime_124810539612369384127 : Nat.Prime 124810539612369384127 := by
  apply pocklington_prime 67 124810539612369384127 2 246 [(507359917123452781, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_507359917123452781
  · decide +kernel
  · decide +kernel

private theorem prime_670779111838368932809 : Nat.Prime 670779111838368932809 := by
  apply pocklington_prime 70 670779111838368932809 2 6527208 [(102766621170701, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_102766621170701
  · decide +kernel
  · decide +kernel

private theorem prime_14158756473293001559237 : Nat.Prime 14158756473293001559237 := by
  apply pocklington_prime 74 14158756473293001559237 3 42709836 [(331510438796651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_331510438796651
  · decide +kernel
  · decide +kernel

private theorem prime_30661954860871105937449 : Nat.Prime 30661954860871105937449 := by
  apply pocklington_prime 75 30661954860871105937449 2 99768 [(307332560148255011, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_307332560148255011
  · decide +kernel
  · decide +kernel

private theorem prime_1715830410680298713685163 : Nat.Prime 1715830410680298713685163 := by
  apply pocklington_prime 81 1715830410680298713685163 2 1302306 [(1317532446813804677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1317532446813804677
  · decide +kernel
  · decide +kernel

private theorem prime_94284898321339817816315623 : Nat.Prime 94284898321339817816315623 := by
  apply pocklington_prime 87 94284898321339817816315623 2 70731438 [(1057191061187, 1), (1260887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1057191061187
    · exact prime_1260887
  · decide +kernel
  · decide +kernel

private theorem prime_122931731283429211231592321 : Nat.Prime 122931731283429211231592321 := by
  apply pocklington_prime 87 122931731283429211231592321 3 143492237440 [(33156677, 1), (25838339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_33156677
    · exact prime_25838339
  · decide +kernel
  · decide +kernel

private theorem prime_295261797350190004641561361 : Nat.Prime 295261797350190004641561361 := by
  apply pocklington_prime 88 295261797350190004641561361 2 2365680 [(124810539612369384127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_124810539612369384127
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_414919810535224035988625323 : Nat.Prime 414919810535224035988625323 :=
  ECPP.compact_sound 414919810535224035988625323 0 182298042290684852776883398 163126104402842953678819422 670779111838368932809 prime_670779111838368932809 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_922997094523433895093910819 : Nat.Prime 922997094523433895093910819 :=
  ECPP.compact_sound 922997094523433895093910819 0 343626642896706612537739374 462198821188198155851769880 164138357610720001 prime_164138357610720001 (by decide +kernel)

private theorem prime_1119258424806985332442833901 : Nat.Prime 1119258424806985332442833901 := by
  apply pocklington_prime 90 1119258424806985332442833901 2 82072109100 [(13637500450283729, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13637500450283729
  · decide +kernel
  · decide +kernel

private theorem prime_1822328735121906199436510701 : Nat.Prime 1822328735121906199436510701 := by
  apply pocklington_prime 91 1822328735121906199436510701 2 199763700 [(13034093, 1), (2145853, 1), (326159, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_13034093
    · exact prime_2145853
    · exact prime_326159
  · decide +kernel
  · decide +kernel

private theorem prime_5994146517873302783552221009 : Nat.Prime 5994146517873302783552221009 := by
  apply pocklington_prime 93 5994146517873302783552221009 3 15806079504 [(1593398523877, 1), (238001, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1593398523877
    · exact prime_238001
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_40171021574846905962813102391 : Nat.Prime 40171021574846905962813102391 :=
  ECPP.compact_sound 40171021574846905962813102391 0 29694550977128775413011541401 14649954942031029769537609265 1715830410680298713685163 prime_1715830410680298713685163 (by decide +kernel)

private theorem prime_73871056037261031941227037467 : Nat.Prime 73871056037261031941227037467 := by
  apply pocklington_prime 96 73871056037261031941227037467 2 66 [(1119258424806985332442833901, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1119258424806985332442833901
  · decide +kernel
  · decide +kernel

private theorem prime_215346707765940143892464882933 : Nat.Prime 215346707765940143892464882933 := by
  apply pocklington_prime 98 215346707765940143892464882933 3 2284 [(94284898321339817816315623, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_94284898321339817816315623
  · decide +kernel
  · decide +kernel

private theorem prime_31737398552447019976494669130549 : Nat.Prime 31737398552447019976494669130549 := by
  apply pocklington_prime 105 31737398552447019976494669130549 3 825098993148 [(38464958527411760051, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_38464958527411760051
  · decide +kernel
  · decide +kernel

private theorem prime_32234857740076320160012529673859 : Nat.Prime 32234857740076320160012529673859 := by
  apply pocklington_prime 105 32234857740076320160012529673859 2 5383059786 [(344271093902473, 1), (17393861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_344271093902473
    · exact prime_17393861
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_325329708903769304306977182183361 : Nat.Prime 325329708903769304306977182183361 :=
  ECPP.compact_sound 325329708903769304306977182183361 0 316244582095779943329741463773644 53134279242459500664553691679776 922997094523433895093910819 prime_922997094523433895093910819 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_27162464013007920426654079080430513 : Nat.Prime 27162464013007920426654079080430513 :=
  ECPP.compact_sound 27162464013007920426654079080430513 0 15305965500277068266422296969719507 13603912023083834433672528295356163 1822328735121906199436510701 prime_1822328735121906199436510701 (by decide +kernel)

private theorem prime_34483237736454994688555469910052333 : Nat.Prime 34483237736454994688555469910052333 := by
  apply pocklington_prime 115 34483237736454994688555469910052333 3 5687873910069116 [(6062588285476949477, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6062588285476949477
  · decide +kernel
  · decide +kernel

private theorem prime_48149724288774429182486321187061321 : Nat.Prime 48149724288774429182486321187061321 := by
  apply pocklington_prime 116 48149724288774429182486321187061321 2 682547203919160 [(70544167512958150927, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_70544167512958150927
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_206868277748486811477998541727283581 : Nat.Prime 206868277748486811477998541727283581 :=
  ECPP.compact_sound 206868277748486811477998541727283581 0 55801900926481484872477509270685632 43124326081835123754527740883622688 414919810535224035988625323 prime_414919810535224035988625323 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_424657469941863030040618722923919013 : Nat.Prime 424657469941863030040618722923919013 :=
  ECPP.compact_sound 424657469941863030040618722923919013 0 385337862358060052044073821429686909 57981895660730836719904984580605373 40171021574846905962813102391 prime_40171021574846905962813102391 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_44890416271421638094051716343485832083 : Nat.Prime 44890416271421638094051716343485832083 :=
  ECPP.compact_sound 44890416271421638094051716343485832083 0 9604567604975062700820523400978666096 28500316482493074676844472748016969503 206868277748486811477998541727283581 prime_206868277748486811477998541727283581 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_733682355979450871730022615216673064893 : Nat.Prime 733682355979450871730022615216673064893 :=
  ECPP.compact_sound 733682355979450871730022615216673064893 733682355979450871730022615213281970109 40582073421659579889541854761737666662 726355133182253131058295423951319852171 30661954860871105937449 prime_30661954860871105937449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3996876107092814838850298168866734387917 : Nat.Prime 3996876107092814838850298168866734387917 :=
  ECPP.compact_sound 3996876107092814838850298168866734387917 1 141674490280543589358957635585320088992 3614744197584046917288231225386733775023 424657469941863030040618722923919013 prime_424657469941863030040618722923919013 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4451700843183984903020374973492392168963 : Nat.Prime 4451700843183984903020374973492392168963 :=
  ECPP.compact_sound 4451700843183984903020374973492392168963 0 261459839874676998605564739574298362601 2880813178817452929685009281856292219022 295261797350190004641561361 prime_295261797350190004641561361 (by decide +kernel)

private theorem prime_4548527534445128162667964294097761187443 : Nat.Prime 4548527534445128162667964294097761187443 := by
  apply pocklington_prime 132 4548527534445128162667964294097761187443 2 61573879926 [(73871056037261031941227037467, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_73871056037261031941227037467
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_574834143264904905790070036016148694273021 : Nat.Prime 574834143264904905790070036016148694273021 :=
  ECPP.compact_sound 574834143264904905790070036016148694273021 574834143264904905790070036016148694273020 116979136804899651030579575153905469652148 18738843697893166233312636805862102966262 325329708903769304306977182183361 prime_325329708903769304306977182183361 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_997848097049436553183971213757003553887081 : Nat.Prime 997848097049436553183971213757003553887081 :=
  ECPP.compact_sound 997848097049436553183971213757003553887081 0 297981686469723324809690218665985718427311 169868359800764433076749803796100344006109 48149724288774429182486321187061321 prime_48149724288774429182486321187061321 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5588696946754857987929909392078064764972927 : Nat.Prime 5588696946754857987929909392078064764972927 :=
  ECPP.compact_sound 5588696946754857987929909392078064764972927 0 3405086988300852710866935522687025532724396 1256654517394327341471579567328758327150651 32234857740076320160012529673859 prime_32234857740076320160012529673859 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9357745393527345020614754482206595894847851 : Nat.Prime 9357745393527345020614754482206595894847851 :=
  ECPP.compact_sound 9357745393527345020614754482206595894847851 0 2471911613390448739165081111643308819328057 2436331612959245846928533332742507899432457 27162464013007920426654079080430513 prime_27162464013007920426654079080430513 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_364952070347566455803984242360322213344634353 : Nat.Prime 364952070347566455803984242360322213344634353 :=
  ECPP.compact_sound 364952070347566455803984242360322213344634353 0 75221067739434148098797144051403376521995382 229383690773495953886645519288754742991713575 9357745393527345020614754482206595894847851 prime_9357745393527345020614754482206595894847851 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1872550087574381857651853120275209296660384323 : Nat.Prime 1872550087574381857651853120275209296660384323 :=
  ECPP.compact_sound 1872550087574381857651853120275209296660384323 0 283844499016529522319207335367670892045490341 1473776615039559555534576919431478149481308471 4451700843183984903020374973492392168963 prime_4451700843183984903020374973492392168963 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_125175449786416066303340517855003241255194676488991 : Nat.Prime 125175449786416066303340517855003241255194676488991 :=
  ECPP.compact_sound 125175449786416066303340517855003241255194676488991 0 117248572371520832708655740892770027173650948930575 49416190689874173371200530144936566237528814425390 5588696946754857987929909392078064764972927 prime_5588696946754857987929909392078064764972927 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_135846018653171106245211324877823254107040415474819 : Nat.Prime 135846018653171106245211324877823254107040415474819 :=
  ECPP.compact_sound 135846018653171106245211324877823254107040415474819 135846018653171106245211324877823254107040264946819 109792446730002964305685519868706547699765486376226 135013368107264622725589982046129018563557740566386 1872550087574381857651853120275209296660384323 prime_1872550087574381857651853120275209296660384323 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_424542904202198496973482037228766792037254377244621 : Nat.Prime 424542904202198496973482037228766792037254377244621 :=
  ECPP.compact_sound 424542904202198496973482037228766792037254377244621 1 157292584795482314544272819309432769496411354850262 214324380789531376161425524221318168014303921063204 364952070347566455803984242360322213344634353 prime_364952070347566455803984242360322213344634353 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_635462544489363009727729670349017031897024688516699 : Nat.Prime 635462544489363009727729670349017031897024688516699 :=
  ECPP.compact_sound 635462544489363009727729670349017031897024688516699 0 486597626197049688974656974608876457987803053024693 596090102677776373444830165988425946579298985469337 44890416271421638094051716343485832083 prime_44890416271421638094051716343485832083 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2628212922882901392526103505078761519375023091641987823 : Nat.Prime 2628212922882901392526103505078761519375023091641987823 :=
  ECPP.compact_sound 2628212922882901392526103505078761519375023091641987823 2628212922882901392526103505078761519375023088250893039 1466985586729213486471551007616559126249300671608547160 1389321821251762072194481863353508167746178624794568021 135846018653171106245211324877823254107040415474819 prime_135846018653171106245211324877823254107040415474819 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6712443739099697311091948720798529982775443142510525023 : Nat.Prime 6712443739099697311091948720798529982775443142510525023 :=
  ECPP.compact_sound 6712443739099697311091948720798529982775443142510525023 0 6321877070091545034197990461648865246543780846031295803 6129880146556008598311760471142731927436744698430126118 997848097049436553183971213757003553887081 prime_997848097049436553183971213757003553887081 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_87127744336858167656869313509479516932389945223709565753 : Nat.Prime 87127744336858167656869313509479516932389945223709565753 :=
  ECPP.compact_sound 87127744336858167656869313509479516932389945223709565753 0 86835859433065524698331637028706104088923368279916260912 49489104722432553605776015119680497539424930076655281783 4548527534445128162667964294097761187443 prime_4548527534445128162667964294097761187443 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_154652766105719612924981569723791457696288381889353657181 : Nat.Prime 154652766105719612924981569723791457696288381889353657181 :=
  ECPP.compact_sound 154652766105719612924981569723791457696288381889353657181 154652766105719612924981569723791457696288381889301989306 66875376304515958020051921412812147740076288942195449771 85116690894939277058472112302053570273490016105377233004 125175449786416066303340517855003241255194676488991 prime_125175449786416066303340517855003241255194676488991 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_145610042497153495453586350230379184010574778851768548543139 : Nat.Prime 145610042497153495453586350230379184010574778851768548543139 :=
  ECPP.compact_sound 145610042497153495453586350230379184010574778851768548543139 0 28504033567210168517008214828203754140762163712255404547624 104267100594574303890286801389010959336325300570123301481190 635462544489363009727729670349017031897024688516699 prime_635462544489363009727729670349017031897024688516699 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_730146643867795352807756290645353063388225246522664572419913 : Nat.Prime 730146643867795352807756290645353063388225246522664572419913 :=
  ECPP.compact_sound 730146643867795352807756290645353063388225246522664572419913 683790293443681912385462509788274222684073233537896161246652 518483618853405960435785848834480145305977155587406036738925 298853352599391958518126078680788951472396287652033368298197 3996876107092814838850298168866734387917 prime_3996876107092814838850298168866734387917 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_45999238563671107226888646310644014750098327895114977261496377 : Nat.Prime 45999238563671107226888646310644014750098327895114977261496377 :=
  ECPP.compact_sound 45999238563671107226888646310644014750098327895114977261496377 0 26414834102808487450701325645353162966837109481253506503556144 40161234524241598890890890007434731242448304962245709099123169 730146643867795352807756290645353063388225246522664572419913 prime_730146643867795352807756290645353063388225246522664572419913 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_216854856712336399226211740473153834350557399608790619355473209 : Nat.Prime 216854856712336399226211740473153834350557399608790619355473209 :=
  ECPP.compact_sound 216854856712336399226211740473153834350557399608790619355473209 142904598737248171377551823820474751386375205647062454196160784 55382199802757101082705464901205851271325518359868813176806509 171815187627264912924220738692891571970710149122614865152854539 87127744336858167656869313509479516932389945223709565753 prime_87127744336858167656869313509479516932389945223709565753 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_25895018307156909639325902161219555796998487258223059380393863127 : Nat.Prime 25895018307156909639325902161219555796998487258223059380393863127 :=
  ECPP.compact_sound 25895018307156909639325902161219555796998487258223059380393863127 25895018307156909639325902161219555796998487258223059377002768343 18549480068217024256030915608356403785651158560838516758437888158 3959953665108823814088401136723766196536505573853947337309709236 2628212922882901392526103505078761519375023091641987823 prime_2628212922882901392526103505078761519375023091641987823 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26474983156484642960815878889071762527468662030734854816756363653 : Nat.Prime 26474983156484642960815878889071762527468662030734854816756363653 :=
  ECPP.compact_sound 26474983156484642960815878889071762527468662030734854816756363653 0 14719761553114733599264468484594987944363913201654206270750142429 16901693974093078053596583399867654855171127226895236668091969271 6712443739099697311091948720798529982775443142510525023 prime_6712443739099697311091948720798529982775443142510525023 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_66974891348705132122349869028297183723950711189822514396122644529 : Nat.Prime 66974891348705132122349869028297183723950711189822514396122644529 :=
  ECPP.compact_sound 66974891348705132122349869028297183723950711189822514396122644529 0 59323781928280142540072157529836832335032395716192640140706549308 5663419378816054685998820670520941488715221441010938934141266288 45999238563671107226888646310644014750098327895114977261496377 prime_45999238563671107226888646310644014750098327895114977261496377 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2143196523158564227915195808905508632917213624731906266207431040381 : Nat.Prime 2143196523158564227915195808905508632917213624731906266207431040381 :=
  ECPP.compact_sound 2143196523158564227915195808905508632917213624731906266207431040381 2143196523158564227915195808905508632917213624731906266207379372506 1195042477497182023844453874865612208622119403992103218843694694550 1657727308838073415409041276145523652246124203084192584917469332884 66974891348705132122349869028297183723950711189822514396122644529 prime_66974891348705132122349869028297183723950711189822514396122644529 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43581315810945078922985493337332501750746686152270129395387417443459 : Nat.Prime 43581315810945078922985493337332501750746686152270129395387417443459 :=
  ECPP.compact_sound 43581315810945078922985493337332501750746686152270129395387417443459 43581315810945078922985493337332501750746686152270129393034557602947 9566138882061994391664154696322225760533469692922395159761521101868 32497875699861467172600037473776966649189443430418963397014299564848 25895018307156909639325902161219555796998487258223059380393863127 prime_25895018307156909639325902161219555796998487258223059380393863127 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_62208520803695319309199485787026135070805909380032057646686692250037 : Nat.Prime 62208520803695319309199485787026135070805909380032057646686692250037 :=
  ECPP.compact_sound 62208520803695319309199485787026135070805909380032057646686692250037 0 3266065753712435753951817555735213592789063484153742391950900130976 18454598633709292323259270008018794618766290641747205050600982713964 145610042497153495453586350230379184010574778851768548543139 prime_145610042497153495453586350230379184010574778851768548543139 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_70406700038507683409572618202899818333727027487546832610546927298609 : Nat.Prime 70406700038507683409572618202899818333727027487546832610546927298609 :=
  ECPP.compact_sound 70406700038507683409572618202899818333727027487546832610546927298609 69678038408694573327441898401601280271300836053570645604904451749987 3233198112419223500473259091317451554028955234946301194289511166880 24924773486411106155079400993898275099634663915775351038551523155362 216854856712336399226211740473153834350557399608790619355473209 prime_216854856712336399226211740473153834350557399608790619355473209 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10859720390992122726811143729750567931759776701669352639207613461295027 : Nat.Prime 10859720390992122726811143729750567931759776701669352639207613461295027 :=
  ECPP.compact_sound 10859720390992122726811143729750567931759776701669352639207613461295027 0 9968695749968462463204046432734193480480907266399337516322232031147280 2061916327230619968096402432512217269801747684060773339398201399218868 26474983156484642960815878889071762527468662030734854816756363653 prime_26474983156484642960815878889071762527468662030734854816756363653 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3811761857238235077110711449142449341870258646634530815138858813746474779 : Nat.Prime 3811761857238235077110711449142449341870258646634530815138858813746474779 :=
  ECPP.compact_sound 3811761857238235077110711449142449341870258646634530815138858813746474779 0 3803327003885452879334269869551529552948929366353512865795121817006126691 1928594774174296678029078115412552976304969310696848934815059322721553983 10859720390992122726811143729750567931759776701669352639207613461295027 prime_10859720390992122726811143729750567931759776701669352639207613461295027 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_433869082773756151149258396486533289254338302525532881699681864965988739409 : Nat.Prime 433869082773756151149258396486533289254338302525532881699681864965988739409 :=
  ECPP.compact_sound 433869082773756151149258396486533289254338302525532881699681864965988739409 38924590016004383542602212504088665345824078156187676026466845426649517906 363774252420420308455344690492717602629797924509139592169158302463481118799 299511857227679341380696257977823662415508509840323522228010327402015671141 43581315810945078922985493337332501750746686152270129395387417443459 prime_43581315810945078922985493337332501750746686152270129395387417443459 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_46544844361844108270533198237838081559645546135378453098078196247449079587457 : Nat.Prime 46544844361844108270533198237838081559645546135378453098078196247449079587457 :=
  ECPP.compact_sound 46544844361844108270533198237838081559645546135378453098078196247449079587457 46544844361844108270533198237838081559645546135378453098078196247449027919582 3670226487742304610535831256357941353656964731538487679198838908325579072482 19005724952535177534570197778528378536621725409488453762096547964289678216932 2143196523158564227915195808905508632917213624731906266207431040381 prime_2143196523158564227915195808905508632917213624731906266207431040381 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_59421461573850504006982847948661818814805487210212023402297579182507736713009 : Nat.Prime 59421461573850504006982847948661818814805487210212023402297579182507736713009 :=
  ECPP.compact_sound 59421461573850504006982847948661818814805487210212023402297579182507736713009 222477894120136898687216354184399589779834307395852539766355563145172492442 55315975775549246756015834267210970469180957984859484443344520692408969770479 43798814801367460827337463821039532431304539447941219351356878622236989027936 70406700038507683409572618202899818333727027487546832610546927298609 prime_70406700038507683409572618202899818333727027487546832610546927298609 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6359089841025879623056748958868988589937746401591167608075658423102438197831149341 : Nat.Prime 6359089841025879623056748958868988589937746401591167608075658423102438197831149341 :=
  ECPP.compact_sound 6359089841025879623056748958868988589937746401591167608075658423102438197831149341 0 966515979085073002892121343446027799138366384809191591423366574764024528769192014 3584698595359529297114014137843771171795298464144347361075075461429734295112369599 3811761857238235077110711449142449341870258646634530815138858813746474779 prime_3811761857238235077110711449142449341870258646634530815138858813746474779 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1495208860977253864443913716319024186088047696062789067220963032066135504117040917657 : Nat.Prime 1495208860977253864443913716319024186088047696062789067220963032066135504117040917657 :=
  ECPP.compact_sound 1495208860977253864443913716319024186088047696062789067220963032066135504117040917657 0 307083225182372576781649348615929551807096517677880359798193073847223478650219358435 252430615447903768882430724888004090285065620674916580605760739376578734584687452947 46544844361844108270533198237838081559645546135378453098078196247449079587457 prime_46544844361844108270533198237838081559645546135378453098078196247449079587457 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3179544920512939811528374479434494294968873265130385409023238889450666441175625028441 : Nat.Prime 3179544920512939811528374479434494294968873265130385409023238889450666441175625028441 :=
  ECPP.compact_sound 3179544920512939811528374479434494294968873265130385409023238889450666441175625028441 1695880327809650574976810225488744234086167748081891319392716230527245202425917438433 2960925350039015870218964225535030431768363638141758575743933887840156028527159275304 2160260399911486186407806088553226886368879873492123483127046548329291782710339785601 6359089841025879623056748958868988589937746401591167608075658423102438197831149341 prime_6359089841025879623056748958868988589937746401591167608075658423102438197831149341 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12718179682051759246113497917737977179875491520861650592182943455796655781774368662329 : Nat.Prime 12718179682051759246113497917737977179875491520861650592182943455796655781774368662329 :=
  ECPP.compact_sound 12718179682051759246113497917737977179875491520861650592182943455796655781774368662329 9547282466700391599948552704693344160381402260061813320366988964397983239228923981818 5944918188170731609528098787832157391004815529882976496884453753863651736019695440873 4004327173247467965350121446808026229238188401207516066071281598465077575626548191740 3179544920512939811528374479434494294968873265130385409023238889450666441175625028441 prime_3179544920512939811528374479434494294968873265130385409023238889450666441175625028441 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_75590087825561526247936717711890553488599468402378921784958725381007206962289790219903 : Nat.Prime 75590087825561526247936717711890553488599468402378921784958725381007206962289790219903 :=
  ECPP.compact_sound 75590087825561526247936717711890553488599468402378921784958725381007206962289790219903 0 17334683792108684591051778319380576571866723998175668538605768481752223553157500808462 4368186320572745659632484297528681735605232545863614057313382770429286380196994201741 62208520803695319309199485787026135070805909380032057646686692250037 prime_62208520803695319309199485787026135070805909380032057646686692250037 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15206274116138671801394602494964475972515444822346320140918143876817045693813265189909369 : Nat.Prime 15206274116138671801394602494964475972515444822346320140918143876817045693813265189909369 :=
  ECPP.compact_sound 15206274116138671801394602494964475972515444822346320140918143876817045693813265189909369 34229335600736990442805899212460878144506508954975316692759903432563114166532699955451 10136309082523610746127216535619718426854867638963098814921640475838091866742832646259652 4216546536075912747589468964415035771420120212059142706938757255405974187118777802103377 1495208860977253864443913716319024186088047696062789067220963032066135504117040917657 prime_1495208860977253864443913716319024186088047696062789067220963032066135504117040917657 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_410569401135744138637654267364040851257917010859131776889552435033028140043150518990691629 : Nat.Prime 410569401135744138637654267364040851257917010859131776889552435033028140043150518990691629 :=
  ECPP.compact_sound 410569401135744138637654267364040851257917010859131776889552435033028140043150518990691629 0 255360777104031299335508208066756757633993429693172221269295830072634603773344393878558643 306197983387212660173535164435137031302634603659474286328786648175741197209197305606423130 15206274116138671801394602494964475972515444822346320140918143876817045693813265189909369 prime_15206274116138671801394602494964475972515444822346320140918143876817045693813265189909369 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_536991983912789082465342442625270491983010624835949289008974492633555556098565345315991369 : Nat.Prime 536991983912789082465342442625270491983010624835949289008974492633555556098565345315991369 :=
  ECPP.compact_sound 536991983912789082465342442625270491983010624835949289008974492633555556098565345315991369 0 502726754641574405036710020231973251415464379640487339798327601769737309441154102498297347 108955595669407809284369949558581652202234985283358005005985645528619200899103008140684910 75590087825561526247936717711890553488599468402378921784958725381007206962289790219903 prime_75590087825561526247936717711890553488599468402378921784958725381007206962289790219903 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1642277604542976554550617069456163405031668042338833757509540185465889815299889814938757757 : Nat.Prime 1642277604542976554550617069456163405031668042338833757509540185465889815299889814938757757 :=
  ECPP.compact_sound 1642277604542976554550617069456163405031668042338833757509540185465889815299889814938757757 1 1012577512713746459602200697751695071653891346203328480753794906698776371009611439243842520 525165516891318891165712522463865330340818200137039952125433837053418213204838307774399723 410569401135744138637654267364040851257917010859131776889552435033028140043150518990691629 prime_410569401135744138637654267364040851257917010859131776889552435033028140043150518990691629 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_188123469966822448855409290845694429759316111813757366862624994092214601942655894425230230136619233863 : Nat.Prime 188123469966822448855409290845694429759316111813757366862624994092214601942655894425230230136619233863 :=
  ECPP.compact_sound 188123469966822448855409290845694429759316111813757366862624994092214601942655894425230230136619233863 170388318785834388534725599955259588895466377684187014215672401399921000753661037805971236271950546323 181507832803493413628952782863194758941682840941474663515526231309236720911898789616429006809417418928 46281422481884352312213120203800938248932130679997182526819611647179313241222958847094837714644342193 536991983912789082465342442625270491983010624835949289008974492633555556098565345315991369 prime_536991983912789082465342442625270491983010624835949289008974492633555556098565345315991369 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11084553770657573821167742129069600388312887797302169862138318032654563867323235761489672016922709391789849 : Nat.Prime 11084553770657573821167742129069600388312887797302169862138318032654563867323235761489672016922709391789849 :=
  ECPP.compact_sound 11084553770657573821167742129069600388312887797302169862138318032654563867323235761489672016922709391789849 1790277956740101240580954812566244868403233877725347504699422094774013704501991835009268245204247407698638 996077144509724929487243213283661765173777767249159896085649802406586830265642967112986634816258491798838 8142243205746868425414545051137636658605130545684789231850720073620198861136580051475478388287202777966627 1642277604542976554550617069456163405031668042338833757509540185465889815299889814938757757 prime_1642277604542976554550617069456163405031668042338833757509540185465889815299889814938757757 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8504076416695300764342557746611472349269789842446985753675643457946442305487768552346128791565363884303986288359 : Nat.Prime 8504076416695300764342557746611472349269789842446985753675643457946442305487768552346128791565363884303986288359 :=
  ECPP.compact_sound 8504076416695300764342557746611472349269789842446985753675643457946442305487768552346128791565363884303986288359 4172817180745413245965303350462469458404203846616806557917380402210619024158553246535530382347969886467066230028 6713605091517610746330434338374265952580756547266444102038567227460494609453813005051428456187476905658614447044 7246730643186911854558777350255255563018544354185760186279855042445701689638567395892482989609250019751978197528 188123469966822448855409290845694429759316111813757366862624994092214601942655894425230230136619233863 prime_188123469966822448855409290845694429759316111813757366862624994092214601942655894425230230136619233863 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29998970295617162007836669272302868820520680025311457263137886035306990645649479915385519862254481969915138744889 : Nat.Prime 29998970295617162007836669272302868820520680025311457263137886035306990645649479915385519862254481969915138744889 :=
  ECPP.compact_sound 29998970295617162007836669272302868820520680025311457263137886035306990645649479915385519862254481969915138744889 14148325667675562063143233848183544259532796048851513602970819108291210924592032727316441160117051693685491279778 20671690345887053694852171199248716156204049993176719066780741241593443303230507016503129406592518377060111171158 15727859689307285338204716218519549960483404232450505208613181174706988435282531841610929740109772726525015308273 11084553770657573821167742129069600388312887797302169862138318032654563867323235761489672016922709391789849 prime_11084553770657573821167742129069600388312887797302169862138318032654563867323235761489672016922709391789849 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661846427276491917 : Nat.Prime 4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661846427276491917 :=
  ECPP.compact_sound 4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661846427276491917 4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661844074416651405 2193297345729913489113644464372187936771772884959508375428433072464026217472623109207264039192643308362133684476889 4557118294940313080727594593614963185680512874041757211424455241476084740141130223318854596303561736282562286575731 8504076416695300764342557746611472349269789842446985753675643457946442305487768552346128791565363884303986288359 prime_8504076416695300764342557746611472349269789842446985753675643457946442305487768552346128791565363884303986288359 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_91496859401632344123901841280523749902588074077199944652587103287430504472529008680067297314905163802089237743189221 : Nat.Prime 91496859401632344123901841280523749902588074077199944652587103287430504472529008680067297314905163802089237743189221 :=
  ECPP.compact_sound 91496859401632344123901841280523749902588074077199944652587103287430504472529008680067297314905163802089237743189221 33376933557662839431579072393166050077090791418757054018963577710733553556670492350968451862202506848905879669759165 15536585281038154678619295832614485796804733090349598701028806227448372209741852085232035209979849539298580909542077 35751996035095424687980355133218296306730090232199080046533619705264447479606027122628965896400966211199193705149508 29998970295617162007836669272302868820520680025311457263137886035306990645649479915385519862254481969915138744889 prime_29998970295617162007836669272302868820520680025311457263137886035306990645649479915385519862254481969915138744889 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979764585250725093 : Nat.Prime 682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979764585250725093 :=
  ECPP.compact_sound 682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979764585250725093 682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979762232390884581 49320874906952636827624209284171594911392858525363107712526837821579998763665032384721803088614116452644223373787235 524490499543230767657642313962905485898083758365924503669470040109742468149124157769144486415065375277123553845482003 4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661846427276491917 prime_4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661846427276491917 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169 : Nat.Prime 253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169 :=
  ECPP.compact_sound 253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169 31916591081322898310481653806092874003921030728846890458680066934505600639912232799517817970909094367327537314268732090 2040855453706667345921269044276299261383262356832927458226248821022921637221355852592658119724750657075284021423408979 94004506142718889341134048927061490524911125032045769684666583017373314089347997613724643358379374871187018584872832962 91496859401632344123901841280523749902588074077199944652587103287430504472529008680067297314905163802089237743189221 prime_91496859401632344123901841280523749902588074077199944652587103287430504472529008680067297314905163802089237743189221 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1079728920800333666943998310297046766686532023206985217197600909256394595406060928460664469874508435426868227489851905583871029 : Nat.Prime 1079728920800333666943998310297046766686532023206985217197600909256394595406060928460664469874508435426868227489851905583871029 :=
  ECPP.compact_sound 1079728920800333666943998310297046766686532023206985217197600909256394595406060928460664469874508435426868227489851905583871029 0 965428747191201594576360064271769328183542042882172152302257689246772133803850123159685294452220955532130362866578184035631351 86263164917958985040460657041266348583534701964330881767669280589446275724944937704939385545029027804948793958218341779310185 682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979764585250725093 prime_682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979764585250725093 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_158092828854664055180273288595383290531475332305943568516855527532795925127263894097143063259676559911547096441207449804440035510733 : Nat.Prime 158092828854664055180273288595383290531475332305943568516855527532795925127263894097143063259676559911547096441207449804440035510733 :=
  ECPP.compact_sound 158092828854664055180273288595383290531475332305943568516855527532795925127263894097143063259676559911547096441207449804440035510733 0 13697689856236005129578275304817741966616982804986772033848105246392556666476782849690882093755734402221295142283445736219169594882 26405457351835444459427174324343328190159339868107250876167872684736687369980690042297010083608602977931689057591964448776174635486 1079728920800333666943998310297046766686532023206985217197600909256394595406060928460664469874508435426868227489851905583871029 prime_1079728920800333666943998310297046766686532023206985217197600909256394595406060928460664469874508435426868227489851905583871029 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075301 : Nat.Prime 167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075301 :=
  ECPP.compact_sound 167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075301 167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075300 121523652741432312488458401575772483953477164857921572006328714119454709337036741435355165409821152741680572132971004578887629394789191855 102530264857974690528620543496297797147315016258913805334236032379078324720575213446796973430877818261358885009510305719884783553360076391 158092828854664055180273288595383290531475332305943568516855527532795925127263894097143063259676559911547096441207449804440035510733 prime_158092828854664055180273288595383290531475332305943568516855527532795925127263894097143063259676559911547096441207449804440035510733 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_245397377760563052682181805511770759835282495413643304125232660365709299267572776707985920801281374350324023051523616344733409846919781051957 : Nat.Prime 245397377760563052682181805511770759835282495413643304125232660365709299267572776707985920801281374350324023051523616344733409846919781051957 :=
  ECPP.compact_sound 245397377760563052682181805511770759835282495413643304125232660365709299267572776707985920801281374350324023051523616344733409846919781051957 220199391879366262969044304851931445647436763915346746454673610227122230589370548205966442051342936532024727153786903253425710917864589288970 113308864591721844459285850866442868933034039761738147654006344865927482736316363538969409088693582283120519047047769295782066461927758017714 167694171639455854110181993311715906161780524545894552420480014561705983604232578097470441369606000035190813931288527733294122159085767961826 167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075301 prime_167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_45319251532687502880187289296497288614100465405505404475935592018358096274147854199277916084272911480167257132740207311186184218927400358642175411 : Nat.Prime 45319251532687502880187289296497288614100465405505404475935592018358096274147854199277916084272911480167257132740207311186184218927400358642175411 :=
  ECPP.compact_sound 45319251532687502880187289296497288614100465405505404475935592018358096274147854199277916084272911480167257132740207311186184218927400358642175411 17087452100141636128513271023887896525776550775283480538067118725010563255404924351871207699990806014662861663143763998135035880862465887859709146 21914941556141591133781020533550968672016401386630389703690646654099376377461468622288382709783738824514203403661167417858523056288057820727471268 4024112991572710457879559732582662997198700523797466486211870234279716633009139280111449336021905238367239149099365967806801728177051261893489732 245397377760563052682181805511770759835282495413643304125232660365709299267572776707985920801281374350324023051523616344733409846919781051957 prime_245397377760563052682181805511770759835282495413643304125232660365709299267572776707985920801281374350324023051523616344733409846919781051957 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489 : Nat.Prime 1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489 :=
  ECPP.compact_sound 1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489 18715268032573090917591344762261161854660365866805789302719540378443378191575655988059812864000 578957263705277370045966923050452112739494653308790041105655852413944497736906674708707083612442064668811462912301367551058296404676742753585741522807 861751022720388523344666196172822873951368853749011247607327689676802271571228384890093034171656301443085183549593688502484201890740453499030880285940 45319251532687502880187289296497288614100465405505404475935592018358096274147854199277916084272911480167257132740207311186184218927400358642175411 prime_45319251532687502880187289296497288614100465405505404475935592018358096274147854199277916084272911480167257132740207311186184218927400358642175411 (by decide +kernel)

private theorem case_559_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 559 ∣ p - 1 → 4 * 559 ∣ q - 1 →
      p * q ∣ 2 ^ 559 - 2 ^ ((559 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(53, 1), (157, 1), (173, 1), (101653, 1), (500177, 1), (433869082773756151149258396486533289254338302525532881699681864965988739409, 1), (59421461573850504006982847948661818814805487210212023402297579182507736713009, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_53
    · exact prime_157
    · exact prime_173
    · exact prime_101653
    · exact prime_500177
    · exact prime_433869082773756151149258396486533289254338302525532881699681864965988739409
    · exact prime_59421461573850504006982847948661818814805487210212023402297579182507736713009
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

private theorem case_559_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 559 ∣ p - 1 → 4 * 559 ∣ q - 1 →
      p * q ∣ 2 ^ 559 + 2 ^ ((559 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1613, 1), (2237, 1), (830182081, 1), (1759217765581, 1), (56895628984182809549, 1), (14158756473293001559237, 1), (574834143264904905790070036016148694273021, 1), (154652766105719612924981569723791457696288381889353657181, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1613
    · exact prime_2237
    · exact prime_830182081
    · exact prime_1759217765581
    · exact prime_56895628984182809549
    · exact prime_14158756473293001559237
    · exact prime_574834143264904905790070036016148694273021
    · exact prime_154652766105719612924981569723791457696288381889353657181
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

private theorem case_571_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 571 ∣ p - 1 → 4 * 571 ∣ q - 1 →
      p * q ∣ 2 ^ 571 - 2 ^ ((571 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (2384497, 1), (5536417, 1), (94600997, 1), (1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_2384497
    · exact prime_5536417
    · exact prime_94600997
    · exact prime_1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_571_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 571 ∣ p - 1 → 4 * 571 ∣ q - 1 →
      p * q ∣ 2 ^ 571 + 2 ^ ((571 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(367032005101, 1), (386111803369, 1), (215346707765940143892464882933, 1), (253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_367032005101
    · exact prime_386111803369
    · exact prime_215346707765940143892464882933
    · exact prime_253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_577_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 577 ∣ p - 1 → 4 * 577 ∣ q - 1 →
      p * q ∣ 2 ^ 577 - 2 ^ ((577 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(2309, 1), (92936237, 1), (17473219453, 1), (13287439049014069, 1), (122931731283429211231592321, 1), (5994146517873302783552221009, 1), (31737398552447019976494669130549, 1), (424542904202198496973482037228766792037254377244621, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2309
    · exact prime_92936237
    · exact prime_17473219453
    · exact prime_13287439049014069
    · exact prime_122931731283429211231592321
    · exact prime_5994146517873302783552221009
    · exact prime_31737398552447019976494669130549
    · exact prime_424542904202198496973482037228766792037254377244621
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

private theorem case_577_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 577 ∣ p - 1 → 4 * 577 ∣ q - 1 →
      p * q ∣ 2 ^ 577 + 2 ^ ((577 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (307465524354077, 1), (34483237736454994688555469910052333, 1), (733682355979450871730022615216673064893, 1), (12718179682051759246113497917737977179875491520861650592182943455796655781774368662329, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_307465524354077
    · exact prime_34483237736454994688555469910052333
    · exact prime_733682355979450871730022615216673064893
    · exact prime_12718179682051759246113497917737977179875491520861650592182943455796655781774368662329
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def badPrimes : List ℕ := [5, 11, 191, 563, 569]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_block_559 : ∀ k : Fin 20,
    let m := k.val + 559
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [559, 571, 577] := by
  decide +kernel

private theorem valid_m_mem (m : ℕ) (hlo : 558 < m)
    (hhi : m ≤ 578) (hodd : m % 2 = 1) (h9 : ¬ 9 ∣ m)
    (hbad : ∀ r ∈ badPrimes, ¬ r ∣ m) :
    m ∈ [559, 571, 577] := by
  have hmEq : m - 559 + 559 = m := by omega
  have hmem := valid_block_559 ⟨m - 559, by omega⟩
  change (m - 559 + 559) % 2 = 1 → ¬ 9 ∣ m - 559 + 559 →
    (∀ r ∈ badPrimes, ¬ r ∣ m - 559 + 559) →
    m - 559 + 559 ∈ [559, 571, 577] at hmem
  rw [hmEq] at hmem
  specialize hmem hodd h9 hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  rcases hmem with rfl | rfl | rfl <;> decide +kernel

theorem window : Window 558 578 := by
  intro m p q n hm_odd hm9 hmr3 hm495 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := valid_m_mem m hm495 hm_le hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact case_559_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_559_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_571_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_571_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_577_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_577_M p q n hp hq hlt hmod8 h4p h4q hM

end Upper

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro m p q n hm hm9 hmr hlo hhi hp hq hpq hmod hmp hmq hbranch
  by_cases h558 : m ≤ 558
  · exact Lower.window m p q n hm hm9 hmr hlo h558 hp hq hpq hmod hmp hmq hbranch
  exact Upper.window m p q n hm hm9 hmr (by omega) hhi hp hq hpq hmod hmp hmq hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.window
