import OMAReductions.R_oeis_a084673_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/oeis-a051179.R2.H1.lean (via LTS Wiki)
-- The verifier in A051179 is based on the A231577 proof by @KoaOkano and the A038771 proof.
/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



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
  | .affine x y => Hex.ECPP.onCurve n a b x y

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
  letI : Fact p.Prime := ⟨prime⟩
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
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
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
  letI : Fact q.Prime := ⟨hq⟩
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
  letI : Fact p.Prime := ⟨hp⟩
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

end Hex.ECPP

-- Credit: @dchaplinsky
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380828

namespace DecimalWitnesses
open Hex.ECPP OMA.S_oeis_a084673 OMA.R_oeis_a084673_R1_H2_R1_H1_R1_H1_R1

/- A row has coefficient code c, coordinates x,y and next prime q.
The final q is supplied by the terminal Lucas proof. Odd c abbreviates
the coefficient n - c/2. All rows use the same compactCheck as above. -/
def coefficient (n c : ℕ) := if c%2 = 0 then c/2 else n-c/2

def rows (base : ℕ) : List ℕ → ℕ → Bool
  | [c,x,y], n => compactCheck n (coefficient n c) x y base
  | c::x::y::q::rest, n =>
    compactCheck n (coefficient n c) x y q && rows base rest q
  | _, _ => false

theorem certify {base : ℕ} (p : Nat.Prime base) :
    ∀ (r : List ℕ) (n : ℕ), rows base r n = true → Nat.Prime n
  | [], _, h => by contradiction
  | [_], _, h => by contradiction
  | [_,_], _, h => by contradiction
  | [c,x,y], n, h => compact_sound n (coefficient n c) x y base p h
  | c::x::y::q::rest, n, h => by
    change (compactCheck n (coefficient n c) x y q && rows base rest q) = true at h
    obtain ⟨step, tail⟩ := Bool.and_eq_true_iff.mp h
    exact compact_sound _ _ _ _ _ (certify p rest q tail) step

theorem z : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp
theorem cs {x : ℕ} {l : List ℕ} (h : x.Prime) (hl : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ x::l, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  exact hl _ hq
theorem p0:Nat.Prime 2:= by norm_num
theorem p1:Nat.Prime 3:= by norm_num
theorem p2:Nat.Prime 5:= by norm_num
theorem p3:Nat.Prime 7:= by norm_num
theorem p4:Nat.Prime 11:= by norm_num
theorem p5:Nat.Prime 13:= by norm_num
theorem p6:Nat.Prime 17:= by norm_num
theorem p7:Nat.Prime 19:= by norm_num
theorem p8:Nat.Prime 23:= by norm_num
theorem p9:Nat.Prime 29:= by norm_num
theorem p10:Nat.Prime 31:= by norm_num
theorem p11:Nat.Prime 37:= by norm_num
theorem p12:Nat.Prime 41:= by norm_num
theorem p13:Nat.Prime 43:= by norm_num
theorem p14:Nat.Prime 47:= by norm_num
theorem p15:Nat.Prime 53:= by norm_num
theorem p16:Nat.Prime 59:= by norm_num
theorem p17:Nat.Prime 61:= by norm_num
theorem p18:Nat.Prime 67:= by norm_num
theorem p19:Nat.Prime 71:= by norm_num
theorem p20:Nat.Prime 73:= by norm_num
theorem p21:Nat.Prime 79:= by norm_num
theorem p22:Nat.Prime 83:= by norm_num
theorem p23:Nat.Prime 89:= by norm_num
theorem p24:Nat.Prime 97:= by norm_num
theorem p25:Nat.Prime 101:= by norm_num
theorem p26:Nat.Prime 107:= by norm_num
theorem p27:Nat.Prime 109:= by norm_num
theorem p28:Nat.Prime 113:= by norm_num
theorem p29:Nat.Prime 127:= by norm_num
theorem p30:Nat.Prime 131:= by norm_num
theorem p31:Nat.Prime 137:= by norm_num
theorem p32:Nat.Prime 139:= by norm_num
theorem p33:Nat.Prime 149:= by norm_num
theorem p34:Nat.Prime 151:= by norm_num
theorem p35:Nat.Prime 157:= by norm_num
theorem p36:Nat.Prime 163:= by norm_num
theorem p37:Nat.Prime 167:= by norm_num
theorem p38:Nat.Prime 173:= by norm_num
theorem p39:Nat.Prime 179:= by norm_num
theorem p40:Nat.Prime 181:= by norm_num
theorem p41:Nat.Prime 191:= by norm_num
theorem p42:Nat.Prime 193:= by norm_num
theorem p43:Nat.Prime 197:= by norm_num
theorem p44:Nat.Prime 199:= by norm_num
theorem p45:Nat.Prime 211:= by norm_num
theorem p46:Nat.Prime 223:= by norm_num
theorem p47:Nat.Prime 233:= by norm_num
theorem p48:Nat.Prime 239:= by norm_num
theorem p49:Nat.Prime 241:= by norm_num
theorem p50:Nat.Prime 251:= by norm_num
theorem p51:Nat.Prime 257:= by norm_num
theorem p52:Nat.Prime 263:= by norm_num
theorem p53:Nat.Prime 269:= by norm_num
theorem p54:Nat.Prime 271:= by norm_num
theorem p55:Nat.Prime 277:= by norm_num
theorem p56:Nat.Prime 281:= by norm_num
theorem p57:Nat.Prime 307:= by norm_num
theorem p58:Nat.Prime 311:= by norm_num
theorem p59:Nat.Prime 317:= by norm_num
theorem p60:Nat.Prime 337:= by norm_num
theorem p61:Nat.Prime 349:= by norm_num
theorem p62:Nat.Prime 359:= by norm_num
theorem p63:Nat.Prime 367:= by norm_num
theorem p64:Nat.Prime 373:= by norm_num
theorem p65:Nat.Prime 379:= by norm_num
theorem p66:Nat.Prime 397:= by norm_num
theorem p67:Nat.Prime 401:= by norm_num
theorem p68:Nat.Prime 409:= by norm_num
theorem p69:Nat.Prime 419:= by norm_num
theorem p70:Nat.Prime 431:= by norm_num
theorem p71:Nat.Prime 433:= by norm_num
theorem p72:Nat.Prime 439:= by norm_num
theorem p73:Nat.Prime 449:= by norm_num
theorem p74:Nat.Prime 491:= by norm_num
theorem p75:Nat.Prime 499:= by norm_num
theorem p76:Nat.Prime 503:= by norm_num
theorem p77:Nat.Prime 557:= by norm_num
theorem p78:Nat.Prime 563:= by norm_num
theorem p79:Nat.Prime 571:= by norm_num
theorem p80:Nat.Prime 593:= by norm_num
theorem p81:Nat.Prime 601:= by norm_num
theorem p82:Nat.Prime 607:= by norm_num
theorem p83:Nat.Prime 613:= by norm_num
theorem p84:Nat.Prime 641:= by norm_num
theorem p85:Nat.Prime 653:= by norm_num
theorem p86:Nat.Prime 677:= by norm_num
theorem p87:Nat.Prime 683:= by norm_num
theorem p88:Nat.Prime 709:= by norm_num
theorem p89:Nat.Prime 743:= by norm_num
theorem p90:Nat.Prime 769:= by norm_num
theorem p91:Nat.Prime 797:= by norm_num
theorem p92:Nat.Prime 821:= by norm_num
theorem p93:Nat.Prime 839:= by norm_num
theorem p94:Nat.Prime 863:= by norm_num
theorem p95:Nat.Prime 887:= by norm_num
theorem p96:Nat.Prime 919:= by norm_num
theorem p97:Nat.Prime 937:= by norm_num
theorem p98:Nat.Prime 953:= by norm_num
theorem p99:Nat.Prime 971:= by norm_num
theorem p100:Nat.Prime 997:= by norm_num
theorem p101:Nat.Prime 1033:= lower_lucas _ 11 5 _ (cs p0 (cs p1 (cs p13 z))) (by decide +kernel)
theorem p102:Nat.Prime 1051:= lower_lucas _ 11 7 _ (cs p0 (cs p1 (cs p2 (cs p3 z)))) (by decide +kernel)
theorem p103:Nat.Prime 1061:= lower_lucas _ 11 2 _ (cs p0 (cs p2 (cs p15 z))) (by decide +kernel)
theorem p104:Nat.Prime 1069:= lower_lucas _ 11 6 _ (cs p0 (cs p1 (cs p23 z))) (by decide +kernel)
theorem p105:Nat.Prime 1091:= lower_lucas _ 11 2 _ (cs p0 (cs p2 (cs p27 z))) (by decide +kernel)
theorem p106:Nat.Prime 1093:= lower_lucas _ 11 5 _ (cs p0 (cs p1 (cs p3 (cs p5 z)))) (by decide +kernel)
theorem p107:Nat.Prime 1097:= lower_lucas _ 11 3 _ (cs p0 (cs p31 z)) (by decide +kernel)
theorem p108:Nat.Prime 1109:= lower_lucas _ 11 2 _ (cs p0 (cs p55 z)) (by decide +kernel)
theorem p109:Nat.Prime 1129:= lower_lucas _ 11 11 _ (cs p0 (cs p1 (cs p14 z))) (by decide +kernel)
theorem p110:Nat.Prime 1187:= lower_lucas _ 11 2 _ (cs p0 (cs p80 z)) (by decide +kernel)
theorem p111:Nat.Prime 1223:= lower_lucas _ 11 5 _ (cs p0 (cs p5 (cs p14 z))) (by decide +kernel)
theorem p112:Nat.Prime 1229:= lower_lucas _ 11 2 _ (cs p0 (cs p57 z)) (by decide +kernel)
theorem p113:Nat.Prime 1249:= lower_lucas _ 11 7 _ (cs p0 (cs p1 (cs p5 z))) (by decide +kernel)
theorem p114:Nat.Prime 1283:= lower_lucas _ 11 2 _ (cs p0 (cs p84 z)) (by decide +kernel)
theorem p115:Nat.Prime 1289:= lower_lucas _ 11 6 _ (cs p0 (cs p3 (cs p8 z))) (by decide +kernel)
theorem p116:Nat.Prime 1361:= lower_lucas _ 11 3 _ (cs p0 (cs p2 (cs p6 z))) (by decide +kernel)
theorem p117:Nat.Prime 1427:= lower_lucas _ 11 2 _ (cs p0 (cs p8 (cs p10 z))) (by decide +kernel)
theorem p118:Nat.Prime 1447:= lower_lucas _ 11 3 _ (cs p0 (cs p1 (cs p49 z))) (by decide +kernel)
theorem p119:Nat.Prime 1453:= lower_lucas _ 11 2 _ (cs p0 (cs p1 (cs p4 z))) (by decide +kernel)
theorem p120:Nat.Prime 1483:= lower_lucas _ 11 2 _ (cs p0 (cs p1 (cs p5 (cs p7 z)))) (by decide +kernel)
theorem p121:Nat.Prime 1487:= lower_lucas _ 11 5 _ (cs p0 (cs p89 z)) (by decide +kernel)
theorem p122:Nat.Prime 1549:= lower_lucas _ 11 2 _ (cs p0 (cs p1 (cs p13 z))) (by decide +kernel)
theorem p123:Nat.Prime 1559:= lower_lucas _ 11 19 _ (cs p0 (cs p7 (cs p12 z))) (by decide +kernel)
theorem p124:Nat.Prime 1607:= lower_lucas _ 11 5 _ (cs p0 (cs p4 (cs p20 z))) (by decide +kernel)
theorem p125:Nat.Prime 1663:= lower_lucas _ 11 3 _ (cs p0 (cs p1 (cs p55 z))) (by decide +kernel)
theorem p126:Nat.Prime 1721:= lower_lucas _ 11 3 _ (cs p0 (cs p2 (cs p13 z))) (by decide +kernel)
theorem p127:Nat.Prime 1723:= lower_lucas _ 11 3 _ (cs p0 (cs p1 (cs p3 (cs p12 z)))) (by decide +kernel)
theorem p128:Nat.Prime 1831:= lower_lucas _ 11 3 _ (cs p0 (cs p1 (cs p2 (cs p17 z)))) (by decide +kernel)
theorem p129:Nat.Prime 1877:= lower_lucas _ 11 2 _ (cs p0 (cs p3 (cs p18 z))) (by decide +kernel)
theorem p130:Nat.Prime 1907:= lower_lucas _ 11 2 _ (cs p0 (cs p98 z)) (by decide +kernel)
theorem p131:Nat.Prime 1913:= lower_lucas _ 11 3 _ (cs p0 (cs p48 z)) (by decide +kernel)
theorem p132:Nat.Prime 1997:= lower_lucas _ 11 2 _ (cs p0 (cs p75 z)) (by decide +kernel)
theorem p133:Nat.Prime 2111:= lower_lucas _ 12 7 _ (cs p0 (cs p2 (cs p45 z))) (by decide +kernel)
theorem p134:Nat.Prime 2239:= lower_lucas _ 12 3 _ (cs p0 (cs p1 (cs p64 z))) (by decide +kernel)
theorem p135:Nat.Prime 2341:= lower_lucas _ 12 7 _ (cs p0 (cs p1 (cs p2 (cs p5 z)))) (by decide +kernel)
theorem p136:Nat.Prime 2441:= lower_lucas _ 12 6 _ (cs p0 (cs p2 (cs p17 z))) (by decide +kernel)
theorem p137:Nat.Prime 2447:= lower_lucas _ 12 5 _ (cs p0 (cs p111 z)) (by decide +kernel)
theorem p138:Nat.Prime 2467:= lower_lucas _ 12 2 _ (cs p0 (cs p1 (cs p31 z))) (by decide +kernel)
theorem p139:Nat.Prime 2579:= lower_lucas _ 12 2 _ (cs p0 (cs p115 z)) (by decide +kernel)
theorem p140:Nat.Prime 2593:= lower_lucas _ 12 7 _ (cs p0 (cs p1 z)) (by decide +kernel)
theorem p141:Nat.Prime 2927:= lower_lucas _ 12 5 _ (cs p0 (cs p3 (cs p4 (cs p7 z)))) (by decide +kernel)
theorem p142:Nat.Prime 3119:= lower_lucas _ 12 7 _ (cs p0 (cs p123 z)) (by decide +kernel)
theorem p143:Nat.Prime 3511:= lower_lucas _ 12 7 _ (cs p0 (cs p1 (cs p2 (cs p5 z)))) (by decide +kernel)
theorem p144:Nat.Prime 3559:= lower_lucas _ 12 3 _ (cs p0 (cs p1 (cs p80 z))) (by decide +kernel)
theorem p145:Nat.Prime 3571:= lower_lucas _ 12 2 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p6 z))))) (by decide +kernel)
theorem p146:Nat.Prime 3643:= lower_lucas _ 12 2 _ (cs p0 (cs p1 (cs p82 z))) (by decide +kernel)
theorem p147:Nat.Prime 3659:= lower_lucas _ 12 2 _ (cs p0 (cs p10 (cs p16 z))) (by decide +kernel)
theorem p148:Nat.Prime 3767:= lower_lucas _ 12 5 _ (cs p0 (cs p3 (cs p53 z))) (by decide +kernel)
theorem p149:Nat.Prime 3889:= lower_lucas _ 12 11 _ (cs p0 (cs p1 z)) (by decide +kernel)
theorem p150:Nat.Prime 3943:= lower_lucas _ 12 3 _ (cs p0 (cs p1 (cs p20 z))) (by decide +kernel)
theorem p151:Nat.Prime 4133:= lower_lucas _ 13 2 _ (cs p0 (cs p101 z)) (by decide +kernel)
theorem p152:Nat.Prime 4391:= lower_lucas _ 13 14 _ (cs p0 (cs p2 (cs p72 z))) (by decide +kernel)
theorem p153:Nat.Prime 4397:= lower_lucas _ 13 2 _ (cs p0 (cs p3 (cs p35 z))) (by decide +kernel)
theorem p154:Nat.Prime 4409:= lower_lucas _ 13 3 _ (cs p0 (cs p7 (cs p9 z))) (by decide +kernel)
theorem p155:Nat.Prime 4481:= lower_lucas _ 13 3 _ (cs p0 (cs p2 (cs p3 z))) (by decide +kernel)
theorem p156:Nat.Prime 4517:= lower_lucas _ 13 2 _ (cs p0 (cs p109 z)) (by decide +kernel)
theorem p157:Nat.Prime 4861:= lower_lucas _ 13 11 _ (cs p0 (cs p1 (cs p2 z))) (by decide +kernel)
theorem p158:Nat.Prime 5197:= lower_lucas _ 13 7 _ (cs p0 (cs p1 (cs p71 z))) (by decide +kernel)
theorem p159:Nat.Prime 5323:= lower_lucas _ 13 5 _ (cs p0 (cs p1 (cs p95 z))) (by decide +kernel)
theorem p160:Nat.Prime 5527:= lower_lucas _ 13 5 _ (cs p0 (cs p1 (cs p57 z))) (by decide +kernel)
theorem p161:Nat.Prime 6581:= lower_lucas _ 13 14 _ (cs p0 (cs p2 (cs p3 (cs p14 z)))) (by decide +kernel)
theorem p162:Nat.Prime 6977:= lower_lucas _ 13 3 _ (cs p0 (cs p27 z)) (by decide +kernel)
theorem p163:Nat.Prime 7219:= lower_lucas _ 13 2 _ (cs p0 (cs p1 (cs p67 z))) (by decide +kernel)
theorem p164:Nat.Prime 7333:= lower_lucas _ 13 6 _ (cs p0 (cs p1 (cs p5 (cs p14 z)))) (by decide +kernel)
theorem p165:Nat.Prime 7349:= lower_lucas _ 13 2 _ (cs p0 (cs p4 (cs p37 z))) (by decide +kernel)
theorem p166:Nat.Prime 7477:= lower_lucas _ 13 2 _ (cs p0 (cs p1 (cs p3 (cs p23 z)))) (by decide +kernel)
theorem p167:Nat.Prime 7853:= lower_lucas _ 13 2 _ (cs p0 (cs p5 (cs p34 z))) (by decide +kernel)
theorem p168:Nat.Prime 8123:= lower_lucas _ 13 2 _ (cs p0 (cs p10 (cs p30 z))) (by decide +kernel)
theorem p169:Nat.Prime 8209:= lower_lucas _ 14 7 _ (cs p0 (cs p1 (cs p7 z))) (by decide +kernel)
theorem p170:Nat.Prime 8923:= lower_lucas _ 14 2 _ (cs p0 (cs p1 (cs p121 z))) (by decide +kernel)
theorem p171:Nat.Prime 8963:= lower_lucas _ 14 2 _ (cs p0 (cs p155 z)) (by decide +kernel)
theorem p172:Nat.Prime 11261:= lower_lucas _ 14 2 _ (cs p0 (cs p2 (cs p78 z))) (by decide +kernel)
theorem p173:Nat.Prime 11489:= lower_lucas _ 14 3 _ (cs p0 (cs p62 z)) (by decide +kernel)
theorem p174:Nat.Prime 12799:= lower_lucas _ 14 13 _ (cs p0 (cs p1 (cs p21 z))) (by decide +kernel)
theorem p175:Nat.Prime 14249:= lower_lucas _ 14 3 _ (cs p0 (cs p5 (cs p31 z))) (by decide +kernel)
theorem p176:Nat.Prime 14683:= lower_lucas _ 14 3 _ (cs p0 (cs p1 (cs p137 z))) (by decide +kernel)
theorem p177:Nat.Prime 14699:= lower_lucas _ 14 2 _ (cs p0 (cs p165 z)) (by decide +kernel)
theorem p178:Nat.Prime 14843:= lower_lucas _ 14 2 _ (cs p0 (cs p12 (cs p40 z))) (by decide +kernel)
theorem p179:Nat.Prime 14947:= lower_lucas _ 14 2 _ (cs p0 (cs p1 (cs p14 (cs p15 z)))) (by decide +kernel)
theorem p180:Nat.Prime 15017:= lower_lucas _ 14 3 _ (cs p0 (cs p129 z)) (by decide +kernel)
theorem p181:Nat.Prime 15731:= lower_lucas _ 14 2 _ (cs p0 (cs p2 (cs p4 (cs p5 z)))) (by decide +kernel)
theorem p182:Nat.Prime 16381:= lower_lucas _ 14 2 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p5 z))))) (by decide +kernel)
theorem p183:Nat.Prime 19421:= lower_lucas _ 15 3 _ (cs p0 (cs p2 (cs p99 z))) (by decide +kernel)
theorem p184:Nat.Prime 19979:= lower_lucas _ 15 2 _ (cs p0 (cs p3 (cs p117 z))) (by decide +kernel)
theorem p185:Nat.Prime 20399:= lower_lucas _ 15 7 _ (cs p0 (cs p3 (cs p10 (cs p14 z)))) (by decide +kernel)
theorem p186:Nat.Prime 21313:= lower_lucas _ 15 5 _ (cs p0 (cs p1 (cs p11 z))) (by decide +kernel)
theorem p187:Nat.Prime 22109:= lower_lucas _ 15 2 _ (cs p0 (cs p160 z)) (by decide +kernel)
theorem p188:Nat.Prime 24749:= lower_lucas _ 15 2 _ (cs p0 (cs p8 (cs p53 z))) (by decide +kernel)
theorem p189:Nat.Prime 27103:= lower_lucas _ 15 3 _ (cs p0 (cs p1 (cs p156 z))) (by decide +kernel)
theorem p190:Nat.Prime 27773:= lower_lucas _ 15 2 _ (cs p0 (cs p15 (cs p30 z))) (by decide +kernel)
theorem p191:Nat.Prime 28499:= lower_lucas _ 15 2 _ (cs p0 (cs p175 z)) (by decide +kernel)
theorem p192:Nat.Prime 29333:= lower_lucas _ 15 2 _ (cs p0 (cs p164 z)) (by decide +kernel)
theorem p193:Nat.Prime 29833:= lower_lucas _ 15 5 _ (cs p0 (cs p1 (cs p4 (cs p28 z)))) (by decide +kernel)
theorem p194:Nat.Prime 30137:= lower_lucas _ 15 3 _ (cs p0 (cs p148 z)) (by decide +kernel)
theorem p195:Nat.Prime 31223:= lower_lucas _ 15 5 _ (cs p0 (cs p18 (cs p47 z))) (by decide +kernel)
theorem p196:Nat.Prime 31511:= lower_lucas _ 15 7 _ (cs p0 (cs p2 (cs p8 (cs p31 z)))) (by decide +kernel)
theorem p197:Nat.Prime 35527:= lower_lucas _ 16 3 _ (cs p0 (cs p1 (cs p10 (cs p41 z)))) (by decide +kernel)
theorem p198:Nat.Prime 36107:= lower_lucas _ 16 2 _ (cs p0 (cs p3 (cs p139 z))) (by decide +kernel)
theorem p199:Nat.Prime 37223:= lower_lucas _ 16 5 _ (cs p0 (cs p11 (cs p76 z))) (by decide +kernel)
theorem p200:Nat.Prime 37831:= lower_lucas _ 16 3 _ (cs p0 (cs p1 (cs p2 (cs p5 (cs p24 z))))) (by decide +kernel)
theorem p201:Nat.Prime 40063:= lower_lucas _ 16 3 _ (cs p0 (cs p1 (cs p4 (cs p82 z)))) (by decide +kernel)
theorem p202:Nat.Prime 43721:= lower_lucas _ 16 3 _ (cs p0 (cs p2 (cs p106 z))) (by decide +kernel)
theorem p203:Nat.Prime 44563:= lower_lucas _ 16 3 _ (cs p0 (cs p1 (cs p3 (cs p103 z)))) (by decide +kernel)
theorem p204:Nat.Prime 45863:= lower_lucas _ 16 10 _ (cs p0 (cs p8 (cs p100 z))) (by decide +kernel)
theorem p205:Nat.Prime 46853:= lower_lucas _ 16 2 _ (cs p0 (cs p5 (cs p6 (cs p15 z)))) (by decide +kernel)
theorem p206:Nat.Prime 49499:= lower_lucas _ 16 2 _ (cs p0 (cs p188 z)) (by decide +kernel)
theorem p207:Nat.Prime 49597:= lower_lucas _ 16 5 _ (cs p0 (cs p1 (cs p151 z))) (by decide +kernel)
theorem p208:Nat.Prime 49739:= lower_lucas _ 16 2 _ (cs p0 (cs p5 (cs p131 z))) (by decide +kernel)
theorem p209:Nat.Prime 51197:= lower_lucas _ 16 2 _ (cs p0 (cs p174 z)) (by decide +kernel)
theorem p210:Nat.Prime 58733:= lower_lucas _ 16 2 _ (cs p0 (cs p176 z)) (by decide +kernel)
theorem p211:Nat.Prime 59473:= lower_lucas _ 16 10 _ (cs p0 (cs p1 (cs p3 (cs p16 z)))) (by decide +kernel)
theorem p212:Nat.Prime 67447:= lower_lucas _ 17 3 _ (cs p0 (cs p1 (cs p113 z))) (by decide +kernel)
theorem p213:Nat.Prime 69847:= lower_lucas _ 17 10 _ (cs p0 (cs p1 (cs p3 (cs p125 z)))) (by decide +kernel)
theorem p214:Nat.Prime 79273:= lower_lucas _ 17 5 _ (cs p0 (cs p1 (cs p63 z))) (by decide +kernel)
theorem p215:Nat.Prime 82241:= lower_lucas _ 17 3 _ (cs p0 (cs p2 (cs p51 z))) (by decide +kernel)
theorem p216:Nat.Prime 84437:= lower_lucas _ 17 2 _ (cs p0 (cs p4 (cs p7 (cs p25 z)))) (by decide +kernel)
theorem p217:Nat.Prime 95101:= lower_lucas _ 17 2 _ (cs p0 (cs p1 (cs p2 (cs p59 z)))) (by decide +kernel)
theorem p218:Nat.Prime 106213:= lower_lucas _ 17 2 _ (cs p0 (cs p1 (cs p15 (cs p37 z)))) (by decide +kernel)
theorem p219:Nat.Prime 108413:= lower_lucas _ 17 2 _ (cs p0 (cs p189 z)) (by decide +kernel)
theorem p220:Nat.Prime 109943:= lower_lucas _ 17 5 _ (cs p0 (cs p3 (cs p167 z))) (by decide +kernel)
theorem p221:Nat.Prime 110273:= lower_lucas _ 17 3 _ (cs p0 (cs p127 z)) (by decide +kernel)
theorem p222:Nat.Prime 113723:= lower_lucas _ 17 5 _ (cs p0 (cs p3 (cs p168 z))) (by decide +kernel)
theorem p223:Nat.Prime 118471:= lower_lucas _ 17 3 _ (cs p0 (cs p1 (cs p2 (cs p4 (cs p62 z))))) (by decide +kernel)
theorem p224:Nat.Prime 144779:= lower_lucas _ 18 2 _ (cs p0 (cs p41 (cs p65 z))) (by decide +kernel)
theorem p225:Nat.Prime 145679:= lower_lucas _ 18 7 _ (cs p0 (cs p5 (cs p70 z))) (by decide +kernel)
theorem p226:Nat.Prime 149759:= lower_lucas _ 18 11 _ (cs p0 (cs p3 (cs p7 (cs p78 z)))) (by decide +kernel)
theorem p227:Nat.Prime 190129:= lower_lucas _ 18 19 _ (cs p0 (cs p1 (cs p6 (cs p47 z)))) (by decide +kernel)
theorem p228:Nat.Prime 202201:= lower_lucas _ 18 7 _ (cs p0 (cs p1 (cs p2 (cs p60 z)))) (by decide +kernel)
theorem p229:Nat.Prime 213097:= lower_lucas _ 18 10 _ (cs p0 (cs p1 (cs p5 (cs p87 z)))) (by decide +kernel)
theorem p230:Nat.Prime 213847:= lower_lucas _ 18 6 _ (cs p0 (cs p1 (cs p9 (cs p112 z)))) (by decide +kernel)
theorem p231:Nat.Prime 259841:= lower_lucas _ 18 3 _ (cs p0 (cs p2 (cs p3 (cs p9 z)))) (by decide +kernel)
theorem p232:Nat.Prime 268759:= lower_lucas _ 19 3 _ (cs p0 (cs p1 (cs p3 (cs p21 z)))) (by decide +kernel)
theorem p233:Nat.Prime 282833:= lower_lucas _ 19 3 _ (cs p0 (cs p4 (cs p124 z))) (by decide +kernel)
theorem p234:Nat.Prime 291359:= lower_lucas _ 19 23 _ (cs p0 (cs p225 z)) (by decide +kernel)
theorem p235:Nat.Prime 374677:= lower_lucas _ 19 2 _ (cs p0 (cs p1 (cs p195 z))) (by decide +kernel)
theorem p236:Nat.Prime 492061:= lower_lucas _ 19 2 _ (cs p0 (cs p1 (cs p2 (cs p16 (cs p32 z))))) (by decide +kernel)
theorem p237:Nat.Prime 512497:= lower_lucas _ 19 5 _ (cs p0 (cs p1 (cs p144 z))) (by decide +kernel)
theorem p238:Nat.Prime 519683:= lower_lucas _ 19 2 _ (cs p0 (cs p231 z)) (by decide +kernel)
theorem p239:Nat.Prime 529603:= lower_lucas _ 20 7 _ (cs p0 (cs p1 (cs p17 (cs p118 z)))) (by decide +kernel)
theorem p240:Nat.Prime 565667:= lower_lucas _ 20 2 _ (cs p0 (cs p233 z)) (by decide +kernel)
theorem p241:Nat.Prime 698471:= lower_lucas _ 20 7 _ (cs p0 (cs p2 (cs p213 z))) (by decide +kernel)
theorem p242:Nat.Prime 709817:= lower_lucas _ 20 3 _ (cs p0 (cs p22 (cs p104 z))) (by decide +kernel)
theorem p243:Nat.Prime 713833:= lower_lucas _ 20 5 _ (cs p0 (cs p1 (cs p3 (cs p82 z)))) (by decide +kernel)
theorem p244:Nat.Prime 723113:= lower_lucas _ 20 3 _ (cs p0 (cs p5 (cs p6 (cs p68 z)))) (by decide +kernel)
theorem p245:Nat.Prime 729931:= lower_lucas _ 20 3 _ (cs p0 (cs p1 (cs p2 (cs p9 (cs p93 z))))) (by decide +kernel)
theorem p246:Nat.Prime 897557:= lower_lucas _ 20 2 _ (cs p0 (cs p4 (cs p185 z))) (by decide +kernel)
theorem p247:Nat.Prime 912367:= lower_lucas _ 20 3 _ (cs p0 (cs p1 (cs p3 (cs p5 (cs p77 z))))) (by decide +kernel)
theorem p248:Nat.Prime 920267:= lower_lucas _ 20 2 _ (cs p0 (cs p10 (cs p178 z))) (by decide +kernel)
theorem p249:Nat.Prime 945331:= lower_lucas _ 20 10 _ (cs p0 (cs p1 (cs p2 (cs p196 z)))) (by decide +kernel)
theorem p250:Nat.Prime 1111259:= lower_lucas _ 21 2 _ (cs p0 (cs p11 (cs p180 z))) (by decide +kernel)
theorem p251:Nat.Prime 1161137:= lower_lucas _ 21 3 _ (cs p0 (cs p10 (cs p135 z))) (by decide +kernel)
theorem p252:Nat.Prime 1198073:= lower_lucas _ 21 3 _ (cs p0 (cs p226 z)) (by decide +kernel)
theorem p253:Nat.Prime 1218179:= lower_lucas _ 21 2 _ (cs p0 (cs p5 (cs p205 z))) (by decide +kernel)
theorem p254:Nat.Prime 1278583:= lower_lucas _ 21 3 _ (cs p0 (cs p1 (cs p229 z))) (by decide +kernel)
theorem p255:Nat.Prime 1328297:= lower_lucas _ 21 3 _ (cs p0 (cs p8 (cs p163 z))) (by decide +kernel)
theorem p256:Nat.Prime 1575757:= lower_lucas _ 21 11 _ (cs p0 (cs p1 (cs p3 (cs p5 (cs p11 z))))) (by decide +kernel)
theorem p257:Nat.Prime 1580581:= lower_lucas _ 21 6 _ (cs p0 (cs p1 (cs p2 (cs p141 z)))) (by decide +kernel)
theorem p258:Nat.Prime 1711673:= lower_lucas _ 21 3 _ (cs p0 (cs p7 (cs p172 z))) (by decide +kernel)
theorem p259:Nat.Prime 1802599:= lower_lucas _ 21 6 _ (cs p0 (cs p1 (cs p3 (cs p37 (cs p51 z))))) (by decide +kernel)
theorem p260:Nat.Prime 2046049:= lower_lucas _ 21 13 _ (cs p0 (cs p1 (cs p186 z))) (by decide +kernel)
theorem p261:Nat.Prime 2200651:= lower_lucas _ 22 12 _ (cs p0 (cs p1 (cs p2 (cs p6 (cs p94 z))))) (by decide +kernel)
theorem p262:Nat.Prime 2464597:= lower_lucas _ 22 2 _ (cs p0 (cs p1 (cs p46 (cs p57 z)))) (by decide +kernel)
theorem p263:Nat.Prime 2674271:= lower_lucas _ 22 13 _ (cs p0 (cs p2 (cs p6 (cs p181 z)))) (by decide +kernel)
theorem p264:Nat.Prime 2924477:= lower_lucas _ 22 2 _ (cs p0 (cs p6 (cs p9 (cs p120 z)))) (by decide +kernel)
theorem p265:Nat.Prime 2950819:= lower_lucas _ 22 2 _ (cs p0 (cs p1 (cs p5 (cs p200 z)))) (by decide +kernel)
theorem p266:Nat.Prime 3302137:= lower_lucas _ 22 5 _ (cs p0 (cs p1 (cs p204 z))) (by decide +kernel)
theorem p267:Nat.Prime 4005527:= lower_lucas _ 22 5 _ (cs p0 (cs p3 (cs p46 (cs p114 z)))) (by decide +kernel)
theorem p268:Nat.Prime 4349743:= lower_lucas _ 23 3 _ (cs p0 (cs p1 (cs p44 (cs p146 z)))) (by decide +kernel)
theorem p269:Nat.Prime 5012587:= lower_lucas _ 23 2 _ (cs p0 (cs p1 (cs p6 (cs p182 z)))) (by decide +kernel)
theorem p270:Nat.Prime 5381669:= lower_lucas _ 23 2 _ (cs p0 (cs p94 (cs p123 z))) (by decide +kernel)
theorem p271:Nat.Prime 9836963:= lower_lucas _ 24 2 _ (cs p0 (cs p8 (cs p230 z))) (by decide +kernel)
theorem p272:Nat.Prime 12412333:= lower_lucas _ 24 2 _ (cs p0 (cs p1 (cs p56 (cs p68 z)))) (by decide +kernel)
theorem p273:Nat.Prime 12696029:= lower_lucas _ 24 2 _ (cs p0 (cs p7 (cs p23 (cs p129 z)))) (by decide +kernel)
theorem p274:Nat.Prime 12890659:= lower_lucas _ 24 3 _ (cs p0 (cs p1 (cs p4 (cs p6 (cs p173 z))))) (by decide +kernel)
theorem p275:Nat.Prime 13354057:= lower_lucas _ 24 5 _ (cs p0 (cs p1 (cs p10 (cs p42 z)))) (by decide +kernel)
theorem p276:Nat.Prime 18025991:= lower_lucas _ 25 7 _ (cs p0 (cs p2 (cs p259 z))) (by decide +kernel)
theorem p277:Nat.Prime 19622857:= lower_lucas _ 25 10 _ (cs p0 (cs p1 (cs p4 (cs p48 (cs p58 z))))) (by decide +kernel)
theorem p278:Nat.Prime 22006511:= lower_lucas _ 25 7 _ (cs p0 (cs p2 (cs p261 z))) (by decide +kernel)
theorem p279:Nat.Prime 23395817:= lower_lucas _ 25 3 _ (cs p0 (cs p264 z)) (by decide +kernel)
theorem p280:Nat.Prime 32598259:= lower_lucas _ 25 2 _ (cs p0 (cs p1 (cs p3 (cs p4 (cs p11 (cs p130 z)))))) (by decide +kernel)
theorem p281:Nat.Prime 33021371:= lower_lucas _ 25 2 _ (cs p0 (cs p2 (cs p266 z))) (by decide +kernel)
theorem p282:Nat.Prime 34215431:= lower_lucas _ 26 37 _ (cs p0 (cs p2 (cs p107 (cs p142 z)))) (by decide +kernel)
theorem p283:Nat.Prime 40491749:= lower_lucas _ 26 2 _ (cs p0 (cs p4 (cs p248 z))) (by decide +kernel)
theorem p284:Nat.Prime 50910031:= lower_lucas _ 26 3 _ (cs p0 (cs p1 (cs p2 (cs p240 z)))) (by decide +kernel)
theorem p285:Nat.Prime 51090029:= lower_lucas _ 26 3 _ (cs p0 (cs p4 (cs p251 z))) (by decide +kernel)
theorem p286:Nat.Prime 51379813:= lower_lucas _ 26 2 _ (cs p0 (cs p1 (cs p4 (cs p17 (cs p88 z))))) (by decide +kernel)
theorem p287:Nat.Prime 53419687:= lower_lucas _ 26 3 _ (cs p0 (cs p1 (cs p39 (cs p208 z)))) (by decide +kernel)
theorem p288:Nat.Prime 56881523:= lower_lucas _ 26 2 _ (cs p0 (cs p29 (cs p48 (cs p97 z)))) (by decide +kernel)
theorem p289:Nat.Prime 59021779:= lower_lucas _ 26 3 _ (cs p0 (cs p1 (cs p271 z))) (by decide +kernel)
theorem p290:Nat.Prime 85762499:= lower_lucas _ 27 2 _ (cs p0 (cs p14 (cs p247 z))) (by decide +kernel)
theorem p291:Nat.Prime 131802647:= lower_lucas _ 27 5 _ (cs p0 (cs p154 (cs p179 z))) (by decide +kernel)
theorem p292:Nat.Prime 154687909:= lower_lucas _ 28 2 _ (cs p0 (cs p1 (cs p274 z))) (by decide +kernel)
theorem p293:Nat.Prime 160916153:= lower_lucas _ 28 3 _ (cs p0 (cs p6 (cs p60 (cs p143 z)))) (by decide +kernel)
theorem p294:Nat.Prime 171524999:= lower_lucas _ 28 7 _ (cs p0 (cs p290 z)) (by decide +kernel)
theorem p295:Nat.Prime 224346461:= lower_lucas _ 28 2 _ (cs p0 (cs p2 (cs p5 (cs p92 (cs p102 z))))) (by decide +kernel)
theorem p296:Nat.Prime 308278879:= lower_lucas _ 29 6 _ (cs p0 (cs p1 (cs p286 z))) (by decide +kernel)
theorem p297:Nat.Prime 333636487:= lower_lucas _ 29 6 _ (cs p0 (cs p1 (cs p26 (cs p238 z)))) (by decide +kernel)
theorem p298:Nat.Prime 421124707:= lower_lucas _ 29 3 _ (cs p0 (cs p1 (cs p279 z))) (by decide +kernel)
theorem p299:Nat.Prime 634801451:= lower_lucas _ 30 2 _ (cs p0 (cs p2 (cs p273 z))) (by decide +kernel)
theorem p300:Nat.Prime 931617667:= lower_lucas _ 30 2 _ (cs p0 (cs p1 (cs p3 (cs p262 z)))) (by decide +kernel)
theorem p301:Nat.Prime 1009429427:= lower_lucas _ 30 2 _ (cs p0 (cs p31 (cs p93 (cs p152 z)))) (by decide +kernel)
theorem p302:Nat.Prime 1033119779:= lower_lucas _ 30 2 _ (cs p0 (cs p15 (cs p128 (cs p159 z)))) (by decide +kernel)
theorem p303:Nat.Prime 1398555307:= lower_lucas _ 31 2 _ (cs p0 (cs p1 (cs p7 (cs p13 (cs p217 z))))) (by decide +kernel)
theorem p304:Nat.Prime 1433954077:= lower_lucas _ 31 2 _ (cs p0 (cs p1 (cs p119 (cs p215 z)))) (by decide +kernel)
theorem p305:Nat.Prime 1439508877:= lower_lucas _ 31 2 _ (cs p0 (cs p1 (cs p5 (cs p242 z)))) (by decide +kernel)
theorem p306:Nat.Prime 2029500659:= lower_lucas _ 31 2 _ (cs p0 (cs p170 (cs p222 z))) (by decide +kernel)
theorem p307:Nat.Prime 2069883479:= lower_lucas _ 31 11 _ (cs p0 (cs p5 (cs p14 (cs p110 (cs p117 z))))) (by decide +kernel)
theorem p308:Nat.Prime 3296639977:= lower_lucas _ 32 5 _ (cs p0 (cs p1 (cs p3 (cs p277 z)))) (by decide +kernel)
theorem p309:Nat.Prime 3637750387:= lower_lucas _ 32 3 _ (cs p0 (cs p1 (cs p11 (cs p43 (cs p46 (cs p64 z)))))) (by decide +kernel)
theorem p310:Nat.Prime 4806161803:= lower_lucas _ 33 5 _ (cs p0 (cs p1 (cs p5 (cs p23 (cs p140 z))))) (by decide +kernel)
theorem p311:Nat.Prime 5227680431:= lower_lucas _ 33 7 _ (cs p0 (cs p2 (cs p3 (cs p21 (cs p249 z))))) (by decide +kernel)
theorem p312:Nat.Prime 15743745397:= lower_lucas _ 34 6 _ (cs p0 (cs p1 (cs p62 (cs p253 z)))) (by decide +kernel)
theorem p313:Nat.Prime 16418767517:= lower_lucas _ 34 2 _ (cs p0 (cs p199 (cs p221 z))) (by decide +kernel)
theorem p314:Nat.Prime 18170198929:= lower_lucas _ 35 43 _ (cs p0 (cs p1 (cs p3 (cs p276 z)))) (by decide +kernel)
theorem p315:Nat.Prime 18596156023:= lower_lucas _ 35 3 _ (cs p0 (cs p1 (cs p302 z))) (by decide +kernel)
theorem p316:Nat.Prime 21256012607:= lower_lucas _ 35 5 _ (cs p0 (cs p10 (cs p29 (cs p32 (cs p183 z))))) (by decide +kernel)
theorem p317:Nat.Prime 68117621479:= lower_lucas _ 36 3 _ (cs p0 (cs p1 (cs p46 (cs p284 z)))) (by decide +kernel)
theorem p318:Nat.Prime 73571347373:= lower_lucas _ 37 2 _ (cs p0 (cs p6 (cs p122 (cs p241 z)))) (by decide +kernel)
theorem p319:Nat.Prime 76176174121:= lower_lucas _ 37 13 _ (cs p0 (cs p1 (cs p2 (cs p299 z)))) (by decide +kernel)
theorem p320:Nat.Prime 87306009289:= lower_lucas _ 37 26 _ (cs p0 (cs p1 (cs p309 z))) (by decide +kernel)
theorem p321:Nat.Prime 150543726769:= lower_lucas _ 38 11 _ (cs p0 (cs p1 (cs p9 (cs p267 z)))) (by decide +kernel)
theorem p322:Nat.Prime 171576997729:= lower_lucas _ 38 13 _ (cs p0 (cs p1 (cs p198 (cs p206 z)))) (by decide +kernel)
theorem p323:Nat.Prime 181704763321:= lower_lucas _ 38 31 _ (cs p0 (cs p1 (cs p2 (cs p40 (cs p126 (cs p157 z)))))) (by decide +kernel)
theorem p324:Nat.Prime 222230410033:= lower_lucas _ 38 5 _ (cs p0 (cs p1 (cs p64 (cs p272 z)))) (by decide +kernel)
theorem p325:Nat.Prime 395596797241:= lower_lucas _ 39 22 _ (cs p0 (cs p1 (cs p2 (cs p308 z)))) (by decide +kernel)
theorem p326:Nat.Prime 568480016233:= lower_lucas _ 40 5 _ (cs p0 (cs p1 (cs p19 (cs p61 (cs p218 z))))) (by decide +kernel)
theorem p327:Nat.Prime 649183950277:= lower_lucas _ 40 2 _ (cs p0 (cs p1 (cs p220 (cs p236 z)))) (by decide +kernel)
theorem p328:Nat.Prime 1036549711201:= lower_lucas _ 40 17 _ (cs p0 (cs p1 (cs p2 (cs p124 (cs p232 z))))) (by decide +kernel)
theorem p329:Nat.Prime 1053871537883:= lower_lucas _ 40 2 _ (cs p0 (cs p9 (cs p314 z))) (by decide +kernel)
theorem p330:Nat.Prime 1145899233217:= lower_lucas _ 41 10 _ (cs p0 (cs p1 (cs p6 (cs p8 (cs p29 (cs p201 z)))))) (by decide +kernel)
theorem p331:Nat.Prime 1554166905661:= lower_lucas _ 41 6 _ (cs p0 (cs p1 (cs p2 (cs p18 (cs p53 (cs p79 (cs p93 z))))))) (by decide +kernel)
theorem p332:Nat.Prime 2053035333113:= lower_lucas _ 41 3 _ (cs p0 (cs p209 (cs p269 z))) (by decide +kernel)
theorem p333:Nat.Prime 2373580783447:= lower_lucas _ 42 3 _ (cs p0 (cs p1 (cs p325 z))) (by decide +kernel)
theorem p334:Nat.Prime 3197872424737:= lower_lucas _ 42 5 _ (cs p0 (cs p1 (cs p4 (cs p301 z)))) (by decide +kernel)
theorem p335:Nat.Prime 3763601528059:= lower_lucas _ 42 3 _ (cs p0 (cs p1 (cs p8 (cs p15 (cs p294 z))))) (by decide +kernel)
theorem p336:Nat.Prime 4432429439257:= lower_lucas _ 43 5 _ (cs p0 (cs p1 (cs p3 (cs p5 (cs p306 z))))) (by decide +kernel)
theorem p337:Nat.Prime 4433137539419:= lower_lucas _ 43 2 _ (cs p0 (cs p3 (cs p187 (cs p260 z)))) (by decide +kernel)
theorem p338:Nat.Prime 13769368172701:= lower_lucas _ 44 2 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p74 (cs p275 z)))))) (by decide +kernel)
theorem p339:Nat.Prime 14214752624329:= lower_lucas _ 44 7 _ (cs p0 (cs p1 (cs p68 (cs p96 (cs p256 z))))) (by decide +kernel)
theorem p340:Nat.Prime 14333804953693:= lower_lucas _ 44 2 _ (cs p0 (cs p1 (cs p3 (cs p6 (cs p304 z))))) (by decide +kernel)
theorem p341:Nat.Prime 15274279154881:= lower_lucas _ 44 7 _ (cs p0 (cs p1 (cs p2 (cs p49 (cs p278 z))))) (by decide +kernel)
theorem p342:Nat.Prime 24977636764849:= lower_lucas _ 45 11 _ (cs p0 (cs p1 (cs p252 (cs p224 z)))) (by decide +kernel)
theorem p343:Nat.Prime 28528682943151:= lower_lucas _ 45 3 _ (cs p0 (cs p1 (cs p2 (cs p5 (cs p11 (cs p291 z)))))) (by decide +kernel)
theorem p344:Nat.Prime 32049597563293:= lower_lucas _ 45 2 _ (cs p0 (cs p1 (cs p76 (cs p92 (cs p125 (cs p149 z)))))) (by decide +kernel)
theorem p345:Nat.Prime 42659909785237:= lower_lucas _ 46 2 _ (cs p0 (cs p1 (cs p15 (cs p33 (cs p52 (cs p258 z)))))) (by decide +kernel)
theorem p346:Nat.Prime 58454400488779:= lower_lucas _ 46 2 _ (cs p0 (cs p1 (cs p3 (cs p83 (cs p171 (cs p216 z)))))) (by decide +kernel)
theorem p347:Nat.Prime 71159017259347:= lower_lucas _ 47 2 _ (cs p0 (cs p1 (cs p16 (cs p56 (cs p91 (cs p246 z)))))) (by decide +kernel)
theorem p348:Nat.Prime 82608754096963:= lower_lucas _ 47 2 _ (cs p0 (cs p1 (cs p7 (cs p17 (cs p36 (cs p254 z)))))) (by decide +kernel)
theorem p349:Nat.Prime 106088925217147:= lower_lucas _ 47 2 _ (cs p0 (cs p1 (cs p19 (cs p38 (cs p305 z))))) (by decide +kernel)
theorem p350:Nat.Prime 129668632043761:= lower_lucas _ 47 13 _ (cs p0 (cs p1 (cs p2 (cs p9 (cs p23 (cs p63 (cs p227 z))))))) (by decide +kernel)
theorem p351:Nat.Prime 139364906625691:= lower_lucas _ 47 2 _ (cs p0 (cs p1 (cs p2 (cs p14 (cs p136 (cs p283 z)))))) (by decide +kernel)
theorem p352:Nat.Prime 246543793732531:= lower_lucas _ 48 7 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p54 (cs p132 (cs p244 z))))))) (by decide +kernel)
theorem p353:Nat.Prime 263241614458189:= lower_lucas _ 48 2 _ (cs p0 (cs p1 (cs p14 (cs p37 (cs p300 z))))) (by decide +kernel)
theorem p354:Nat.Prime 307472384243951:= lower_lucas _ 49 11 _ (cs p0 (cs p2 (cs p153 (cs p303 z)))) (by decide +kernel)
theorem p355:Nat.Prime 347054104617601:= lower_lucas _ 49 7 _ (cs p0 (cs p1 (cs p2 (cs p108 (cs p280 z))))) (by decide +kernel)
theorem p356:Nat.Prime 351998605031939:= lower_lucas _ 49 6 _ (cs p0 (cs p7 (cs p11 (cs p78 (cs p166 (cs p211 z)))))) (by decide +kernel)
theorem p357:Nat.Prime 1003813415670029:= lower_lucas _ 50 2 _ (cs p0 (cs p21 (cs p24 (cs p84 (cs p285 z))))) (by decide +kernel)
theorem p358:Nat.Prime 1156959473059249:= lower_lucas _ 51 7 _ (cs p0 (cs p1 (cs p245 (cs p281 z)))) (by decide +kernel)
theorem p359:Nat.Prime 1204810105170901:= lower_lucas _ 51 2 _ (cs p0 (cs p1 (cs p2 (cs p15 (cs p92 (cs p133 (cs p202 z))))))) (by decide +kernel)
theorem p360:Nat.Prime 1465028126294951:= lower_lucas _ 51 21 _ (cs p0 (cs p2 (cs p3 (cs p9 (cs p228 (cs p243 z)))))) (by decide +kernel)
theorem p361:Nat.Prime 1612158782494231:= lower_lucas _ 51 3 _ (cs p0 (cs p1 (cs p2 (cs p105 (cs p313 z))))) (by decide +kernel)
theorem p362:Nat.Prime 1640429933596819:= lower_lucas _ 51 2 _ (cs p0 (cs p1 (cs p3 (cs p5 (cs p8 (cs p18 (cs p85 (cs p203 z)))))))) (by decide +kernel)
theorem p363:Nat.Prime 1793210147637877:= lower_lucas _ 51 6 _ (cs p0 (cs p1 (cs p4 (cs p11 (cs p66 (cs p296 z)))))) (by decide +kernel)
theorem p364:Nat.Prime 4180947198770731:= lower_lucas _ 52 2 _ (cs p0 (cs p1 (cs p2 (cs p351 z)))) (by decide +kernel)
theorem p365:Nat.Prime 4483169522154283:= lower_lucas _ 52 2 _ (cs p0 (cs p1 (cs p88 (cs p329 z)))) (by decide +kernel)
theorem p366:Nat.Prime 7247143198011781:= lower_lucas _ 53 6 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p31 (cs p214 (cs p239 z))))))) (by decide +kernel)
theorem p367:Nat.Prime 8521615068402967:= lower_lucas _ 53 5 _ (cs p0 (cs p1 (cs p8 (cs p193 (cs p307 z))))) (by decide +kernel)
theorem p368:Nat.Prime 22304363606180011:= lower_lucas _ 55 13 _ (cs p0 (cs p1 (cs p2 (cs p348 z)))) (by decide +kernel)
theorem p369:Nat.Prime 25433976650994031:= lower_lucas _ 55 14 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p11 (cs p21 (cs p38 (cs p282 z)))))))) (by decide +kernel)
theorem p370:Nat.Prime 30670752543001049:= lower_lucas _ 55 3 _ (cs p0 (cs p50 (cs p341 z))) (by decide +kernel)
theorem p371:Nat.Prime 39156510297925837:= lower_lucas _ 56 2 _ (cs p0 (cs p1 (cs p6 (cs p335 z)))) (by decide +kernel)
theorem p372:Nat.Prime 76015850482192399:= lower_lucas _ 57 3 _ (cs p0 (cs p1 (cs p8 (cs p147 (cs p321 z))))) (by decide +kernel)
theorem p373:Nat.Prime 78095850918063527:= lower_lucas _ 57 5 _ (cs p0 (cs p12 (cs p18 (cs p339 z)))) (by decide +kernel)
theorem p374:Nat.Prime 95931383884112713:= lower_lucas _ 57 11 _ (cs p0 (cs p1 (cs p5 (cs p354 z)))) (by decide +kernel)
theorem p375:Nat.Prime 121327025438489491:= lower_lucas _ 57 3 _ (cs p0 (cs p1 (cs p2 (cs p138 (cs p237 (cs p223 z)))))) (by decide +kernel)
theorem p376:Nat.Prime 162622713963228977:= lower_lucas _ 58 3 _ (cs p0 (cs p56 (cs p219 (cs p297 z)))) (by decide +kernel)
theorem p377:Nat.Prime 218578497459609121:= lower_lucas _ 58 22 _ (cs p0 (cs p1 (cs p2 (cs p162 (cs p210 (cs p250 z)))))) (by decide +kernel)
theorem p378:Nat.Prime 362555479858691113:= lower_lucas _ 59 10 _ (cs p0 (cs p1 (cs p3 (cs p192 (cs p318 z))))) (by decide +kernel)
theorem p379:Nat.Prime 534405864101881613:= lower_lucas _ 59 2 _ (cs p0 (cs p194 (cs p337 z))) (by decide +kernel)
theorem p380:Nat.Prime 802723984881335773:= lower_lucas _ 60 2 _ (cs p0 (cs p1 (cs p73 (cs p191 (cs p311 z))))) (by decide +kernel)
theorem p381:Nat.Prime 810686071918112233:= lower_lucas _ 60 5 _ (cs p0 (cs p1 (cs p69 (cs p90 (cs p197 (cs p265 z)))))) (by decide +kernel)
theorem p382:Nat.Prime 975736283779373863:= lower_lucas _ 60 3 _ (cs p0 (cs p1 (cs p376 z))) (by decide +kernel)
theorem p383:Nat.Prime 1063610419690134427:= lower_lucas _ 60 2 _ (cs p0 (cs p1 (cs p4 (cs p360 z)))) (by decide +kernel)
theorem p384:Nat.Prime 1138324413369812887:= lower_lucas _ 60 3 _ (cs p0 (cs p1 (cs p3 (cs p357 z)))) (by decide +kernel)
theorem p385:Nat.Prime 1186100655957862501:= lower_lucas _ 61 7 _ (cs p0 (cs p1 (cs p2 (cs p161 (cs p310 z))))) (by decide +kernel)
theorem p386:Nat.Prime 1311470984757654727:= lower_lucas _ 61 3 _ (cs p0 (cs p1 (cs p377 z))) (by decide +kernel)
theorem p387:Nat.Prime 1449192555056121643:= lower_lucas _ 61 2 _ (cs p0 (cs p1 (cs p5 (cs p234 (cs p316 z))))) (by decide +kernel)
theorem p388:Nat.Prime 1936025980052209483:= lower_lucas _ 61 2 _ (cs p0 (cs p1 (cs p13 (cs p28 (cs p145 (cs p315 z)))))) (by decide +kernel)
theorem p389:Nat.Prime 4350665758304293357:= lower_lucas _ 62 2 _ (cs p0 (cs p1 (cs p378 z))) (by decide +kernel)
theorem p390:Nat.Prime 4626047090110382743:= lower_lucas _ 63 5 _ (cs p0 (cs p1 (cs p5 (cs p137 (cs p149 (cs p150 (cs p257 z))))))) (by decide +kernel)
theorem p391:Nat.Prime 5779113097414374503:= lower_lucas _ 63 5 _ (cs p0 (cs p169 (cs p356 z))) (by decide +kernel)
theorem p392:Nat.Prime 6337288935899877271:= lower_lucas _ 63 6 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p177 (cs p332 z)))))) (by decide +kernel)
theorem p393:Nat.Prime 6412870369222579357:= lower_lucas _ 63 2 _ (cs p0 (cs p1 (cs p379 z))) (by decide +kernel)
theorem p394:Nat.Prime 6560051477117336269:= lower_lucas _ 63 2 _ (cs p0 (cs p1 (cs p3 (cs p373 z)))) (by decide +kernel)
theorem p395:Nat.Prime 6668415382354396651:= lower_lucas _ 63 3 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p40 (cs p190 (cs p298 z))))))) (by decide +kernel)
theorem p396:Nat.Prime 7755873361017441293:= lower_lucas _ 63 2 _ (cs p0 (cs p134 (cs p270 (cs p293 z)))) (by decide +kernel)
theorem p397:Nat.Prime 8342036161561694971:= lower_lucas _ 63 2 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p295 (cs p289 z)))))) (by decide +kernel)
theorem p398:Nat.Prime 10923715762327749637:= lower_lucas _ 64 5 _ (cs p0 (cs p1 (cs p81 (cs p184 (cs p235 (cs p212 z)))))) (by decide +kernel)
theorem p399:Nat.Prime 11745161051920138627:= lower_lucas _ 64 5 _ (cs p0 (cs p1 (cs p3 (cs p116 (cs p255 (cs p292 z)))))) (by decide +kernel)
theorem p400:Nat.Prime 775218815042566328897:= lower_lucas _ 70 3 _ (cs p0 (cs p3 (cs p4 (cs p86 (cs p268 (cs p287 z)))))) (by decide +kernel)
theorem p401:Nat.Prime 45558937132872020685262681:= lower_lucas _ 86 43 _ (cs p0 (cs p1 (cs p2 (cs p3 (cs p9 (cs p158 (cs p207 (cs p328 z)))))))) (by decide +kernel)
theorem p402:Nat.Prime 278103868118327452471312633:= lower_lucas _ 88 5 _ (cs p0 (cs p1 (cs p263 (cs p288 (cs p319 z))))) (by decide +kernel)
end DecimalWitnesses
open DecimalWitnesses OMA.S_oeis_a084673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 120000000 in
theorem OMA.solution : OMA.R_oeis_a084673_R1_H2_R1_H1_R1_H1_R1.H1 := by
  have w119 : Nat.Prime (repunit 119 + 8*10^1) :=
    certify p364 [
6782189569,8830481872878963821240302563504946131965013835738077538265010276742915045448028815046887030766230134184424575067262795,1141898001127351919610595885731502300619840124815414277266348954441675736637319493263599000759509790430325732844867409,
35812373246581440380814452154848404433428558433795993383305982960860585625991277460334170446150722994014164450103,103335751,29915394285310591018459411791661165946626618317407385084029030522773396268509420291846715799047383343493245764271,5292919561574583260122208624680093039832423049137654647797385379059270483549770593224158060093317597126655098896,
372515155156805905158855193293619647406914605106803693749860004640873207631053584730410108700349631759009,6782189569,354570418815335357709373409681114449151216218866589730510775132450506738480082616513036594775076043083426,147283798819729980152481770814527570729366085410900556730131788965776348985373329888844594689880770306533,
919524866043157668423826186740175424400641308823879736795233039564447279292542428510263083516494037,6782189568,454024592916983995239148113423971578081627133086594816277246429402039250910936569746215399277717982,100534418331713654949883278624240290801514549462844378325602645771334700904221304748011325745128262,
17970359305480668088892266978968709543246494752412430325523883746191945971702339593478680851,103335751,4008674027393688069481442139411136445240550573052482521496149171877772819833415750225831581,7326118064873748716576918722923210288129176329425828457775397162798119216999725365468396575,
435919835665647877180580898965862350651234590510974861363300736840129785594079268860469,386207043659835220619854478133776741818514291980152118906193276469840372230012888261625,105276567595320366748793053169042878257736830957494052442552481534034789223206377849923,216519722465049671909381395567301700052492839305620300320506616934879347226670295797666,
7500857520573471628821338339972853442274667578599515334789840329317446529990916149,3,167570707057110454842982686323994327755316128543413247579216773743223591611011485,3000881168476191521268518196425364060268825221794654822731881986877295205238060062,
71450418811681448914223836775807076298197420927480042300413380035438629,31101489312688507718855420719903116768285675306151021357320009743500242,21358386421687128007805028148769711231870063527473597052318699286104733,1048127215917846497087279928643605237876617471516917913439243925944985,
72484555971730122572972434498801477215191118102762576450817737713,4705719681025,28541072628354947077705049725789116497584292389460203904950407236,62815201205298062642265101760482060696848393451364173950395766576,
2899382238869204902918897379952037720076291737922230840986040957,0,2555914535091214932851528282928862220048520620566445177807023958,1635901348693731096905609612003424375724657904498238231446152696,
333683153934908548198139579920457369041775399885437,0,68521935298194074066185039111767771662114337225714,22030397245225151221469237364345368849858009336965,
67291964507106629415225308600528157272803,0,20449449838573073444178554349828588419803,26351448875202272265139550427443030463284,
3191394390296026951642707221104063,0,1710375617436036315555443255001587,1903018782907420057807870850409636,
6992614510220397300097927,0,1473530018765808650068332,1032561528976619425811659] _ (by decide +kernel)
  have w122 : Nat.Prime (repunit 122 - 10^117) :=
    certify (certify p333 [
0,228475719714988462156662471823462424100004120090666908183719591204160696437264256450199093936135,770549698588713921624094800986895759794326412965171906390324715361074197572971792509060470081627,
34669702001116472667146566653572339567620240843687913096533514401187944257439157031588637,20006740674020469887195955020809810766839100291372484091810271664418555709743565641466426,12966441983337979037320578453135092072668358984062861780606090400908048337488478905282124,9622072278026721966577982114268332930273046763855133711531475093068741944583139890455544,
693394040022329453342931333071446791352404823659390512496715311912744721336901415686069,573634489596410741522942358948455759919996225285073194231250315039905657654843924764807,253269239038946637293613047022439538680886379618901664233920789757042500771342025895996,136423359301508614447832470728911750517790788525724722716185109694742271564389774074531,
372993028521963127134443966149245180931901443578900108120539479880776059395948046107,103335751,83575864201568740628432232529033608115077951933922078743458843768634165272896257916,43083802530808893205049018449184071009121228019221804146452359811023247863309818014,
2802941479213982859913760717124903668178884018160935756975408387908451814498617,103335751,2099231579945658501998691798420928229104684912532988447770331323230139381042062,1238853680211664145193165311723739902276353605876536622868778820488416388753176,
69441618254236023682334771507405204344850384971632404624421347150174099927,130003423964114190336001,41851260307364950071786943409191316279209061078544300617249109683002210761,8903766151645347147268825686032104997875293887596926336407131586519288080,
3700236772027673102054818258207695051884431560015058703341615133353,0,1561032205489520204383585368374537819579111872394349420864764539622,2635877853086236707732213553445858350658461328193689732736006220891,
342107689721493445086429202866835355779456213713113290174057171,301056001,42308671047245095093151842068021738258175167939404101316204876,338812355540996590010736441420684149929155798773368906936481305,
1241963043254293202326817929162180740860156920517643769,0,945991659816022119350082267779406006193145501729997447,847354260185677187547976571375764082820492279064849581,
28718025348418588688729655506669178952175351611,0,11517009687049216653978866213318971951926921875,3942220259664137174595780141142473997297554575,
24960627247039927310845981672632678740353,0,20512212587935972912742732623914504594018,4440479517658149968557079404703611776004,
8320209082346642436849739844975210155939,0,8268312159060879547958835650951210211725,4452819560865015391686101668537513893869,
5972870841598451139204873640111099867,0,428993316222464115611998944393309369,2555936191849120978526531147668066545,
55719708279875364118996619047,0,6004544649036676668262249489,23868116179383846802829785153,
256772849216013345507186709,0,201143816241585129690912349,34325218468973714894558865,
3786707505139182029599,0,685016581372695496218,943219833775293452311] 958080191977171173968515800507244699932457654175140208148580467520443724615168489141318109581369 (by decide +kernel)) [
9136814360385310473597766641018776250165623659207015122851835482509712249974260650807006897281047953191964855877292141606,6317043318336005948992464937898033985102027897442798626883168126462917164583117684465452623538644692541183342195267697844,6965982307469986799608767794746787384888545151160387930229541103096983522837871993510133845938829926421252880647132571609,
15268993926007012803011474943882557195610209400751926126678729715469859047905676523773045061512701091006788943329,0,9458088935543507804885693695511669892426760915696516196828085037914198054895707086127573387491484926376056273354,6619468584655064945710364151190156021510681145301036396679052013384953679711188667277927298475847261631065060600,
3817248481501753200752868735970639298902552350187981531681775469953804013228130226142316940677526393291691607573,0,624145402696297281103565215365436620304235577055479845779177229188392838343370361712936408457351136267107664736,3013266938848109745474826627257594312947760321396273000338309354701975248016901711656026837468740093323556038624,
3911115247440320902410726163904343543957533145684407307075780278818117331692164361209455216471545731938197081,2083345304517949705198866578422970246208926846452950993809950364117831131076938887314916912050306463599025681,375647336293624947778364048149281189716375073955747814146951305499149214993603671566057385606874451466093329,205616519211962273892429008074321430225807856421142207387116109129898569155432164991273005668910074667976508,
2194003639627721988387901183161590362845328028061106449629464809739147948630028534531762708943861233,1005927921995609746036117757795948475992344997672611761956888150946195129679106817016809092326718600,1564708416517303804756839575861270521282943779673146478083187171499580661512969881595502207186717261,1088235538905202330244748666147613026981989554572813753117916938163886233909655903997313301137914809] _ (by decide +kernel)
  have w124 : Nat.Prime (repunit 124 + 7*10^1) :=
    certify (certify p334 [
0,221483599854063387282679780467158003826859033986431236391929846650333467472935589062227014778,29468207358245581387543073188648578364713041279804726972863129204326442431949133466392625592,
4370547832259983258429243851866113186710397474124750921718968052929650850901060954461389,0,4185134126450287687980738607453286345197254260214559702626328940182910553497804959972766,3519947263060372100153186005504145553456258355203104452969193442611652704222678577695288,
367612737173856780084888876429145696585953183259509683034036587281904792556186323893,365658094774268715032230324116385178837588271929047132338310350933854856948584579231,303093108703201633474386317709821802249620080087158792748825555150707717593314653346,336655029354883562831555761754620853053876558735185688241555734489108079271786119774,
6338150640928565173877394421192167182516451312542030437983942641519073448924744241,4053220635961093639837859781178957296501509238943498101634511836060419123642434025,2808554722602217341723448654133142832785713553481225635620121694576946674924575536,532956505647031639035751065279817043818721014432074034938292524924722838062294608,
2048809187250123809609706818227901704857914675325839779168701296634913,0,475569877222655213504528162275354061955282557756143368140002877779477,235652045034907706282431701620015399016005760882504463970427171108591,
32012643550783184525151669034810965382876958797067438129437603589959,12146124735578495906540799559421864755402329612154655889487424529285,19432408569167090850634962159505193470051857153201386936987326915179,15270441785218648137169010226993160604103288417601978480896068414159,
27607245032040373900373472529403880756055558488112916829487297,0,4327514685301129240401530878345830403282207350776442778202084,15168871458278137535720705427672217728569496677976898871543041,
1725452814502523368773342033088385600326179594032509159509919,0,1593348336430807043500813884152797484069058424009287712494543,1713374742872985587562528852302289588690978135370179621995382,
191716979389169263197038003676292969915400898802375543524313,0,121000439852390623094953044233517276594577815097351112074863,144346269319487921623265014482165919412591478415159251946888,
26042696202974955839375591281765026693447026641087,0,19404616279141167810015902216731266106759523256871,18132268487714033763199993814341565248535511334366,
11801936675116956963598159131588566139499,0,3376822252875731297672855378882921945196,7678041117039912119571187968787313911134,
126902544893730720037000007432343121591,0,41257479123716642189560158922077133303,115672380315055285672420269671895547094,
2652725405254852086756339191353,0,2502736704399915000242144438902,1382976006962344934239770172467,
757278789489470997277,0,680692154309211517873,652936021094389000470] 247709539488999071137994253792215697083185197651322644554010723235394668083226067429392454131 (by decide +kernel)) [
1027143645619159170811283080477980692934667486437222327005701950762002088574218796469989761825295283215603949846155136820208,84367240141656037749277435436051673762627930945939500856438020360978732440143379255629633540934373475888172029005734433024,611845363384495673992711934656794085042613201077669139783306970249906068269236985130465554467360803747444584389504799620285,
92592592592592592592592592592592592592592592592592592592592594469087586181762821395814145503239822922027355926504277227707,301056001,78135368474134376153872562824893237276694309931228171834635907514034086252862859699722698607718833194159482072934824218090,63605894332299563939851099993651997318517437718294830993738918500269883657447856213609817799752793620185760406466039214959,
371609461987545947677940112457828855242660656120854498643812347728542710722372646232106393412773060583033897951409,204398070100794813748358264719916308356831687289570120933228877503752566672116015029009342318253230633376456517734,124846276382958584247672796565701224861497603933229347960334916095276771831126263548232368572104209408086836479240,58593749453821718097706780312130845920347879151686568884499999726473199599822134181407852073563692246526747664231,
83852765420764075934449411501668405335811091507044603445345986217962281542363699869956321023260774311086477,5207216135680436841683403263965040537839560480599283250174526897336290351190054236658086577694221135673847,13182894243730206129067512139277943370801476510592886122743213046392810982718824352629939928998969763513811,37645307611187146474430356170334156610370666142079314509795496837298767695924966796719021147809135504899176,
11272765723065369729347842501576151942861591974709694502268075333797974099708147655019824100594371,0,4511810249042502074762089012775978859045709142951392525702574183108912838531232837858701122474097,2506715611714064420295704304730718082066731308878121747262938706658602318446869804023492925176530] _ (by decide +kernel)
  have w127 : Nat.Prime (repunit 127 + 3*10^7) :=
    certify p367 [
0,411870018500238175417804934910213485234885634595796113576683271193212974550154438511518383140597687713376889206788577437231182,1056137282608530326328461491160634393142790395209141047333501272318622417224046761659580864783628343807851895463747312666312776,
4241513473803776558766805406572394788197903928871515649700188625586670819534751912052911457507824546713104751189020802461,3934350187617019631341585111161897493102179323819503576283867642013373551460044159659023557946439487288985933288264325108,747113139455154827547659874623149651540100647001225659868451860651834805011593199575889616972217931896543664098104272951,1899303643205580667278516738329780870285720758880791771396869332527156116750485960388935707133731127302035214309538569677,
935077926323583897435362743953349821031283934936401157341312251617652004628528993296386280456871910441982153429938709,444500415937146239829348775247854882563829479859877372894813008510545345148550026708498771067020102069881681900360083,191390151802784052029483632160588954870091407853226842679056949042124487274864004772637022835344003483627220281572295,789209703812504846610131921318444539493158085355324076613369512221117198764580309568658363791648190516112513824124750,
33392639207889972345804684023363445634667309360064582026733944115502767537441476799057980989760038405541227,0,3606642327459407073298819643920671829595065745242997844760593152890259910799727968072181118161537893044665,18086080815569793629603174276003904281753827192184033938782129791879856425469604302759711036555477436842452,
13070610636925636235102358404440386300024624101907705021178452523265499756457201979204796691396343839,0,9177179061856841773004014879592898298131530662191904452050972404259982723715579465727277609065782519,5845503800127442897512464366322557700984544136730026059533253860934750007452114173391065908466957320,
6130599896870789799712929851034032526788871488511164596145570861377596344830265950151746876849,0,3537092025015432124639010735975854097410378883246491228464226293459357877991132320491240056484,145500193193505039982405902430283457594220564977286896996255981634691865700820068922961106865,
1164780760858150387496405274218045481432755120635156092977853527488918511322108142539283,0,573128220987354485690597530595999883673736633160675742894598973105806918325344017203161,964047163293071020700883278593451294435195299125190055200061764961749999339544536301646,
787724346859469109680163527281409395059263535856628004748341043065161519893531,301056001,298261491657032398394697965122420576492880077898388157385482639580123438442644,723508088188861176102687257385647609630234136765334871040145037812402938500104,
1615282048234549788119433400096325339559858716201107422237850067689,0,197505251116338072511873891557620280061102573508307249794885677227,911680674172444800461163781474949966153296483774274285172920701383,
14475951079788994486941649487561374854224454285877,0,11385686315031842229483141333605295971674479545279,2590698798286627850653213435350935579055972552111,
53922263738292669964405086573145809219289,0,10842909066922462824090566189293496517578,6951379849844310108072720415992778707807,
380884953403540767279852544628218267,0,312108294072499355688679592060707486,358901446521874052606576966121665257,
778656160099244538049639,0,392785361836365826104469,31736956086774392531292] _ (by decide +kernel)
  have w129 : Nat.Prime (repunit 129 - 10^109) :=
    certify (certify p398 [
5742989802354306180566319789683733383235979645767550860971224929616469104541654892322303328132568564503569,9229562074766822499712370594974475957044372171517216989503037356610221154122918079719044663496556823947387,2243386104728382552613446347979975756092469284414826136164420884977828684304217572727116027198441571529822,
339522299136967817864383229526206674308066678652517771890838316811502994040755330222197026764335019769,73834116732975324217178745660960532587006781449912509281797790521162730245747595722897535593407469287,159565741305973602341489868421362991401121768954570773746992540275488704293388173461167478886623601325,106914227029142070164858128546855734634395532558850762817600548910116788169218122398103580744993609927,
29486092059154843419527541804548987487749164369099063428089176996674782689530169868204842189,21628857003793939318856149058262258072999726181088814871652391868765495725029313537782800096,361596996257253009261216811079658141062162688868202852656534246535350746551401027469821134,26081501317117445247264981680035247298203978407924491074390985720671484716554069328485626056,
68423049392615279737520343540251700912310272847834967871194258821270339131569717851037,4696555911118848000,44731210944259896644793650090612442962623421172941708519983952305985875085852783171067,59229096334533259862882785977575691081193937951087760732607248367592602716234631411157,
6220277217510479976138213049113790992028208110734376126084108679469039755646421755317,4696555911118848000,3224639033356091406678994344676227672695062194452288346390071667692675181229511857801,2340019953472009978128515234513846377197630606075661077223765569433847222660461977024,
1555069304377619994034553262278447748007051663638314662787617465027624386712614459143,6782189569,1500057052745803570452018651904316796256013674837567657967185768934625766505255977753,222254672264214350872961367449418980911349420275013093255933953096132317458016783606,
63657695307153192988621608806365276174844453242481267056578317800723,301056001,31308348098427293709554238819926399670265176274008424562400134440998,3461852316105143660605743622296737882186105859177032499411995033800,
2942642013645498447843191103834661995029218025717813552683,1487153042582897063150603711284852921124291391622762172898,512400063388989729123844573569382724528219263711240273745,74136807375547741432836125218672484027836898464672773830,
76224576830781898396498576521091285768381502782319,4705719681025,70016120003408660921625223457356450055364764728225,39778501250645993084141758149477063100832789178303,
657469059596019025872373673945406007843,0,132901948768998857047610849541823170933,189991541696166681721921350099146305130,
4472578636707612420900592440972948883,0,27336519979736236355825211697178210,2752140820315368538550608498836689149,
44785350883751513701089484303687,0,25443730694014835831932848635929,2213511537093010215422454584791] 14632053003606765078683459659661402835980441583208905667256605744209240023515917297513637576831815976144157 (by decide +kernel)) [
130003423964114190336001,17836014703479000488201528207972789309233206774602579375809909991189878910851966908987115366786601737381130949901675814022556024,73843509952898633931687679723664913489345388957297570897467098007227851653326474829575130158988706688944190369091264277115419933,
642260757867694283821451509312780989081567116249197174052665382023301828823472783622944783887046191031912080650584398467180701,130003423964114190336001,561920032784853671675399587190646080166351664951003418684754529329372897458176520488848641500251975519683572471549937139858388,575828473754407915955381408199195449022404678302005132052503561236550183006615315371395758068487897509006322221374022641038419,
3456301900428854005876952155970468134953566976195254199751731524470647899477177476870108662170264012729879789350687729,109494315457122397305706317559840700666753270025488312316688867280791155384835586552058553661839580676146598861979067,1708152831193226926248768186252529916143461574940135177645832353589288779792090247501377047295619267328283695042749059,495239076085054519314581499428368897814582833582734424423201475849110110128045309519670708922572744597926558959163520,
16451373209969223035036803666824382341800577728781934579858516415993214051677604110977033310999727075991840415099,5153387887115694284850123748538844446253919422903506078010234324547191661775294679644504796920759041959048067367,12244724569817172525774616351542651508657838947091768018131220813034069074710031377356152445265520718115785189480,16410395914874119235540449247211725287266586745701397330711511520691050468579128727220680366156507072887871754448] _ (by decide +kernel)
  have w131 : Nat.Prime (repunit 131 + 6*10^0) :=
    certify (certify p394 [
103335751,295834224642370530740312455324658927147016343356294878004822577232203009345601459884544377080879424292234,332068435299762274660726110581779626505164962899435797063058189406360165489596010853162888640917456426310,
13417555408629157364099202759982754829718088371495383753477593616404554318279207984194144617921245369021,8276244905031724122303026065105614664791537673421734182633203551687629557368814708863038078784563382618,12602137808830388522148550110126588709067447949751990092019448844335374179956508405570985421217576184009,6036554453748339925802755721270665724957172626841532389205368497605114540838782518367249879917486764969,
112085703617378599292438289504316794447472920535765208788211984801560217842816441559088518850723493,0,15556595370299819593718317911939381512750836806069731046372289283626724912541526624532682190956596,29218620263542748586268991625009344654650500186177756227088254289470374095013124350306130938712850,
326780477018596499394863817796841966319163033632004725346793334254645151202268448119475717681427,0,234926268921844273643300343674692692526786311542929442128998322709019807669905574894050060797698,247559941032461816413190254450297280929262986436394865409595675236730912119639800170180551073922,
55115614271984567278607491616940793779585601894225539085838894697899811001902336069602683291,0,11224880247531055181760664243789188918060649711580747774434567929910186890231548013057430333,37588338252747249090922779992966350284517412742386478633576469793639469870352748223423546269,
3218664678664499438925458608562576696756123393873186864965212014924336859056449,0,3122565998321188790548338057114349615362223673390263196665537937483504441515951,2749551777698243778647549991716566404732477907368884938619702879589371316735965,
3926362422809434204875026653540901395908516284886084961447454796758401,0,994480777738910037314594961438170393142195443632674092659035822479896,3554242016169566224798128805743665755062854477558310684716259803528116,
64366597095236626309426666451490188142330612161556514222249949414833,0,24462535256396494190041874050189392428149277150952755250309235609499,27327900466616487063456636978710891456013000208457330608173395446209,
43257121703788055315474910249657392287169935220360729206023578143,0,22320450214834535141885421664062107374919321458567191148487290999,36299109759456482172109563525960795823783038841355362278917017389,
91806522185480308494419104178806754149575331256820762493693,0,9925068681860063804241232452936709552998923486004533822597,77920582280128727498646723602863180121353124245752335469237,
3318627898549750885425791793601925594136068062704073021,0,1372733842481844799641327679206700208275626125302301886,2869903079195479428937598028303502856377351999914762487,
2690932476030647414844704910871919383,0,1961204132585738764305776160681177187,1616154494004571955357411051996766692,
139600149202668988227623708953471,0,70271123641664894294946133734695,83764599715854161783206101530241,
121837677827546632774850347,0,51108069710852894175601003,55451653525014776952618910] 429361773076133035651174488319448154550978827887852303731540369551695961351319048151908207613191233434087 (by decide +kernel)) [
1045128116727524312089021635842381637214651137501458609718305362876225499668045213306692072957451860076889826588249034908440389137,3676508356618359482140946403621416675899179233205122976647201246688457444473613924410662615722619022561500473288071358881539930405,5814965415878969646473059138738977410737622318284442599008445818464106223567284945371734185796475749412749783788999493574729643850,
31785627556359096220180313508001713881037838882468192122504351451823344014393827395827708929562109406446003620523812465222649,0,25134220687899285805697245049217492462521614384318622043043246725141066645165049293579983384271465007842369936662176633649269,12105030359296186199082969271502523044016408772991281705778970878265673109768253366060843869324632397908914679851878140299331,
859071015036732330275143608324370645433455104931572760067685169911962562194390257254957542744959946835628967507969361927853,0,494775577773417260192793350267960458333277664308293783257711545029472292843776393021594163674360620862118271904151142801061,320267165062799824522375339989621307734162643441424814254801430516687179356085381189810631541281582275124711329345663015048,
41023399791639956557716613739762697360844998086603923407081090487456622394174226610063405210485159697568731656637231161,21376887916235892379485390576198280867899587584072741953428484021348651525710414443292374368931975711900197333740231302,30019357413379698810396782030416167282858073840330191600494010545631068125906151483308614030402308072300139755312478853,9290521289852271119115770443960566831389077396197587527052593166842247601686762379237403768872112439889191293191018124,
211424606851057124883208736840309382471374790513224680023269454459088729302679766051283736731917261288796795637,103335751,102928197420957472611909996959762073310492464053596435054133289767573416831659365505857582430390874860176156056,170737538004498774071684950982154018301690273328374845280552608980731583832334803490039757222845477120262568386] _ (by decide +kernel)
  have w132 : Nat.Prime (repunit 132 + 4*10^10) :=
    certify (certify p390 [
30077271914821375318536728528809822732218992325105754462780896287490529652778393685766283211001357641,14001548721462835878277945699549183096501078968366773666411584081285419640809043211007353126046664352,39243896553461427514054002194403652781098437740127250853589312111453580362197638320914038503997209259,
3944613515760675505436868962937059893614530833999466904342957058763743145911751357661169877668483,301056001,1004720272069148820342492632074017482143041841601262689224969529129348606161958711570458979677581,2132065810064416610040746546105201512174777087847946151459781800760038942596030820580785392332215,
1610385994258905496899856948911724401358739354641983948809645563115190279263298206179,0,1144465806489548195938179554517288607542880422902672789231962085162494697119373358765,34511849224514355546874780741239971085664720088651675445056867556789184107531608473,
3120903089649041660658637497890938762323133661390675001604188747930945661238972761,0,1911291667848849096593014483231799766945842993910596670813844757819367111652730882,2457094570410428263155899137744133946702561227542918395393017316019529125326460599,
4602159531912842384844638270015687233677073904083779022240962184720163413,0,3206628285437149837411426648390829868601387553036763857144740389493910791,1984671272743293277820586203044357427341053090074746374308511001990137247,
657451361701834626406376895716526747176473175087542994252899344444212191,0,96048972514108291594227947954141893491767241245804799252031974779657637,597594361640103831109987840247041719810516006082058711482750070365836012,
12620966015930174046041175146212983691766196709502010925052529973429,8987270021916231359020982778108391101954391980111426734590229160397,3949753958644763173404490658226540703460744154507904599812487250882,4026250611149942983860220850842617476648416599009877737673305354939,
1402329557325574894004575016245887755451076125775042246594814175319,103335751,715561759723120660399561515975670772734732810730666340399161463117,383838100672769814932038835871322543381559398245839421530538557061,
4223578889856079361746665952599467383240208213494679140651033,0,666326144897512572659218112867781107143796137222964172151580,2063714566413655246075932352435237126520017859601754606841128,
1953375639230505843596722732939689714154407401322037,0,1782503422128770623090934326868390920926435291841304,775670224520628922407244905695374512853116058508166,
7131086137872204858269894749554219730544540623,0,3246027023425615139129526522297452800761113853,2966410831405759638448751583400501348197434125,
647306225853089451498777830389,0,133455840475281318493296961329,449204497753808900318100653948] 54794626347431543446023546764158698982199447815087050968068953542620884846646507328415057576265256473 (by decide +kernel)) [
103335751,101979763797958494949071278334792466938372968941331454855940773091565546070912508320259482004695605474245530377666306981666154971923,53617275351681989456878640800701215747833607945272049538867061986308985043232979080765369293662343308632613703350217038356581301263,
17317816569686893876420060958714325297866444998614574674425048489933270165148473525284781484856808321713813005841098031537796791,0,7455775392487526162919670052936194497588361054025352035872740721672976786387827348457353878514181152221510527630399410972060021,7598135359347379277370564025973481149453748893581428524724604617185598861320644817247185017981344290452904374424871304165792288,
234798749521217173876295636405368041893085918414970642041665064494983717079013749177398891563384275587459682076804781678231,17843656211317964235523274220206959205376199812418356002716886850928741823401702396438117774425745930090802137017086350095,84885855419112035990565873138798333000863932261059854033076575341477454052643256692504531612249788220295640134984708830195,111776687347939672130043098671186909895792149253841872783684878914560950541088429762420221485675863311586997545370082792512,
109589252694863086892047093528317397964398895630174339985889556424969767987778294107844510660668768269,37839428064397302156211662533829328583449909595575008625527013858511620894784181349679108759375204023,29985641029903262001474399193493958677578683940352936953174410747357678061709648862109677655166465027,3219654023348051622991574631344583854585058896510773173448317528770178015600946240533033820460843854] _ (by decide +kernel)
  have w133 : Nat.Prime (repunit 133 + 4*10^8) :=
    certify p346 [
237086502652823064424761179783985587949340657638403074466797356663790072871015064781385077023508391900803558897722906167194680109933,1080813952508020677821171867196257585501596815536033222930892160910395941694616959430103228685808431183554674086951107566352824938364,472409901953123465707007349954010784825372144277028970065112624763581122111462582013899739677944943593889084434215903383057221114879,
36356311076424923467617599493942051779307864518078660384259224523362158814062338707174742128045794231679060878268389,2567593205333508896652932512210828364308407189572253861897201174372521304122293442818062046470466134861650620873417,15405747016287744133150815352412641839312558430883130384344527244473752842291926720629307535732648303573605541450762,34385363424778110188508514980755642599710034893564347722103136563860867139408709801883926942281638046956090604025694,
1473281025082301895349386520591092996049887737166443884558101583129228400266283660789144813729357129447183,6782189569,1079525878667592069347153456467099032218638833986524776932510053344097882262192074732697714137571876121601,1026880617609437949844872552059965588116082821738051439198534658190237197533034651447876863349994649159144,
3216068598738925770245331850231593529905888970020615247251442909653657632811511855455697334547294533,6782189568,1894584309332833002971515846227365732780129519474216942520570628635922323603030960379072165737795545,2449177239620716048068274297097497593673417033067502443359156954783146321260599206532147764342561693,
422638943357490460575956590627623944337232080627606288211437527478419744619178505191852511,6782189569,322909498997605326476468938694258790489660160997742621057925454779658005780256512568282144,35513896456412230258401035578215598705181811290612287266994888873060149992176683687571983,
8164339432293526998254781185909632286127614510260858042827821931013522314199751,130003423964114190336001,6324154846032350324900362690041006235657944386345026615734546547097727864495695,6823758001265249311167676824987782877959330814350312049619885499099314123960911,
493224154672477919304946607014416256033865659918860593316859061871028888277,259671414145871440911871070777775162655992182379302511799707883176704844758,55993710473168983415882233778308038267470078854270054969276208225885898219,294877748002134163340691924630008126953405668396630250051939059031068174100,
246612077336238959652473303507208128002650146413496542208915102808418823593,4705719681025,194772100998484163542724202017030049497723347063669607306226708801992172167,100375711241620961790431790997201990513078953577433664324948817332001322125,
1442175890855198594458908207644491976463223257466086458463594927034816003,103335751,583955810218553717710743008426815304127188297086643186766486957533888171,1254148066070131315556960608188244726451091643041241808426060190383063729,
2767291923256037286368743039934146370565642571769820324733853,130003423964114190336001,2449943068114756663683498030156108543988415275515011981435212,984610460023342867090144956575351440629997355218303791510222,
34875957883412195721487006899417381133957731308476949,3,32298967844409374047307126636012144911537880742904643,25100754860605621586071201580582925152685401077094796,
38072527273276489805561991933909214789793607961,0,4939250368095794640036816888640780693499645895,26525287820993991625371027045353932018200944147,
28533242535136908655152517203478249,0,23532517195627526407826658953180643,22439581695110282541883460256594972,
173382532537775502349,0,108695216291780472500,32622222706892911756] _ (by decide +kernel)
  have w134 : Nat.Prime (repunit 134 - 10^80) :=
    certify (certify p358 [
3,15719786560745048419790922922869248792126775677746798256176936907780117043322851343570023424271277064255,21745428750647354189309719588630899321387363368451296426407079557204195481745279457672891842888746057546,
183790571080571697023139835366570615847635790805215556519541803621916814041626107602344191288967301,85589026344034850049110041489556474313040339929714057281455691136245088457229921916132535301419691,175653602563035349144024589058924734339011175847801797218685288292314463389274037294213077642761450,149401821593945696402294616810541765061092665352135669937134154436136500523464086789069909007670264,
91895285540285848511569917683285307923817895402620714743349481288904381823775224342377669970666677,3,2194043407459935579630721673924612643466530580810568933162581728723678720711025186091973015303213,89030402938946763221041034051743884350247264781274222003258659485808672769360733172247406870285961,
1404785589375024053969310168773779515368713153482574958905985206138916631546541769044438961,244316182698970578488106663415929923408258406524749758468805108799976129844690824906937911,790243957865258710772593375550396389034812404787210853536317135007023341434862980366173840,1157998361055606079451925354975092716936146016349135466452236596234859501167294541725898527,
258399845005412335549714184320328505828902737751809072466628313256526208620364397521,181377699028464680686290532377179650816122760610599294305989605253961949373830857197,116722690351811440536596238725406785405534920867477725832332924420649772586671581200,105385017363597119769561568241866072871761679786432294977511382042570977293847481194,
247390947827106113499008314332530881597801541461209984150977610683748827656901,2,201437934159050752585739256393124951035690020258654055486859044750646101369530,30303240935857093472932301766332218273697982027743309404139912430744485923798,
21365669262806148554612986927301460553058603901335552799204362772663989,103335751,9991928088781491621896828186016683119477807434088084073256168066737099,11679887742863738516635528838172352117381139056455579240760371475058484,
2838095259088945969169273354447993518801511585658283500053549081,1342293599263386077078454476226773304483419138050256018141577878,1216205282513608597551898626310775728862496006098495481370430182,2775786543356221878961615556709843490911167901211428273730063172,
539695426337269409494379284463199703750966749284333005669,0,509138799645811669498240754875142043913470181492570078975,85441777168469509411744067174851071287042119676508336423,
3671397458076662649621627785153757834828516314885370079,0,788356260928664873728108252067183785726933661663543225,2348462766661706243892777760627565830505094380886824662,
7423346480225053136028249342583753711414869961,0,3026414240729397260582459032624037925619835071,2026730464570877397406269749704959253472453815,
221838447773082714386581829692520180497,0,59370176546389520334519688935654494331,81570399386468762144023546644690744317,
20664888165270685606657,0,9001817966410075292773,4655922086329695434028] 40988238000104777583312553524111112463876343522215957554031942656691497010437325004875685637414996354709 (by decide +kernel)) [
10027951825974421230220887945044016323872717447434133387455100704896443215607105786532350719807600359475331229541241467526977536374225,4123669902968266920513566033319535987146995642179323929301787971353407670898795991341043403282178859203020688131675092774988454505238,6524041281600905616745506342328447202615750580975329109672019108828037786990692461010619327848743041338528405609000460769839588958424,
4017032216598377118984494255643930264320719852173214393026432071987409860926475842501377187831810068140855361747514821135013105667,103335751,1719092526165572558098571380454173945115954175742654378712809000153727801407702763617610264038302889695740511261631106955399609297,2540460421313797362978319147838864287332527073731465686150444937163947826384389588281423344651428145655843671782408940436916648434,
7072239817954889293986785661344947648451971570727490128567662098438962811031882256859839327911043817741633229295317690396616371,0,4897813667721211439458726528142074419845193560316748648102020759099331164134002531050150702042638442515664892565213502979179897,89274499534326825026917090182809576894165532423219114824518373955905842313248552736900929217275091445109147547535124335199710,
27980695953786284733693092378234883551297226082193117992633915709490627991838610946807924906843054827684473970819169,17205764230616651253187608270611305330828080045029267044333010884060172614467709690359243397739139443954623208385716,13306198136123653381149171443359169146178591119425932111692963750849279905491401629045497538217558275380371362947012,1842204109533801298956424491015319265417510066914918567140862615475161286139472567720685956004577839519138628101036,
966150890983953756213290023764196110331039193473744621823420273428849722084700579521427365092181781399240362581,614586329352393308826646174633418286649081359417385880075284227166816106957181744892717632798543652699390721537,272018614644584504595443663669497000060159288486290121711396913595469474451576744474033174018365648474178558939,727117472006176022402137491337069949245304622466661002783794562352569977987405458678415929703941781662631000780] _ (by decide +kernel)
  have w136 : Nat.Prime (repunit 136 + 6*10^0) :=
    certify (certify p387 [
130003423964114190336000,895870272549243712053629307674030635322683653268641604127600429342961453609553459369404228353488185303667278226694135552386,528313294947144822689318859419800726457868301966261933383642637483156599210841496090973030948190494834521266031675439863403,
23772354167590223722764639003425083681785450736935779826116645868288698433727939996308570615201380528222117557453,0,7294901760861038057237727398739019707278686125378561080281551742752606601053157441893608358288427023726584898411,2211613269071403857589271746031989083061468960343034740941958081156377776522898668848137881315253726405035392163,
1002672156885158535693814121364253392457946380570069586496575019895088335292534976833490237519629139861208519,849348237614195743848562853156226780218370818490844779306616056352264800078037812572540108492898714179395701,18229394281300673876993239195088204243461581919230426508682088012459877493606165257882283360237849634038312,741919192116811672821938909215660676892710901135524450958364781076653558065645257555766974824801786266653961,
13251290630998844073874846316235209902174640929480474548820224992006551095735247744694512859382839661881,4696555911118848001,2537347671266347197593620259279638422240925777738150039029792342236180627064853519996187928290554599245,1319910103341614612177443425776212569980401386938210340324314303772913078780926051474080382649546918665,
163218159312491612929497193121058017507287331187034317226809912650870913181330027752205483966729,102264268911240189796589855825210374287476901583937903445968903686707220087940056359707104133240,86219727071386455164112298251427076724377743687451732651553620583252986098193620975827998195067,129570008292649382590162245199906752002639422369467052205294007086868655085474018353144127404286,
1469218572432838913439827044694795677003671730294149294280734958217325449267659724434769,2,831735687065942706338765201365150058698181358353469448452525862469371962011892980735959,247817907986017942895380207259282407679941665993250647444614970347086088289324922958083,
56447988040407261279272066013488741409748026054084450025649570253826219693489,0,26830701309955130862055573053902723650101139388512272738238169603475372334966,46150836758698812893690104065849568545443666780433300125644694850812527408854,
8815649684483704461600546817356538526079299839696869184676582011,0,4064641808150393198874495394397780343851613030207291002012562822,3342221372003507920524950993117545829354140600506809369719422593,
81626385967441707977782840901450543788051948768374467991358141,0,28645990773365362330827257377941369673851292509329477037426055,56091681881408926877863618034019175577199633596937215912409010,
664709983448222377669241375418840274232013508375210671037,0,177848927400404053503285763575415466556805436337004475983,626632118215078342342524649322584765443577983630407667976,
10810257079230115316290329914370888721,0,216274642700708295866435440645500965,7091839695620187310517246762733916214,
386080609972504118639204425133661823,0,321174137950003728258106162686393933,210204009541988337486881200943017095,
274399864941367531929927599283247,0,16774849230319016547033705959570,243910913491019278290329170191385,
8106532442670998714684893,0,419701013944810001130567,3110414978113944006433265] 1296256158951456861575290113062553288032949468687190561131111268425116968904953934095281227619549611693102784076712668013629 (by decide +kernel)) [
606252195439409890309954926548873013918224883951039127353551650289386388833319635671543034630294560335612048235521700720162208831250249,455765023902218409454008780011669086203891382485851226479944119736274501540577388740003145216396755133455418049863275628456544189648696,1085075696666712783455331540835364789895336455565811237917881614385513900997805983415938266010344969212708289487732413420743853498475254,
1876876876876876876876876876876876876876876876876876876876876876876764674159204102128759925909034447277613329925261979321155290252859,1801117010134893724236260598299733699480678175620701568805121297861492263756335726550222742205326476077956277967640441827234462942013,1108153586401706552066881237507235193877060485894287997726092206754145684212432467296413030897808058986256445107117466948841424127317,1855311402518652410897826634779280614450732542400800548879241803941609225306262143520916535199028433013947000813374915167427032906172,
32359946153049601325463394428911670290980635808222015118566842704804564320615415464921129032961973884518367286666876160313992617521,6097370841175263954428036045500938363187945628955579315291791505999629611067307090714304183658027234313344503756936213546149848994,17466091639415653992745649640401005704468682286138297983154774442424336514024455262666340742866886829686231162836824315555778908527,7688894183228648466348240931899034303799149325140527730026824999941772349951318005486828163097119252955930305778570973763248748702,
73212547857578283541772385585773009708100985991452522892685164490354840434140315795838399121904026158825127719298788239818711857,71564321173065459588357769281667847339019286892440656097279319821472350350902613394818710202556944533177179285001520483751316480,33087390162973063985638612308771090998880893481080475862761668106170913517698815496985500333898862703270241856577746362026630617,7305459489712388927242915098394852396369526782494064407674131643543426231151277115111952182888838390241689267448778471630594137,
7321254785757828354177238558577300970810098599145252289268516448607126920436296476247765569677448563495485336734476655891845601,2,1528623548769507989518657497517272975810645076682079796131445841582427502324402745602209276192442735817427234265251266390552388,6936925107106347083873391726268449866290168502069014874031268561300803248518894697820060893846043678457903633528096202853632599] _ (by decide +kernel)
  have w137 : Nat.Prime (repunit 137 - 10^101) :=
    certify (certify p392 [
13665762284408995934991027743503184728949711425401520678954381123828066132210705319258238824306677411126971956,2359760219813218274808472710912082251301044689888533920060645004711732730277072198447121857901567606892964441,644830639791976384913932439007038118428095180130138124510885132693552396717374788751534283631227160350739191,
11458737524220860013428108756653383557297836076290308804585674773485589428744190172917129003787983952753117,2171553010858322941682776815331172582093023788994268011106671908477837186213251552807184236738394144178388,5973888237890012633457408739557796957861325713752976306640369443863942539713503858435773124291273294701107,7592264254830648117970912053716131729672244761388267851173341773291299333798773793170964780980837450349881,
25869969439912333705957871356912002023339920478625103673231200552534264061195161155166036456909807,0,22326913238088124613603289740503028297126733581968316494626090160601684938094116815732594917023139,23233646388454083611323296230936476842373018752912780172310110879911506425341990539219779140749640,
25384629837428959018881417455336747856935095617294687593319661870375487217258860065784851,0,4864590394784575617648675848978992119991878217155894631794165643363511017788224034691202,13132055254304244671762141880156668777017115450460453073739483362930784450631057547228909,
81540821811073727488420374682323323519369744747995962059677013326969,0,1412112875138875528851791754276300783836458774581155335585880917906,54873821823398319278873072161273302844180969031600561765152020346297,
27180273937024575829473458227441108579158371290944329996341323482857,0,22164017963372474907741328767755918872448919679739673524802628184207,437643549374317491775333551504261327895250732795247272349045809849,
7884267787529921910100489308113296722078327814014132818707,4696555911118848001,3414248933285911459998813909206295221612817790816944845274,3070593614129992887951084186590561168988943125621978526138,
183355064826277253723267193215689081159602544124114338691,301056001,181430625812638105386313327791659737388430411254511954757,109159764678814311464970243812740632774628955590327124674,
30559177471046208953877865531928662022087665215261871321,4705719681025,22031367222397975695978175422005806371804411847986895637,28850293684895164083747662300853307691436119893776754717,
377273795938842085850344018857921386511270834791974777,0,260731504046657554790546058681441558049645138307140834,151405664713793480703953278991573840048287827162353760,
66682290449001487659268539954769389819456347383,0,35331278222720668969415505974189481923865680949,48653183188044207185484517310050409642031486140,
331513640102593913952878103345967231,0,41909839422420193932402492649725995,81380789241826546646516213983954751,
180098710830246768060217807,0,134063383493603130503564675,161893208940510166634369539] 22825805148247953146748792643253540046137289463970295146576008010092851967234910386932946531978382996650521679 (by decide +kernel)) [
130003423964114190336001,6306669535902622421238083622278538265991168487904949045887025713883305463290915349486577893496885847742868409083015776219369136287967988,5864865791123711239355489668684138452980903213009053713767555251064227083351017158928320098171778511513158369850877122413370933410262988,
2777777777777777777777777777777777752777777777777777777777777777777765882268807770491674801499223631273866245071231436802687651761813631,103335751,1885238730027375436845633043681720810128377034699493275883562471785650163182183162815180273434538721603186562316204128227602388983509914,2285736522383682761576334048431610119583720223158910031809281493019352940200727187320144282541827734862157933386153233092832841114439658,
2588497891546152846406797833114750338114192378348931989269068780392486301898585808578157046879147668577905064059560269659,301056001,2317262188942634366430091219549510736583110562980269920780206153329072804972557055988769938990051250399431351688329895923,1634528882143125149640707813029494529154135800173855358889870578300869866651372211835301950114242076311118059024701005553,
130860340914905515390310828223772545084505080496941702076035988509781509459232493310102619709061055672472761788427,0,109186901978613900723585895100924451642481267844626272263088860874739425672599855234483308681683040560159310957070,122713885161613028222243643181052407572902106572825534047542781349482282981254885821107006839777547262986000925690] _ (by decide +kernel)
  have w140 : Nat.Prime (repunit 140 - 10^138) :=
    certify (certify p320 [
130003423964114190336000,550583642317002924726972359904302352649546006772764211349089692049115886479854077141760949029338651076871458088,234529645334835827350341752858210964606308608622859473319351820655875841965320948402750274402935796377040742592,
1779209609896427561203456680049110002185748797576636190857170722458066230557491314895545510711157573,0,754522440448016396387782185845544654880971957529235880652151962309762698078316725179822369887385463,1530873405338491540831180399957416386206283329169301396403719058086029683623009689773523061983350041,
16591881841749622779220099598957488625835434763674827374772016201474944058670704923634571301,0,13283570949140363278488003491196225661859822294174817558470932336006651519613408168221897342,12606776535700104195216839684422457409721359933872248556748199342490240267694625138057533177,
379967026581796289029915187397478675156827623636022608101886778570519649568093560021,0,105583316076634474648888554497560506273751653320537682592340466656611021936417325962,319234770186817846546505869797354522513666932342637750312829049052796857999080419825,
8684754070424888559934013129765684523992479624993583406349207494583,4705719681025,1459808329313638664775318116266201473114131946486993460894288984980,7013863588255352837183224277528963242343103900532995762635334258874,
816466491531906417216697671313874144768302179599517814640459789,4705719681025,136326034817155535246448452796386479020260687083413415302377722,111731344109964617450789648279285561889660732369175468742330120,
68533871604299522116464658012765062523150745224764770477,2,65551596774078981813925631198201745747506907631532635911,34232330452309967987381692790228401316173812416882309082,
130329792012209730448154850813136222103479095113,126947866566900402308058971217120961590831760209,47671830092305413979424279410341920071115097616,121912695632067159993638942706135496097005527077,
494868938890844924272765078515079477,0,482273137010648315466648060278525581,351304986280871244231526270565222774,
70695562698692132079519950253625819,0,68326425448291237929595432983261850,33506788173059327900304844531146564,
909328501075897702584277,0,2227893238972691240141,858013637038504006157352,
146855378080507632937,0,139523957786110214403,61984309636712272640] 26954738384323592266990967415904258660383188722845324999894189880866350845261613347069182663146141144664315572341 (by decide +kernel)) [
0,168287846328949462445432539610025080033067839283449422588349228680973256994244813009822395804880962161241112957519729182608104260876935654,5277748910583664846334394049381497944081090068762692453277188200775467360199869901211464158205279437458886569923475073149373636531060250724,
226442513462131844287178874655359471269172962266216767694864980540874061102511564214726962240725268733134394818809561862964442790884737,0,111620088386631002857856515434184069770524891913830380864128690836178022079719092345501639962152809240663679443754255174904446886633316,192990851863745733447049587571382450551940670541833864311375227491595296241530771580153033030577126652311874849514348779909880432056406,
88905580471979522688330928408072034263515101007544863641486054393758014629254925923518772358023620657084127225630231775980909178509,130003423964114190336000,81474219850154280050294841959281803093515231782163083849913099044214359249812376268985078571231477366590732389958601154124579080304,39128372552234192104014095235802126892016132804501484419047585359664257138376428952736560210345314826533473496757190371804522452601,
17248426053223773452619554919222102958203634088500186081468778019711168065066895353727083483582130132618954447215569887943951,0,12212298727051488189975129371961196358045885874622091217809289980850489046209350608993261327098519909095525484891173518083878,9603578372857094867414227480729778982090500328082771247781888515457205766017449965299975422410271557483436630589340742328237] _ (by decide +kernel)
  have w142 : Nat.Prime (repunit 142 + 1*10^23) :=
    certify (certify p326 [
6782189569,16297441814887645991453577940341293841741828957598325030078894932851303009770729477269219503181926140292355802,18678827833141543424253329467959750895305986388037223126299224536035205996816989241272035873561570364962971778,
5340526653571323336833752672009735917144005585357490027487766646077682122014369392906304180306625588003,103335751,2888656731892620974891357506455176005044500610160534182284683818902299858027800742091044366415522229114,5164705281986496032298784041063835486738158937850478996419303765011492334015213232147347117965610377157,
667565831696415417104219084001216989643000698169686593100385160277914450946067515238468800527700313413,448692537324729314761890494532628350755714472307665068927461863745447083068993821617737401721824984393,135787144617006290646475494226378422639881812747219408857203238827397129491686286137039871146343261259,482119319651633771484624985468876465687343144476337196020223337880378650223282589473017392909242560927,
101732068225604300076839238646939498574062892131924298402069051816731114774401924923810311626484529,6782189569,74537855993080555099602677764733859239484505178283621877335316995139563097258424841120238462759544,70751287085548479819066110967046383474356888187324450940616446307178209280460616548967936574407898,
149830806674539833558279308255818010659843670000226325891093076567260833333345228234308833,16267670527196282477614596347256598635545056872053967390004767917211613044181883780442821,41075755312495696695004825271897634872869034176726292603437231020092918952452210672881286,139085084936459350118853452506751545143297745861718347274589061360644676506656424203202261,
7252217167209091653353306304734656856720409936892871402615148511550239660650443620501,3,1834981943438298246375221903511236698046600211909608751869879295807815001428281587590,967038132388563169666111508654311199424533828989403507272969298440503426400051304820,
548969552269320973563146738583762800835723987826140048097504504474520638758121,0,461452608711075061329497705210611517360889481642961277079174138471159814694390,418023447081447369095750665641088208259487455507949769730881925316940675739103,
1993201507035850474593973366532554891726640943936592344018662710788717589,0,572997319798592640723334918577803555938600416493944824253354769899409878,1718968067139295442611421071972874265449436715637812624277689582326459152,
2535973346390452668856705103028680313036261161757662417903341499569,0,1298133499650723018650498947341720679354837019134577560245753317219,2112148847602968610431664620076890622014582860408857976384288968120,
4190001629740158793572022362929138450621600175280419371533351,103335751,1324320093576498037146538007397199435228699257336160621877184,839736991132681434366731885423321989532221071182878441703219,
959513059847063935507012540745740172793019151424228479,4705719681025,150517336636591362522230019631746328034733468952609912,882315030010852969853485604837767426354107983561408101,
25348399963064064838052942336193021902223923617,0,7758920792054494549525729883620930220761252030,9296472356936381378047398878822659226864898945,
3214647640719977491994608143998640834859,0,2129600607054773665253490840653784678896,873940017483231808364621883997836840386,
33900130139306078353350744528125341,0,21524353218224147450544394197927958,16112636051784648817564572668185876,
59414185633224982633229104591,6782189569,18356943126726879369779335529,47909592023587383577208851619,
83777174384441830308509,59294116990253080212072,34113323421310066500426,50113871607234008733425,
1444434041120660322277,0,574079336705031256963,78435512226540618775] 23625288296902480894401734226619869506863723308364830436728258144088124573908686144109131180785417070768505147 (by decide +kernel)) [
391928486725364551158497252078245464099949748869787830738695617060272108925916747297876398792131036237289718275870207751010324708642760665561,142823783436141639943774124396827389116686436477146731798375821396054558545935493415608187841584003409997650921281640292304409023523064290161,342146907349016212498409295012950777446732865301653269018575096339446814168920845396984392718804450950565799733691905951499000218286987443622,
57834223980382631225854211488190251463205866703680570014111550651213360742756000107043070012486414704843414294128670421143751109577220133,31006254130067679193574333774237126544234949236634090250216351112263875361121795459356467069099614383581096770285219902535907629596170859,49264085981592393213636674736902601429152155331688756001998156956718551314476044027609629376451863104802298035851187820056035413155826831,40566488647618634235199088070176818386910473653714444904484197275338120057194256763998879901904628444289658528855225727866859906029016855,
4424282740237349389982727317028018012791146473659774327884910545533474467982199378097243687405578483944821902496932222847907917383867,0,1414606289174941465084953922928951015033487498299957245430340660012891950899202817415704882744638439143581666029360248255869817826030,4021766686400265504405827334301244100687788338339625162654328432253431290522972334309149785755296509030159458026322144803621507649541,
7216248012196247316868735284388227384686222137592009163352833321062819923308121709280682883070956196617251606238956376527,7027546053602191202084614144760110256272623933325992506661632614377749778703485940031280327994120757593529100460138424555,302172945335424852840213316665415221055703181928367264635342242321965010220889567657752660665934235337987974351731269417,6101036102726260126407182448386052326807384144693023833724414309567156919842701223907733349050144178435411058523860666350,
2402213053327645578185331319703138277192484067107859242128106592802073725914666165746957694084696907130865300125150327,0,2189339242807629934977241698656551092838132376929181450159325485380292250085519514245524686329689050103715740684293932,1690132169006311810249625064501295902041834870222381871894507403799787889698069629510243653555372398080293108096657726,
980095084996999419904255944391325286492241561447514990668356315443163683240890565739298045994508949297220491338643,6782189569,348886253103447320089458248311560781803405767835364581219631710219040837336800737157676232104165168655067753509802,581753490991056248160737456606953873636450859718033660716970256183621336797633767193090499283404068517497810527512] _ (by decide +kernel)
  have w143 : Nat.Prime (repunit 143 + 3*10^17) :=
    certify (certify p345 [
0,833151640330700667253154187696836589607774390991493717518917642874264059399849726388703396510406380606282513897721,432556551036346746371105372058681686742755160107371512268438490537569900000488812578073937231902997695951874385300,
49048402196107639054802069250559919503530565752495999393496017970749964739683824329698479556948016985807607,4696555911118848001,46840976743805553316005865162713232326134294289922932376427984253030977208809166712989417384286873644908879,8175323125753198002588078827684135323853779735236490173831796701620189624492924327642402891866655733426888,
202039230573453661693932134541929793816960670047158876574219548192301354917052194805378412888193,35464662317748279920283587520550029029838113396014566593754717817425348282998823187485949783565,134976324892672608338200044084527161707654627197030109793908725456739072402713460291292268487989,184267101343719635573314264832805833197000328773289246821889498852874433337067113302806033781616,
309876120511431996463086095923205205240737223999748298787009676519852110772082747916284568983,6782189569,181038857790752101321923324994338730041658094498759384677568285339502665067601087238869358211,302729389429743515743025133923801707902781218839164906567719347714909402736497207587021882922,
154397668416259091411602439423619932855374800216542930965228142840300275477214948225776039,0,144792298852989472208745392281757281527555448849303654476003240317544816964405606747127163,19952912810569657216156664759602956769863010679886291497084345617954807277049074347525574,
91427577380067601761271127556323797224936067593376238519553924889396009549010527,64695299881315769377173282208377088990450207587097460184866663060457764205500222,54358469730484338127384799561262785308850214055468858327852385274474331792489662,15238861706123228122061213961487804804156192816818329530248943910819542001808591,
45713788690033800880635563778161898612465007938943081224668803835890251565548179,301056001,17634635290615964365177565011661302104618052265421425090867182745011879923197651,24415164134162386145292512976486400946514279624242719157908656180214900929800901,
7618964781672300146772593963026983102077140961665894934439372204735575407483777,0,5174025571436154005170548838330071035033172858569102197382209063064689704620690,2348829743673652501100387494046622874530687669065612438772190787577328886434612,
447885225201169430240729591023920287199155372195563476935291569489,2,307843971925128149454160000217144299738540279314027205832829465572,210889627569623995447793373954069954557381603155533713316275615014,
2009890085771285066764161702269983370652914028886205845429,0,456369807083749925068301433022307524105256345843548172894,1638897407576898247078587558733283422085629274386831384937,
1360792204313666260503833244536438577604786032986643091,0,471224311204294655090996223365137781713054180330351295,1302889914737774826201384144812190564380614207761136325,
403656996927020703674401726935437762717377,0,106485315877065810006670046327320735391866,322699497117477225010870285838076322254122,
29320467009272364555517531525237,0,17890158692672433072490190801936,5900502135094443578205715018277,
197076611366490545117331097,0,47532141716371795795944621,26471709270998996918496635] 2406506734332442925650767177137724094047904885043506257073432740663579028895421541389361370056757375503180085855419 (by decide +kernel)) [
6782189569,9207547317066683166279444665464245980108267931571105158179219025483046941349278950622087005095089218468888746360484618330195077504308511921737,6605540732806008173330882869234630244124318286089525673671419694528413172546796119604418328415765792009462612847350659641709790034885341475119,
2164649384134080889170907896079462752727160319549073927808174025788194910277330452731043678809592993449302423080453625888835568256709,0,425614135735826543868259554614869804255008413819517619212545813916509269167721259964084226124097824005827866761031475466776100222352,2097030230684291429662667555557608570956575067600613664182470492431190483891758718032590634392371438567793521871168866673219334794360,
4853822211759769510751685986616669251442166970610164693000784867491205656628199447596785638154790919115265233045638252767439759,0,4652463728081689938444349231793883162057424788576365989970737889968013972874205338249615659240416217517398622928611853182539079,2508851539958308252850854416788549596373524095553386696016916923945972919115473794184584067113783021993592084504979755906878044,
539313579084418834527965109624074361271351885623351632555642763502541642117285827595152234068550806024937499355889874819437831,447969798236535674251867798617146777338330300402920177643258630172508589811920745162834277543144954075236027163483661205191737,149059460069270935166994566160468773590689639251293963995533704159030344466083301794860284055231846064145338629638097527335543,155080661523786401902012025435260907721383804057992513668965009560182932748404205189901657955538301057580656871227682973748893,
9171197164540939989655073712071866522416565516900802345707042533421238110076354787173948461670675784255921365825428837,0,5482156325360777129029071151297611462444235155398343679727890195835656070339428300117957092701766753687357003349616669,1886987206572089348724006704867571875568449675303358232571173984914233801985814798835900627856608666789130010792406941] _ (by decide +kernel)
  have w144 : Nat.Prime (repunit 144 - 10^109) :=
    certify (certify p350 [
0,25009274826798083334654940609839443994949812329475542170932663078076757401902455517706845137538552982834618835,20716779218742119611795196157304995924744929416935692145799156025067443062446143717252932001141508092358215821,
12609261095276043575519120064062324256073464031071763636795400632268547176022017662199756302544052970584232417,4696555911118848001,9931201070171286015037311024209294551360451767126030159741679826431633673309485042352820216673138560390412468,4528398459788666135955906819655316943351100158493870317820857586800567582877598047813390595509607303407662918,
503122619215767564936910873690001974944759566356775125791775197580528397312033172003717852118405956953,2,341239695037653989402668822394360419466476133170058196082112154314573989959386283287496655596185923151,159984022158496753535589496347579309905484459372567139694935364128074011177489151558493008260873603794,
12672669047897367763660797141409388910243640795836726791026786461917524183586746021,12234165226144239528491633200720475858231222053689003687259711830912222668904009938,11956664061783392804574726828880167191433713093776580058665274495388170770337780118,5752626475366889549408117112513577913939027730726138425649620877217577912582734525,
4181772733613459169678207432697819228708118513360811836820473676622639,0,1147599725978408069766577718723214824047449522546325870246919869860042,1266877487253382144518315086694788416409605717687199206094538390790269,
12934725337641539806530989590539840685944951631628405121337561,0,3250962281082445311530434759571069684995772172231831562151449,10944329611688507431452061810247329795680959937773691094201627,
14206853280513565670366088915079926134927774889548113,0,7889236159019588001614496780872326833144067153949633,7740899996931173111915809643780047962488945068097216,
74276823742746246749812130341785239263223203,0,7760888621800421707446955360926103520347181,21054989469204806582366017126737633553273343,
58239340163298431163452839357956997861,0,1629023767083842694652848849234820237,54806701900617750288741403704802700946,
683456047355432048544113521410931,0,122469572632563856095943145969476,613439876908453631866748269030330,
2712127172045365446379366870507,0,577996679093855169843606052177,1024397528021330476871246171322,
45276116555181438221767,0,16346759605700038034837,7051372600405212718255] 50437044381104174302076480256249297024293856124287054558309930730515813217458922020760023476486325169500357577 (by decide +kernel)) [
45792713039409297347447495576195510099649619128343650141768903886307682148821379274147311703685088933829604624216335420486777379767553984694312,102823456304259221320058018526755859931190362556992659020772477762900382357810449542408289596847330231940801079145538557577104313186382599305526,65204070267917582145553384925277417353987946269582039609081383849112077439969094638909486459706396189081159320946954735814412185944467660902266,
187590723563683486426122833655426588809012758795472460368645786318408239588466697469619735413970771699541515734505424580168324519046178733,4705719681025,68703447244829093709569083487409124119835174777152186975008504352844882649113418114638746700073276917504761912047122378843864228237723983,113012259140105104106372138045932064745145665937545119454785304160165184649997219323413685535719313300052864122045027709592718378443333017,
5399315800433707569881864947264887926536107444659599920521531378049480234828852799310259001553552146759516419672863414402178567949,4705719681024,4359958810073294207002465877762323995277011498704350371683736546604812694299680994312030161424765712307574411980900014581933031288,1656718593369888047572387893344297045620366874849985861024098414077376057031467064094436708207063457881447005106622851672830285716,
337457237527106723117616559204055495408506715291224995032595711121219794423887687932566293864243276301636072659593361569041750929,91578030395185278550943512292535306940824043202421156120233125159567698080352892686874625557220122701011266281299782033279790105,182646866320309786369583077792515427973800897043137711940423190088661761954387548372756762044403764946496829034609660023009623858,264270330583445861956094808129271061840712674682129830400549450447553042113585326080953103959849785712976134232518231640409502023] _ (by decide +kernel)
  have w145 : Nat.Prime (repunit 145 + 6*10^10) :=
    certify (certify p361 [
0,25937657371834273103503415175075703389464170124457681809614675857693642335746649282306673847896863900528506724895417917100,11121818904268587630169312876091760240075447401770044117389854744782568549552348518801044689516953924775335188380785023765,
20141063323509809832147916002313008635493117463416074239534247962172328685985331819517841411123230367641828951483,0,6634355293328930637027384739244748602972919023771556267467375642129561076914691419737689690168575534044496122050,19129344671075046962812478772689948064634858742572356312938484891560276569335220271108163771721626606791714351532,
1840889021091546410425202018406126531825693676933977561767023707052160374515995686544268379956084583,6782189569,951410583437372797426560138375117782570470754248850404270075886023943076200569378158430761630067940,656179912336609688344624862927997104977493159084900066312386059449931320652743435552730951104057270,
385646000335303849464098158375568420791512736272326323407751146142622689102691009,95403100842009975113649157522568459195715499835339480866227229788366594319217103,31786957201638130138054859832626324611893090335661528179992261396657876233122469,112419834020119223293794973556834465662975712403855051375744001451043041370154141,
517159659284178340031479516956212995014196538347669493604644937549925867,0,273662656256451925795753468983705593586450397080950759165822685890790363,515552889429083243788597847150003320771442454892448258666731934051418824,
176384604121479652125334078088749316576764415272990411989137058782311,0,86820340761904431748087697181418985492682044128686568532728650470912,54670064094012145716157985167373915333657613580575995421254143178913,
23323247158776340789404739242739225959601951996441477399,0,133735537585702607736477564791180070995324473765481623,5555055827100701295895030080826813466868321046343110527,
7060017720295150240739963298760203120819015229,0,3974447505015700693524171560055541322315033418,1482822558959029322564329408284106527298900190,
151233162399484828325944160238771854189623,0,86701926482939949699939855951175229982966,24424169715960712558240477208748942813819,
27805324949344517066637559221827899951,0,6925022403247063506329361098663449208,18015122507757941602366705047519589579,
42118450872181548109698547,0,23408677811023244641893154,12035626917737108029465217,
1067939117933731476787,0,851194799092106730320,67783194105348726607] 84012557917685126709645848964103339372710168973077660586315059492505186515408545152157170022177664461244844910995757038171 (by decide +kernel)) [
103335751,469764560228463020929350712120548833590237780616125518565722023594174784353886451319997189049184594196990655601269097272431282255936597106825346,217923792059396011046428548148615979120570746987908319438443770534621641959063048824920727300625569592237566881123688813035204030136301412831637,
422347237004375517375365330360008784822529691010761407598871488182724308132951244576815531889699764256225781900268828609167265221990957959,368771219690753375590660185356812339152206857800729822819891025465103540824535502997719282614056358227396894134050103331572305690623801268,398388187792429193070254291250712380045111514255017355971189311167347386367650169368482218110414114236653235427011360067946381351334000320,5132782031276803988082358168887713846016454102024375466834633167221428592447017827260695509148399934691157852794160022170510350280856426,
356535130361252618948837342907414885869626985087440871930891996358838157785180788481373396727449872632884185945262230924179140794757,6782189568,304555372146046001006622025762327001255687900635989821099648704426234310309476673444304619627296585178291588487803769539016439321694,85238717932029933801153441561546619177034647617998567298757900861421137250452618262862481819677427971070927953303118250290193536197,
1764263716271387660902562828246170126826913548434630872312616264385427403278828334139870701738024792627126013941523212076659,0,1667699037462767444530121052103687533169974656536379054911034209080946380308283889659806139903438986467506168284742303450929,1656022554904601937469556568785170398670834828687236371329860655110168422221577308292884972788196037847515922659085678406760] _ (by decide +kernel)
  have w146 : Nat.Prime (repunit 146 - 10^56) :=
    certify (certify p380 [
4696555911118848001,2055042626210388414032444903719729358204440027449247692184102977508288642851679352428060505184725054313293214992981,1280000038379875435561272345973687444530718467418978955852952147804697947768854837154240168703976467790500365044038,
117656032874383224892598893516918827569455205656386783496302329462638697148584811465454570812656580321621851,6782189569,46461550787605114964130226628166167608599298549369414823917924251786494785704034094997997408876807867344571,74525091857273361395054407264809991539186684644856796432196471863486615100795836327336127620791340191659423,
1059964260129578602636026067719989437562659510417898956118116147780226363232389252794446213866115271614577,365385039983428056630036997620266210523819749938815447059194206250028370209729258492829196847803751206210,285807389560316933955979602039339848664894036170357624813317257763946759055823021567481029056730204005894,646556603278583946807259819448734938894267884194711184233393292208526474356682407019315015488574651728054,
1045799614637741137757596508660755094512750025939315904164880866606044069349107993923131221,0,564849509357714726073975683405818031767898240616537119522999626777506038485587847644942679,792913831917101289955106414220431099423971564637476273900797598288506210339098078571857729,
73359387310542798481211558903040017112479316394467731622375632736101060041825059721,23096104410103895679857977371915124112839527981881313408672288509783971523251269764,55701978806890401857007607646211798368055470991763619551586987373570708603494510697,12643049058558039388349263023030416147338740800556582749175832058570857086665656204,
61803972907930427584055511180464104729909738691608932279299789978178251591,103335751,5742216319903870107566977038517329077835165327773788216811178852261975050,26570605137090171365761618422599193799185763169123371565665947976261073946,
108809811457623992225449843627577649169134445268245621474830003535130071,0,79337635474104315534848605569068984118418896539625180145940169042500944,88016624431369742078768661311037869196552879683561571307169180597011754,
14506040722253565154706018347897300287261291606346977936282178287271,0,2060259583636311561295974900944838406452217942947028709937035940663,13949070882040389396602669264506097311550552090708186983103004242236,
20420927031147129523551375723693322974575660266435989774007,0,15835084558440568469735579371279830342519924536569688902703,1417546866236407169975229468761055193268825893287424799865,
2949296220558510907503087192891034627678713225200543857,0,1695328729637720748065394929303030973411146420219977033,2624199859406236004780129045990441972560502583294977488,
1382698650050872436710308107935046198498955474990193,0,1055223330231896507955800002749129007569286782503851,1171545509131821997978080754693646277248506463984444,
334492899379365306351551009782754454753442069,0,19514581753094672275291810382562494506301751,188508610924999626039378510257203172681713707,
111497633126455102117173970570514907224035711,0,71301898711755087332388818451381417801187345,32288128667701837670544448624074983287287718,
4221788729992610604156067,103335751,2772234911697192602647800,957460726994122856707322,
14262799763497600963547,103335751,1130374629815285943872,1031167422574132869182] 4797391914419804042075974848061073973791644132636792965150707278023963091043190186545635713505403612043367303394353 (by decide +kernel)) [
1990370393655936903195693518170780384335759192783735309047139534113907637433313985178477639774197666830931236673145495182288417379114424002824985,1823610005382445612964118667364643305169433238767092406710030089585020539061039598821422791363201996943928004458523360393921991098945533225227384,474768798933798662418330509310337890018463099750206081370099975172677759391816834464636434952579365918351113836878171767844748793816637167761157,
417753859629389890441578721445365558084213597260265971956299615619004723276624583850756340321825947244239429678021308690597538516291,301056001,81010129993254382797911780062254075039521590988381532322230709850377625445876259073663442384145279213393221339820453818045700518076,225181636497554987403598752292302274115622870255165692957932605419854389041853831627396926306196560772890157331963790218697976953791,
62273229843618478803383983465118154529828951404561916825542001749130716152643389909557275557891315237041533356128418638887419,301056001,45980372618505842327848677517150916708839908149556346792246431971906000851232176741844759892336239312190228163738777906222659,56718962621155063147808531392074995049875526212263275619944479469711350379324986359415145566333836862147884953760151708392664,
10378871640603079800563997244186359088304825234093652804257000263115123916538405903194345382527034914377176769906233980039491,8901132471832560658300419627282029159842523170877748446737079844258809661656004257971569467335747395222047575631583084495641,4600848512999987064411389879196310715447093570089656153793162873834621480305864664876383922367048461414320491576862467967543,9481532565962976258045317572588677436040831121923630306988052616204239740825374020905932876242864240747637251308070569652181] _ (by decide +kernel)
  have w148 : Nat.Prime (repunit 148 + 1*10^6) :=
    certify (certify (certify p382 [
2,115788768959329645742979955909655875491159674520887684958171775749986468418150221702089357137231614071536,333013411823854323895022060291612533896547236330361466790101078778109479022490277382572243763569906854093,
1725463982928499274185939850948462944673147063995427791252151350078445179007273101320890323563541,0,1712536323019481599974254517452743181941159895330229369886531473723687532151542726523931754160187,573473611224011893099357548165757190128792599808381633834305703649627969990556789989728102609561,
3632555753533682682496715475680974620364520134721810956076843970050366069013431357620620913627,1053529638444152872684229905304205081185494533054066643631927345490544950161497383288888797363,3087491563992938975897915714813534476375353518316523230690082138758916048889140969963902380278,2397808069686307110111330626876296347155283633379232584426617433550697920777050151269176065646,
242996571913417799350907450376679016681016799428413557982428374630381684438516751366200097,0,123368808222207870594780243078644947187476627094685314830746610854393767385906119815459328,187013267314551268228769814991484175170600998045893991595469807179547023237569516990815343,
345129538186938142011737882531128388269539385634806022504781275461035146670378571,0,181895329530381549646920753864584171716554143943836068744756938843354684189189503,52311511291113398912728820762692650156830909281791620957135068103967450647431772,
763729891982602659906479049637371958994339237811837112762888458064650939697,0,396564623091398727954486188077046739949801628353572394656163246421428254192,645723561576569736912162271132588635107266673487143727401652306789977148355,
1587796033227864157809727753923850226650942773118861033478716048082085697,0,637558009099480899020943669773764205789735573046207190381195791597928401,697565652208040693659268109761051926110127233533492941793573960427921086,
1934086822228489914612235756821597839471031204917125074877,0,457479770126950342491060432226339494692667596171747857883,1714632269963337682172653884069167937907564089835612910938,
136072466538228414230475146459342475900601799976043,0,113715374215000802580965178981335525400962617974174,67086295299681375797031424632393273788749513275180,
30579458425896860384496491055330834397,0,9007703025965409758431517484958105375,12206754536823064192724598504019159702,
981050737612013496395501823847,0,448652214146020784184080685024,467419798319864657373973124547] 2926902897796189707442306550661620782524632478434262759237814404193558043173342343447670254339322779840809 (by decide +kernel)) [
145094893650733286369905501867425379997925136845723922926179969872195482791130581552014072912202122790359180049210994427984994072720,14147847023435238772000096790511886035583624236037260314697770002006211271868571501120230397592284067499247477025233153134355952367,255943209452558075117920488485595596131232246307578938028019403720491551635001654710762496485925310216229331923201409312982376746550,
73956591314983693672448013287015366819301849983471836467368869521856387945985548088868384221523467386176471620741135819,4705719681025,24299855447467272717563533710997188261509040534917420949375460325414035927666810861982320439957529108756231135084988426,67872434179029866580726060655893194768515826187844413169578323117570623519560980143348694939844444812569582704242366389,
96172420435609484619568287759447811208454941460951672909452970315312295746593738471750408072092661417019567466772851,0,24157821807690344586584090816241554287683880773247131374966822310040159067270825360172752678162332769836251326288896,38968836556462201696242860906865790822009635629244070039163526111047364699405913207698776023611596968850285545622258,
34433376453852303838012276319172148660384869839223656609182127196828272234222175432374006454494865500047648037371,0,29365375826030926252669571823389704806860679803208295252758488913965619592385093233860225563945771741749995697986,25970039183883757238088394753682062103586747750652583636898823029635734074900304876432253290408395420483948293360] 568210731477462458491832254550064261552432946144522404982773879794826347523695938901045502685457848760561791844388438159516727100659 (by decide +kernel)) [
130003423964114190336001,288436689349036407564206398958556568908044659033850532340076383993398522935806208644294616075808885147332202913877252283948644111908097264613519013,598877060005521796966368012213651870023933124809465784595834714308096064877230923226526603184338987353201960039570102499314380428638817974695976783,
1693614615623154489323538143842415257028881718124606340452781093028387860015429334476735398881425076421877909478195523675095358830792086411661,386609872658144221595891329489629627494420288262563029349980282185646671361834347207520611151069791345705725084269552284428141964496817694634,1523570944471666270478231223968609646323925058559433782783311327382769716906927715083574950639970140325494839444810719417707363280418335965870,147941947544831790520590772758654110384515425372544825447067930205758904622396774738585435495618346513088301441094691819911547842435459115965,
211701826952894311165442267980301907128610214765575792556597636628548473539647027374772165351796835764413714240711905740286810744109585305803,4696555911118848001,53116351666964688753126161985720449932133298055214855242075487197714236081104675548029372781044793695737077401629618948044702601934467718405,96940373993498739506599053334196924990384015467948149579524119185786349527056693869883488933819539873645187223494812338668726653532986574005,
4071188979863352137796966691928882829396350283953380626088416089010548072474130264364538671320801340004340822333728179611985365325691826247,0,3893585271785782755916810953929366509879710604280758308046260922110882708840962672267709667547754101729814360648533035006620833687511832021,1736970656974048612105416394806496281545129874032138242910567992031068933873373666030264363391985473396213198988572007875984787555890755190,
1017797244965838034449241672982220707349087570988345156522104022252637136519004905197178317523196870815487025509199926499141846253328593091,266950312765663805939077548279631601552651336365366869911618177405752837697898762634765657994427065071069364894917030174821284050049869352,535183229776442385962940884043267593091565848038825097904964729322710533360819778553103446802463562870135043854215950655945086333294985199,324956923564851709642518483152994444044858866018310828753457344270061581860095979909082178934085385867683353213218961359471128719201273030,
63612327810364877153077604561388794209317973186771572282631501390789909569756369889858499494808440570237932353220911479521995651213828509,4696555911118848000,30912797923538495273624021539373213771626754653973798517491358897941616694194571866986958749728240139031363635639335880898098289352178138,18055056492028731006095226257874510795837609465699043897932469077553811301955070145619633645745893295578565674759505399273972944035277697] _ (by decide +kernel)
  have w149 : Nat.Prime (repunit 149 - 10^15) :=
    certify (certify p324 [
219733184459659390587480862489487988327886263147728266864693752428312420279750323087696929749204964387461163695995225,263777052011942949500655708900912070755459418289215220064064839147106993341506330740700732037194597896549672184689584,1146452325161624099614833246716619188789633833723497752957546925305695465677234650360802681628318401569426756439638687,
4840776878762027584931993832257569462566163529477794673658035670424569366157173485129488257969026932262850763982491,4696555911118848001,3032631519425347733721112254783886597955435578461238667303753853992098988429474707195347596488939630431894331557896,1933972902717820021930316066201567846465920888713818803989484403914303003209568931840815262140835308425713712868878,
1028119559969851652702566712795625525639183511434049164058916657349716484678774504439427126429442133947491,301056001,577587302937065189984557665992611924661307283108124526274192979880980755627007084093619454428115723816119,847373015511599511677761787952642515620294597562426033541241612662419438928397166564876787329373848860553,
592917854653893686679680918567258088603912059650547347183290401618207397165908733486200496089452983259,148792975710241240136385184290604042477963317110146662168241382443686516760288359280496350964320429162,461281722536367004750598567474406772401094641168845041018650834352519390811897184101534179014212641165,169107046273510058938894230386055082346204440442120043059015180470654110413434654733276927626533850250,
9411394518315772804439379659797747438157334280167440091137826864873737322347377893824054192235164173,0,5759035233428322928311575832180671624257526992055666435063053564107489186224408023993510215115652941,4568242148151162593179766629895331982010546410717216575060024483404334213983221675516789205410367107,
6526702824038683399484861929577358011958070435065896360714879694400344545427512590137675554809,0,1950009498914774682133372493447132311809404669863951779937192500480802909189131573066871051233,131972671785726821027916441772164026476100903877733038186304290097731979907329361211101620122,
194210396290609618120230456415533978311760973966744659508895363836581674998513,17456956158447235723248625893689824327031222246315766818704417162204145791297,186991000044169976836311944316879426531097827534164747244627029053084573532938,109717418078546089788983091462032302968666834955385465157945095393617222075323,
52961645407539326549935072339169843910420040315142900836205431051003,0,32419391764308127457217808244400302094169393937950950947527725784256,46304337007581939278616559295754542194593644784191390000406528498687,
159890487498496021126670849993116276846099082253271785277947187,0,93031454701435637216596007193748662133317503557310840365310012,47481975718922072725661345129619399897190307403740225645379920,
60131811770776991773851391497983760582359125196871324818041,0,24452182242004935674271248345251318981907394169584873158561,7578017197702881350592317938417696538447617786090050031540,
484219351849906925858220460913005098196330600866681607,4705719681025,113796191349824059200667167234678203156409109514477956,94429629070172732152822325120993144087136780612487802,
23539646304450304180561631086252394581097538131,13089111855777786205235472313889350813054275254,10527327005055001040623931281881204146313944281,4745017564858339292599234031010835630739903377,
3985042543499289686907343055756482539789557,3718541549852082332989460555545041676277049,1470748881684982647973105884250207967969754,3804476081609609670414103882239293441771828,
33848998076100311619016965142332783797,3,16948547647688086781578453822539640466,22048872865358997506238097177111561965,
1148107731869746796545492409,998123451614006084040643191,682960456500961039885188101,366144796644496571267923818,
3092612721270221284637,2,2310505165033517670922,3078659178143781878455] 1161786450902886620383678519741816671015879247074670721677993884851798878275670118763951842081833317195252827474438071 (by decide +kernel)) [
4705719681025,7562609188561634973129008969071658571888948199752149191198901528874325976164006736316099944819085846421537314871056005752984807097536111585137464270,9151423384993125842756079256771928097835770989881320325610677628247620244790936611876388016860165877971557235582537113240467832979409306836228105130,
7254039379390162817376895745790910117058181532431411163656319150238665240771065003259078121574335215367647449182283076028963024624559349,0,6769425814789233071435164502403658543084788592777340875543692706595926808214553956386509643222528011971167712179336379096698543788372774,4793569765999698652737575114964908791622367686585969760968780172297555390805662916044941909044275185520787125914830957127715396733719123,
1255893244354252565335335136044132637994837522927875893984819797478999159981663664435242486434629101671969160500594217189856187499511,103335751,688154844577801287185596630665217111108707919397425994992881864469170333823770730789575819774997385789939234467113392847185607892047,1111505583404377238971227249251149114673964455262895039520785554334609444387009955619097181016770979154911040651912315142562935778245,
140543111498909194867427835277991566472117001222904643462938652358754218288227714627003752935050232992442531250625887654903882313,76150827308881463232502730328823768286850569924414141166809502851873216930026725774132817398326564660186761503851566802673707351,14552133581483394481467072483494316165740512616254626920292979734064350231154141938647745789519676298245917877031960064071897054,87257184740337217139722803788581723535867136607241979862491081828615817584169085440761746575594589231084174403275710297625691041,
1348652830811910515952670907571169431648757328691149059235569065741250095872631134618034385162551812277481909759005235463689,1142553618866891653070873942597303637970133872551874111442711548852402550251385309933250098501313822505945041200540431668333,1023403616543287607288045900932974360068693734842396170623329065773126559496296364560377872672693533824433647067965023628513,353731582801537613678981592005227166898050250165429428123842268441187128654833829200767401670426684570237226677470268667235] _ (by decide +kernel)
  have w150 : Nat.Prime (repunit 150 - 10^101) :=
    certify (certify p389 [
0,1953567682918334597554568904041550104934500932159087871565655932039390537698911635651384148730443848748601083914328750,157144832107288981440458408947681690734670322883050329075349381252516234989336246443645810270297670612844455476531780,
1905320310214437873196469499162786733370706179274643339230395327129176143831308532201463198488214708313411727421,0,278513574120828288480110946935072824445416713576537435501253905158861289581725685565253843761212039341427039213,1273326778292404316651980096863156578708842699063329710808522229636861604980101434595922891833530209108336609998,
9617972287806349688018523468767222278499273999367205145433307637078083010993162374660683474814638640905559,6782189569,3196560039490885107413486830052387331598364513664109913336801649962791657066435075597398531338990358423847,2693294384640774347728060704009276074556478375784739999925203077259171394252549598813546096072091194375916,
1224583774910247909474333861566398974916592375762739978603870501468421810283122366061806290902203,0,304292019883366927272601072530677046142298384207536491512985934488924221765465153980326692498813,1019130748531979608007828922890067392174663226166844767222160734527773652115875870643808678523037,
74505630093217105777148788946006915919872128962088996168888763447762687150416984691288503,6782189569,56697482350464894545480024039084540572357777370717287979631506826688454089527004269573294,61507843751412921875134987917205908314883493335562255401560471943403543803305172247735579,
1655680668738157906158861976577931464886047306719307400874387091443138592299018902990413,103335751,1278226486607976416356678147666403660769033250338827490023462250386352548052800735628277,877485295349009738447436507765217047217152547538723829889436085898994112730635494782261,
353964554986640132293921490160212531600945775579845805904751400608123372418121,0,194165805518214743632357029850212679779939607406948417625737172886312436423437,56619943201903057419476581710405551224045818618896118964840904022411586415503,
4917408439440727594455912695093057889761775148482580844748470254144243,0,1929787787742328900057312655958642789703526303439197571206683236793616,4843727195562359497009644466000454112482012124172426540258002571069432,
913322259995209112444399721390692152122529910753674736508289,311649414088175815939165203787596059754831888374793904756234,840379797943023061649094494984716560715896082830080800347672,170644862629061553155746528475008716549908958486654297019551,
15639883213096719222638144449012514661244969529576115241,1985787680625063919205258378687944870790722880805154369,12470289024262796025904138069630619425403621554991581696,4756033040247077319681834647594468763434117589590519766,
1738377026553156568524187591607835943485163841,1110003916971787480196901906885902429603963898,1039309761485890518150271552403305808094844487,1119608793610414021974266226393571489313735473,
2266332865589401088495711078207191541633,1391439073182053785913070785799538237456,1541706272341300325094903090165715820023,34142485606620209597346791748171799432,
216486768219271092029554655695801,0,106392290747286607474894635124561,102141947860997116560969941925588] 2145522136402861841432475212452740094060017736589618350363749327197692088182134315366819721437109341950944817111606011 (by decide +kernel)) [
4696555911118848001,50388213856591227684060893093731107060863173242112662362937200372810252485650121051485420182274037026191016020332926163307658696479447737211758757380,70840980056109448577624754109600861971551278028474110847138394174847413184147369999229037895150407421272561603865014972825181880266482739517780256656,
4830917874396135265700483091787439613526570048304830917874396135265700483107582356641242846998763748410151699169604739725737290484741365386192188781,2,3251512030089739196575527985986077583201171778052838750505901612918774588188072570730385352650666369093959851611025940065368954065569636430684640273,3106972301058151581744427048285636552914668068349736403404533967283524526402903545178673587778776673702234549405958673015944588854624434350029970562,
1268179794881657798716542189493443893450759883440149327460666630072070505602176834364666513874250514950761007930121871228081508855359007997577,294510576818998422148319317995401782570636710414642712622087454325449187804836490825104130088111624396976925124647210192770915679796704209293,450716223032457663598424968042202870686935236910539680952896783366680502478346133267539230425461370698566165000851653639525004966379716376922,777700937510088156607854893638023350321540004361308768466753224758801666925264829689194831077790681540142802624181690150637979198339671488855,
370436274460501223166471015612741715608622778480387368317488934356070439650216734896831577652399891092538471982178826841144069,0,166736690178836433153074638680640911942496333238027439354397344222883503536711943010307918515984230893640688716038582801540728,176374290491902782682472550587159733134304980385486084885845931514319605542545986042072930187719216692476416216182081447479585] _ (by decide +kernel)
  have w151 : Nat.Prime (repunit 151 + 7*10^18) :=
    certify (certify p396 [
4696555911118848001,24316564841918051022567629873833050712710121112438621502140938185343017100158509813198194073976272363839250718866535615189847424,5827590529025313628009548915560166578065868616835946044058077055772096764024990404976356275393180702258186109514756015221534695,
19021728441475973758251969905873004383135889586606463958776307820270292289359570912145654181492466339029156027304631512113280651,18650567589802535383862673714187298529447003865947126472994989840340071101469295645722027986674364996464794590811652878367222732,3593781147935955033394509751348240006625491879494299592441848104255452533540959081457112103987820195961499952585931515683427484,14142702802843113805318828288070441998201507323119302329716673629400509975739195284678847721052579052913971159647412926448110953,
1038289218683357864913050901344904732964264130891508306038031546255332318025082202170326253442214685370499661219092762539,4696555911118848001,230385244558827573638887756847953214202172765929719531700823214223645253507489009855731409492715462395756346770200439235,670625393857575327839849836093619135340022788033345520949614640926737422201839049695894807137722062584394614352626514672,
68692093223563487688465034609734370222287112728508833617872085867940481876921016371651705181937145501,103335751,41275672778205490725323180758393255889271670823252062222424201110014794403366064521040867336768741936,37698460694922972980309312004984052471464067475076599525790910298337217950314348639830140543875106704,
20416301028236986311103634915577030621318684468942593568835708433435540331053897981385595691,13882519884755806024153656899341956806910623082611676729345979851229047948221239508022714245,12656905635864830833897269013000753146324399274254424098697229170173105481222054828833428095,16610609269362802872630207626327054970658945992328708657154680290886674416258361545383170398,
887428004439058516665391259054226080222866703545394570815271876117653546668038821,0,12518404619169067784216079197533056216336877503877388768818779070772576488954517,147382630637713251585381890770369717800017222591906349385495859771329337770449908,
112453268478845541131062626923056346410891139603873397431344108275579070339,0,39025099128779537943757657093155516076930507870407037596657440433123860199,104903489096327165421229506739627549420010236123433751436699891240988679913,
76870255483517133988182991943522545306609195283334752131847941,0,55027489213824549296795379222212040891967008667676783515699327,71225851967381157111573627485281066113860981407233785719955021,
25623418494505711329394330647840361886735813974944253240068691,0,24694818763927835644425532057401146128214845544308425086707475,22729944944002044606926279549903848470370070512493323439724961,
14363837154633305413519969827546690776831329231,0,13552196315439939547702706847480959106270032698,7524129620386150906997116174540071669372706215,
103006135586807453738126583584448949747,0,94126468838626182769729322726197692845,39012182407661250735441243797730370164,
8999700160591756677772370197,3735290626418451754394903115,7830986195648096592584484210,7305254735276729183472960544] 76086913765903895033007879623492017532543558346425855835105231296870425906201617745798563237288726795964739202697398744453692267 (by decide +kernel)) [
249493008343277415009042296149928193362154064372226476568835764315872174427459889718251548899010897374343718227605128761751497613471156566733826473942,382892111033256515851702303408553022612600553918400581178442201781807416656853453017657377381300729996296975483810928781017685551611061796193525770933,673422843028116729380412135628007106482121158520768417635070980266691124109764340491443788760821886751735707121014745609686018875988634728901060705884,
94461826837509948837679810094699020484698936319211224097846809725136015348258036048824333194729654987277612215159768628368023072262227125723999,61480713702918886905704671617521229054122623389197143415034728730342316517226356216115546100336797093427453001702564471575817284579497945821575,46494067183572034618554869782759777554719157366437401909408697857280961841929632313296184998249925732826865661099462766193919769859411164427440,58509710893882039566800207375632022909233471073830987052232768821879624218241300543420035103373268471202735319082336068315133583927937145647897,
1067835846729179512301237947736279495876136787049787184158519683534393855247307825884482042403075569813351108653214541153793911866387804593,392243825065649081524967018818261733451763471653544516213550127825514161787989697450786541044012969979315299011975993303875361271950594072,301769855618327159355315217701739049029058705753756327391111397615194924841671892176042465839484974631397042670596701436794166811004072240,553382446461686499290412651408355961703610008679038609105422107540763164918884379542755293572359633779060129143927944783364245278083171240,
5286316072916730258917019543248908395426419737870233584943166750170257489577649478100186639796165938793996211514547662892419662113131289,691051978510315491258822790181094596189465092687785172312866070125027954734144702309110978595030209583214218380935315614907214948523741,590012073820331404195642843946943008006384829488748156611570685132021529093769887998933975196523742627791422142962004762388028302914405,5285702757406007348612343729059798485515044783913706136168624566506283844037215890808858229404471781430334385753437927505030860749166970] _ (by decide +kernel)
  have w152 : Nat.Prime (repunit 152 - 10^91) :=
    certify (certify p349 [
4696555911118848001,11602525856745325659405336425461244467645083161995538179876956820393073862350758616161775472501752426937316055222006418,57513938842407186691173239302044711398638520339846435435367192967735698636946739836859039925732818119473367122322376480,
197347922399171445552272565558425184237575701754432784728022588513493259700915517245787911006210814750376795053,26857861448352630811442450042972028812797251056743074283970775889483757041650841851311085891303778170270827077,74782288483696311238811854753702640757943186889269046964513067831387265323095075104481849145512025167905699517,39288284867501776396988776855111074168325912283945905130834452488207674925713764501154193732319728472740818967,
939819812711114375881272223012399152784478031412422299708607774436845827772085900750139213526600960293,756122076914128002657556535920049858501312372117502980023370444000760788421106517842299489572314952704,617727506584668645176728866250007575942925816941265529925907600103391875948535095734969356771054803702,719259480819447672063970990918139083820355061534386007488164770001309085925798678644207386490983919523,
15983857234868924944332300737134837708074727692337065083824269249517957005733689685755529513627,0,10355515213121573269456179966505900517870427891814194219831457683419723020562283277613431045547,2124741741620286766500375823023048733232836739020008417160559823548106884058525575398741748566,
119204963148291248421020888497490797867458521755994337936266376873699510020174629,3,82098088124700761666233401847063316825895079070743293083379351046807751650299774,8636559437120332902578530397968345000726402825166380129567257568122184162295208,
978180292361084884962096176865118475246833040769539248401216343457580397181,344478060427633820295247946116088619586337632068300431996769423055676870456,466023962012738355705128055478573008922018477631871536124245202586653576969,38553874216517666823370725114844817973392150743697114588864966863354732007,
405211388716273771732434207483479070088539661545932595235854557728023649,346616689973634615542103073385780471317371988134960817178113248463815252,394105312991205181484427674973446432768542067260857695615515322062126455,341720010417269731446897928431275094405316257834517019285361372032400138,
1074570057260844349898134475794810648943293470583624812194569,0,312519219575728320553013908747203671410087850741000033417246,130010011146472377664406840970418545243120602563136701306494,
2919777754107042986686211282000117100805621814311,0,2389258446712448571461965916411529114127492131159,944891844646098835799352370765283087195093485686,
59587301104225367075228871318478574786799066037,0,24873240355431188020487347478911513212126028638,37778544321354544625210462520633176764593414910,
2340356296662895336494528656115867703,0,491795674675604821998475636315766146,1643163961469185604291866952663393264,
4719880924631810169229009,0,755498774571592198277527,4479555827815795864429810] 83926999752109879486402274279335944887431224498200876176692705405223476799603817234825751606208967790281134996809626111 (by decide +kernel)) [
8425916585039753525739828848776234306648924596969926479042726173568501578967148261405470109248721923053154190054450220640638253392639012546845866890046,11000627239840846319980571372880347396254620937045746619410457340081725747844052517151706132042151960648966221497851392489341922917925974768315559654338,11005599550983895387109457674792386929091681736116539388968353153782457749513171278959719882055507093591977713036685271198083673367129004026161220872917,
708593279106379111418185365577050543270264060765289726539386527306097603956090608570567393930365408754954538291455298674002732782404229600303,0,400866563817134171252142902488032613774642021422785999519836724387982148109805148162301366556244464368166664896159053906376760243737704876807,106706163573781219728419941426475020657012503329700263876985607125569039939698045658918222056452464919606785948824944092077121825714379870916,
68948059315504273006525931581857455950828349462555488283535504852794960693448917541497246928385562681796325017792907806153943831,0,59361877403957296353219339590399850825823428919149402149027604058134405949029809874115678087018903877898603004701040367132997523,19779956066147918094363178570582571976467851089351510998453178681690836076531931672189432620699836979797490189276594483838270213,
365586010920190635042768306760787375929650413914163016625673422878576836637042100490683809522228004481641827095494184883709,103335751,30094108040623687022453769593114718077700990588454591194136955002026921180354624612242391962443245951661140855999956374752,81246196079113594621835304703884743573174364453430510803917723706264997093677673372631026605023228866246344290670193626864] _ (by decide +kernel)
  have w153 : Nat.Prime (repunit 153 - 10^25) :=
    certify (certify (certify p370 [
0,203814793344469036043005034227179832608193161942009388443412824259243043936790023685298244574954415240251650,137201482925062875944328515615227094395509753418226153607872531293935474492952165211620720663706874752466892,
100044297950054433236006969417994341968325678121735212451574801716750421725352934557219386521489301769,0,57118531909663739289159779751640324517769892769287485227659654633521587088975094764421007524969707279,12545887143191257000910645744404171591413176439556621396111747302900380816988253750898040247473419593,
14106831952329647050496872126017828494058249818629197136073552967477273858250281587696053107349,0,12721735185392202724105452954464076200022432517448524958017761904031226544578762711823358695064,13906841820105882857143435385711901377439305356241622511204017648102405473715239031505200837797,
362852165460279175332990053742727096361893306812514714298693574435060137877680557,0,314950099555880919170502025137366034765680885449536827993484658648629949711892406,359186846897496204111312026238538402263421051417944931614715379584576181126652533,
97830187506141594859258574748645752591506127978911888712987468528591456294953,72305305154437307376329268041889159480507576794796493594693339952492718039514,61930687894208287295432429725635495943725814028723758210569886547207299840599,34520363166776081691466133680987193240496063794571214608427325437995392290585,
196039187022463933406027752291822057113805354189361888302633531544911,0,21966845124516676704921913779126320402828189949020817401173585943706,58583125799916815185319882519071434852291778571544967885613344911924,
134939679905978312094099094743060731237628022978675219,0,9630590210452054529098264608232619649536034197452170,26050644918745471037100847630344577050350842575440605,
11244973325498192674508257851762636643388025952952371,4696555911118848001,3309234168261080395530778605529586014014450435585984,8993815513756629212780897284195473545842428418704387,
7561529194689251624688808689384200801,5624138274580233669786489672896195628,5575887058882674251223703844633314135,466676624547661775189566738895325592,
3419511767625890062862717,2,611914102169926684019972,976062843857760672051519] 232039443203523900651297776638105282948049623088174635427330021779042678322719746371565467674357538604665569 (by decide +kernel)) [
27275654273508860604374965818559074814187739127728197417801012074314259980118870570410717457264981715438801321264398000781531,41542746769157766078833552716061589820302534561736258563348354817963866424919026739667679017689009800343838834719681658878295,9376095114563032581305457819712020027206334394284273376938078709307794292344010799540662221072116148049461108309706739841189,
1513901840888956648619040033574612771512320002082400242652820294287479288216345484507139612580370613116623885287252836404099,301056001,584674197635953009358748599553028092682287314144266842265330949336061825681498994778778840918127851184217856809776090260024,1101588573570694063733570772117391307695984003950323386832179381016811101649375038350301804956821257238796884036387355814514,
84105657827164258256613335198589598417351111226800013480712236774765342876509530525181741798911435874701758942056657969009,4696555911118848001,64608416752069194563018255770983777785531056233158966306066909509430980650671589941332093499001635038081200302180057343594,76295365385733160483037561746704126545452621966578574105434075495135038922529302584068033838724154842361175230345347263772,
13224391947055234145918762886158896285775244119041248822062435774973434424776731629593298411604494646477839252473,2,3243635879901598086706334968205525183026688403816082109221525054552363926190656183438483137083746640471247728904,11017413534247177753737114598768202605396039925482565272355321437405301939707844461394949709437234249071039098112] 65097779158225135890618721443708349175029760089543210434071272983166290481535916836820981462608106713532143271619186273226593 (by decide +kernel)) [
104249311567837194434939878467445884623482952192974334560708340246547555249224586519915951809501206356798621194727135996410714247021962475361119860359955,81877394098449115748293098771968990607926790639247736759929473951801225561629272358821006176171011546255767394588761752222015906172402802869933081492924,15009074350262343596073864312267851320565030135965587442983837074045668167338831769057662486191621692930219333325490044204816642497168910142797505730657,
33090471765477435131031960816467425464976238831159777985338026650509113456651210318760205756741455798665456200492395735268021169858421846600579,413555358216656057400388038426624001,27866188623486290916896603965702970984052771497479693697436480340726830088635543417351825293921398059221190466441158879681456744962807333451965,20977910165391935221484134230312076542170909145564342724982113263348753213344165046356647999584589041654860537100310598999785315423608959776137,
8272617941369358782757990204116856366244059707789944496334506662627278430733738042193749418336988679006064559341749958444437482479733357980619,1372093905832327134667378211017454421901973772498675669399053314759117251624337850445774661971912719606898963902875752416620452002478772817319,2740715095216622128362133071129712950504397322946276812146785535700301567594627383504152884217145183841106302804366641773380747191963940338814,2422869237687931354706897420524696841950873320521497448104533668948071171751766407450561919123545208007422139685810137852542563981924376670671,
6961332602949559170490252762081794905314654233742559744872170518558053408668270587383681288100715990935321237280795284689515380670713623,3831889853468548965494113235335660509470724491780971459754165495621738562350520285792016074153729625843636562940615212020451000934866534,1069518578137005801933275796141201203133547789278489569215426791241880971116971677864141285927811040322220615389537384382962646605631056,49199701681796821607317431649875111749792099441941788049657067583026632989929266409222494602119165727657990023119140088793285842931390,
2481758503725333037607933248514008878900054985291465149687048313211373405880906655865921241352799946274325933400888690864972383414401,413555358216656057400388038426624001,771188095338692235193078851443606411891084893156558798889146005920975756840432810261652672895081582862877959581261378101860330358807,1326158294398893875931689878244931265100217864777971750914033095344086595610795310590767178233999881538383434034108824934144286217766] _ (by decide +kernel)
  have w154 : Nat.Prime (repunit 154 + 1*10^15) :=
    certify (certify p388 [
4705719681024,96101198038928315414333156821338335421828032947302803067997606738042216175518898532644888492887916910063269590666772,6113290734921586507516637061952006461409937203423699587009360770059163072375582378164738328187823633445127689397291,
19414232828332886361741784351741156836638585026496946774925567489865176804873800017293173517299727291760015053199,15665263877029203783482145840977710986869667198412285536075546900927165460923547088457986724804546480368643196837,16285568122313816176373548074181507286912620830346337808618482207862309290032836503812767632818993011371234434925,6744285682421052775727549635867217712893900901998122872373258632408838697277014651873204733644566456617721619122,
1729892695931823617015027659038011279599004118625781558778268362030700413338931659868202611021386804511589,4705719681024,1286216120215794127528873558971574151775425188379686548669057338668204150049023244261642677307315174129073,1332578073007445808188166104335504138547156552146210564307600224895131159065261138146748077612854757107466,
80927668646186988039918520101438737017361734453193918472184641095761778061989946168260471,103335751,79940210411622669766273436438583137821152193935987289688173364703784428353158758637444336,73356001496822550577463821207745463410907373962520798401034551674341636583212992776132337,
517490141293031347465448247415241600273260594523883978563318346237469907533933,0,353648472462135681341154184971562335781105677762991632939322088886996312443359,182861540963761733330102483161436613049192784217214521209037016456702763182619,
39806933945617795958880634416557046174886575535641535442231129727222065234629,103335750,36012078648340033955594541284276840486689119355744127993382950514917079544962,34527248498456164453364395944390789361642201904667364482017409233046700700851,
18566666952247106324104773515185189447417145392742635401735585515577209611,0,16077405417192561922603624895936475336089635811594943264775456325995777147,6252452382535190606410787934655362826129233061548116867004395780147523295,
5447887325636194293011859135589068542004468779335653575590561475287,0,4513892890169452179707126664807017394980244509686430240179969910007,3836225219833871520572479998249488734297796960197300678175279741216,
2677011891194781177383191529055664894277284807001405804701,0,312491131488023634079633260522196637188485037528933363711,970275312414007659388379084191014973904322027683918407781,
11322879945838135465298473211789159433808934752119781,0,9295194795969322494177959906601566645397088133000734,2348094466636589695769089408192353310964127014551960,
34839630602578878354764533383662340318053683655599,6782189569,23713941645163722431662566588025954437216876454254,27435609398604639510198454047870743412735917925462,
2324967007179104327978948449923715759384180273,0,653655979908757331210116722469533334501163245,841971013014551681725694541079251106726147959,
16984464701019699675391306019473,0,5724858532285802172223308554453,1844931163400834932071680983219] 195210111088887172367313641656757331992400972441426799821896439298260394513780933515525630981054457299818389350733613 (by decide +kernel)) [
614872617153709373471606837089854056064273659662737323806679728920426125720781565102072853939529546033871022910192858538090548244506692793845889322137442,5065444029792406674964218714265572227998960811588264437023689019724707596492138495987527662710173765357177578119157240866151232504551506642155498382856,578615142779202537993407838441669162774544677287985064163149981048012967984985725043540232875404196481675043829637633150852560058896334497556192222390508,
848410969663571601984268579996289733027182760064142246791861700576158770308401875670670564099377883263061618906971645378329458315090133191,387241104337567870864842885997588479332198565902113650531773777465015796877878199848070148370809639340669795977550727228860297578244394896,546605737132412112824935109105148490741043585630792448282747257111465021010047410914422540279469855405244000447488947516073282344169028250,648420264887993963267989772840254101049036561074007926316635584065161549733067291429742625541047795251836408139874081808786348727101871848,
56560731310904773465617905333085982201812184004276149786124113371743972924006170670197117523290017483913899417921950981405162528647897279,4696555911118848001,989044330508817546451756280753848764089218505542290780356234789346513598754812428754637215160221545440009013483300307274118612227833270,24656633762507886626843496444030963539987953730354377997298543551833038156380459068067363087347496214308070265361402443050179673765723607,
2708637896413853960182660434808336360060559693111017560928723940041659630419453319960281528931231481705796132291709474666289,269887608851144550416254452234590009258049683840679298250907024666866442326500423531652525075811634064565045901125735929032,2228905177139632782973498986124096806378888133702134550590122520672248643998382337806668726201908603305754174126153333046971,1694360732630532905176750583184526021935875904871929878543764330419746874245374842083196220775478132544090117119589484105819] _ (by decide +kernel)
  have w155 : Nat.Prime (repunit 155 + 3*10^20) :=
    certify (certify p344 [
1147796978307654147848451411934752178355512222128416162981624220813088206631235178700077950162839602289087513585194206458882732156098747364,32620615033556085994676498550549283503843766022680663033477396928611057676628193781607560297552380670533058916783564610836103236832102028,477520397915713645980049360009872568559090312768551973553722398470633358267958091586132120690408969100803763616555892996039147202735177547,
86164875465094506373328357458389155796525022231522114087314676144139014359125661029146114288869475252020374769583783787,130003423964114190336001,24119949909078896170772758342520195520520110147576244662681399216107747369844761818603554093660943822297938231349560425,40661068556323573863370018360024372278068159642057389478673610924117610543484323679795572247629407342575499928660091246,
141823293363527112019444145094434842653603226708131522901171952401191497697462233627629208945220701641888733,4705719681024,88958538772031337695635264026334068593187511179024775357855910385379126220757097551542914601444991554312246,68150190457642832627925941515654988149061447179084203594289519143659090323311326890048648678382178196970730,
1337122053541048802411599896083976505378342747148516004355672481994126005565109028795113541646980387,103335751,1115052566929877601532964873069309461638190801928236708901600465074193603299066191793204130611923152,383512301564469376432421119201403121065960110454458013446243453673913810337066634422721066809201707,
2330065388275043244387564676031767951192387756365501549922424303744231148377119842565043,301056001,137607490530320544035823511085565962323850685968302000999539252210196426506967800213615,1631258864514250235397613886325488162618716046214460830269187162879468024568240184456768,
4509873350268552135906574952064572560024262500669483897226577468012413771,2410928426670504815636865849055545389648868611797270489974139213478106685,4403492794445132309247591615517494438120018504905591324236677315843891921,1338146250578587366785233210755805051676517923636504735241698680994002289,
6622866785614844541137253718771747591975592172701476693730189,1924160730370942378756103717520744329514396925899250158397213,5942316976784867552813621932640745047374090634432305939520989,6011453358914491390925242066337138496973820132527393846485559,
238149683759530033862522429065027475918598763774609,0,65788609338920977941504357794413166009722046075690,83494358960743936869607437499391308899015772617729,
1603043085059538060880866845015429174700029923,0,459915806620546231173744522774769579982985984,439853311224142036285109504126404181276292055,
3175417983236973432352152237353800838221,0,1972942240879098159155354261443718366638,1117777333252077713764492033910521994655,
66154541317436946505302377016488897701,0,41914513494724876991045779249726646602,2177198479548336198217362923236960584,
24357342164004766757527550442130369,0,6750828525525917323593655015635070,16083475232928999295783148595268953,
51071448567415493922349,0,50377272154462968301990,21478561872211235518488] 1582883466323866894422005318304740295466341117613589178873896251786137281433940609048013995917788145624995149178475340274013923973594669253 (by decide +kernel)) [
103335751,10816587474077925473791174526008300232515101407262436247007221518821811575999560878440406938672751133140256667987603321965128214500587932485130842104137839,8310810822618492768177445646384474093609877050646351459103580550896923738596016852600767532232234857069383881223102578402617867265053760132547116518946591,
2174123649890954654216069278363138829274418408878912270284269276171622190184330251463514525005827928857719970721645761377807465988850947285645228289,1447279352144012579173267736560468614846074528732803204243229427185185914392448987317412102354034351128465368976891251729663701021949733971146954675,598176468034551873465188554488307192597386086606872067336305202913933702781911483303904599456898202598614777310915753396001167740046989231527649001,763778576806849095951004569722464525726414091695469510564108532005731882379669554977903901937058009138606862977635161952187671091006232062261618389,
704383142514120768017792366645609431482521797338047184598883832044831142418521181078987006579202642934351270759421147466301787474090010519929,582195045997485993814682155710402840195596089094284045663596163958403725377373542129773744182930848485870306324683237560243240669477684904844,83049092875258266679055679075843797824529882444588281516240175243518608803525120044402871839827781872230370771471243103674569257412771775183,628164771719309030801356284269790131117243889863163786715424075138701521128058903931100887023283204949907431288887145374999596624365149985576] _ (by decide +kernel)
  have w156 : Nat.Prime (repunit 156 + 5*10^7) :=
    certify (certify p401 [
103335751,1452404405894793454864520622670495633997341335942401469847122921463119762586656854902836446836454753460449566959958,813094965790296392090794361136627446674414146463671538230651317036220635461998465837537873825347872708220558182657,
16151905708410610233569672238339460411493218692397593989538651771078874403680055721196957113619212725701,0,9708632792575931295363580839338988707427783349600415900762028611757551386652733920734270483039855807642,5869434368776435235946739608521320923319277792691188924994017214256824106267519568184436827356221330158,
23362316198992633237190933979855308890840855335592358446324726510044415475464489917527341,0,14219712630119489810782347954703470825657059833831911347109353578884348609705216143410703,11097656328953966198885895156606331040008230140436067744302878550252304067013307140658887,
1229595589420664907220575472623963625833729214696546146889296279417790973206468511162857,0,576199724276341276029418869875865518629734152370426763910378155805894744487971386142039,1129706060454328671934794905482942730794835177084714562455922921504984315379618156387320,
19004390027071537059135139388859585768247019346418989846997482705668694335182303,0,10377497561219686091482152824316529148054262589691501551200080883461052082278409,13924217581588863783170903954389246090919022722335015374682821150174583126842314,
74559291314401922463220588123968644845126170870357664450056607177406233,0,10712339061879362457369067272417243538454008399016017225963125812030971,2525627070358040492637648307308691097550664034975486566794458045807655,
6351417609200265990563130430528038617351147024573238000405088887463,0,209417265844614657759845151453747081848954727423783138760415437203,3039277569415405448502401022979202195656208617612646196396881760576,
1807975408255128377615465536728733932292322841704079852194014867,0,63482262045531664417392878752379687183139413160862324970187971,129196281650067600213484262286023742486584159112936156326828560,
16779198413519395435916748213277075798170004617814193421709,0,6930393512925864439365014657042043415640209218337782534635,15712969273530036492122981252734650770846288078862781532096,
1540365226615202004582461049621509005099924157147778229,0,472059149331809412806603884055419369225259921337336224,1046433783878697107493260656841856335352945167958371947,
2216059495167836782156118970748691391117808356739,0,1272605937180821784489529593005915491794313267196,2126943386194273468228478698769814225038461353362,
1281036930655068633561579413496217186327,0,1119082959850312848885800911183207351178,1124491867070017433463490021587716024446] 2429916570003449393433129226751061626068557356192382143750186388411869530814463482650936019899812661236949745313859 (by decide +kernel)) [
37916988909961744327068487325839370996817289218897735377510072529425780309208287560660668180917790163831734904065294449371055437644223902297090033888990864,30402993400321062400023747345016452395405799400017563530004172199374414633983323765751804471138099288909303415567686177713599244730675812242230149642605984,47940605407847705359633945974059698736481872807490179279516267290343689824098827763046443995495420523881740924247122170681597342447407324262883859126850605,
7922360863537334125569419687066745890275302040007922360863537334125569419687081324120618264529614613496519590410158915066716392257635743816442755335821,0,773646128586606129717895328282745446195409471323801242159759397529679200050277805405334069993988330747981854583082966494221396270728403096183863782486,7695078906813123406931611102612544814605425127904109755449106454677420818602228044734043862540237963018753224538170710164074708434675847655361012229071,
3156184257216254172100737569585221276041525524566968584533953874312326814010796311923372772952585042381309075639508255206344647480309,3008383996532028661499758164995683804154478506083043894508465940960154745796426014863169656952937176546231535171290008499697014874434,3109991285516501572102123543813450155084894185543085644672868045497974403800284752162946142223240653108925876046901952701294225177680,2280753660952381906873504645279439155548157964660493555512992771259624591922441242127722436992220424213859862508815277638958341263407,
4185404528640703695831598449508510589597735988222896359645234572282006083655084962386797384057745512473388854649141923866280869,0,658283774508196952535772247760667510620360802987360026546318241854621986421165976413833524933134516198084980413209201250599148,2558576925439868330384044654916893175149134157306636670858164741388471238151053084106401665814831463015438491143777424720380059] _ (by decide +kernel)
  have w157 : Nat.Prime (repunit 157 + 6*10^58) :=
    certify (certify p352 [
0,25704814197242299534016822526220820267605011790799823095328465821119635618402968675131292772995924146512730345053224,14772024304740898560282490559167268750723651946306629246624724409849061379444372010327842841262405344764429902220164,
628062835644864540389997873401276078949496751320427725512736190366855090894738045737301931550064482122250921,0,147660998273109393030001481647387568812106802759900910807246172029644578744316865790642749464616069735208993,256727738281889509294053195337289440429874779323591996054335193983823787319746921439331890994920155758578548,
430719308589703094278314131255624219193275382684914898195697720522560739189893311946012772447860069823,4705719681025,336376046521134417876488573398976531073102985715972510185629676539196671556966275393157988534938735747,155814409582618744338951225082141927051369881711691792635151889649487723700792234471113493910315905818,
1133471864709744984942931924356905839982303638644509670307542623634462814602412731519169034750959357,0,565256575467055102462557578944784966775549009845863779203846816874117727203805891909499657803352,1074684725329492743687664582892493714179107256716039560126673504939654529747646295791700435535577668,
6589952701800842935714720490447126976641300224677238576062853195518360670668997300234983843308257,6219913049064738770684497997308411480856851796895499103170743719735835032395352453500116955795390,5559252143404576542839735556149499684632873455663468344320783953007544918047625085064221719176788,1691497160504869470626687372819187441842265287257466611247593167867066036358798160229294816438194,
13097027414125102224552472932179422567276872400801228661907789572734325693844212628229695007,0,9343628464615022416093038884398886902621169504717762380585620385802301041920859098062990047,5425789623567309994432192243498307501384069903628001935331442094219619408634597073786073186,
31788901490594908312020565369367530503099204867004396331065609788729727613149391227200121,103335751,19279477288636100726060184942940383897480885806314277472664884437989645084308829407271781,8114729381184307424063118527159321606027928308196194845534079711521091292910694538500082,
861586168299840058677314630911084346672807288109490534663848794464302684853,0,105838011218168630971541113345122628965633050083812407713579527952611614797,88733232850365433582211975077784202302071614949911994684145524961724337582,
35971366411983970385659428478251684482493500756357333141861304622959847,6782189569,35644402386645723706170309053818457004408794468940308909745440273981735,20504987264136647686427130890254320275008353896715008316075688880815557,
9820192850664474579759603734166444069429170226280693592203262805787,0,7126329469737074637769977006586454459434071060193193241504975005502,6031365873115972937020077636722379789721301846651842340828170748991,
8324323511441151154770842019114495772851215775673178779519,597747784149379683997149888713519168102817708182870145333,4561137837114286345906766400505879524383849618429258881593,4288652286276688944614398979135916229370520905227463435883,
18691779334034304887755703304943737131426025707,6782189569,12231244323604498195456730824209951690516426687,3247456454778914057719271995796438725994514230,
32581631352798937180857281817930307,0,14414409629013683255041975570098152,23043207130969413879012016087403777,
1817356320315433168971626281,0,863480028239371644937019198,1756853691352277209023329433] 58523369840892225391132536681923196401229793107581453706630151099971355105051003947322319051157788147862356011451929 (by decide +kernel)) [
84174624947044425351826445009706079833209405682299487887755331341598218957114513118471167504760966131850427956435661597535404026973141562596751651041547094,850812611716849626542145111971005167920851012101234217158894452972384342784442301229131503149478847127636216990461727743654656725497022969845204128802639370,939103170123325711935878342321745354753047228808610658452921461384184349212465528364889600845293442184312853734847473323803279746530305550028553766881685129,
667227404577473575459482816025254290372295543841711240793429464788875237416190004128847406426488996609273094902109330421472361564051148098062543097589,413555358216656057400388038426624000,283125052466195802883010970299019423659971216701065246372273315364538462381499976307158229145580637673479553721101954903924259686863709722360989757811,128148741357921771130402931283485898025732486662762586398409362849518530721260887936157471518426621559007740019026994183492427132399671392715174484333,
878214966132234698582635079952014847572435053253101139918992001722078032896841351642065122668488247613255245423148382333002219946822098823,398691912711619025101298372128256833554010321146560445852486931222057606610021892380993116487579076132244012858076862450338917220354762765,690683034458517902823927312109518746356776354022638297885045319413928404237725507735621713282982370290082896546600822561570729874424907456,124152816698787512614733165599465078058764766073173600862506875545429582118862875941457453572940099153480331267148496439385318567242977168,
9450689451956683913964925559627365266325144445105518231765098522136213462562270972340415732514796402200870084224868356067957,6221682999061221179067970787289355117464910344797315979019607906066543783399447077015387398184999455175189659554814817698308,3230631529263542552100495547492956987918355823734078142644001623913642585790939004015776620368077058508106412905154015974219,8790876954093946422773845865188410173208302002369441252374763434736581130856704043560957425487698138370175835054064848276087,
34491567342907605525419436349004982723814395785056635882354374084299058613292910745499348809607055076792124384421197105823,4696555911118848001,21720368649306736108796007864109859866659664771552857925107844707010058024048726977952750846816400887922259203500695114334,21879750348894662961928117246563144667745352614561750480650677047250065712840773685087657101874979001901871544836420705832] _ (by decide +kernel)
  have w158 : Nat.Prime (repunit 158 - 10^89) :=
    certify (certify (certify p369 [
90921917592400964945839339437106180374468103420355170155942259981956941195873044777341082927499772984702,166094573475389245378262333227050844502665623786986445198852007914379188647133901811013069519484593261711,84257524226117514306533239692433757615531598477451052815868304922951494975848241775378493897296067365287,
214500554072554225735215769532469909098120234569003709516000313414857537430937485317530863480263,103335751,11194876391697469786123939167760041585604628391569248323765708357694201568896353429192938678599,52141729889213328436331794703426042903574171148962578770256586709017058167507777518798654753553,
79771773016069684920985526400286623181476125269471805965853070257565743806480143086922967,0,43756701748123170569076881954378670106952145094797717189600176498226958055701321266837898,66258749070649049472494585856722988613818242161363588147653264151411548398090473619070006,
26590591005356561640328508800095541060492041898281074643804100859380247126735960262991333,0,23496397882359889675537159374176889613755839603168366453046452312269018186478995776302916,20352090370790185983742269636903558774980948169387337492093613437846818814733003624902760,
49825182526923141918259399627681571559956306175401696325822665482157334569898301,16039725468595446342128139724373483794068923275010722212211727176354718883710614,32967702311313339918324515961357227899142155108558327392943846519510190053889620,20567787615669473854616660666201194487375767048633564673268141745570773489377803,
9970839565918679666157358439851855099186906903006245067602634711891771,4705719681025,8271776007370571948612829726997382227567048001344937426657558202231242,4750710497655147975757188432460333876062433141598009131695715204900436,
1424405652274097095165336919978836450415714954826131832936293130926201,940286553968176290708076098308992154147914180675431256445309238290109,249911501905503219960123277590512508411347535772911527990429168144112,795539581710396622037240110179631043672721694255063149068522421288930,
1185322301289170604705198024238030965148763900653714366410337,0,17162672280076049821121428018038719168501248003877552838222,709573386269102989123832592362578493997324383438285192115152,
530691507299913457992614435558206135890802710660211669,0,49947118294208236504597793291108278698734385130551057,312293818272679840629024669126541241531778268170241652,
646713925714953208447769656169364225073420645459,0,625996081243160733001937054400090837990523124672,159817806510361934535899665395548344864750371454,
3216586694878282492515825414441769,0,2799072206236611371323224408853712,3116582945912295451474356455404683,
713686863740466494976834558331,0,31476980915405438252335109957,699265004538238486705666639445] 191770303373949186605853507975337289796164354942814315079461711611650707401120155194607522516278732266183 (by decide +kernel)) [
4705719681025,850607648313952832809747925056089481509274185738631046661879774809736338959120330681227524945325511779566670152667117868243976449,475358193914710173968349669679588840707637750728804265565738476063209869353331900032275159794792314071102658195996292443347135943,
364339132067649653996349469365346214600628455952922914759293065129752377886967752969890865616695875118100100737918216487893,0,138048025900490737196615901182842403614282680373731239057066658186640499918377530580106405863902901383556290713822832316509,308864074345528204303119915922252807908878806617487461849641181299757027926543076045312528194988599499199817707537822404357,
2634468803138532679641275438840656085096773291921899352547727193734952058734687005415280714845883455025861132937690391,1239245088657682762032955100172969926386376876032959492519483515238428021798013223390008146916929243880488998729021157,867314490074801754799146270908909480559823192833323893245612941649803674879448833900443098805398510097075448266014503,1662324869509990679378957115024119860547001661245492856566379610688911427458384484856461504180999805743357409061876885,
3874218828144900999472463880648023654554078370473381400805627311207940550144622722520238372990413041287686432130953,3506143751666276014929882926584211885680678836710006415174300806072119040219130888098724976001324646988530432826470,2724935885339327576044558174253976867794436439263757137936521290257400110306997387697667333682045157202725325547721,605342199166287089928552108677504411387793476696883989652434039839937269601360931606295448068649764439414927205005,
88050427912384113624374179105636901239865417510758668200181799983000794352434473791266281657303529647426015490323,37732027862840101150113752149979178856707336400856927256854944090970275523376193028681930513904167021077168561869,30045902052394062883831499396640795450076467216629420845789710565041623788068826151293604185709357631783436435808,19340843515296916848084559778300472025957813752936768918852652436902408229980591017888982326045578753296521937781] 1652256103578867121894205062603683162440974010039148243058508492858737776931283480024220635416180013027882338146373053107547726463 (by decide +kernel)) [
1320892247102454194489240296959671426772656366098916973034029262318563018638753897556162484472846067170238249355235283264939414462266426110284232480045059695,3062354549344846883510566219765102634674337930608613918857525252365152075629325950590068508140697432659876262049614148011801317787484228612114864230809367449,6725099952346356249111443535910798830504484031457620388379455599115253452595763866312566829227660257947730866081755706773009370563616847829893967783544741120,
1845729873483153811185783804602619064850254366493919270617757852016338991473631700223249638254478470841597417959161421334303651434489284566661466270361,925215160980279465780415606830132383428819479530211707679121397980395944311140917009421076847188704242916940976564906968950726691991906255304617466439,73688917800896283413647775589952889107812465034019036591128961596638600538352416231301114998747021459875575678553448624910790971516115869961718831722,738505830577056818298951777605012096359051990582801999616443704958408726753579625690541734072993423756929484846810409518735008117157825761269949356793,
922864936741576905592891902301309532425127183246959635308878926008169495737114196021600544569974172346369319459444580910976257039278130044801909748361,503689433664680307354869658733474012604433793077146647225729548674525408925732656710708931458684707883723129257537245575974478903396131073538170753501,30216813607591458551290165445891291111699716097130236986185358804229274110655864520773907025843832644037756510067452653283705942093196523679340630500,254570860628155846664726956202430544706907457396640624114024478669868220578410355864744844527022613779127554276640977562542830047662465715553953383091,
4568638300700875770261841100501532338738253382410691263905341217862225226429395816438634575933119297011620905376089574125414897347279505626573725281,4379937883654455530099849708271834820051130525695297860543497774702321348820214135123061800003058041921246471382784578875725264366702684273742852128,579557331937541022926580990223151118446515881018034272733565681669066716134275766272776453587599097143759302124038874834409106847640474281673958220,2812294251116510531470653252833719777249406480434591947587860946097059147064939628888689989132439273051028437633865917345823609903192832602679550411,
977963636887298324842315998774191176468073751961742146913656723612151432684076252549997300757661124193917846207576117585203964710619216563503,345349706447399218825410745178847592069095397654917936899505794519352041383944647241829779068893941879915905034467380923887919564457944768576,153497735971847837591466347265418728808651666792712313180986986800987324001640344174631486121351999248804670464315494368255186730647246433379,431873270793707225728709507394841283318016764121013537614277375565525600422873195097785251154613417420192385040283808017940638204862258892252,
488981818443649162421157999387095588234036875980871073456828361806075745471577245669078446541887600784014355000949119732241232096386425946153,4548427120699700032115763531205573457484707805682458663963316897181011502392136141309281390297057649384076207951370649548383702510288939018,430944974195534083845910448869913344723969464800601829053316399013157981735982106559394370005564799531702914044900922641443185342965967337805,150038402529342158088385716773868233865749569099960937711950941033377400785009045688965978114143943294640211712920344188252027712480968939009,
213141037361673858724352453075875127954885647295050123354547595579700122455624994591886957753037020008228130053659049365958930912949,0,62952279462539050181544281342695486808696060452366308490403030118097919930076094369875635838658709389289481756589014952930895676668,48666337116210902771425462480478735281935789617481697561513316593317383428209855330703727092230853030590934593976908352468845042282] _ (by decide +kernel)
  have w159 : Nat.Prime (repunit 159 + 4*10^40) :=
    certify (certify (certify p338 [
265888716348809629635268563443405737549573045056234981460377464752047478969599430562284689240391734164402,280686605741379407850754301761941420557907135396337256607782058488796422830691666308960725676038007639714,117359225524926059580393263799994623578986006770196291129652368071722611729948969643946765727821908644573,
42766478196822890560398916013196910240654926687448184548956829384370331326146199605298788611223436527997,4705719681025,33771876394027109011054653976463697754019032410899361012040458802208105813043907052803546988277119784914,10002469104413389630421268883518261477793552007133997976123372651173796487755686946659546452971430147372,
209865925001584505645298439558332074986038505679891037827023669846904974762657779733667124151061179,0,15996216048076716684628293658239222186195353418842334812627032860445940528743460472718265613466041,113761540739116089264437575816705756107904805478558284036236589298189403895041328561633333849177531,
1070744515314206661455604283460877933602237273876986333690856136900555387979569351610630283642029,0,574710707161579566017819826075060619989502088279490360695172785945949001538440431403181230960980,193743810441020779954008438732543842230353041350826267423748087922146051770062874870646768676795,
4053752653134213920848925475096543372277698317975777670627002519487553470019212116083,427317976428461040090414419393919027788291867047635663582657547311384727751935905224,241893289201956054958370424459981217808599530745825284993531283764091501798966271484,1397435579567015756727324154387244565528064168946224143595024841998458992063911867219,
9616946637795105936017302111686384869266804724166173773803342343,6782189569,6581981801463189104760815750282856309215359021697033531477155604,7527036047140874834149593165860965926555429018253275150891851052,
489185399156844611883657439311718377312482633082382853,3,183009526027464031979505791773215850836773301760798662,120079678611038183230693555430607972747458994338741193,
2052585997974640576465630942675109463832049,886097297009867764442804069350381073015608,676445693025599754168790573622990911326254,1469905645103354650444048790001156165585742,
749118977363007509659677240967958380589,259187673177260098782669538196896418940,136004908226933941045414301674693181360,701689199607859851661187148202833806043,
13965157476660219784697047457774093,5391464422738061274884269027961954,2819181390982400941187527248504177,8898627157076660895113400317475249,
241420150526209510048373,75752923440565547966864,93109063538264387758120,112211556901703383522197] 727030129345989139526781572224347474091133753686619112798937426710365455112169211482599481406252348648889 (by decide +kernel)) [
5563024455759242765493355632747927766483959201067483004080575917649454436076215526261659166597971427326423739440435254222944271080531,15128811555280309500926798796355447202184618046199994533687698409255209979529168216983319059866420360060150348947992415390352184950566,11119458396564959928541486437465074225322888836046164559959697820812469629964225353421048972121708173311653901332312145226088662753851,
12776148412896705431148641464803791931596534922264408836617680202493322023497889970346424678454033822470098568479407788969,9782631734631915207231046267260087986881033300868107442503172179145288306180662158782173521088310688993337612645035401827,10272346494620902952046614417132325190412470602163453055040711254596654771332381420237673268195429993741714961656646787690,4903327888844720656937306031831715110390678277129995070630855065565404977616752643776568755038959675758890322319330554880,
193937604775094957982145795770496939933557331330312401171755788382511655138221134361244414494584553833178660447149,25048081384512932789395296753205522985730205848196827030541014011262793163351515052868894618683540485522328146829,139013204298804822967716380096559006132000323738006264593171545920032997559991871346795933179987182183564480640816,39067790331288669096134009784286887310288142978172013291395095355049990896043425723001894564268251538989332871266,
7050738194397402675130727687431721803735815143252832151972621630758618402207436612703805832338985357032229681,2210773540689581466038543567333405670785925680414778933678988440782002210705646870044740897019951998206208143,4001768909283656657873068750207731258257592912380848908536596381922005494772717273386644012970754242770611356,4896675231695373657468769268167290463817235874757628972498895331128746716451659907571623355264243640021920859] 25439418681315724448323268463256398242138235933867449684391499217585767343605637289266886867425274500876093674574261720551913908579081 (by decide +kernel)) [
6782189569,91948992319922889166571124327389439691707457899946668301590054511847503935480458300256272972429155802654854785778730678639755423236695886556804559999929679349,55020933411274158777728968360209319355608588580401293903665711581611656523125899886707097769490012642872408558389797489328451439421720450146803518265939905067,
7538903986298011849287418271872720141198243652491627368621857291020299886141440249778344981029645379438639113412748689208330603531782524117391646302041,7112070510685454913707080882799618341567774918684047451451107291379874795148951600247598662849457587076147830768294217457136614760285995879375813664877,1332287845493134740302081563544995891291272651237659909763870750190624192448021800955528232588680830920512925756081600875361664272521058763571469018739,1332477922443188075074733060670684968579875806966258296199259324091086188505568747097790066203914932057076377106257771854655163168451276781933583136606,
20347259970791801208293977716977372234092940721195608694514232443268503816726243797032399670932725239155525749318596502249582406335125332679543991,0,13422042142359258039253650109210533610313099640209645461500988811516397726264819171931848540475796877388189462000671698458088646047725208108002087,19075447751304567871137495626393050336835279328597349780396482500242450856919595053539409875595244092182026744640113632276427357821449979727868506,
15840693542737719246655277776505883826609363166008385171825951907303896409492664916033340570798810012410359573172130984175288344103929966811,0,2868814490219153786386859394566579654580248154995459088182486508010096713853667991225119073053310163017829715119964047286982296002683006297,9017117635384906129282720058468673622197537434584010456036502191165515123049762346229758526672085308195684384042721004834810358204498063909,
1093895003296576151277900543920025124411944145156300336428834466356184119654767437807936814692499349394116096633885091758015826373619679,0,480425731650530921246956873407640027174826694380868476415622894178812665717929277419881792931889043949281406677103433894043002059397160,1091544358106594384304221533531871240565783285214669334990535304728886977358281415784562039597363664427724403118455250842855118598567115] _ (by decide +kernel)
  have w160 : Nat.Prime (repunit 160 + 4*10^26) :=
    certify (certify (certify p365 [
0,631540515456602893249915854903741487794360713573201628773322929663184673458381230813743646127096976,1819321200244689055459199471087841128563115359949256753487357970990249173994968456670752066828514237,
1002247400922801907334733472605964646175658296009497492472934015750794578815313306061425924096413969,639214949372715966547438845850352912081071498825008785736799668625786412016554992185906613553205254,665722100266845561632522309341297136383712072194652617227543266125580310645973693899568629060613580,792909664123824057243216125195882732250526092513116193736123850719017493842739506421269447450060790,
770959539171386082565179594312280497058198689238026304730828155092742922613280171664016898263013,0,591920888529499135460621139619078390026532993504551354754791203665013230679995782896841011565634,347873613445405147639908884722181807755031778311313104221982914619735385760573398877177093932514,
43065446914280134105436470371283639523458555952246195420804887855585490016165811,17590583109230155264152288395752109657832838135867510103106168956683491075332951,17035106300707486457666276309570947396262234038377326751143264768452330805763188,4672124244074833342360685211468357088484251784339098720299730806979350397907410,
10500284518862068705365164328730869644080393913791378478571607536460858651,6782189569,8002018835719869507885425424254288820249705669977754407324437652786801667,9184424159562762448738874353613252869445142801940147619333229975441815886,
129633142208173687720557584305319378378466790221425609911477494978622309,0,35652169843734673106063947503750968155484981328314457588104407125838623,88501661002236936648167982301689792279641281016987472020014942479675729,
6055076939986626545871249675618635985323626836242838569943346333567,0,971187007645231733411100816695342898270138884969846323982156010503,5286107601303666400323019453070095685568353234443141605659204569502,
296965663413261399174147855716722984371432640243045063,0,74716391165914160176068735409175211035293402086796134,87665944456190235522670763888593090922509734278399161,
2068641744947183144105666496224658940003,0,818627695092698941749250292910112297244,2045666633480561123826314905058521817525,
35345203409227192553871259,0,16087057892760815931789597,25240411452519238336447874] 3006742202768405722004200417817893938526974888028396603119632218600116173352553270382078552874877639 (by decide +kernel)) [
0,4786673984214922035394393299500466097926356916583402050174743098008241930153799924487698998766315645865937289629293727113773289561,25686416459208873449368108836650185788609982774472065937147174500831369663235030490211049502461104205545076782861921613987648254372,
376672710565463293820443094956465494626585661043885833996510507053678747794187297301863562696353310360908979097286871226171657,4696555911118848001,19622399325621884489321123340775397868543450139205410420311113583464939090181244693904592831848105442521343893152085678881338,286513864652450565371484408970560418190517410826241287764385910590877485505411388847444764827342269270109519292005747138730066,
12259492887773552025087958387363973305586065289080414918260833771767843179889201095844510749820953438645149887304513239,3263303238315790814942760467911276269364853469146240732538777850875802914133442165580424499010683539325706201263178576,6987732490045894174323105506248153087684514048740236849551771835415967879094606053769988829454903055101687671489665392,8022369226516943505453723980543701012476953725821273813919341553307269617045074786411725822058029381928913727971840109,
44554375623363856493679843534856240071471900831814502643066023574513698110823765058788831774781230159154999386321,34266559098557075922461489390396527941762957622087165422448575477419019462345210352731231127959740068340091449145,36716974486081764913966142190513376739469736658313712650079121225420496605300972314087543800053195505660973748105,42804793763938713781045223175747507244783180562972322687529203735616851960648125496009593876621685373343611643522] 61564517832951017131894680768969589838253040197995832365891666804250910866791492168745094194756799214667824273895790591791827586601 (by decide +kernel)) [
96885823324618525998798406691552408187679958517132331980237992001682453548524778982715333447284503796712094391928860519163298875561316936862077574876838932880,253065105170439594946883325749721096353232621359567651276490812960436133125215763934278861098678718211922419865822891491059412040490234741439058122612800775265,1109095615375396556274418144364328502077463177051366762399558153640496673215561682065442371634833119961107393270386733476469469643711403333136836702899724638853,
151666946565134880638351322011902764514992426559405025944013350850369407357250930384238101277872150538196521351017116223929552139144615560283162127239,56158843154570009337461158039097418256485451911942892599796595243089260120005314081759380812251079924160879813536025740284402306674857949135498671055,132624673079207619801657330774798611662117615788298792283476530672927885359360386433808235257411848680817809403985041712449776978141130273248588181911,29854041478429856748149471970510833309825579212860018202971836743754060406434923895057177011993040390940534176813777015624793479287062269611318350255,
294600511634163000211469662258921703659531083585271067751167008921972475264026849673926186228027310816468952785941434783749761791077680018229,103335750,322138043244255354403868746420539056749294843624986503342064905637718957654806208821936074189663083071511707634495265881071380278091593647,221319735200332273080365319246745900496823812793029197696562614235187427122405871080110234880721775764067680344890423400615880245347314019171,
73650127908540750052867415564730425914882770896317766937791752230493123470881354611807061954128061306963031822898723627848505748100335302627,69424025571534389712066232472300603871908622997745346147319467811363238226840088170167683937017529739471752331888996833984636724830159188176,530911601810546002003196290993267385492757529439461443753113654338986106914603456354422719576815627591314937473032222632452089957506399210,64110030068498175660422860996057615106990232755703047083984476631671210301800135315168738363166828204881213882033045376607940393827490082148,
12275021318090125008811235927455070985813795149386294489631958705082186280788722226177186431015091634844396518619521607288306020512923531227,301056001,8697285055719934540093005146247226418461289936841054159674382253027534268650730881603099811151189512358543542520208947788669005884835754622,11802635125222669428030311848338343477508246002971069130352836551599413880905845994385499694399336894845217840671709619305744444964754226089] _ (by decide +kernel)
  have w161 : Nat.Prime (repunit 161 - 10^101) :=
    certify (certify p400 [
4705719681025,1590837328901143198045787625352505391551914697517129048013629160718661341770074067281376067057639080287621091323891,5941869111754302518068691279635536831331603115161935662644617622114339618454409100452613910468974019458172338828429,
129642084699594102355047845145956409615487646729150602017872056840458521906896827500717897739920634238416221439721,130003423964114190336001,117126672199306486417194896708957509716570550822884783439158447226231613525542712380579031833649226552269680232221,70728232009206428599291798669805132551328510086749686601828729941651033807377396039490357904340949005657993083586,
14973124887985364125784491887293435696792362677787262772617626720449305452948181831436278017734446386529,4118038776437990500049269090054480386970891176632243466496108003826347935251027142396637697834332127269,10651382234816936372198163800610797046727574153739604032269301315160499674616786053559032760547971801222,3674508728214878262126215202133422642270580797995533744821819015911242841362800366127021019856237152272,
702699685000251742340177017425072071371896127172295348720904832946688443583827899482723526589627583,0,5173425476187211373014506760326477825271149773049273318735307541140252886394085137828186496317977,186380673346369720321344739282446560291523215900302090539075830041116942492836319135914012333152062,
11475545019348745486617789065284143749374094953095141734692064280603172622263300597,0,7173962545823421837460138845758495892157331896842853406133431911849752254053438143,7766882454649163545151835448251827670159188223089297804786419303986730464242254875,
201325351216644657659961211671651644725860285935529975758412180940857238404405751,0,153602786061106749956503144523942341084794673835689575970109929067000958978280020,64226439281348888611124446198555556293402410032744390441368188744783295592321285,
2855539933068000476912437343955658279218816376191636122286561184404930043,0,1290990152405521157624180837865714179619102686359774426699853619872280845,1924002723651039177667339351678704892559433566574472213837036930637367743,
48069825820954825885671627229743086031202276958498076459153150638209,2936651379650277313664970683482764879242229671164825323056249447087,41795415857508874841470882060782812705325966300203412402290928434272,5307138794803857844759542386368016872651661776671588071236988135192,
139692088173997009310500158566476384689466015781565522682097,2,21597336664364594104246715263739355131255240635798289849880,10266195653926412200534892268256202030095465822981415941990,
10412517748280561862305520195129539565039089,2442169348582565131207718267674644763596994,6702172534149614139168724371295329250870622,7430399905455099875040034028790233813520123,
62879985749145646091490024150113,2,29516691722371932203009052023318,49530409934747573089685228300986,
3759811252956525568960589,1931145273946095664126468,121015123477346243622307,1495025387302464041337519] 6352462150280111015397344412151864071158894689728379498870884034640749435502822122476461750974949456542381677436151 (by decide +kernel)) [
5512969268736586608568942071887355378984665271860415465177607927833119773729748109915798201486449788826643863303962675076729349082592144896440943000023611481116,3078938351758790280091870353933405027670780733632619919314313839091021537272107293570513993918253750942618306616077857275569248233736291604112066857442217567062,7155148455114897378899084011467822538296014829717178442306829114855350934522070262867755070759653692895708240805615870014015281623737076489368764082769083450725,
4726210407945389829488987202746245996263213811980116183466794852510238787058450274973185281593641127257033131212347787159644236427814709,220259767806382299930884540642428078172048566544838892488908742973175319316502508903330835666682762581384419627506327303216872660539216,2299888780039624261599191026880167818077057876349094112318575184495046908404498713392045836367099609271820759995421288935986219504504791,422664931889557715311019393068715510818990330659519417568028514787849355703782712432554802997133045042611206197118428833593583237423632,
472715583911321247198338387952215042634848350868185255397759037058426577267967192401291938922638852054958246597888801670336774464881,63088762576530750934501265590061273487837390276163229339671404950124776298334463363383034746580253806170710446312570672289771429679,122528045164351537758933616527619210151680470412887335932884122713067393517050421221124196467262668374249763012143620246638467161304,60573568599094129004881840208230460374760455304299482542732617267409871683771521613057699541640320729116549056784496449701464590454,
3604557168415168092629889621927702749502838766787252212575811678476511723183658306026630511887119924319177509030130455198007,800711329691983946692707996962943534612876283487204893502672150279393700674896257783984797167100447321306521595419726100718,122212098676617452309303643698964484422944232968786482242662378484194984562500318024465800496071709734192040145255302298611,2917762856586065088659686272920937320965048470764026496272936797125107597881681475262547657467753798879171044898444595575558,
203278788808963552492715021188859650277084630071308143963866835180138301468202464165727219732210277271776422901494073,47409910529112654047065154988330457467001102343111248448054014118940510527296416285710445792021250071897632640026539,40608473821447717512480594102220386223508731517218066984567420191228805653846212263159893173317901874706642013514342,31152878569316659273353599981995593186443654571032830151477489372820866166885125523902992213159539019600665440135916] _ (by decide +kernel)
  have w162 : Nat.Prime (repunit 162 - 10^134) :=
    certify (certify (certify p322 [
0,123212466923628123875835238952650503618882610152345388312038201911187472562894074336509536472300459094077487239316,49475319746288397873598546301798250381700374614967405418323876865302333985052339005747926312173935280006647699733,
14891522517879596960162743574383423720266936818894044950298664512234245635973835227496485277,4315792763379070709613806986554852632846094177216260547713739619716049573934430817873956058,2466571497009461527442287885654183831616121553787035850175177308540454729667383384969746805,12483580827862828616486172180103775172784613950829548895635005606930735665598565160305296290,
3743417529010543793229571096467531475559701138289052299459592002331452483237787481,0,248113037184537694598724578099012366388049520991755684134826642565394237603510283,888575610011579569099244871921989552499068906242784713623183068540476008449194364,
178257977571930656820455766498453879788554556873763319968867753039180325200345421,0,75072233832067721568562619432135513257783923297922461344872855737885180086855012,45983189561980917362007935982564066569262248735802567587654935022714807684012425,
65284571327242096827225932313618246861531033232202920461962207841059611,0,42808125185572416145625751398695856085368836276405069637215533588757382,21268864499540644472503063367968524509606519523312011634251909406788073,
900118329383172383079606309601348708423970836838494754980981,0,569191293251828581563344572652120542555207718412739136740743,678124094724231453398221356835799216224143281954455496561837,
533561546759438282797632667221836365130267648547874364299,0,363571368654361697692092653819545029848132722819177960590,159499434049894613560245812202560213567360752992487404577,
243464317431466326995610238845332398758523506511573,0,126395041970621493558904314993919237285405981566255,22724537134309134448084796621064290696047274162772,
480205754302694925040651333386622039993520886523,0,86361305371432758570859474075012544633597352821,202799076251165281811124358785135097206593016235,
817376768203136300576141347459537,0,234799694517879893467543902346817,451499288230565441278488988439237,
5484346207976650724833,0,4716738151239709677555,16524501910473798235] 250011501753099659106921917155780964537937591634730517806975582798441978065180756300746412227092343930700397650513 (by decide +kernel)) [
0,66479933666719860590537989797722357077980069283378736016835362838616047017647485486164541879012662518813528437955677346124532,79914484738618495491037106495897157610618644066580127795805632705379718440575336789229787995086455716920199377104933635543042,
28444344291096656842692824464229533766409457990775650309920615256263499205424247704103684937604799496120049368440110783931891,0,1396604496572439277204547094872536052354538104405936474090527893469346681751433737989948886926446836545146550608499769221868,19494242979379756856220479377121298021265475769716524850793794229313188062198654012815934457189504992678545696759347605465969,
2188026483930512064822524958786887212800727537751973100763124273125132188599491214939028257112755954851719503544874727122101,0,852603773130095474857728399104439565566510627878560550102192143242363531523907096792248368103760726845589730671848571161565,258543087027561598881604072763818445818437669954520172003619312015515453861016028138236212501870200085778182146576395170284,
15988735560114229399205870445946504244130184860224286074791916454031484157521194345025195395862377469077506115083532573,0,5447664438669953442356071513070943242947551107629923534972433971632062044987693921426629477026888087542586804260740982,8725259750751452241891525430437669036081816362380686004254307363482522152456257237614030203610103647892404029553375739] 796441640150706391595399084998426945459464823741718208677777228325572461104156577187289114926936770743460572606675918579615931 (by decide +kernel)) [
3412495218122651922917541294541799969989070051393205604330422726178015754214862388026910740838025162510224017529706486798712751038049631172072118598934685365098,39265532715260408060616645692898293722841889950796760741435545150170236119021914333445467715114036614724284266512620136803591234742419409582906896651696177275893,68755419316192579592386767692480018645854083053667037778218233901085630836664951655954898138745359576454055734590003797122204786792184977595431361555889379239550,
566893424036281179138321994954648526077097505668934240362811791383219954648526073990246764662105130980754638979265243662474802533190529499373466452486574964491,0,556963085284097404892378892936477501870496257619069827814163064270244578039211263773118731127418413775230408554852800728106101248291522705893569652902153127836,325626473570858890855633511608036924752366602452224915041166157425222261069557818487671932566859448830584093725361101997672052577121871854146759427103954139369,
1046967869229948122953241438392897214105155852659671816488588972605008570315974154346883647732455581423124934875007151923026462644575228239624437,442591528272540119616415032163223524465200449638339776682597051489019526408356963232783875516470275873086147017353895263272696378673929522367236,326813402650912435594217034640920721721972417179697394226102750516253822939148764375550297065554552742274271190800303322500950440013872947157695,685525730826299686421071627703643904296228732224348183718433609519979172536141548514924632041632321615382407192277325696281216732610293800883334,
260081024862459150985330294008114979240116767458734610217644808989840772349266752854843696715114593916772625993216917772936529038150411199,0,248856016919732718660745269234478218820498087508189936574778169994715274618138869534837416896085974291467642199555021181722266243342387331,34562910982359683277234263958819353170047191727996178083633308475840406781820270784056119542601640680810140903050455456929655764434073186,
35351505350341056270943359250797197123843518752036782685557266411559043489612898317545896953214386566218794110243514134642480366490409,0,3404132278286822781858465120578337329020087356844114318653379032053507930825997412335000203513636212430794704127175231624817257235471,31367383253934620562889401283530991942460767918121765229589481869431922768558471348437611665360741516214056760049116919391059013560158] _ (by decide +kernel)
  have w163 : Nat.Prime (repunit 163 + 3*10^27) :=
    certify (certify (certify p397 [
130003423964114190336000,2690903612385282715346365439376088155428365224065722505658765921713006572424221113108806636496104813447413,34297227581926728866453094817349181516003361795809779967841342627001846481689957554777022766471233788811123,
362507952113577776126469341226167448308571253042593020877093861377844542722642588446462508379970617,130003423964114190336001,190039534584322920328900993780728269004773251321380735556501184765832218986305570072837468754295771,282231990511868543897114917953694687111756776983414851356143020067032876843717788433736290541881935,
7926616493857341003793089043495232071120881049627832480691920511372027783063566660123312187601,7433206537704063549246697266664809014628279426232453869672846723924382204656793820789261733510,1678278180882595085773779602136139181385452724759744618809887963001543274922227841491512676047,6715054614630031669473721108583402630867359881250109692966486197183700533679773252506837554433,
105612038434373885021512336347984081763966006515961003402376401179347977323597239607317,103335751,97093931697865569833604247173364894431749393412352924350472645725506039724810391058241,41118172454590304676699502280554845873016092347562439932513481700407274493789999585564,
22533144789329272642485057778976770840135752405492715364127860628325058179750807,413555358216656057400388038426624001,21763445222850417001390653270996684418100742662961252512518406398777287085469414,13511436339735504454364364371899454374829837664057507438598040188800250156805147,
2616126486903519347576526435963801350296832092502883459623886456340334213,3,62484078660847524997944299168436683063450912515483714465431748347433794,1222354056861020715916612958733415027428711938042747952743074682195206112,
57174344622757596598914405139406022048926183072927291741170557617,6782189569,42795609385160352338017081428465534666417258419651063970518398122,14503795645648036628197261526321264087969694905526660081363882363,
101372951458790064891692207693982102532928033154341300176019629,0,17649791242120257192721969310714246948806636215224613086757994,81461338995180338601662865321960846495984511771402943544201507,
98744500459303658851508779369778174838232963,0,95833325971258323369118607785849690989379562,60538102338456272996047444342713277996452982,
57951029679785662735786856449,0,42596398043307374095217906804,52526595253992203963289533536] 65471361692419738317340425231807985450924600949746407116803585484934138107779716683334743163681753088448309 (by decide +kernel)) [
4696555911118848001,821941364614078138521039530593795867133573757317519061486569271305410635557648247866454338945711756896383581102175609484101315,1381829453329816233658352873924950608171208758584171515032510793160984952231669487092496980401394832922247119180452535970713763,
588927412837278126985631990529100572080862850851871538320326588235105881092519326021813391762646933860394580434058136385197,2,298176618645301084168750132181443181814283111225713496549787734298040224477315505663283019740995507380947761947205164278944,372880828561090154365563428195702375576550997683816036260925346603937246291301907575213622345613169736248595351522061557539,
12256238908820975013006127603394454876413085297792527408429433182974066707560003841681342943638200370914944913497,2,566556786857686946341308277233852391874483702413523434472871776199356747226955320410481901300195792248041641792,1553412806451087421634815005651738902362702304275299361125685871247774917501119451449073829537182580088158595941,
17022554040029131962508510560270076217240396246934065845342792444647081515377849727277071222920456703934524089,15094233719705871319280919954071118165397952845080121583306401527535100221429706051966131979540737199263827683,12368374501989110222042254057636652614815357732293232100359262042874596948488693867429183874038489671561170287,4838054512705917118598827691132626259896619281617890932966718522783693899497189871001538269763511773456755547] 3087746425505849219785668526344074299419963927016362475413472303448371598703523948560073119008426850622097014598516788588139111 (by decide +kernel)) [
4705719681025,47493295616655442532990119536874155611808769997948006886391935309010793832693796464826338043681507217256547850386134072360119539263034173914203316558707452364510,957132419283430520042243762547902813875202303005234621616188561092562618655159370581866410994705294040738235824567220900477150303010091764887701084915943259288679,
123456790123456790123456790123456790123456790123456790123456790123456790123456790326267413258966431927602602528112014427987374389426293596301855727255088030720561,0,66184129297155137150662228451806464358839300390151938425556992591226500904791115824702484868557398521333038367389831588382682840593062453463232091582766001758317,26349014676806113686537302681665705836036823612321520426087596046091053030779042598660530623095796688124660249168591856659564324434410785614178461152882672493581,
324350081072963436602304551541426457083435051464858301104832435654524033918833439785973647308346798205702068477892406760127873151374375174402654331700981,0,284534381687699153699177437018638314654248625157479004699526353205233714446746096489233251573817173901055795963503866557461948788436797268355460793340864,207561913891883751024829886710790614670024893780527372554617221794803882043692610156042002232011235140898323781473289759602060744319841695481681773544532,
11583931466891551307225162555050944895836966123744939325172586987661572639959222185707841539305866028123558317282421024034685024432908014308143120201817,0,11333353714276225624532927621223868026357164494041299358100248543569461652436164409058583262720449080170938844063429175831010740105377539728499607926744,3454729963433522259586829065237592304474523576290788340908001335402038423693215075518049471981183257348716802739576218094033558092184677024202354273103,
22575018324250323772489669057272199505983931454586160340625593702643620700046124321151787638026446915567100198560870992166236157644952083,6016839503746376333872394275702628955298497621151623486779581129496702220341154691761738085456059016143781876270418629033279971770968525,21976145380630652427912062658230160285693751284313561323642969282430025847517219582303636503094647551476676467375558907218381484629715610,207151843480403912419963293235250739164005673453722318562248050856257534243429145180410491600831503964943036647634293929100851627246274] _ (by decide +kernel)
  have w164 : Nat.Prime (repunit 164 - 10^15) :=
    certify (certify p393 [
769025925602874371907299218254157722010695285353813248520847996639020289128473275184644831230433781155974239434871536786783839,1553916399986846439092995773807070470643370720783872078236539353379934248855135465652539577805047902775764940772506298357904726,333866868467491476716858913435069133748609651068266892489835766383770690494047629966353834376728899180814679019084273913562446,
8151821445741258142794228279977421979780850302551908839377873043782327731134689487965983551362335013921256206086077127,6398858462202873782558631503762992140069189805321529679260853353587813435651555408020778662208885741396722546066125078,2648144921233286891800189226629992893967753911351054381484086867010153531525573698378433942644533817199436213290635633,7191171553054211958304164391500256333593141140468339896690839607490678989962401299675120740198247484816139857251849213,
4075910722870629071397114139988710989890425151275954419688848915907776986002758493845494043534567475935049655036025127,0,2329821130559829982240337584216276355947828952558190884672015768127348618493541540581122356356677589290456090669185942,1961840039238152427688391674171501289745824047551083145588936234886730803473392452131193739861926967686452991816684885,
4034509038943494256069194489814819679781491936766461968050117732600861870343343335790213130122479244344278643,0,3710226932092297875308648044137536096577089372669612345085410302988191287605259956536870322464889875606174335,1332413753383938069672777388747607623739369796365387869794816597248660042496047233139432966821954351480148525,
32536363217286244000558020079151771611141064006181144889129860190978472466744910127944396345816388850215281,0,25662787549563265265002395766910742735566464267394331622796856644254016212862642806088113813333787336928655,14945224884101623436328097344174248674159666103744277976933720552699472477970359955045228402376111989737730,
212804918854810829115713317382763039566407961660048623523796341227898036314743189784340179084483,0,52707294009174198636693455988526523414585901644415786073778681073833906231088218976719996555727,211159094487089802664484521613817984406594923184851965677101068317196281469611299132495502374957,
1027312610987768019304163568468911999525849000634641727807949874259417002477587562281,0,982032661245629241709797720525285847335035449843999396779101734875030628897756737032,523236408789095545718444983129993578259275341427740385521944937076989021203974576956,
100835445696400584002851327997679003594470260369676154770927646377622642763,0,52866412844963257939085393953982090992423987437129559731412892075754165616,63108100598769501480359472276909604269469980858666097209910108497500625490,
32178858358868155478719470966854999522705100911361205005574807,0,10457263905158808188971562058652127074279917967842916610112152,26915060808123363360943108807063601688345727114909625319263260,
58146191648674959711317715642488061588822249173908403599,0,32638347990906341991218223727278867084698927772406095246,38148456178581649468165961579086052273252603385342476771,
13414242001548670060084909905712286973476286396199,0,8002252051508006290069573953172649440494513841059,10122716960720689449330882591858271145002582907508,
49544516690549540192441056400681988187,0,27021359350945029527234562761681693742,4125532323003465391373258139864867619,
127247624272539245054296792279,0,20620784212552156052312877594,103831161190654559792850209533] 1670982761153375991087337311369085335371079132793721686541167027008070691674817272567207615526212909951897255776294639459052889 (by decide +kernel)) [
5362215657503246213060057511782744643482094881513909075164912934413808726239730761115582857637951184173478363428057523730615973811824792493398190713178461052249313,3665807180777121747254888863074340466678046031508669758657779450617859930562245018608858286912280094801276849016163987038324150783831008201400551071567032854449701,3888352240038498907886471532951509946315657570624432225003708089458046804333806545719927995435506193928012580692246376791802866162216586779159339707581830598609321,
235630942376735798900112461936177568462099045675832898829875590632520161525953523113819276654751425579137401729038765379660513682677107523862465342334399687,115264204364829154755083883308545588610403349340744714464194474540926825840921463642537694936444287159010073993383848128604190333033162694709860048034537907,37582528973199028567311273268738667790691555023489408648837813225260204836863352129389531579289826398363214920820954009989866960784378079037465048554297804,37531838735658323209213807775367674298265319294670246710850261752002990318114673296821559977910560296899140156974649197709330293034079190748272899032409346,
18636849431052901412947627551161053573593106183703444447455375773155949883835825868909377051788439660499969832791368022792589407004506689863,4696555911118848001,3703637932395178388887809596173400260322064419579868045245897627881467139217628942401938323921335644314947471098831708074384328967901453470,13494920727222200118569423252841612589060604129771880438068316747701050968969724096976361819668710885919337304909456326691690517807355217791,
1433603802388684724072894427012388736430238937207957265188875059473534107069308860774737885829693404284435659197185950177170441354369955933,1396520453336034479847714661850637196568026443487234869060155601208096028646940273499906574087524095603225732295323284218943385812540109174,144078201795850752027563101441308495114771140161402649268963375788925928284059929572224859441311353612205240632384716862060065472452695982,612126858340121657974755943922337000972871202300482598710659482101646278581099138170167854097313180403521764126267101207370020682380374274,
112263414439207887554651090603945868162117379577757029380491390718365955237869111270232962543390853462816474560166085401799102454128413,70367253114604064072036461783883351341465424520461234259082829795426160809279621268541781551549748989535309631076814486504270184848675,89618207825968657926300821752912778988746226454564446259854021060522275402069633107164337446223898851368202477481596442847645997532977,63238901267989572955278499609879340213865213211018302858949023247556773078360166258455831453512478890680026274307003136442205276885884] _ (by decide +kernel)
  have w165 : Nat.Prime (repunit 165 + 2*10^17) :=
    certify (certify p395 [
3522974806948307888634708095817621166103586202054370041184882007094475268624339439135745604296524502648452145736634752599778280201578,4573167441664462359439222678736632487190491495114598525051207727889427341178687070028893466417021931243115719329769911265907752574364,2751516119886322692837620379922304925157611710216471328494055894654270745279666572900887915748250210904999016444988308815243381919022,
178925335080463496677599345207853539611614131068802674204162124330712766154563532229321463270875280182750118342582082255961,0,16909809266011761409956781637387538788450413839326415293109041356380436334242668904230793709464035761481441823168016480448,127330441182123441869629056602350655608054920966857204797498819215705273371043035350272299588472879808608282331923684911790,
795223711468726651900441534257126842718285026972456329796276004976727967462351863576041881667386102181419944571685252027,0,754233403559791162932290351346634675436717391041740432893109476191181468614276819460472106612889935415677585049656143883,513600559743989572696038547891676246090439315497248900778363553745750865829761935454133319536330539394193420460344429957,
294332183705953121742328873075578398680212766884455981193549445486957160077342536694239720933297988931292618907,230333285301595929901844265956688770990562311394636050580208033994625616658849055762003969505183243603736005949,235497053692956549581247845170740935494047471728756756107508311601868798505580277445381380260429454405380313032,40247027600949707507375913056679355127695115194506393068316711274595799438609455484087367981672488682093745545,
3485446618790868318685117088826322305555534882539751425046060780342069806478671593828407271926095353,301056001,2048444561907537926527803675635676666867043819486866544247912741520482337100860253149037002609365042,2780882962041790653234320150742200712311189192186904354616030713082964672759835789909879427392400567,
26104675869485648736970583289521461611881694916768870519245497942173297208553140215352801377,301056001,21283049644562944063106253129786882423116615374902075297001046020633536253890987598678874651,16432715968860110662550280379537949317151853471383742558655207856730514404779882241195727011,
17633342682522506393887284751204260204103179983885082781147862298472726933386800809,0,9639981781642642248369658651244090255306680099025306817233333204881376192979066346,10792918077418613809853220200755059142372007691032322657332786448043743304880732664,
50387900717173241511383409286696469999700121887078910706441485089091,4705719681025,9881436623390896726370691932685065976758242210442166198153141385422,39760280464678782167884107519778855260773084276263602912690007664268,
1399084843139179659290555000477482490929085596930280568675247,0,1307378946334481930486924046716020844349643944391408701562739,938303697572028466138406142442235722842967635378112036952037,
1592612777397402410619379522536375606355918241422049713,0,141923393379220982803110566333630932889018345559013816,1391853037944840037701269597852753386893429982036138292,
498782579830066523839454909158668005579307428602627,0,277745171678699104253677322084016952455585660350284,165936610224808921866358828337719879695319337471858,
4876284364273424913638660928717935146027,0,1659307092645314966607051010374291558117,2533895818592537847553232641744167627206,
23604514554051519569480052301,0,18428720055004841674260008397,13703224716258192519617656879,
53524976313041528406295573,0,27793418891644068877514360,37944924406237296521633593] 4897114396547902614289941477498531409806043508200808757139443199514158981287477716782623980234795617048407518438818314708463472381611 (by decide +kernel)) [
55902523348043641117301514014347085530266936590626181651366721867795747445801099388405309941135193695044325268687405441217598519634481348713172425680907484264041026,102310394404648872965093467087297080111156540143597270016800788673382414092151485664886632161011038543098648076725593409751335299044950331139233785007439391485112410,74327321722776909287789144736819124739664637975412007968492586854744056837627753351541519738760365717580469745480649833041351683269796874230467288374700111161998106,
7647626298261212527356495308510411625528629190007453061022486149279905496119324014242183281083475858049171869520018033429991754453863930468231473,3375878120590080274020298218427412822710784784705525368420722029873448767213900852440920235460590731213151375142557272298336912509329826258366963,3873279962799745932225035261183210880986918882966886965437387212577230890362851025326961303545909992457167105828309895884339959184007444022891925,1706186643216895122357098790001461703077559086112015797820397605738542059782980372658414824708169555324592572583331359409356628540119946889751677,
8563760241361593026102935099594871823458581300357049502725001342945532687715214860461237760556121416196856783667016346673695063408120905411,7618265474056187422335441605521221919469500053094735161780538506110285828206834326908379878420933609085048934507721659076144220141418820775,6486080484644813986917804449978427383027169777438778896407355603057856681057273444346005295132861035028074526177695175637553823112165867542,1197206869989468844803829967951019196122931006529567190566994603939898241689747523124134143981580796352483061100362371922795211620229481161,
778523658305599366009357736326806529405325572759731772975000122085958038108709232447136705174315458884109365968486005099715108537431337001,2,356789666511730933471425759730606158769999524808589413454496800840352829156316284359408660589218116389961100590227487829170390174243714919,775655633638261349693893930360810708604139082280679695780147273539570049102437695147795198932895778760351822162667590799122267120919866735,
48657728644099960375584858520425408087832848297483235810937507630372267167106702506338421583117614469948041253774046207926835767036771069,17022883395291011112205040421270296229573410139627990204493488013349431354065249083605657150379315064968665345444165319944511808523087981,47038168173539070635251062392573844043567742506381201764080292182061163977196824962067497648323503202015633740717312824822990199490425780,22703812042399495321139561173295643764560981097691334273822105188745653096970395950852830918615768260532556187250796440227113713376533150] _ (by decide +kernel)
  have w166 : Nat.Prime (repunit 166 + 3*10^40) :=
    certify (certify (certify p399 [
6782189569,345586742370522532574938369263620607209807900900217426886551282318341868974570031550154868457706054,592594203909619158444078534324784321505049026385124494029570211219292017348467102434144896544730451,
34811083173664791660638814400983701090611205900853989213707665717747641307985583372386356462070901,25550034641007687146255471335574925789862118391574699879114714333002546664481856091140712624637334,4768050076253978719677698431956112760553974133137105311800573367679393725377260621536211606230987,24403378939536555058800645155553946058958635841939837530736374097101465863591992802884841200076185,
347753066858994052115512226186658438571094502695080800350847191724445814439938561798976701,3,99396506530695678607986755770973429732151891507858532572209831409246507063626907646775049,293753569654436486968232573899296388811934654101854869585597619196038128713502826972826541,
24572715295293531099174125649142060385181917863343180234382815373155147102643902024081,15085909280121561653990894405209344432185692326761789698223232088496751200967263359429,5579694950105470429683754214214157005484911899106249630614781275131336478519545228000,8459485170161956446307976307573689897358762120459152371921881806711524372560970089897,
58473552731970698157451676363927685429396196836965640123615541250003968047653,47894700922541962451156884291002091653781790989286800758776579567452823062156,19321022705065775206204589245608527149892780585908187913680626639701961178919,47615392031734053683464708750437032198462521708328399899986654530190676483173,
5342972414258777249274923278808206436391477206012405363724931849949,3,2496364697161979336514552102732778420756039889701225742406493697070,3010879062599285586531169608126926983239895546387057422150993508103,
165110395990691509557321485748090506379306896710400501552238809,2,150055968464495641120019053600984396917731763067377925407970902,157769721655364417125795107408490851072211133477807785639388881,
17227778557731424994789074923772811747570787728390669,103335751,219171239245474297305475041096249524303152858786437,9885103364273100039964501267280921137368180182220166,
404483906783701751380284445822748530512599813161,0,322065276492014242037088418991032214151930962780,311454377251027288901322025324304673848396819217,
18041204992671656983174398622481449,0,2716674698373380731358663677580563,16954660938678492046471502531122865] 696221663473295833212776288019674021812224118017029187838074522558016213455517833875379685479527023 (by decide +kernel)) [
41682187346662344560945712793095096947689688811091604119329979086374061702226248407245989771430301209316467570663509547231820685,15406502269653172071361337633902935488367929796449069075318090632571372582426768710849740568448128080049476923881947475103349719,33112332950057836148263547793953492496639333587873189998353045513182767212977099552797686173936099586329027514124695409525346410,
47618520571494085129680469604251022858557284290003010806480360008786661067185665056117670546569819875976883341792053,4696555911118848000,24825403406412504795715882936465920007663394347507736687141999346192390293886370230126537662594220598265445919001892,38416702673875715579229446816816614701072601632907898927328938817417196560878012773473950996057219564016269653404767,
84055477229108749719212921158474779675942624953007275749172128876510610035640378906665189541857507824686510797,0,27248415038599587328840226964211577790815455581738091010336182339275939790214404412873063053642120944462829226,43971424834737353943520332677734749101661563133382794609799011827766976875229381454033003208051171554689264350,
6465805940700673055324070858344213821226355765615944287985166711686177131316881697583561255818225988203519239,0,2004347623140016035993729360057380813929728834748290529048682216806790331715460740771677967155753689471105132,4679811219616020996916021934878034649264361889059317023002456915276323261931382225379418221349788865716580462,
4464173306190772882560321558782149827859981044725195369071805256872055272221843619978823616936535534431,0,1824345059325147747383063427770738823195661409209059271134353451448917321681000650955312657872175886046,1989446539316645509914691348534278063738848180400250900707929855161358938113134764604982693140275777905] 73746930518135580741752934268748600133950891001879545880870875662651031765724641236921753920776071111847873187394524557725885361 (by decide +kernel)) [
0,41786865686215002130360934410943151576345099932893618802485077096633804870474517085048964809912891336372674579092373985584959914709888048923258351072221888785547759,703555439335275234731884887070062856080101079699173361279207561228304762188907424244576814075742849486069607631176113270127012323703034732179698131335817911262918726,
17927607542684472746543340789909355739458029384865438057961937978893121292260388467867223338928124439358294202009619107995558904433091771426858635402469042429,4696555911118848000,2701531285803920000748592279056900115337864346860168436887387387024087586970491900690384279234094315123436745508982440907882686643164952368109984620371159780,15953464396429075098467256723744992367159522781213664208020460419883554504923998775551415569469970640044461677475334677928442855163775111456907625385007680175,
10379409981012624127528815414009821366639511045944969661192348652808500841962022617995548351185876659364403440011411624477193987242237775892489470388053,6025615437665773389589831958238683257740215722372862367350824999715736213102780467300838991963713534185968964082309338005752775864429700242475169589237,814338811527989969276138140877256915627036650087828431023777970914982005289664051918459082923108087310665084095670518579177051868781967095211262419121,5809780392081149245046625875946615614904583717220884126319927314321041868409216344597716767543734961237398527721596609099118740382889689265672126534285,
18987885329552456681331214560644172971493613843033021384167527304147749450761170882380604173324498798585853826631902159908290311469298653,17962464349011024352724081403278813616121872458239757021716073136496531920040378320681986872144262162315725181314830630287476076538003656,18504770943213616882536809261231185410014076933694843794119119706378592402161358872214218381353000449261621489980087813901290094275553879,14715400336945038227516496483428104471195117330081243655334218690597311263771324931837613274529864518390514493230751309333074399914073132,
2373485666194057085166401820080521621436701730379127673020940913018468440411781008194717073163355184980680204388049448264284649916927343,2102535928948872698895744097949823529628300805689077705487315285562392428405341181772942466696326935054501817468911410728476144525112491,1796979900539808623285368420778312028501924072198978876984008981016013033578402099759437474489820577538803639044370315122037275037379373,1825305192946752421394102942830711453245158741374516777774938178218795109492928100927320346322075162029514486727816046078806853935239289,
1186742833097028542583200910040260810718350865189563836510470456509197526207432137722877390517403515938352100617731454907271857215435931,301056001,547628586323144876634933998257363663595997569770969832967701462448886033075616246393476103835434652365180310263286869090079908985391374,748696918291021922806209011912337333138202209423079369020252715216753239805534143272345270162333495407693997715721482539448823855513307] _ (by decide +kernel)
  have w167 : Nat.Prime (repunit 167 + 8*10^7) :=
    certify (certify (certify p386 [
301056001,562284832216568926116985453259208365275858135364111322451568973783393858337068770661515833,51024504267996206040969000677280022666456757417799706611059915259229065202344209206408451,
46717904973812239241950695919136483101175782688917030863796019853704764557182581706107,0,35216002828870159222833431063909173593532761868621552134008761230357851110300827323590,21266258104648893554019089397263474384954917906226582332585745123465299068827003175386,
494662498134473754203027147506845147401378546513270803070599314026106458686447957,0,347408989256348310404060305939864193521656318000440439517018821987188520129763502,191163860008583540337383154276915158504099005414840961772797810363955768024925558,
204998963172181414920442249277598486283222231769054223227257756492500191950609,0,16334501244016638635163338583759537868977120059879548348391509535060335446890,53538505907326074783107758074618363732853832406400750425337483622746453526272,
293087200562989640273590778540187442771119720257270579398550797230712507,0,2308960431518017637636664073449114669638594544725775785584728474586751,40285091262635782439148109197270558103893673916367277612841277664418864,
3489133340035590955637985458811755260643525673404382160446557955709771,130003423964114190336001,822564281883373476705110417758295055094491476247721152470584487831048,1427714513751657929895354840449476912050603854470477590592370368955714,
4031075797992752728081377716430257623787875251874080658287683,4705719681025,3666826300320027736695689760215247303243800017422405108036353,1907109779088467791843193609258952268839760678706814329906684,
143966992785455454574334918443966395376744635542757190557721,0,46930408878042224329525894884306116416066025516854629848632,31902829217836428094608840073348631938678509182532457437460,
887960745563472417426668070485020878012025402691137,0,275418735924220983414991756482272510309821073731102,291890406906917810463841415811494881598097707798055,
52131717638347134118627570092024700198640371,0,40623763347997280940695596431168351925263117,42659726005062285573650543459116299646823180,
25558246984036578723371397190453,0,13218243868972478472646333798890,6481202061151687714665150279967] 636204429933375073996884577026800626871811807309285435774497245190761117484903468930505883 (by decide +kernel)) [
0,22351780946970453218273083154097699762711865444159115213429826234284585312511498263581728629952348594598903773833553783363318062895426357,6666943864466163091507645571910586380045882241190549403050932449148435922799205738410909144160073043073911483657195500152324735971471212,
8133806239826867897183776018458523928978262253109549292401669077688381575757842269175963717350629162788537247811765386714113927,0,2475901351850484671829118575354131691894365642632709658305942162035769809482167112367966065601114238638963167718414047529775518,6497639521738686947482986905963552455805324322084838061893645141422810659649901285606925929543095732552088575921173079273304228,
2072171243953999862807780646451460347946146439962248183649151244312404848052425215890901613254747169908245221,1806515791415056671378782425931106698176803888785579410453844661046364183368687596518127201264010723676575120,1559972326481288669301420058186561330417558345260856825917481559008062876232234118276845836536360536233518170,967762592319937203845069763853771198205581938401613684104775326165789052926124485862532734580214930522338911,
8610598861640760467994165764404057189755755157868903573929401675389890422182528586294474269414601539,0,5456073955594571537744922860143302789832753080602733411462064269594403373951854973255499627608611229,8502771014317520467826481783094710306661650330361574603392837403283274494291155746720680702318755952] 27805824524963462744294046291100237709270179914150463193753021100978973753671299452633222482310710270475200003522798250347498658515755803 (by decide +kernel)) [
4696555911118848001,8562567358063497872566495079442991870858822647336820438776281984951971483592119408772142611843864770145296846818196637600498938296362707916828852304519814126742595684,2640098572469984768885160652195186934165621455238415686256138002865194838680644729423601310875727410437283423969583914031357136235908394502859578479352641428722197451,
919268149412118075187012374742745326032662959097293005358384047203520942852301780165267156422662000096993078024330819076971955570930482191038144593706929347,301056001,524456256842647007500057489745034220797499718393441386703773297084186554071670959404848819509740062624833172829912485658369428859953990368421492417278197518,343904123953863450526986666776605451008022879798908658220733469962335363082768418905364510577405166807990280587854040114839763277378911562077869517659078064,
2439571820522194367333382445395970455660528504947905038767115059315486743777874887472750645644677242916826268336096384137114816772737908872227,341196294220292674006558621093760724440141755031447974777868326924876447206901871496498709768512577873037297944423951206307868005077739287470,1479959613743482850911399035039797585842860925187388394717765346535198015033645909298523727026685125729804102649892353705360034953306689737429,1646634207260871253842128317202413001164134188346901161557951404691375583041510885130366840433130350416285493366601135757490489446823301051413,
1223456279098392360748938036808410459207887916222620380525132928443072636293335953425300283883131437593178527342733312042265759282039485137,665533800388547294510899488142519451636661197980894034677183344203921444676848653476452650152366823730789757100168336963112674177838004043,712843031108881312603290346254827642549821328857267692344286724412392135949934667040611524010281418882944668857641739046209046987336806113,1032789282264271178475719087367080781036450594154184634252366982438180249873378588429833042232674560719411513439873943007807428263622830894] _ (by decide +kernel)
  have w168 : Nat.Prime (repunit 168 - 10^106) :=
    certify (certify (certify p383 [
127390963487906577890528805110456953711092978813191853599522360852042380850168296241356574007138907377129696832908226578,164551083264388486202484614745580174924938949425536835439962564059531902951347834297806807958300602366519393886937346916,99128406936612993777804547877857587339737598873557962069937208723638559530947422460227271770470297753917928809712871587,
314224839143150657121675141864066644669412720992338683817740990116183535452087544610125106142593337974055722285307,30627364639173685308152932373978125501779081218738803991322744621471213461278152781371268921067058263202619108516,86067041549959283179763346334227968251373231350692844975339818925097064008938349765895979551801682921459604648659,63172171843353207460080673817831421124824708299959431546379317497696343465949893934552911434691148733114334544090,
24655534503210791671635567626525313206752205870137213830288965734150621119134543431410659108522830837,0,21391390602204481903829024096482479739947893530978288162349200934142067368781474943215040888098551036,20567861415951415252668510595491857325971181040859021059093704478446795839264947235019516791326582554,
4906219622758679750047852190398890486426332129092553383737255073737987035571676823904742069,3,2070305048025119640625399478383205174804196728731151024427853498546868339567813621682673396,3683801938540065529163674087281530303425973930207056843072605971354838459500126603560377792,
202030743154844310286876256578218984209954824436428891785083409339968961858545553529,60859046566760146064080066254774888149603748896986849446893874691790010054975104982,64384458996485618281144026473753829943399347780862722398633576100666776186072484393,83561088803885820481982138312908016685020624587541246575777000136653933021599162552,
6620354178853262862310089038640054340460061923209507619779308893120591339,103335751,6543335981572149302497079101528662007065432214781609088067176160605430157,4874875433754013675114289643416127430548588242245656247949870589789222819,
204432873605893739572322413495555037846002717080988207174884678364909,0,37831546846847022851994016700143780170241286317322192618414322980870,62325610283915597059604429395623819909539951376654903294457664857141,
49918638653976609791693672747818406633777405376125671,0,35974142508421097962772947131583134333732451938498917,1044780822421505211594055048692462106765262921487963,
17066201249222772578356811328007214288982274203097,2,3077018918770200473279474521731598225162865522247,14887577580102499538941274177529191250571006958348,
331766118782460229507754501690887121,326608308108027848907306302923663685,99087860458064542070958350489439097,122208889764870747340314888169883135,
274718603099934111141177345493,0,177087895881086663424113473837,147075532462904670760536510055] 211567269970244194289366751341934207789270915631420643475800456203847220541714894553774213564319387565996988331071444569 (by decide +kernel)) [
118316296104534523714232036884000755753441647254478394328540095956569925321296910876761199643663466244216879162031318695760780950090,297275250072867405675267765780319163015915770053464827386352898491527569492639489666982047879130245784544877980628517719839831585301,114970243322770814952288473588878017631286684319124034747190752212054559223714588960264260633512292200744963564497890540934711230852,
321594140435343503043556524451165412542169548785217863923379948868173400270541232484671522487662658597574600984653928041740037133,261594265238811427955949015640519224609755732647103031677482928856230307579737415607144675049009103117884382936781336118505083123,82870398761751870474224120900771562932775293264318121121764311064912336540615698054328308583044441224387062610367244472361688104,24667444897641018387714058703327631895538564404062751820937109691652471814735196426003917793376419826952324824643248801414917059,
494760216054374620067010037617177557757183921208027482959046075140783415060903777943658758660600112176241272405254230285412877,0,154947042534650057962036958688924920101785375214552082064440898684357695557145701299578353463316351406572102982610657221969000,182888871250417003934967976676215917131680996096254702156095828022673447908643741085070856745188808607270387627285617680769998,
58392566511787397623865223370373841349838772714272097599320910717411821895642739136180572232176019976510616730402677137203,37841808886379154736619416047702542663177180507307919066516110523431375830817900879516059137291399011838480426916739831092,12621891575878565898856953721207067210194244603917179055902215309193223542093372504726623748622925839891818023582880379548,54314286763463631574568927315096210949514995647522081863337280184313394210765000678912749980360961413159518659710696042070] 345713700967994265771823263785002818482832264944109203717633445034377615881716646146618089446856657959178442152179964909525580156457 (by decide +kernel)) [
105323905355796992278540470551327189143084786515163549269547538191157625452351908343594383996909404367544956368771964355216088321070176771064520926223340935230776902319,56406788995262721373242274181871794806894868069657606252510844813140463666929216140200770304689304594873656771360647404102087904520535424584212919080292101332184455450,34420304862979495531123326436326484554762945677386977171091945097486822209454684830167617670122981409642577190584793173367737482999258977781868392258724553054764030342,
254841997961264016309887869520897043832823649337410805300713534658511722731906218143290028756078137808429096029434682368192954174864320101514338738395153894262144809,4705719681025,70539968185470685757547533448353096463658573912042308249704979138957335186158083599639526075507155989827467254197652328130359023588585562383490182654882571031935804,222527791607428167983065826457745629727726775100296642517373175350255435622350267827872256549477843125655506893041588896335557496932717227290916055321758066825387732,
2564730220280869309019762496000409795758611819770773532894166994517296035993077254628892169929264244735246122090659024662774971569826075665514221121188999,480035405654308438636358113390666894765118629983032018873225096452156671842346837118449775460019608009673597810191289248586088563082560490590508435270619,1262271093639214509995422579332158279480760912301790023322405138258142219386327569661504977077811334309656657234818807287552412502331879544709214213224240,116961636219577561208145975735568287294521774941887738640553511686661510720521975611209150130237153475403962085656420517272011533896162075835401147841342,
18540036901524434052432044347404822973675350464308514816574184159198711143173122830924145318749092710279575783340218645706638382969378230142029737,4705719681025,9772237442608264442533561956162773691312389430851292460843537226488050512416965383997540736951580153307157460955101094918788098200821586751989652,14543590902983200641483360353075669810143770316015333336212586166762097051881355523058466094449285284840226579713190113921012394409265362220782569,
587713291645590251812099548434504791420814850404985646319976856558488929760680590045880626018833872595576995739568132692436177669716641,556913258971696443842430601958146775204569689851870307936757614105994162285242439745321591865666006471546740065548267800148303227889159,541582227769797052539203482024550654624890134863823719524184224693110581913016105771358417195561131074908857140037285785154684562395167,71662625308717729237700494541830565084698055665076833523880603334781117025434498145213598657625468576438934470146214962727066186395458] _ (by decide +kernel)
  have w169 : Nat.Prime (repunit 169 + 6*10^31) :=
    certify (certify (certify p343 [
3442042139624224899968394663377323061654472109679104335160638064314196269433224039597287311191,1020702721608301070947561994766071671627322519521657980666705998836217335985016015873876061432,1187183271853884103029409572514482395711587323010476358189952403112162113533132187278688817469,
109251547428295841149392765944553554972676584584247459766238146941765495796205947608471624083,103335751,42944493403058068947160710988019653983028728228321436199214333796114467938639573177993096537,42492737451691607070730588259876225123256519563038788331204688569329850477996667857020032733,
3436950250788295959644350556301561544751402525239877296855393035037343426637949079071,4705719681025,3246280441694052842762669825787985144418995079540783460498066207374967077227865551054,1679197540643035713135320654635561617142152359423237288098047052131464204314880659143,
15013713812011979079851116827895602483136475414271230180687031314866053598021,0,8663688401894810759684134981934790032081747240178719253018495923865255326604,186307578656045300580219067471550319288283492817018170309785645806506878432,
92865843670243760970434504814689106168430829367184774374003929670537661,3,71694738060139346015555927325962194679512843798021099349252890451583726,18126662223281494274972797910117730624707003775521212148221404532219855,
1289803384308941124589368122426237585128564677813402341108006112730061,3,64106305211866200455371236634217425922621610354630348772989171581555,590661633018190799218004716105509886623025185617796488956667407869487,
349729767979647810355034740354185910812875973273175053435823185529,0,145292479788317634915848435169415465639056996318082830912550698659,28032250152023833659878655627776342953464209104906619405118193772,
105902852616988257610316349243810284869245494325543253268443,4696555911118848001,85430579661879971441543202182152985776537825983274557834805,74002675239254411458287143531211383058213509291419364540167,
136241523878917169713664244116234335240640654976840701,103264121714717584833838780922493411157834091357485059,115530871173306417701279595350545655226675029193162341,112033268935303591141340472061256939337293162593016004,
1145500416222280168692591565411165954956139189,560917085561886569281924745379847742790817044,495898081035212648258867815802016732884717110,1063626858592022212093988628787127107512768112,
9351787217097560361601199748816781039873,6025720041427886031256037320743266306364,4452215963897200104925015587314574974967,3337576086851343090510762696984527909539,
30019142508649351044084692184697,0,13921687313972396362892875550397,29752639944986378517069458278949,
1755002617007522931418333,0,243433489003792537666014,1126451960305589361267951] 9067878436548554815399599573397945062732156520319316376111834966577852994930026954506448273831 (by decide +kernel)) [
6782189569,38875746061485976328887049048761396669763477584800769185772929148011543628739261344812964482982904543508277663500849323734913369559044786596,111314410376574353162778503043387792536439103903175362360014213933913725256539252481886654206791655616690194175045376997282027177017504418858,
143212829411705354410256680641785959814122070088201133834382512209979974349619503420342663846876687325517788864025619,0,133041760193827279813943158330637233856806216514344210760154124633306009291704642821654846064281250549467252647762013,13007904766360121954800274358490316839834488553601315917537567152252177097866382635364298625865519496020254672577266,
24228284125190765025996459956122450261966201891360207766549601303448827496809193823239686189186368478841,4238469990529701012523755297942804469710088775925106292362318531258003171946912202585748658016033455511,2503979938123553458834434036209745016247423411038239780147658466287880021163991152507197198531344199634,9008987828471728157610655339085685257688288302474064239933058267067701964235188677772832670684828001584,
465928540869053173576854999156200966576273113295388791260412576818874726918028177167265400585567639981,24634555513481414000237646834501041869872079447534354054797800204184083475071279120744641487723750767,310860272147990300950861937404441303715531498408793844285950053610936157292012163044221913503681131480,68332343342297064976942171477449803184635532269150566767492827460296761607352893006080751258361675716,
25308448716407016489780282409353664670085448848201484065693853394578361051114377187185288007793023,22940771171377041101376732662760007147763159694674265550567983698219815843486859455567382604422031,18570471049049900816749317693013460025167710140245238088584066488769254503805942676472317906633461,16960509482588706825414772641469643622687319979697079605012383925346149244444150234732150228093542] 123474196788758536625419562513229421720768045806235958251694538258641548071656238688594338844044891538285174263392782987510126581894307189829 (by decide +kernel)) [
4696555911118848001,396955496182245385340055916150825079496692101149661275404295183307928754449998305986334101732819612040627431442488287393721498064822140541323398539364760914340918883718,1090114128030084364898240974091614448167671348183200099110360209845772496777892653239300980817669552281016836896813069560552324129153251225776940323829387633297709286867,
101010101010101010101010101010101010101010101010101010101010101010101010101010101010051825950846136908497218534948287776626509359797852999315748814990390529093434435909,103335751,75128989914235078409587172287470791137295645757294487047061214640660754372980801907627125922794183260021621836629309147707609872146849140980361191032096720300976523878,73830893423207777733358642526471991907251384295067445901698005015465513587598359961022529102345663903827737029864409868087939678176759983412336778729695561879132654154,
108050221224183938818680016141838649123286988000244971461559469826089711332596776585163482765461640839862254871242265450294323031191563706493521241757003688815541,106422012564844432910245249916144472839062645065133724511891816138216346361776929181669323894730471616955237623507297694639670135372112408730357574546935017649978,29674182803164607960054405258137715345253039026831740460020257789531433433421488255212725535564096297327910283064435281790162442731081409373083197885240575829163,99859622727852549427977587966443343713778630809051424690936670488017812193014510315458548440245443488771696820252754936819758032755467088981192700575092849412496,
4527180677260817816176311063051018105471445426750114026126428534214174857862185322648823221125973167473871774771843746516683875632775069811528054810848372177,301056001,210748252745010635225189867884320829495950426407630616862857731013260373201711814705179736313413001996574460681968460355278893237924797784151650594318602807,1555305886032013395537313349457024181044256124652586658225033265638647153896827251249420076139640054691939681551057194332080791780657754076944119880772481184,
3808561599949257062211066405720561512977090372893348132273518032587798553592210761338569515819295865791522047529406450129789365660289322730796907,6782189569,2233264537434601729944901057506636423785460462402592989145557064872390912401290511514501128679817931244159313626328735895325372096672939581257251,3360642001268404207304280697385875747224631920362936882404498216949427049902083599397873480876866812382316582985668569806943742871100091991849111] _ (by decide +kernel)
  have w170 : Nat.Prime (repunit 170 - 10^6) :=
    certify (certify (certify p347 [
58499600091154177824158994751024183845827441979045545212477172738321141028970169945419993111966149974280773219,79063742475659419806596917336232701003669101494780694234197527773676144364266770003085735160641335849070646011,75015778625447664612887150813912105568872974801865791284164630668481768388174091157875485629525920830917335006,
61609479529283437027774298551609686058501240003240630427610219314844378255074891996586012378021264853,53995767610232365926889769759095048845206535932530200940771571172742452174530184780465374807679493461,10180084627441299246446435605627361713314339003793763279211029320312296807048378417929809499943057965,16700630762454052661656452945641965189659228481718694262147349120978222800922398051544870531041332845,
42606832316240274569691769399453448173237372063098624857756871395616915295949575206878180535492151,0,13951391985541386782886941750483273485005192260880702854984494491342762610710025503177617726690403,36112077232043234100443228492641041913581220580030911966426390063015832626203881692647535062210634,
1423454240152354489165166691148384610892602300651510472882919586521984619013269627795802062053,413555358216656057400388038426624001,496189658027173432231683633490758223169780985491684786056103085839781318827577594450212180247,826678190857079226498289195879945572225105592952250796305338709607272152417649057275442069320,
12447895902620433999677898184991951333962399767808343444594121016171519471405192055356909,0,4594272285072584246210269727812589427802756152887852827792190012027772559974245153546471,3565780275179285395932039061964062789654927980825540120436705118901944112330460670782477,
3358787807300663382318396918404720283650684671962645055904903918131471,0,2713010154762181584340094484064154435350519969415105091183927742989689,1992095168619566585589192991980791229179115260057127230432822563460723,
234315720106035647356936256161861351094767790932811116554151,0,119292117127930936954431661742717024714155018631394260573156,92364958433652246681052721307425908212643617674516742999701,
324088132926743633965333687638070233806046068313440150023,0,162163369385031260556498411551878046264523478513983640026,113525156661294654008581550653916701743753214480322404534,
22645221190846515585402662359592348802451,0,4869863638881980711375791336433434077955,1796153458526567463310904942717990810890,
206905055771904291045749548039,0,140652309185772933131140532264,8302006292493299611210541476,
972130588687665507979,0,557342011996422023104,454533765132838815062] 81332252607910523579155251206606033012423049964051799265646023446074205671302905569118116160237717841400671317 (by decide +kernel)) [
468494894748230355270404765702777890202110923575859546062969133393263968468754221559116716616901598852296968549947888737673902984910490995187,1769372596636897446119618691136692901290296630837247704191104750519637688443440887988992465714984352006443550454136012122016841421789349016452,501339166226176529995841624148802366322428016001455930772856542462573985182231989234727104089112347112008336666514020281881479117818211546188,
36202950501111748594116192416538077871476972304053321387944648586433690789395243469037243492486481661729964760226141948022929817737143,29852445571189460897078022779413958399973351003365991363514995292017645818137728059260560208396514943842868850345088995302631355081502,30495409076965407984297079886214711121107063180754599472408575148715863865022614936589816063912333567296467516491798970522581183567796,34633887001504467469820146560006114963022595078232706756954989697222641159987162202837745745464020732511411663849461560811226797004725,
7360162199752862831295654457941812957459223906496867574541123619628333004021700240857043777723676478444071420590789,4705719681025,349369197493538157876081283764143033112794024264573079899132326827088289672263235150646425287263142723455405753361,7176546952625609351157568453111221657713349681664027070520319547773453255833940453842368976990086000868592483197577] 1981919374674608334366323966056112779346022433877929430960042299912547791080102301976129793704940095779355101110821347271908050299026873765993 (by decide +kernel)) [
4040248399915744091538092401261664115098942488636260955858260152597027405051167966220082208239226784190254040965125860274794200921330740363088271486765253650701855872670,10809093561537691611220167177889655625654952509722077468723319104824621437463551800757242894214729379444050075417004911177474876345169886971412756410021821925744513781643,10922283469679213578229621645018707973394883613267182324749950133291467265889131055801706906419316368298175204566616313436705909643253673614212408757600128925599845559381,
2180157956623145737118694775834077568611705890914948044398498876511973758862162301495586468326893569128755466134989599329110801107185971627735785374043094781,0,900596334120493405242944084372405260751051704543104889622177830697392803180433428782563170492776492733155755818262505704319785948564135565918998807511962283,108126587791859536236139260693031688968531058497041849631434061468993716576423905068858178046881936414075529571073396730383260691691557831446861821099454711,
2843645963845460000911328728831147365333387972920731995871141140939370502652569421254669823625475511275197819173849459118255246740822940253437319944999,2089881582228599213281820680064531483867973782327071579368330531496995360624965335411435853637996941400949493216880281884278639067311371854086045452790,1604581788072653632060365772497779495245353939653813121558828873049466571374234468093446155307906537082257590406369043942581906866686436913724193068354,1881130900664220330625430778433832165368272326538138708987965454054713832280039959488914236594903188906947462280011273599487743975564091581105637321373,
602503489901080933647362485681058284921190819898890547011852859173414529442135286943579573828206835164439245594603776341262958778084403480054033,0,229116464271873331512196402304044762255294796515357392474557219305934655599578570522570226142235442948272180537536955888524434100271117521153133,257230413152547060688237196716432870133654938520170689680068268742467652719312020318752958996721373258470299191880133447914840681972407172131303] _ (by decide +kernel)
  have w171 : Nat.Prime (repunit 171 + 5*10^6) :=
    certify (certify (certify p366 [
0,429489440869670200392083019794592311088249130647666146260083215083449811344400941786126058341446993143091973160223309598236,506077442432911995092629387527806941011818946767947665352503786657612872181305262394258858993205919985519295066670104088303,
2626288939635573728477503599748681900900863627428459634158506333323107811385628840330376407809022065172619786042708715339,0,546456675931353366750392672417661152977704481253741884355927810086810567454671171378297015472588149178879533088877032678,1169718431686820689449409986075727196036814320576146882605547789821257264298631060310093428090820331446278622033925718892,
561176753285836843842079875129602028700276878790723802014430535537247436188565053474558544248932104079542383033,253655761624001793157005402373751658072114448018865081020877718862593034388093023148145249039443273137127587487,360796526366479777961009026325143964115917441964812209449567744845527834194268570731061500445660597183502755814,291747341330644828075880943382718771079838151236868127261108211598524439491797871956725906477225461083971149478,
1327727069124070303838434181290361589095762237472213317661702934444170490959781049590969,0,12712052870965851035125310619059773367905597980326890750310462762782709504760847479696,419897148652751818738395218413452893025863693072155247429740704072488962336400576555349,
1984644348466472800954311182795757233326998768327257733361778020908694788223991183809,0,241687460253455512940596857374393001267785522814209016698183919194694700183730705143,522219103714977330460479839013505601244633489961576842649875539189260595409870188670,
11291850479727768142480960763293812739757277640721199068203524091174669207353127,0,1756591083001525895950953995245255800123413877123615978896715372468444809099504,9397700688095724665281060809263163089543598948550819249089425254441265816255537,
4906775611601044067979348518903951789748682089525284077796796950839,0,834416566787433549088182014188965194281570303780105095629891100388,2005664772358473228637260753194083822171668785369960931956700793493,
20792038796070409156116276834075364491749156470944660323532631,0,703746877479942481283981134892198496146471049899034031557340,17065056130764188450418511476269383720401478668025195892185902,
789821036887764830241833877837951355843486202439027525703,0,547753735445905066149751339984887358686527844299948716453,42924868079428793620041602872148633834209611904594083494,
20251821458660636672867535328383884331282776286912256603,0,1626252292695697311187177081117739596423515149298497694,20076969932968311943940706733249556575267744319335427084,
7326997633379390981500555470297511874427212225003929,0,1566252010402268731225223067779912248437130773057622,58236754132564747911616306448825512846731459121299,
9010901390293661103385691954739871363,0,2908136834832808395430726363874056188,783503844109460651906023267914824917,
2629216688601942594733951768561,0,1387554222195312188867668061807,1388420575368962245080301100088] 869301639019374904126053691516813709198185860678820138906465640638918800232804528510836623356060263641933329944036676673383 (by decide +kernel)) [
4696555911118848001,14638526377650792194154735234100910744774518096403773492022220733556871417239076232963027005488793522966589100156578088403756351870463830,24253143276354061591728664256798589693358791113683530766866863338144713351882512219050884201344173597228248855081615437745545571379132329,
24232359252128712616778338383661208048424173774237336709153279574518378474475673254865488454919425202640217808693680686366701703993133,2187232178949204165184673508584046922903593760423913533875656250692940366043893289382659791325412930485560075257898448516802767164887,10283956611304621446148042754402420319870808003286725455830542409335989288573737823242963768662354432993433231860078794531157637293033,17974609092006992654977049299793867498261998890691145576495846148812443109864340787053269249609723735863046800321888317971986497048783,
156337801626636855592118312152652955151123701769273140059053416609770751743627643169846437277539031903760969025452752129680795327839,4705719681025,149638776222644026786446406231497495854578298090825147366347237609198795932244168622635264911608922616305607851882175670343631014008,128408706109006973849913597978301024190095373783988134702382987774988689672951229057483859699341286962338802152060266510897005189662,
4466794332189624445489094632932941575746391479122089715972954760270856390498782033139886053067827845544010198462561684461277607409,0,4444825813857057390671467536071937721442125461449540809522196123575545637926721823675283554046909348042120153717867364300499441555,39771337256806635719757691855210614529486570704732358876408627380952053974169373304480086342403231015941606304703224709291737184] 65209278747478365651750508590432310858309451626472673084331475335028616546686177338640304181565161269693018921623903532532887886933518829 (by decide +kernel)) [
103335751,83809464136203279542801246012723594216177915567857955625784060864436550624686477460583803991836220237157178926562703771333261522118512587611363594381404478743533006594750,78822721674525517083236873820027096314715562657272198444895067397145407319944488018220579848835669344962430635976673813575568349835989447591064751397851061161886786535325,
50505050505050505050505050505050505050505050505050505050505050505050505050505050505060069513199252094328492574317853232885165531401676645980781678040735158761430180281,8454405388720953111834652695609801075091889706407346886084584703606476099927473658341475742539156350561598600582742178690346868618793809931846140080539944671094822739,19855690633998995176589228265578035184605294101398553518913681460192743154646520301378723014013462585681964023111048129112968054939409231717893949556176799162723056868,22383411390122112647122873458993906760620967304747749549948848699503941682510999895985684064641007208777689581216019158010158581520107465509145613552221847499164238302,
7316915118226699846476779665972112889218068119759766242942063433925375081239342711852125892156163287814269380700404380657886096489132442273138237204395693601469,3,6294533612126625599124501087629019175042058361545315001993705620820731663341862821629478820815634385847512027906050559131145262490008849529013924566810751025875,93768205788593831863154012587548694605987611584192467035433935353001238662095858593318767390329750059705857763799140356079651982350289355736464249644169733337,
523634692272609504861892496985119705926584957602042051777391731809289065250015218203794207268919993470615949289399458768944527752282493824883660713539953,106787691113314826797930005527681302124041637064574526600912592616889722377946663755863055603994599128137195305338353765759056510874411343286084972864226,337332918148317446958731554462776485882582969099978593115267126372075830833200544337422783338583705829673546511352978477347509267363481022886514168785292,394449155957864805321456703264954767262825317974807965930707549177795332418687773469543267025072694531470920826992793120089210310448787108258942733806224,
1462666738191646661625398036271284094766997088273860479825116569299690126396562802868672782716156452954599799106967429120029182464873387249166776539537,301056001,1333737583324978254258027623675326412813163568807248856267094560570123445621967403299632879525793043280017951901051397221865610369144101600907120155774,527708603575605015174679940625590049495350460715558090726895361383223557849318705640107218076985297686804435956037582108385234091057906516257532606759,
6771605269405771581599064982737426364662023556823428147338502635646713548142999862384931287214236932144710586415382430746646826943492020244549961353,0,1639179487862988288400162777208020549693986754153353417108504498931381821537533769362408891372514746912148567676664816346005818468728634578567493641,6746864650980610670595046413156758465274297222466083614185557937371578269337736463212615301716107484783434401974621054700807463283978255199334944923] _ (by decide +kernel)
  have w172 : Nat.Prime (repunit 172 + 4*10^7) :=
    certify (certify (certify p391 [
1815369261490886419263359460309067995672479533900006846862875611369662620659371824204561956582764119264721,2637386310487904006595316403798928332827375081803244602184794309880257658696907402168333478913660367667680,2142739096166547272316582615334894208855481487732877932973971922725573641804160277400972235989937892467458,
2535205002432687084678716232606523044328215415952195483754312668483601542962115376465259203927635847041,1251401214856665205740556943324112800601000654165504694789813065792608397986546488140641228040129599270,1566548031229946928690608648195472494223261368849350927832538462617766638200245377793347894534586340386,1460338886619450839945279310582041105772083892322767626138896066487482585017392182515368342054287276129,
74480453569986881451759261414021915979409077720324022828393865418905942843284592676033199033,301056001,2786900360020722800585140058403441449232271007895428571067239967754948003519301490220026762,22030315559463335354803114816327959579995012871961352127950686583556628289075517001641632565,
6889532965954266790152029589107899343445666604838424542467380813458365427140195978769,6385117357175951519139411149305843870035995146018465232875840940475157512572608428530,4246832156067095355181494293155632359732655142165669999397400871550608936184168563087,4759224727858185307270686919686438331334729398934259958292914570627216630764409512994,
14624105228428018182989950476552933389892900642342258400205589782441122274751329,1235362065931630497383032715164705145264230400413177082433603268701333236443291,13605696803867540687438549207814596235816932107063057926407386800653741434869079,7027264939155354712788862889428579556832032507763491660201764766532950148471107,
29329667026853665613547942633061168562915580105435875362221577164673,0,25820315057575921791302353997074680362736004185022340036889532841113,22303669684805140356574059643904788967480894060636113925138289040570,
1660702509872241980269970139463290831667812256711527880976102881,0,709074180051462365753565548131396811249796045093222755316741309,1012079727701908132682894710650822172141226589676411806770520347,
15235802842864605323577707701497561340191540317741421694378177,0,12375250128846835576821536635842899202509090079389168779338017,10296103864356862298240074438289290887624911752170614362977428,
382207265053998520811091331296073667121588024050962399,0,2014801231984219186471750338630295761107353810725370,179198597948375000192183038065986785564931103083527709,
2358474271731542116731096665963700028767394794973,0,1524310771655458166311122579321574234575408766864,682432844788054174866013215183394396380075241359,
3414941615077922595032108906769044563609,1556235797231261215988636014360468151230,1254837999458179109834736541038138338827,1632911521005651618430070793321398239777,
81592471800488793733496985554731,103335751,27658942290674706668371676824552,10557420130519934949281316234090,
42144871797773146135343593883,6782189569,12263890034535834517457524080,22308481095770368711367213607] 4588721054403163623268476381017806710234069902873473951190667570077243467585737996062837150350395603402293 (by decide +kernel)) [
301056001,15676570344652411821413276632488606764688335259834009177704055717458808778913887517583854384350575794955680900704324830841110419,4856772230540503373312574397331969458481458868100604286492522066248912059555339327325591579525654247932292872242235847587228308,
17197484242369345557316152004888341051927400040067635213624489500126656995470544785617348598913560414008061471972840663626233,11908143666892262375455464381268665798520125581047403498008036046523432512038543422584030463442263380273815378824286251589567,10965232507000903252644846735002432824563189835637238711247308166544231083555764851618542098224156107296552688733330240848157,12871194344006579272573741099209618980772348211155849894967983885353308297457227336471227419529253632420160564131575853159183,
567323627489428751763388171690063729365948364509583335877189497080707724947098986133845570941616251587600611052833,542178721862438168682856981365538123330522942654308071882580468149367560873965611341694866462931045767807559147306,554899015051357150622397339196360329363997838497445155663506148086835216616357461989548920936301010807316455254876,81194514320998085444893758478320029628877286532099680223217207719013937205088785465072912315383712931394261883524,
311032690509555236712383866058148974433085726156569811336152553520558861666249580925305215109030697149273580481,178194527209271561648795515751867251970270861326974384999076260836867093225779983799834662748119542949110317553,189220593723456453455767054013240549857268751759815782287151061362663755575940182459708103674854469958242754809,134707731735421212719274455047886185579267149420602267173279294783917109716848274268553868177702448641543924845,
103677563503185078904127955352716324811028575385523270434867998693994357231097885864397308289647774418875500663,99985637072938406756402430656712158029222149217578254869499356378058687293234938772103921492814250410393051333,74489115150112750191399048597557774834313383461614613414345554360585768631468689359663925826818878203573056885,81956755527199588258931501572324397891486105222065707333650959802232416982784974963971210336361154108016003896] 17163089273884606866201519700878564369823545239987499943197240512907475626244092472865596136844785006792330498432972669739120091 (by decide +kernel)) [
4696555911118848001,391587724612824944572695192908230174197540248097715392928973975051759105922639819357087620421926201607449364679279606069525950531705686688989450893917133131948248810134693,762622917157840385042538687345550657540834031198865028732447549788378407473132008050797130045519847826018239946474526119647835518868918791746018178886882882953841363234016,
37988046248303781501449644738260708869175144240516634693837601550547447064065924485848293902597747266441283280160535401368474153348462835558311067157299008164268639,11445532866697661894000693261059346927248783049036907622723845909145281935704783207867132118486634581343277366364660045385285690956174012829013154529160227079481799,24118169395603248850705315871412694291304507351839634810650771920285111860679599112021742421104921260127545673744079968147224396306630648492390472852534441670021770,22425056662458438598276176691009138668517643398922722472360202064517659403741948940275964059213202548023750591815556368537846712969167306012127026016929538693546124,
15579368331902224901306308323419840609482431704196038106756192102608252061662006899142643674188329746928676986949149586279365294639900258408133543979310559429,630757358996090492533104567984125736961286374033040263062007914627206646468080584546563556800647207132763174677147103018410674920217176761786212111194699044,2638362058536293543000693618139356425077464991145662712006826162863114964105232730852037332264045890402608661970045538141803441620198793679009350381202159313,10945217083167456958921020169382600953336663084863095244639384944365022873334222528093149070887183972174286090140289850522741674738892455062580411419817032031,
7404642743299536550050526769686236031122828756747166400549520961315709154782319002631644538427050503841463949143687452925093165619152578512602772234150029,3,6069099509955195814339471224220894405594899069270914846477269563177383152631259423192541531479881645981476924986817310780457144653583372906051983164539473,4633890078280980563082929736466921861677198326438782520902173668082931669742236639684637182869515072388678126133349943695155506007001230041443713679609029,
8227015180769228645449676425143589208393881112780727968256434115501210118197156563068407336404179370466858573868156713285745885057528080531257727937,4705719681025,5791928299777736865458160876792181862620323296311289971229737428942079328249600236221233097475752357168155987760901054577236997572618573085279715242,2806715799672915345870662971935086336265174080692283132768751221900679084990389609730178187158524064494412710013560072867901913293649274827960894480,
9042509035046654624775658716801350971871541457106448326423017876847545989696665872696239548451068778966447808420200209424709111141799689,301056001,272125392904230445080044713989697587579458708027467727051521143720334891161270765187508111495877152723057624728193256588166807549655076,2658883261870208431292034479564380885687593982642894997108678078993634139718195928363619702486648991548317473547446956999560729259751056] _ (by decide +kernel)
  have w173 : Nat.Prime (repunit 173 + 6*10^33) :=
    certify (certify (certify p402 [
0,4153236348179872371353966530119339898804452728523106562750109572925101744811609214737841461041317051096185992238284,545551130078036306380015126079648037230960118034743928178511510548196762769813510286491388477314963634917916361491,
812182906631457570336209638695222603378296309995134938521636795242589664065473321319983698302657318097724487,0,719132381455328143471531243739026397570995941256824537553097123958537010444340740149388807182177252256842887,734782606423325048894462062486722817181515407727471272388011111023450372727955353854541264509315556383158002,
84135634908659074376265921304614867642941269459119853241742954691562290358606344928757214664850026017,0,18248637345151749512763599716415106609078292130400405450671382919584325861498653954666381750200389051,46004860959079094908828373961399960160640169834165814958494214813296910202340542457920521869276302204,
2820598575502332440788022438050718014111812982638385679990326781761227737773941184604864841558667,2178841619004800430415321611502069500687887562155504457586871385009248411307420309427560860794439,2353013680215956757072778151107712417839566315933807039253511895891852539506334367803902546766313,1498777256903132942433741868184494196776751245498553944853292511488947312225756783735226528357146,
47772747798217073283222493107461095730358270089691572941730248543656485976583642670846959541,103335750,23705073135692246590130670203509752102780640958462698957504363800215860968470741165997496885,5787920315468295085781223414161278328684010083266657259400782139258522639239312212763287275,
47854099767822371314457070126676445688027917553045142108573522833819211845089346260549,41080051033939715523835648706714313121366144433481160513274159822570486746641809926070,4956376591512311126938590054458282585893033012131570312434131371799382758180083797785,13705308882016738359513233104845713120423115782278990406119974730822796525381154337604,
11778305329329174632145988078816097500159326866831212466176585651316055847,413555358216656057400388038426624001,2025526346741033193630535920330048575017057799508484982051053954482912343,6094324625159449015538309604132658940928556946159177848138527640054535854,
141907293124447887134289012997784307150284325330031645801308446220822953,112576378579682712147902495257985705916169868068698345641057368071150981,77400727046513348921067988717397664229582760591825263261018005023329012,11604463511435404996647042718826254618456252276347555275073052246897365,
147992894449247833166115753831967566259548076906177604729,76915076665140941392059266425045079567109865262549953897,14811062215482722060268313089251895415067585969241410171,125647334317361032519679082899243059522084142425855114404,
437848800145703648420460810178787655990082035744566693,2,239291156768974654893481627795666882084880903330525542,19187464464962899696619889298806083437679015198556071,
8257717694209258861355223930862277683544210489,2,3420226495280976855738448745681798794073655946,2739592515663291301224487107847711542951093703,
1643653999643562671448098133153077027665601,1328254683291278205971660409691151359957721,784909178672214736908861135070900399141743,1351366486420602804433167884055274369880205,
327551614117888136995962295493177547209,68986251119672583317911296618862564135,212239723705207150743072851533837361243,129993394816131058657411681239072556932,
163775807058944068516033063003756281877,0,103297095832233261874308352150429035787,82754045247402752619956087436626446044] 5541638489736270037921375770376559849237192062876514999562708581219430969437429534628469295294933620883868180331633 (by decide +kernel)) [
1675117182489078088160053310717490552356392345946251535068126971519926880594781315277786344380673902707905914872922191737809052190691688825013212,1155296234156471891568591171583119440510021734213917096028362773248897963461992254660870262473711119073341812408433128045976258148877433783204343,1348383993507278916265026279789671345398347471570613653188748787844504892243182754059789161919539596739254346408513280691901073524535213976607133,
37641164590677035838662688218270092817101141997884146552311790522395866564772843710981364374737256720630656990072093147473382905740457436029,4705719681025,9499900895893051216827986052647564481691152646484816785103472131426048349221197621066541407198325107748233311646619714385204065226452157072,37424234723482777212973912709140090677093237782004758534464796224890600237854227543709034082838835039004616654877550973482077280626254076530,
54710995044588714881777163107950716303926078485296724639988067619761435768260812315642985322950599359698673778152855533884495358941332677,413555358216656057400388038426624000,20131651805407446780885273269384685280266712345588742244957717999876985998701123118359848566914059950437515387269893493877786132451605482,3641882238147707245316475360976356826428130233969372091715981860836889997346532655790172362255945980897170028708659852914191564130274142,
1071671923618834029651672081562930273131827910469652993809998973982625505716609735722147343997384147671013668818814324617259035834069,413555358216656057400388038426624001,842144869428956185224581271636878359285428387784723248581556614368247081551521613649968484137424180301843702012578356839004788067385,540984346658015191360189409608371749764702767226317089746085985419759234205438910092813725334710589871015128630951720390465959039288,
1363243068475122429328658439512633722912349247467622689892456790614330032298350661529406817496614104562494657337386339,301056001,378443411518223882644341977177668514846335209615958130861435297057400941696768665936204008030005617512328829648494765,626770333680943357619393039648302795947887194294815823922643589804491772556416687574073832401717611043112184164910350] 2657014526126710605779521835951249311773535411346646136834584669394879428099873264609211700128481466518687289654694432287436971563762862650062909 (by decide +kernel)) [
8839598410742281719517117606919709000889875357749524009930720618986831745677398332660934941910876481104594264362646307609874763091803664054332370991674947596099802651255171,65498715704858008700765052688053924481520939782109997816397255596016111662643770863994536285301408750755374480727637316364654343512241878481523170486472377374892063358902,6634513566458832404121085718971433633889958999908171602676554931618884503810919055786083282442108064337237760014178705954924321051560925224391651055733445956422721198824976,
992841063377284367714933322674525271512103129093361398696048658870622206038380726362498647167330267484617524056260437101034998733262746651233258965384844614953849,62890757883136584043843522775676489396542148667685380870789427321136062399948885596020117569670947331581406804019112166403854612928221599558489297250668609364409,528555303954964408976717036756156314836662240677685348450494095692029335899381452804965586071433592039551396376661416422412114849203292251397637190014757902717882,89773454388582047911135397144877274692988170946044983893539949108350897803727355747404985269345863178356897285131541759677782866119227493156499448492261535666376,
496420531688642183857466661337262635756051564546680699348024329435311103019190363901108371416129983734002761651035816163015850997585208212373748367908730372948031,413555358216656057400388038426624001,222208846580523086641135936102196082797812415736252582418433858482055758974458505834573590791135691485851313367351982582875507327896495481064795575946971447377313,272718620262934521638304546837861468569482271863355705577500214564422750751086651432060747566559284585326153626739170366597164030990951796079781201149245016448260,
15784227334367050963345467290219478989930453530923952434335745991390546682391853948445240379713001620308035277980570217597146158164074623253724661131252903,12770636364535313199371416963927470049278540254043282886729627489338794402355098095053614634762742813862367096793997889532104520892392561266111661816077346,11750709906017305150532209967104307863218584716788228868840029100147357754143710697246854165279543501985931272159802877113567595822185961954881237689055647,4338780291783928904835150905425004621886714372574197979926737923077301724660458011069573680885860672366397786973828221065220338444447791301824478811139104,
438450759287973637870707424728318860831401486970109789842659610871959630066446028434709369195065130454039707807029619549738900622601918481236643274742591,0,3197770257773224823056545577592415510099974122531242659223073027351535144283521168353209247592400176041393986960402291789816618517544674541785135910575,403001931837016776727419773932678758519691598175273144164189734254528909717080373726886472056590286783213800430740484234127631357167452181836773570699240,
745664556612200064405965008041358606856124977840322771841257841618978962698095638075739508161861519711717687608716117716267140436240830160861837195477,549423611245906056500797773822192510805215157604497902559375779075519593111526889152522646944329986268630947539888427655084596076725253753370744358409,131464889240673611639524378633975613244091082928696718789432072096915221069566162835583791802351211981425734221948513468609436802852211946098030571994,365041130422763503345923851544508795953654740269240760762430759015676277812791561759577929855013498940801384667404678815755514507285340067552769582,
74566455661220006440596500804135860685612497784032277184125784161897896269767505707897416692865992236035042469056466303718834826903921841106535234793,70422860746608811201221642814747375496541607941245692254964649439227054701301714816918973277541582390270106141054285944933880097386929430687120224705,51610307202950802732697832157494158913082974394053005024836446529648212781103885511741159044175713226923614464368658904419025972675467193013579803766,26164459174380396117407061148719953832330817931430886580301964453946943528834487527120493709955974051192007652914529904092240590530196225191712798559] _ (by decide +kernel)
  have w174 : Nat.Prime (repunit 174 - 10^62) :=
    certify (certify (certify p374 [
130003423964114190336001,14610835690464926568931067037225536812978150881859099744412577392233985071372892190932450865517741995920510,10354214248189591709503637948449618017224189210441422415995495854500742984145539816919734437908722326085546,
2378470593255466059267165217117433746005287815045115442435321854321033423743922574597554723747,301056001,97974935340475780108779551751953688980812502299074255302187984971004979253676406793297091737,1130212493535699844457896273992446891728044926326978659394109200613542063323427504292033057055,
767093675037062212362008580563226182714486627865910652278147709845176718225762534876187,301056001,16874389407923099478651827060997215084355296983592765186701454201449868670035986527360,709147887516599574046578430633020055808170747670804586239290260388071892860605504336078,
94913842494068573665182947359963645473210421811527611295802226924691246259149317659,4696555911118848001,49715255624146415839536508756402547354448957642569564428329398028936154738774468643,262442666596287297626849171303846331894815428659872641911189017580676295046200167,
686145656327079453080575637501634837765109583892795177190993580666788064901001,0,258181003676774797339269322288140941736698070591905042742994821491401702173697,474530304720669831434744214389362008561185700765981289181255035592753500894764,
146803277950093293454463186237491311048250413533380552149685975800889,0,121487114597348934148946743896391434766453770240393958563805556725849,39284662339903946365643402472405057730741372019204103835486560646912,
7726488313162804918655957170394278278940164242627677083757132714153,0,2913969061089589887030618285929501093682449065862900829776372176996,5492664149258357092412872601840782092717249032491812283314045741115,
15061380727412875085099331716168174890106369688105190645269308383,0,5606522021695877660032271175239089039607114288388252688190649107,8693978568751839157643019623611655783746472359357211355508264310,
32160379692260841668357434571852867502410385256111,0,23557492340240127607431309899637097449837597766491,26000509925406552750433375603753166085592527475339,
4207271022012145691831164740392987677097847397,0,2124997342068731655070868021036677387445751986,1527695972328578259872167632192496575537683438,
150259679357576631851109413193409901894797753,0,31044449300771780646372790487550794141977536,143746048184989450800110018212028823973156204,
13239904780824445488689091762817596985459,0,5887965490262747765591331883663168319119,11849119553730755513696226211538594187750,
9324855608495677593587699467,0,4066579689530326945871533992,7680288260124619999257411552] 27277562211417504800333079322958629366302730459770084707146037643231979115732181868162235196574886056860811 (by decide +kernel)) [
0,17811124860618414157678355930385776106597481611520774511791970238647975307724526450910005578618921932949442639255171524423,10263757630610563012376394061874654780065779781060153995162864868453762357445215323102569813462875512244298103706114949042,
1935990502175737108114777342263277347159689819385534017284280922238675391309905186040338660856427344419602425126540328127,0,274448095904370360807637013920991944905829131508165049571245035181828448249435809318901397589786662755875110725358371964,1425902810821601944204157409839038611837324059862478815260993587575753289436881083891356421848956653400725189887851367007,
2369633417595761454240853540101930657478200513323787046859585635976074559893219519889312229447006123800124469137269317,0,1795459185896370262310826675819683735148286899373551872456091685336622373357928605522543229925075717356771422251026205,1052269174426136881660789818387935172608438190115363028227827081537775129843592322073005747281401315913147627509127521,
977191388661820691967132233665669938418429015990803514498959804281272539092329719338085482242477483665131781373,0,226783918514714122581659979079867567076223189463901955321211838807577474065715081775645993760095346297835028215,955300203611528545039575670833209428004231784522167145444919197675986159372397216866455877850166832277642350770] 60015705567447850351558097610161597761950384400951554535812694872361293338753651187189604475604412383019568865056521800097 (by decide +kernel)) [
73745729240471052728774682352074660910481345861967448683094076540721828035024106213844805565652952448717150074344378012124488870468828943782586748024272572757990073132556613,17706882156962967918125826204292207710333424905739499213037532333552777047889377410994134480495104250531388786233598277188419708345087101250101248670581683084786438321085608,92785591643712320171283212710975590531060770286000386855084272922481294297657186472273243293869550932996827683753676941316395959031595518925556176029734531186079057876407400,
310853651547875008401402783677974367688662859116653488725530010488404258098808902218789868446893593263334077271396336280385197917137509842090090112288353066949077381,194627063852386982583529176592561211620985141479065545527309775942793383734214609206999262082508364254003971230592169397711027535879218999370224571409286736158872154,249060403706021302195918073390629740465674793659966364516773737704446060634739048087770730974119986299662208698080388661743506667688668450466124528101581621041463591,221719243280588073746059667903332337515133957420059884658373651036885095838326137313801690136598894136589092069035777298223620120275491676218968187650435357230002504,
24519554339282252209818795754664515698220652841534885071055593057790586814710114979476923873354113277304377080072893433469860937411606810200292177038029391,9801897788793195745386794999743224931624208480813898659458736637906935171751589454410243484647559608201489867308688122081865895848163141162802691012545232,14855829902976412052271771973719781960091784295790664773744424246072962780148003904727501583080643181422488219141768827138755709029032829545401848531767092,15337068731068569966202001787033012332191603130489693060679694431629303976447596549580005626975316336881672002742496008256541395650223941709799729046118602,
55773599006520608464447920269863800363064658605933769945831903324929277412227346894311801180788106956280505123400381558286726846113,0,9286630264434689459255891179755199293350651499789958122753297806995276990095585576723199084227151208362918507844033910386413291658,23523250292050569342992200300353085540566580550351903690317375943149366934674637546094027760348343893094182135246615064870780684187,
781044392254766324475177082298643033274022302593983530729066410747645657154969445957949974440535344197258738571197026981040019,301056001,514322211959926382377618306200959135036654082989191394092116081886958455731548473702622502101914713929610487713036059176127046,610037655688736775948174401433770037314081002681345149569928852554979091964386110955053053217778522048725998881397468673070099] _ (by decide +kernel)
  have w175 : Nat.Prime (repunit 175 + 1*10^6) :=
    certify (certify (certify p375 [
3,894858988415346111030549900600134114892963864465348300970556236207310192822984593219098009497597508301,1439492791544217977233577897870181284948642080465845522112703195934241251101589272934806621387553992213,
1578046443740343514031103673075848448717256063672116885455702726632668187697139706722105225640455597,1062404987014464018832562973756299338212929547962288778869558125322142727395796527848653864391651124,12558708552478294174070059241026069812353445737172304715727271995231091496731516740925457859487663,1286744054743205220362386776987522756906945303114839241661032982097943922721933352586679848987927745,
12934806915904455033041833385867610235387344784197669232025487543311462963935551813571543682743933,0,965168647688424622782702191487213961727102515198727252809052201186313551060032081589821173379390,12049792715650411430981614246363368863371503070834007943401216389325101724267453208203535499463120,
26078239749807369018229502794087923861668033839094770274011000385387146457349807780961169395129,2,11513833990117038476225886002746505060118207623344151252147555760332965299137955062828917410699,8319792155944020982750974738705174300689388930519049220063913250998464739711520087371560812033,
19669170986991531954596433468647400294457132431856540097706113166965425920919503474889,15818057231016005669965882440970013119886792807883164287649986720033555440254097848032,2732986952205332615883528526277306076648694674143078152593973553328740016944921692336,4124440734951977247480544351061182123518060612252876897097422609370611378533826802686,
613205230920050254227348592986887401622931203363550186699316973870035811082809137,0,454745244026185699563383086927751750978426600121788069217022300833625037210021723,225439164992551408640953357804437857671985204746755859884454474193009806523954741,
30190794688594862597969011520205179539312345552214793239371637039871218734477,0,21393383618110117425101969234794339066737469834296265245560705704326079438095,21895496210581218957917234892253644062043743935333692569329652572647373666400,
153718949232391422469968206779533830303386014586144852234266018829501,130003423964114190336001,79445109305644810840460422027257157743102118440815510740955233008347,143062829879631118521117460168547241649550640561717863693939165068259,
1460831813435633653624718055057483420913670340798224895965814263,119483540252245872013198914117687494718547401311731925884541306,886080974045658050408240471605479306835782933563203740478372707,151737827656431068856291940550514523142232787655841511553577368,
2092882254205778873387848216414633894459113823678145647012303,6782189569,612581462066514279382768383740441881811078513204253678511310,1115065034891666855997980083654406046369691994007674807550914,
10648036663287283572140809339141033712308795963575379543,0,3031534128050876248097650662963587716775975553255971212,6855390574118399668964471361638102217195090286476415589,
119673131446841306928829149614455076317295115961,0,100325709411507814131789148800149461382708740287,98878109298630582930990411714391560386630388595,
2017581612363468160014954714339402277,0,1223108281787948536888439981653013815,344811215162282124087037294122245415,
277990187083406105198707703797,0,201079442401511228996783654013,7182893516742469411078924929] 3244463488330146264847949151843944410562678466909869975439932118624232908301709798262770956210952840621 (by decide +kernel)) [
0,1416005386342874790132718058195548042719838344706388734271193225916939317428859822361683512367098090897792094435333622233771205574143202337,1585751181748299624472788031753945722830761137990474607948762131627583805217818517806093706714639883557272093325523046459276594095968331229,
2043263354193117362850562956800624729878847446607682317199428500899114395767969508183206190904274399061958307349148028104054781,1526452662587192748513168351542813922747981676349431090932763066682148611195530552164949869416166250415023415585906365001353673,1372366105857729719745956331105112471891438528367011207749214524099859491544461148030032202427441795073923283733041724134275209,1997697780936525340708592181225367587664966660040313402339572364680256889021763757960745840146946933615769381379208027696589472,
195524633173514907557668114306248828225257384645561451492397741299939256341793829718150311665496727275861094277,128078598398265189974462136271081452294898938577906475108431568080262851380848199539726727950253033383340356615,145783542485737949058047603644369317489086897863283625775898045106348419643130844542593939013475091076278359192,98205178884963111784710160443422819188057688663918865248005460891579135827526060336783734092818767651214978603,
25215970231301896770398260808131135958893137044823504193978067765954530121753064977039750656397006252673869,8740758114142794355580722133167834450738017831601346510552852427753604110058691740236982639202292468007020,17401705825717953879464333714263520378850477036247243130814176768948099369364132716309379637140086649051578,15704029652683534463307818800212099454652279461160426396430655226170044436471202088146641788756485601214014,
94089441161574241680590525403474387906317675540386209919803523133698570577675662403720181755914316743793,130003423964114190336001,52810026076342033300045130795325124171477518793650761977263008367334338715246013075320175410161912140037,8538679056976472599473928744027130531024349602273771456074934194260121206727158620609448837415590593780] 1585880671196468463138588623429328761566779493558911092575258638484919563196592388362057795593143382159711547903956009495010832564364042329 (by decide +kernel)) [
4705719681025,260869714331940094061055177999692903550630167233557923766168794648659048938522410186457709748794577130229868432531654472868956344618188715690351816442531631710983572886014619,27295968005563097959928317403149847482143692708921312449255210416869545872977856948012957479194239712585083726385416649805236177742870420337899983126420567714889958526445801,
14430014430014430014430014430014430014430014430014430014430014430014430014430014430014438316371884287555935809676326513209839672797985451173246823607508101055799590837568361,103335751,9905642890662923306647489533257783932451327046801508556971294504857118891438202209601311507771890362458624050068428711940310792841753789801818394918453935317856429898649999,11415701314364811160444359830194163462122141149014365214439811466390206479108335723769020422742452210884039193071047869075052911714366286665126195931838728111910579732885201,
1125028724458398616725161950179944384376010765182058781361217470876709918332976861231798259885692728420544081700755903649347874300325562892339199170744869994260372663,103335751,148155848627143236513438057895986087345003566318510131706904045172579197632055244982790124374318629646495791364766137737063981306268043175910246537055151812314225934,386646444712705736358285663015265485371967522521228925058342141511191194520234570170311250474469323696355881719377718842245002780395130319959497944384397388261660295,
2381242458127563149922181607945776688745485565700224082023393031039259429587270611110576625536976341193427881930506384665983177973552611372121509943320622183,0,566986355354645472926291241706973550065568366955233881356348813579215954136551192483522746648625433919669643456653810470968838132821960218166355769630132651,543437934143673236330280059637369835098324006255467860700668487633620853647449502899316177565602341286703310972264991460138833924803237499062253014175453820,
557193951405645536226948268123579326709964464824242999345847673639561335656868011943879377475875701674180533426511429062176702082470586771839471776127,130003423964114190336001,124015465287437010986093470581548173416643055787374158111132843807547740739122719419433776997161955242263752518528027200106928263303006705978223979832,425427171184871382640260740602465868066480955316781014663923519903926498971338649059933811925487589400837805732373382539532049058063980498471415739720,
129249350824784397176281203461744218675473083930466944872616022648935591662805244306659475919534524588456547869313114472099638606965700186812457963,103335751,110383338505954760375100462334917682044124797139218856535915751860619449673082978934632003639049137720855409894684223461955420931994520019550492368,106213110960081150755090975568405106684484076606738228356035629482995579206050470703800329368481349995872076872261649929170732807963890352226462247] _ (by decide +kernel)
  have w176 : Nat.Prime (repunit 176 - 10^113) :=
    certify (certify p353 [
337294019693397616985975076959663900192240025493628801692842372986441924290847861817102898362685354546741524609604072406,1487020482014683337480107579730898039302213600002726475112615041375162001778063576878786985652859629215184905793418284713,697215251208006344332857433586780489710116135157312393469992266520307643353576062085658910964515473276817451933387930161,
88307723308282550334087616058767177184174300159585704843973720133040904266875680414253243626613038805289587369034544671,6782189569,2372914697570311802184113672475308343499399701956399767230660178892446121896487841835572921444791514575142419957436613,47901924800744674640943591545454063012925374613040763397591772843320591479102416919751326521457238548765586016090862274,
236269155547512034048912845065315289221595467024434742291086800517780561925100925730492498585028112824223586238541,4705719681025,163933106981197448187222393536579768115689988205941596132584397049591669684778367366010039700498490068513494309236,127995930229855514460621142175408380957797707171242971941958091232710349953338472202256539630156907587074222783667,
330029194184184044437502171821558429966933751653084863746196584625285478824747981275480830204883922579053,3,63204656932297818057228356102745206447629482440850557753758018152025281758593106768251885358288329594252,294702432115299540425773380283918242464374691656161633221458014570016103120727804780867761510726948974987,
82817865541827865605395777119588062726959536173923428100095681663290213466369502643039775355062321,0,67508987776318092811602423713316207830840503925249625891267201483096381308041396847094213209735696,19562017315772696594081519688474485471797280320427627028728981069747265175126770383255938256529480,
69248080863832176191153523757577026241668431922782111305167585341825922515570588380149057579,47573032466577161717351551193228361833818683180840257595285380628619672232484054804708449111,52296564233600157762756193076086631051282428353642416870392271189921382497014237423570429073,27798740521651124266949114367329150673246018486130999637426408466229691466661819995719710516,
194720249078202018820171947245036431673964308589802705793389297660812728657748677,6782189568,96423138907308589423431129611126179328057668915474105019883233955386323648875507,7746981209439019109544246398713654736208311627017069190065541794139233104299738,
474117967076216262040837465899772173542606237651461065117445563525192782869,3,104482799061611183539817635712287202004616963618415068039401806316510373659,410879246518122811665888134316617510225649419005916471965179103643877932542,
449271458343961798724194607335679741110750878030611128872654913765961,103335751,419155874260017443839154946252097361025621728133352276983960079565940,24607220692806307093953530253682664946300300739373582913169679678165,
2764829308939054852037800696816202194570785631219934444143757,271049910386397743014162898259704903854427948546175373809657,2232324924390084538530155598682284466139829019977114113992539,1743158560905501680725485002894323577412656582052925368492113,
43465000888675265209276709631388655675777027344150649,17912686192832549963406818658605547204517888496648112,5434003830839339247292482056678473072649166588824487,6595182451103105579579482460936213648792863813060620,
622405819879858641771723764785548518149949113,0,605194783061500268971958309473747262591890893,420757039807430893359387455521741562692124206,
22784723274357375107707420024632526633,0,6683782569656753269225516453972194194,10742272207253925117052323785201484415,
8786345189374866411756026641,0,2070507058176157383774796474,7364860391261885031151940772] 2207693082707063758352190401469179429604357503989642621099344746393948244304684652835351351849784161773072462666653595747 (by decide +kernel)) [
6782189569,6906160387562509010848015721452078960552671143286354416620966910894857685645247309152790627861666858039399040499565135291298354603836489006145685024472266909972006722350410939,9176298045779238906412661373005351526827973707476450858653451025832192593123122046309140836849662439883744005808308969477004127788306559829699401191341950423233910625988412175,
96743519258514683375830434765463710506741776631257321734666566688455977860077549653955688382012630961522858778160915948584540315936502215910286125866960661,0,6033859917787345780378469419985482989456563059665315810808234239892589709351564287606670518335410990373357493689855382003563370936616427338140145915164190,57733698161521832833708700471298217481627572989175113012006200901479514183758614500589197206936787859579967945813559718826772435781033158376586541145548560,
11005831473233703037541845350726601355187351512408341473142166304249706332895072572462559777016703861716432066621927493934435269913672467171455593,0,5751396937891065026183253881772183123509682353282703281263162157678682479030646916453031720991141516584487781916150912009900542357726535996464741,7535361119023630431043537203437924088287079656363376576619670879731503479322649713325849672367435235593208835509311291530286427100818872962075475,
8099429501797936799495766917467828998166174178886781433230351234709823380846155377519208447993540635964310501101458150894351619502378263,105749438867619943586401568924180600184589606917967372624599593805650601978704861613055021371470709663123802432115656789077130636129200,3741002274599247223756617900121036739697370433871842728912569108236394247867254222880518900550614970213170792724684804503299068771026093,4896584488884243794575955992367264038568222596196414648146390844983212940616172924289954360777639811535910871671139920474886491738012407] _ (by decide +kernel)
  have w177 : Nat.Prime (repunit 177 - 10^167) :=
    certify (certify (certify p340 [
0,34742718804859005116686784788515370565665744421853809582821125144015838312523478849971987957581324011,48258420072972931478189748315457975955202710937685031598392639703381898296925917933588183332150794356,
3444013709218432325738586385448809867337297206912305557535378779994688798501313398512697566883501,0,1811897381530266518716817523775721908309150868487047470480952529216974889466350116551618033205464,566492591151873139882753385232506418235771582180004340179963921309517169285263247525943500863289,
15726089996431197834422768883327898937613229255323002616693644777843780342244509999805130985587,0,3044531100828512059107894828811878775588467347474476936177918544067282544288327154445255153269,3719076504949328125562678011857810918117730515650060245344432379775305330564381913397912546886,
827688947180589359706461520175152575663854171339745855790324997690410189591432697908662705293,683089578244645370627810693130093850103527186059163772807887623970113387809215123979317314822,821542983880541611463735496995126358144584512773765626490577076192173322710252821372927047618,192913929670846278927075946473505260564283047064313745432820780818467983389357575836194751214,
6784335632627781636938209181763545702162739109511196481755369701360950004539787335619322589,3528963922937450597791965387855277250670680627055952043131206385999675206031943331962687107,1558224270489253935900929179194674941437207612723322146622567661836442843670699370774819940,34227764583701922023900688663615321723945217726648995939621883092601324879770509713503247,
11729942934485730827397555172324126423667363907567048578641152010428897954330214049,1476057478433395492467302804128624673694028757412079340733354770517015082721141704,6825179044649910755006590816534496106681617879703110044519480419260233589045961924,4508576575625517551270342013917883374761446554652331161352099570864443179164534197,
22131967800916473259240670136460615893712317652218099895610821728081315829921493,1078788498289027747230261173699347706313635297194977805244102179183712356713310,12199762137793646934320862931577270578666235195217859780011482182654893089748033,16763521319998886893354243142346939383319164200743748393814704089501453606487425,
1702459061608959481480051548958508914900283825326469636125711696678863647963641,0,659964061570230844430510579521589703778514013232936604390028808005204687357789,970123733706785793355904814001563155706899485387276543021701401634400002134431,
28133098810145273278177123654709838711246622751939757228341737577167,0,1807466092850752334912666042955652599741568126429586213907999229155,27984296151429619656721316881285171687173437603178931249435426190100,
60391830678295584411177037201478717342270442944360636917,16523268825161635486065491014594402002830578404186767043,60031553707854691158379634649998519304116681562753796359,50354726156747210460080918300752722563429403608246289369,
530528132062373611201470253112147644888304209,0,257661993988504348570115716168773894665739135,496351368345695245375436655274722855997550655,
368659638574536254381474625786856907323,0,206192178254285123545971506843321580596,209783211813309383097852541944379735216,
894351260099940210915854928686929,0,196313045619704876704054827501636,244729688571807110277517335552640,
1985635537564489763390497,0,1239777385304718668056247,1007411107430173684962503] 72902882196735775471234396607180407271795907275919831365161410572404375026010592923893705877420702657 (by decide +kernel)) [
0,4219647153711927503648654384734605658176012206661090839280942426399327531735450145901587937045983431510407357249622456463681149664,4987021195030195890615694956803929885317495673654590928991152532726036514730894472919174773996131837202152456871453359880412460513,
100972292100993196507332696557419041359460415718473113600179387416826557310293178329142515080407294712214332549437282800748779,12767504107842610308449237851755944923161233589112555094480267453376689154261027671809566307960827614500028078897291147387742,77219327903567193201494025811605167551530650620043348793764388419524562177635998809332009965292341943869326693744275600670664,62329423245568663313985626696419346567411246804415888675112898309885071373705753716544738506769428454149325113419536140015724,
1799734280995886149068385436999483840001789813889795978899532788755327432788392862767781148524601952408605863361776028419,0,1343929470670563500913139736698855426169164181547617022455648364077516177153044448629422769677751227202499497971851485915,579467597275437575194736506515074655604076278708683698824681939023805088490253085168636652257827051519075790578180021629,
507069290054233586598827492036755462181507427834191132121648535725594178858584352284919095780746290719616891,6782189569,238440436115351627456309086041661333854797012418210127323296538085612866282884074994668900386226964642209615,400977447585741613044635962381931408521611424793038204539788333259655026408125527712149603632566588308826444,
291611528786943101884937586428721629087183629103679400855326969301518888680648535911416193292105648217,301056001,177201554286269861311850190360783574254236571318542421456368330894717808112816317255047053732480615734,201356653677005423298725212889456403086323036724790150705222214817224083578334964598855107848691351371] 5222690836631772096145276396735942495276730542622303327855678634879879194958768101681234096786692688425199521421089070027901450271 (by decide +kernel)) [
66340470359489499738469147281850423674115104765960517142808675894989474014139563210106486289125499393389258412574307543476810706528311100137368079172205931883567830253540432598,57216542732753811451403692923950277712305786380149127350734407107167455458216321407178906041663444313380384335607902092936175735856140428602772828481593598535414993821343535522,94320944990907870946828393892898630100305144516885234494012346095972087788143379365127358238301477446000271006860700128043006116765340339400908268661851449114968317958309868931,
404040403676767676767676767676767676767676767676767676767676767676767676767676767676767602604394789687049723773802620866079735036154336211154530115529074826511536915508066859,52846055047923214083423167014586464631031316557443604918418950113731462941717589520333903216536292352214815956497206614305142461891002005984830349135767725852725094704745868,300309071937289486122985284920758110498478846742539638375122535308074434016155842940787483490940457709816230627780194480043768960386385051928209638724477777638888549868673435,114216778946239736567639653594999491166333710779044475834365829670615072007952332029246034648452133942777312434227898723544085908315750443701970287425483571936620758911195702,
120755204156247137903733594243843091862936859280066953991900375092165987766710496106625664149487013610797151176749011776228901231816688283865078343786873584320363597,4696555911118848000,49650214094758168082846437541758865604810144934912900068529225095922663415269035666347326039006891298847695065809582541960027950272859965341923034481498221853746025,73270465822297449599988835747170744707961603922452699138374896082148070699972401994863121488815367976679400871433877188859567564423049809933145128183344748802471677,
98852980291608617796393975479578393388689849363831334534499626548852909857670143829568505030577614210820036986600527095335373795488810588937166263877868911,21465642679635931236252828150089743429046258888838331132962981670243786670596638586191261080118346540283175790939410014193620679658408041286045421528865798,49029203258746294039338548601473376608265579040878173756634247310371332608244597652156207173107147687539103277148870237918458913552486165699355381162765463,70453964058016291912434959620730905220218034798028257471996954283992233093092809798470605915080008815376902323129649988827521939357705310007941060759211999,
49426490145804308898196987739789196694344924681915667267249813274426454928835382932480166226176791761817357529268024301483422723454402190887698075305213037,39382012621841468187365886150529920780347952482667445973830746605099746602426348956296104672203859875274779313817935973201816274878752860171067103835968796,1862292252115299162445540038573154040277090979650692767285745588964441654840419063977564451426684297634725332977650958691033901259679798811713419358352260,3098879631688033973950187382063768917249724843877853464282884907982271105295045971356225447602479244200558574533622638574370514483757871099269511731567572,
4830989023884389188934380666980746808130975751925630578266502737261769805033285480976020197581182495407757107732187746196850294219801,0,1076006790355461762909902684689676373260365968805172183164261227016754772582766502797902393578921907345191245296782606343540898566313,471188074035209624687553542722526575919761669962002369198443798998214716241235452399463950997785884529607432296293729877448065995402] _ (by decide +kernel)
  have w178 : Nat.Prime (repunit 178 + 3*10^30) :=
    certify (certify (certify p336 [
0,457546568264341643854202163839946603015727741084510361450861105740873788893193117133258023687519121518281294207427757958247,31206871863619970832432136188413603445711972432380530373643910973005206860294708475037932224027823002198647258123371718782,
204725968431547046207443059814884537323440274087616825460775686232937356236786118425377530197295467649332687736711317,4705719681024,49075938518398592372375087151246147598273410938422856207716851361123918197324106023965298414976348198412979675191083,14311085449892184530517438348618644111867353699999824775260210490615916370286372422359728542778186929131697029346879,
18741312853337079963687180048087415904708906941295084837087895481679694808440876886812577533349911985261,5123028168914507457084542884853562823107523629354445487238988826464134526412221988747569908084901505961,16607169445281535588189971887225886091247447428864214779520714649881910833000458104976749134535542100722,9360508467339642806994023632639325244047921583994088289032225090865584402535500514593535905363136769617,
65212579694827480492181928431553912845034959501771430777272703352493812107545966326504375833260423,6402774265921664520467011123942067550743097766420171984857545478186608084068072015753622280835343,16674588892224639054778623404343656459118990397377899224796757368734114589728508326231213482571467,45239072410020229792474462321476642795430302374182741599548512406181022525989960676394209163252758,
38363559765764979543924372592975991223926975578605123381827506242967922333288543983117,0,15111216439078681406055986692417652039306438783997755304758487626295250858302557295146,12235515776792206117981425536258271056382948714884327781659958682907362765617162022664,
57742008931066682436264475693676649504101415721784113412340701209151125474693897,130003423964114190336001,16334902895695791203944147278064411886589092850073876353714012526450274978848969,42002372789741713080260479940885984928234428892965995381171912202660543322779533,
1998062525729841255277500110511666476490918936550039768160942593752484963757,3,411299865259386520118499980143133339298427302071021656153579863466577909463,1671490470575167731635983696738925334610533977693925452442655605034976918011,
1704150597826307000942303797882570644427095184379522281753,0,328643350103774233917166053021904575821355791361784315902,585031152503083071859835134306911426702102816940300829911,
1394442667090542231536895603773221395749954263333,0,1082169652774158432783334267198019698869215476387,756652853081380353285975570432618028848129520815,
2825548202354716864060925887254769,0,1547688073536300222060480757674367,816444091450398518258563269004601,
1858763380009982988973,0,566938455843685410175,779623271077056404631] 779998569589330710356694589944556751358963800423952950799838762949381196147836081088144780814852482356186199330271101017461 (by decide +kernel)) [
0,24977453667689226992276541710695779250134671844393125692863754396199498163370353449002120249337852538974546319112757223094606921810817309,14686521005926534493621828237939254684383737906376558092908585577860311712508644355800988844667457130748877711660732503938055573555037749,
5162838950517264503958916169825175610030095867384532123612025978958371781591049396788707677136369108451729726171726827948063998911403333,3186932219032794173130735985303940806946138778236188920246816181095903430103236341581703303426499426693296208108497995930279725352199263,4801296480855998547094053249749978083550083965626625466847934576087445886264295866220865391607303731146292448733435654697911803623058600,2023054669877928476016558836995942266340553664402656535313541483994835183950447654651336804785352364120972724898850036392364598381750774,
17792094971731861022134553408363116212333535052466544867983658121135069023954801519722334541419139637733143745000644570562338370727,12976219557288051256394326067217434471404273404607903756649729820071418744573708417995063698714012421504967946711447823696962019602,14843166663814289045381707667318186700261829258458795146021790761915448129208916860482956153241911256533227021834564165271097433405,13928486199443957749892686927314681242573932872986900631674759829425030833617326997953384432428694312979588315992339081283631392638,
28696927373761066164733150658650187439247637181397653012876867937741804704155338702760776266515737988313481853818733701793811551,21394551373179339078916743861131534936321194064685017063819544911866918250024038018276404515686068597604584007330484126134084707,14959280510074382708821204917103281534285786144112147193412477918440119338517290319930925489471733963584782575531830575344573135,516526351048310563052873625679692430399754078240559598372726410185013363673510730071016323254261135177677201334890912857693129] 160048007466035199622726401264580443910932971888920495831972805347710270095677549061793181639032264430464977286446392957504456094024752159 (by decide +kernel)) [
0,878588904378415935294953854715952640592298503498198853357517468163533964587368563696840455364552352793930153687574502967427973788764056401422305323847526258520164299165093920644,398137712030306754616467020592543534543385235956715044072419192465976430025148073436264547696924570807952359665773146753317034851381213696798634078187605101496761472926108208873,
4373803549278989711492832764385618184364313812024586130721153404817806473657921021066792410798114681851270766239025487711719820523434136254881510876929556874763530769,1742406645028369293368734007188592247139615089728317280608744288214781328140604642776194464908279078557948574176618418648848521523935678746128478413843804859220798161,4085718712138310409777939026701378372975519508616486173888221380575312635123359540597849034855331080595909490536821417240643974217012210536674782099620738483180304636,219069971804166917055251856020162231375468752901413595423780795714042868896591094647736139314948103678926234103421123475135264532925303892929699430004593143213838793,
43730109847681103391749606945093453106202170038948002371261766565605714356909163994592746271440089862893279757833835804156224250930479126450796227829107982927,41685980787558688105792777443655779261050869540839175051963399687891723729753321418053344722703880562519748167253026681386843753301772218829326393348750577764,27775344734629268439070063783113600137399116089310143515889414070089566877974473858761898294169122151466565573289450405011805048715934820486872381251412067051,20071741033562027764179263121388335254983438723162624676605064052148243126753998269155126029993789578015587301785058546742230467268702088977787439510541892804,
4768925251584559865374396982213954966344119246054550606671829252359779375536181042202699687572428706488506297954966089814274666577559394308287135733971,411588868561508267574555880071429245840122840457612227454055591020634811185399966207601065835768950124708086181717270608249873047802902886607357240487,2402495839552373899074486348551014295615392273913440157934217808139976515579783722038090582707855187691123666144386844586986041771668866155973367368135,268559767263910910032083737951527302544958890004417551721637909843394740157541304295673662493283008475036810235500340578640070730560032612026772252518,
794820875264093310895732830368992494390686541009091767778638208726629895922097333020095276667144582170900678406327484457347751578745839253588686175207,716177485082380866217509819440138559174869455875169594853566684710328944008089179317554466127903825935525826580699131608424886655167390003690763338235,784809966796419527715937729744004763074684521611845697867210241246425352301738121252462459004477694174055218307396896364636813807610592880660046600135,243440621596827042740968979399111344081913303980493260677363554747320820262233283900770807569078263670104463903244837571016144665033488802094914120120,
90279517862800239765530762195478475055734500341786888661817152286077907306128463161300382304687738889381264960098093292197078050866539068362163697,49797822619950206647600387823030793689684535485917723750443188278793759992702451019791089910483353605200503339619096210620409714574879505453415984,86574684477058217462232062791432856735517590384323351352172270649174001585037189638300611918983146332440444359750276090181200717072757423986549870,1870331934198271106175137987619186682032516302771748939980801218040686060510774023014057388827649340596684438817153483200522398150028321782652505] _ (by decide +kernel)
  have w179 : Nat.Prime (repunit 179 + 8*10^104) :=
    certify (certify (certify p355 [
51946878202228749394931913303867836210263400931200121643270951687774488932995852675819942900547145686516472661871,66142685135992641059903988210536360085850485737312021545052509786292034969301157395588747563395253952542337409225,79588003184929622564420441750095600031219146986358046858551620237343901171653454145051542400073544757831828847707,
138994842009208785765965071606443532219005205999582946467662392449836577540622831794863339807827202970901,94496562290163207732827969483170726270725580128125755073937261770312354993331370862206341951823325368973,54831251680285805214061357896934127811037548878122823874065076694442356399992010402028540399967952077195,81039601812856426827196093573789085290187198542489490595669730696808152372977292173133530765057521734518,
56551741865339318881414601623275802651823142249222802623959056530221164434291329115982530799,0,37913705238419733700120879897406320034867060702544107182684310189028446167317539979194268840,27687794469088035234337625875913660130233624876402262719208198036877433741689980615981697205,
7841339692920038669081336886200194488605538303498348956006148386611438591079435918360611,0,2364996822227712367567824016631623256235131516072152474159677906818908673631682565596059,7147082757236961177631504381778262120335875379289265764434923089533342659186301633405530,
27200798285152381262485142883877823999343858756570905435183533856305474430729977,0,6852345003520414310219743450864642342962579903077749364455115695464036928800761,11523961939442072296058554490357481055729745094333407382661576530507625848876466,
61679814705560955243730482729881687073353257780878635962326468796785716505427,3642141000917047489421591979186019946861608199277295695018024220177041955043,48463000739165579137327861831769646684028735837065632718207324405155211794861,54871156049829643536564785000663075442147774748780037101530763158609855462221,
61057274732389511781605235746213296303997227295675500710581373441135917,3,40301013441382916018204892655730971501140063787239371318269271251255290,47488348958728037127872163113110165633585577433708142556233465085889199,
24076212433907536191484714410967387938054586498318757727277918967381,2846726021542354415475068245020969972278326992089645308168123955458,5831763707455828351605858006850120305837478241234331644711512521318,7830459034861545145987599441128023778109831860923531210973667819978,
12038106216953768095742357205483692888802184789404416784189111904843,0,9301377305275185823507392604023236857788077047859037310833785247132,8610777592345375959359930903410715483962311223079088676660141909475,
392100605490914669436046870348745460563348931691,0,12671820536450578643411983600281608361163960909,76686292338194459158402142767778806068586646735,
11663074356054514170485121056140296619,0,10559995148993901311679972724025874221,4459784440229807124650308729522174190,
10381268046543632269280485525099,0,199121221418971725591823217287,7201963557033723276144352365419,
4754901941688406309606993,0,2354696240061738285299990,2530056350055827549985425] 119060771647100299467432001493440987246637577276467358575611286456386568388939545602769689697872045480066452387401 (by decide +kernel)) [
0,910834742537819281548358034759727546127058109800512688172311640449047345711962421683813987824812095420347931003481358842377267477843800544258549,474913117329191363937075163265751773064884036981117494431637676262842602997735699238201555458238261494827532764238427335177629034895074974814647,
80336387747887006921114964057611680194691693218716287417555576880370355783426728562685254333476568535104064904330795892231008133773423047,413555358216656057400388038426624001,71919364489343673510644738653627290680282487323508275165279204142664176848063854837101546573837668968368877807681459729493039331569594629,10635139271392733020236368921977984154476537857799252411180875825922867995094375176424066584992757920715060901662552401937274387461439784,
92724216583182269735828840543109642578833540733533593795953721180931750960979958902539551606837736859290589420305024805421259,4705719681025,59406587203595496772220128321200755668996792198182893194333294136535166267319900682747820690353066252438915086577579309408158,20634368647706507893622279702997629403999933545703931291667785815092354562405051757101930282008581976102471268434090334780986,
187321649662994484314805738470928570866330385320269886456472162785862852673151737787230933152964859016833857349913790493021,104124469231975256661675116174549440571754621890606814073046777252603336194766935711961888455862366654512942884052501242466,109804464963002544081744764940372073140466585287355243606398242712066216680929924384369322726702229661657962875931231705114,184945480149073513892031581173232524453252405248845635068561812802408733802410148512599993696187839684584847701161913085709] 1095797326556606537748783274621797770363776500972930656599648834872862252643376367153228632703742499560507314023645033190594939867565321585868313 (by decide +kernel)) [
103335751,10684655540833093819080403451073606720342381018596019998145591602681346064134650763068718769703862201666584596921712554752937779092780726665997773858536377079307107081322596937531,9797970474485844702812861955460574296966976116264408756887458215970667130407528237444623751073452634308903292285460856531251266642177827893820208332060529460454490568946801571509,
203172745595214875495741499252324296209609258175671282751446589948637929928158117157532021772260096743971953512008782514626721749940764312219730055005902164439646862748061107,20165826976052916170825645993115842592697342485881075226425454146988534678686132013814933941833828894723643626087435706841469660232678506251790507661794399338696281481518029,101519409110540404931798435791042871879863057127803310915731604162735458335994610600431959031319307554756549047548406479674029102816265752881807059663586934710324259680143689,47078522109935878044599159449912164703425843758611437947703866394159095618919753676354449828662241849877671644113421947477286590629072205526321515456272081247950652471254873,
397639570435318879444916007437805283541363895229194579381905735719434559608253140066447624892784020454596497871434248041871217484496646977138443480825425592356332050811,301056001,178864656899430350797699521166017623043561361913028277206160072758980474363057232390572901894282498840623731497884886970743931562507703249798960733487647903074787105241,253495618880848645937439936048962761248069368310565050989595141387149259738683837180146883693901518004818827778918399441732057927147210170243416375535293538473509702508,
182570968978566978624846651716164042030010971179611836263501256069529182556590055127223587614792630254691765010031930402658563716514503855694924010116038735223323883,86841944295350592105982488520002607145934991276829027496484201169671699964617089934865783193815305772754722661241175639615633340886230102075370199973355727265661022,170311056730415340112116876973419913316581554836728325595319835870926506469828372058237391850332420078968246192394625302057195605702953928490325982452719205146943814,64758720370829674205922811767058592437331248475368505566242854021283811987894352060280928204634470723328987308582436763004351812963453350935131145307346901175209091,
174548460349875298791465939031231545043475595063477151359101463258063355360506521967438704102811885037120129505112805963508288035052781761341921960843,0,108295851494456762358671473762912581497958492943506748830348908648616532679765765761645443128931671078395888019884735598497000061149758841484144406536,137644038821915777622038698736603753656397082889804545260938617320757916923274691846796711129803749082665193543724574367824154341051148252705607623890] _ (by decide +kernel)
  have w180 : Nat.Prime (repunit 180 - 10^64) :=
    certify (certify (certify p331 [
353312139159083766506714383767564445716479350166259630252050979410667930971316710697824409171624431277144238179006,205981360085777638774676576323897934124261922661910421995602048820559891818880666292004901545802482597315415977240,90514950078253528235585871863666952711591160507943214395802051875546909438028850005626357833063247030183577736777,
40423958243954900961201621343192582328340931919518647422073307364419092388984688546297456039619949,2,8606511091070287833091649380371016374222755427630902502584422226925092251554915576090061286142909,37700513087092653138500329106470208406026732354730782995949224209407908969884262189131918564930374,
1634101402870537452431360134658952897103284204715212405527019538807073276347673092421,462696877160958338417843116806648614550170449956638944432248688273669346400188816293,1207014504147399461498908247178355694626278675293274023359105777777194882867711073439,1584760540688975436324939287934536008860807166925291308480034054833512166981951001733,
326820280574107490486272026931790579420657341861798453905059846467736272191261824819,413555358216656057400388038426624001,107491863326738995364689950688729548778545146164476815959251152656347654869014575992,23811692359416362351889980150342748265215983018295845568017226437452104111980513271,
96378732106784868913675030059507690775776339265905407057489309467549099874540831,6782189569,55871355679777440476587635222846173362349871388847662454513218067023665151826485,45067965975070151042600455217729395052877242845964991978498461110555233523112969,
731058189573893265309476641074696306276152861627583743179059806968747,6782189569,431795072337420279829744129216743620148545284177867083068017610333461,250755183556367456514371868768961114154584336380264959314834686007569,
454000092888038742382892601862243561107928838310166146469616881,2,360269520956817860343103073046882557671839806453091519736316899,298937973884020447471872239033614698030164355647166388796507240,
38838952606372856374864897435992391516828568490887989,20227919429479034195781516904092240326585421363573336,36163057626621803397200641130299185617672265479045726,34776306190097177656306218290028784343647038034909726,
157490612815930107578352421502694187214953,0,66204797469531482602392044024683514774313,84945654299005402925356539236520889546245,
113058587807559301923167965113234229123,0,27374785852708187055760875843018224184,2140745647316550042497619803101392531,
8541103558779126834023914991107543,0,1814362723685405585644655150133522,6075169360434226721777505614216951,
1569282527914455010339,0,1513574447286360679055,1458262762405517788637] 361511691359314756053237440558506223283416780740428964403252829095965501410269541289509047056616197257679443558169 (by decide +kernel)) [
3,250066292276148657732790966681366158084364821398939246851520369230442933031660476876851668494034122903632121120741790659894654882302492765001,752678394269055157016421063511412662187767859570134047825223642933096531197679272248406904378707581627208951338018022058474350991130692918815,
27501429578219572626806386901729784021546677666718862950662112523188308892664807437663173269816902617390311324680976327115535017092441,0,18594501587676293130576953114782443572415683355194276203604173526574898070108595982735148818548757893006839433571705032274283644367178,19198640157911178105898760327158439313489544612212025428813006667031522454069699123200480381392997298956661509152788347017998738236708,
80179094980231990165616288343235521928707515063320300147702951962678707475397876673743050826523583963080684747433217763665027087663,6782189569,13736666250909616028991085193487324767178853301029027960737868710880984388948125530082849735711296011643563311985103884159690526720,79176639345312130592840728310001076278370317484163765636169108159957127707997313750744640882534750182313448336589088805060098843781,
9796243812454711259530628164254401638534027924504144077399463845264405530392767673678623140477481090266384925749403521,2535049419109878744659641467128782745082444570578652145734785045465843170518195200717485937208427285875370209307225643,5976731224992078534802768096145301803502564652055197569255568916875094965211864653283439617013959097985014549447463084,790013051320305179048060916581473286213052320532996213962831425975312409340847561159131890804296020867639863600123901] 1550228083894659089400449223263606195510564673395275585665872620819601712765322417457262170813570084447862226180473089668592395247774152832381 (by decide +kernel)) [
13256036301216478226052071943447948482568109253012221892059304598665029988818941944523455655436649748562879387082509185827195329545203806849697409265935353688508501368423018915731,23477058288950908334517210418378227126168813097325522303622230574973360104889420885497433352975277450880236616825948697201751431768475514135490355986383888892230607441841723644981,97903552166442990960956540444084315887223665185562558410645910662882782988863315044815456278704904425636782887078337144391995704971441862602073239720801678647858588406747252761906,
389855032503627284320232342683431251759890897509733729889973845697970671030469987492768312698461245871857188900027065913253019259061256599267736492661571247668766802437467,72076914965921999977385181835041579982868563311365148299655444556748463661606008604827135861543153418859595569550661135553670747960340229940944023445123095612678319216098,160107261269078623482978417466938267682762676901627477767426761870068862152267230956635687811649391419034010156934352152328439597117935488103328886678796258712671228874013,380669936056724110505355076192501329706233867026885866749542627444715064895837804178061181366779174340777200503253219384541294415429247312577870239139796512579850487121222,
19698207980429159530059505248131956864394115446141252394385373537651968213706731681439537218368286021475642043545500636785677234426992017867149428760602061407109,16578765480880434963602796162354392293769372861916621169185958812530709842362821993270764704292540738391112049705097110671261933394210537563592380900582132434364,1709519306583643586074306586756871718112645346750208016386693949778490151462760172806343508849707787814570266935577846244353729780066710388510804212352043838666,3759698451492152950228364732764357165824991505919683104548729602808319956000575340075555149976575363011507110238338442532587224693896653431183061986326558833151,
14119141949759761859925527056281995449601638469300140764513541448907239454467726612460216342304252994470848046741600574454619703145033165767023884383183,10442968619579969478861387206014792663325401721323725311230419357086787828852355429554019330171207229968242570639203139706904644992187390880976565469333,4852994841688439715602661738527467054655782253072220566140471938796826789470969292094004966852929395277174826003840638834431114425575218112928615499719,11406431400853267738128078810488526403699997263633065719379856670283810007836651502264491506867512274726499566275353983682676303935927314478476243048895,
1086087842289212450763502081252461188430895266869241597270272419146710727267263531195981609188908946819914379039434211301504355463941840194411514810329,414402890026040796714022770749483143002622987702758379033970200229719666939979949266092948191233944657327683981907770661435639921498397369298981037885,667565966290457758949303484901400159097865734550019521239011071933082522685988088585493843237230379523581006073443298254440968768545006304553956955094,864404082272626073418457733412560632732210247700359875283764624227490152370147042419077200191375007005273683203365243624466744310477956896810272934741] _ (by decide +kernel)
  have w181 : Nat.Prime (repunit 181 + 6*10^19) :=
    certify (certify (certify p362 [
2,6813481431473664854935543130409945101012492924650319463689374852952149374092504005150632593008383748286745360862429514559,27724786844795147085879004851785590234030049639094510271203280621566590068675088711455462769529290812723571269234123666699,
88136748062253250468120988962187774089552962749438036606150006998724735887182310825297755213063570928453632615739877,48907503946109156344118627208328359438655463585914699552929709388916463096163032518989204499511894228066399713459851,76049603370364424913446422480116797885258203679052573636198143718726610921494910698286992993060848996179604121950827,45503562897415950991364325180785407507329067598636406388431982153865714869498671281226142790766388528432418109588901,
3681262553482985193687750947536298894156885342487695154644012581755233441642928536097270503039076685200187,0,1574359329487937724994640167662376901575269493090390210813173790862801905702473206757955213205436028944680,3090422168182818769472668568945097121219275286737678451821757337573284154447078021183765477250486042323335,
654378591485077576722812225464128277716283614590166953009149397499514202192250240469279797328699,0,434430616504628150658884699486166823573937556717982754801202770252883678945295626091929408265276,320682276560267891248235713729826737525619162568692204658416929876402273874576529105697414834560,
8872373943546881051884113102426582602918217438672521126502582801420929835122837227,0,1339308360074581708615425662237666893049709237681948651691476673877620128863223040,996878919385980853204765900774122687612761248736630836388319805082539122383123283,
6861787781974862609074094519174286551801682430039014259817277254713235924497,4336017615364328319576841391892327863483688501007416149180491744692966043584,1642632694621468058115489998846299425627095160717075745387861162825657879142,6450635252794493024280497270152884767122109910100616500512579264961908808339,
21178357351774267311957081849303353554988249801996813319375039929043015349,0,2290115223162927286369461250542491962410284085827173625485966460759073756,10521911224825135831561758755167944451272255377162000238448447610741371967,
5244995667213134333825096322883597655145602799413836911214903,0,4561517656834037106487671365480150534216067013804085089033882,3826226072585465617363058382618495379434726192735349044746840,
42298352154944631724395938087806715387096033495447461978201,0,27078970526732081156199578211389939123394440700943241199081,29381403690250020635615813164875750132487162237934977866406,
117913031305163096311648025891292347484839673014249377,0,42311115379251945635840230689535483166100527732848575,71697081333513203307906624079496793823548959122406349,
16412551480381364361829950891755721316013959,0,3272977569095055719819142018660722068481523,339869615610562293104352428519211925924202,
516347437181245588820294955848677621,0,365435849929214694135248809664342698,433473766753658313540596396665576768,
9058726968092027883495141266776633,0,3292579838461142037010557543961923,6691723463280088677047868592739392,
2588849421093098256937,0,29395263240545706464,688268005839135225478] 95231756281264637130804728573643889903761976250767798552945100997766512031514606298256534740124367561465536516383456623141 (by decide +kernel)) [
6482471577686333927740114327641710420290461280331719481851610143717462104599041246233728732081612450577640615300977200617881396619399736947702969173850,259326873098964501697440947781405399807933486729227098569107848886155401949716324980237739536945923278727662796622098056335326339307274983469365771387,7358755218026082567114782231257148448077835350663002006739465604989723459852582837806587720048168977231247540781829451094209384762648385183160160792539,
585607186174136295620195846311909672358931416898728634226706725929464233498066118231430704827273483741915484257251142439830428858610012595637947,4705719681025,555063002450018215442469601899669095459150187397321541985882439042454989333840511926635301762609419856980537738100549911031655955505025067648322,3661818829049737776415517307933388619231540586471114621320334936163989025697394389039419980779113562452998700401362278593946386875731091295162,
11772519087623603563278189119135680786090091371573688345212557117767756596293042692376265334821571727677882604835122675347995012143280621,1287809454304672679209863311035306422243719112493170316605965461002237138180529951521238839500718265764359087027685226288452084636133540,7891515888455207555874257294910456572772982240013658671434937783177630032799792282376571275684798377638374925463202398829642788957299822,11112415709405397219836537508276236202749375132209364732338454580716508677712025199915782482967160073775226478033114951499088360646121707,
6386203483519094060136912776257129799390316622585988263841077294916448285189598002519076339385487377283939341158251318187196593721,4647468314343068197656813462154260127465788025147457000678356934637440844857280699759388206847697843299982276359795344290723298959,3408735127101075611845769174746382953090181115966690472170361811792695561271955696832597849239158753547098217027699896471469069029,4558639831761132080032746574054300293613154553376617204907606518811414333300026380792814324846197088987577375946257109630729488867] 7576632623295869323637743475251192293753643386349102967915869756613482610133033505031604391627647613681303257165732730379443799638678189113134203334507 (by decide +kernel)) [
0,64508821197967662585310096826253826628402917737725491579319270467491377406883659730383187815073795377703409941145567210684579166306258744970119322365196528698380893549173662267209,506287253724960597394297197088560241903913972071446245415534577485566958675346018632823283610353033150663110077697365943120460234932093043318922282672166145540268579036840899429675,
1258336479174531269661507487102051088461054485969548257203976343274191518812130363659242483775471384030532232348800089438512235963268048016118075501153791919166895656928242813717,1135456728209373359362961475180178459219689130280429842063920243168969808699130076005778464963214507463707285459313245719718693885939602400704080286676413216171714381920822318633,867035042966474446100109062011917590725912551222601756077387541773721412155735055493117784136106262696212473631310856793308115065990205121186917292633528533621453870995642893603,639370347679204178910612170332821299637516241744159328070514900342815254402300269695076819385568799206999717305849815346848513735564485387057080808195484151314542952628048636473,
304809489097261825204712162159385594859315104714405508455832450786719363165055588308920161055698419455857707541061204657046527708926674298724115885252775173360480067945001,256828396010951088763427201268604832731804919311453788215015777422562807773331025272666542707240362967154216747906189853988712722557754550490202510919510472987337099280131,238872947158202442338902935071520823989331713255609464309125436911298831422512221712647062832528158435571698363507220401641661553851041617953413980490245686734477815818670,71635543141994466684056069532235964168736987132595280561441585107959307315408797261350080886639131040407224353404476318554897393436381566320064137621249022185927118425998,
10112324265644423411274601487756283481851830728077097219820109185955474294860351430360997318414404630046689678239888947713061135810041308252127755499765403891871,3812335609883184800086840969176168961316537697981717254700105494848458121055968745878027193999928384704833267795392889737526377536604778049749708619148457721594,5103305466286742326181903938368665580208554093006190583968912075150434042884380226538776690802893811496710874971916146373285637334534453219581808788953542841977,9485638243895551246957631484972924038910224494431788388619339821516746435115390230276023716756461583573869936448442787312079757933676016742103721643188505617009,
4124112669512407590242496528448728989335983168057543727495966225919850854347614707546305919475993800630940034874048677996699243216741818706513662197125939577,5896401712769256912393873749388734542662623450402117220254990390173367846363660159518681655767270405724309945256302245644668077740512830022231799968838640,2407058500409649332570587126529931418345076249048660089951410158052378264285523963872326456854440854979542923667694220105124892369200992689336236737588581899,1456817564039879333263464383405277694773895214509083854719354835757715069120453997212881771786127280748405016300550916779362770349790763934829669242249744019] _ (by decide +kernel)
  have w182 : Nat.Prime (repunit 182 - 10^17) :=
    certify (certify (certify p371 [
10087578513845735319544932161102470342449944035104973261220536317922743159180284377408040067397537686260766182700066,801309043251661327264982316535094593597158240482031945894211958223172176061581731913625003243784934479216259930324,4694125463918950887538737030224258373877075997739011745869480268429829937849313135109570193328977980731689212208111,
10171551699634816447185297862682157295249137170519876137199195930617032844344774516228404844703788539512607303,4665242949986615929330142744407652962561402519377206811463336311588505141446500884874305375318542443645502572,2895843776857428155366877072578069947791276230334604210095751268119587136975772536295492711961485396947358223,3324358337343208034983534061288445389722323812542259465613933910414714923706491036175318754275408493894418582,
7846016073498177215147287337661347021976398565038237625856721932401994267760513088064045120643007168671,6782189569,5873316214638756101906810418987436614194124622683172760716119171283549112890228504922247046147163878980,194550815754755344762040648756193138293594041276371480356468407612075415662212263546076741534834950620,
1790101773556508604870473953379271508550398942513858727039254664483314834304337266367630014940810143,6782189569,41548456935657216593892234710379383402416024511509494428537907579582757665151125743955222633523383,1703880926996083397281280317671979945401289586389988507641019586642141634384109207585526158462238702,
9874966223917158867795416793243967038212931226573211323572643380777369963791660092696642297,0,948650654851118206826466004045313960709285962860078807230009665120361123646396833918841332,7991351839578588316302082329751171365241447555539327454784410456008500492314437087160175495,
759612786455166066753493599480305156785610093870147046657813652634555800342831312178406253,428916148328429904187370528245898112990223537310482570798930748355958407071115138525492806,372326564889925536825335380560466687746623172318981720380350688552909292723433403980536431,618045686236924445240744583966781175745630733394274100100670893137632444590430736077716895,
169156130779860317635236919823262155227369702673734547500256759092831165174914817,127400740730456164761330204855549576866119922260506734138048421075634451985965857,48837144833705132595801375039803674317048517098077582647117109677484950266240042,153025619770585255700038214710599862397302786383036989122001996369765693890233551,
23618560566861256302043691681550147336970989973242766743949042558062484203893,103335750,21070445425438255068101532562194929963341390722652090113301571497557488917723,1361960868064563105468949161136209820374792136393177568990965672965128145174,
487619582816255566511476887850036966723080045827578287927031007120527,0,273253046447514951649083006648695451958121855361284476462250006100762,94399996959737709167865207149844590540927038264816085390290160779796,
1839768426435820341194205067271988516511401085140322946893795657,0,446939445199586488316056084608032706992928695764736405484023120,326217859275280606293727855736965116184781254156367455165303271,
111536314910761253032651277725758867277220077946357389471,0,37976455782134378711068391882672792149765297868983181451,27713444555192512377300543836007603081937365052800590432,
424119866724317743096136547785306690481906961352557,0,342575503389637830116256539537945290762473311631650,32392972821503937862958676821289474058417599397064,
513136783353317923128834148886203136792507773,6782189568,371176596368830487007296585902709452041226636,80769262036613185536521365633127577271529967,
2438225669873929928625462549733994757107,103335751,576614396327545971573454185579560224293,602709132285557610908639954222838307772,
4582507509089949683537407627,0,2577023977208371903877299259,4010630592159052462713841039,
47242345454534329880644081,0,22828678915510020974754362,41211750115575657750725646] 24795679812681374524493065494157703582178993639160487013707697790038083364959252102604323284257674282427151723715639 (by decide +kernel)) [
103335751,1365367352845554942359968683630993742178319458449752554914806741065404934687918948240297497661708179342280689443023010572751757889527058297318,1636614535696222658359926452286014819561467213331494606745946934313824139208568169011573442713391160147757599263290443372616883803127887488337,
142002050983966580290822600563719442417133375629743655176110195917634051136203076472956203853339977411070475932215958109107796855214362157343,79999300069910466825619594852348069584549618715368441343028387488580243563537812310564335953681779753883386536462566740491001120182039138411,76605600006069818369150891080233025242729813035653252934208588747245730753710149584384836524139165781830633353078688832666093061114634723100,14072683897005079931284073501415131384598682219300370460911330303028556107251269919668795914807690396841027105860644845560158387408111774888,
169858912660247105611031818856123734948724133528401501406830377891906733897512697701755434439987149542944142945983703502691308920218564409,2,107504998721839667507521802294734728438467504023939012294928437995850667675824115375821650501292382443731051250062741449203857261779325640,160065008749407509554555482068948630065230389354235587636884124791061819327018386915663582023117741790882199289178145518454247827900598123,
196069480861860635343789614525953152355623942109614809085361503707528970860070117988803398583750062255102490896101132822805931885869,147347145661929075446776568122573554604644266890196213032928303914745948901974402106241536123803077612820565767443975572069284347238,46830130060982875218504674594249979678555495541512807581808115520397063992047710584837100767792488844732756543531756810303549600007,168304506175448248906910106156199678440647040453253202685804221903586043179345395537936262517268554016540247307915311880376484109032,
465046098820151739495199660650770143130368233687326550854365267927375932599532045079074882004516061418634397233441523507579123,180230644790626450261857332457710375133323084039803615617871965325590650990974896659421559011489016720112135349015273562002686,246882714794147542219151643192360786462386530845752151563309069673280613799141053824964190518788458248532272447737295330843550,308835326576868487686216874495193059205239403024581730846132548593152469425035719483349013779688234807812517375604761902153324] 2272032815743465284653161609019511078674134010075898482817763134682144854690612581967237795806394346118122512033660013525764148392401839903921 (by decide +kernel)) [
7504074865784928375152434214366775951829967137025768037722766229237257522882764970379463230246697103368221642001439293091924351467077396778586535910346336330875878371556208554259478,9641614676758543190401572187900908844598572329513077480400016324633052026184387524287988023943473935347187257664578260469424725374665126369795784692649239748894189358490833515526458,8687343820483229115618080192501462526844607166924581902592477650325595023411109622164873102090718558691290643790340921322514021207033450454273827727606991268832654846794974772511282,
505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050280597327451880565027723473810418785975073738953618368748862678798461064803196108487415017,4696555911118848001,185045815095033287718782291419797118164525330976104538394017065234057858050379111657961724004977671489526938219723428309195604970749642735497874269741288388191322803693891918877721,56657509100453163001255444645494177728570882775174969968548759431926061356367570478290212019851360403169690160502896925489685704744661172168310854481544372164375785205426290679362,
6245755228602760848658230649994497489643600967692332098797354847711623987547463055420959512143507294537599658792447442552105272219937493945185003302822335614763745652066381379,3119212332130186176583282115075642142023263446509719156557302540760536265826392894279721912548615238369631837585386135062322834338125233412596403101990107665266585809791348510,4297970837903493265301042896380057096563850184054717227981166668946818352636958248235084814531761997899716159717727790907626263120729114428325929293998344669550172703976697282,3798910470188617273045267454312146506511737267992564159070032725955897352248854674486311735008501203271211862806817801861422627420454803870074851305409079667751942741987639346,
284210387674995146788131919407324028419044853267766015858586930537152144194601595201393718057599655014414994062950227761814450584313155643896018659804771399220774981,61359162558979845252537524115129245242754553150532059369313003291885509834083313304843170019266348666720031409795832800405007798203352264352690129503528638641743460,165784892254490257665427062934568217180149853025380003738122712407566719838930287680321199986770733179874112716574474524758322093002328768450399552870010684034609505,31763040672640317031486129379467650281690038152392779568503750647714602505775917121416706925289987605723180780714687110133032139676644255137905504892278205459406590,
101146185067945244800802214459662242304552554030064907084530333697800091944074192555669252993782098069672326380459480796165130828706207532442153572539929861,91892275249537295748140810040315648284234404565647869120908090568777256587635030803412813637589909483852672009316096600723294487983346741426252105034858172,19187648611942389818639105565582616079912476353790880272332518106235854180900302398305119068507219023882060271239298621338318009663628645938304896864381763,76468874668079310386172107715183060028751059819062160250648659773825731719455033829383434205498159867519800664499871449225772506400912627666167539663599610,
1032103929264747395926553208772063696985230143163927623311534017324490734123199763808041763709352615075314767390049026723229980056560505254519688188601007,577687499937879878591084220104067033520291388134447549193754918370061506675614583369878203039723226371458478335628988703307899091500085026947397816056981,161908895816851982954457738273828457357170041671828005276119047196587205248865492832728982495539806205997740866837520035484215025974847836077092649752579,43343733791543681384246518390389136866583447567786129868343932505636795316659686911027713365102599629561912488337956784837868359380093291059956073959504] _ (by decide +kernel)
  have w183 : Nat.Prime (repunit 183 + 8*10^31) :=
    certify (certify (certify p385 [
85704289803126244765287951454196317275098444221146951737899150695662686792792393151722082790724674716557988,918629979201971544961848221429856134240656599386445047533670182277058971144849323717670638609299473240997079,833202340840500832821951971494460843334309538823188428717539184848252969025453621339668137595985172817957547,
477157052567584391415418623529683752592271435894725087140292232217900787477372892069485691943530310950855457,200963765819157137860522022644704594199073682208818479111273466614221333376987135985700274519271953997192754,321057723202497429955175545320590950556582202600899934317323678012613261170621426683784043991606771811057317,45655211139962908791627214515705410706209132869345882590469980233172039117795008862480277134540461507753749,
1446794961773717515545466487253049266238743807132092791958997647055964287566205914717354733181271527,226641493943940777605637441053628019221077090156325133832965087022670789535472704857642835177970462,956821916778897966376045169190149196364064902541878419676090834114719422941957730965153389816967023,295320752429967380135926316164703208483214786755973721071658185530353952175791430887456879609353424,
482264987257905838515155495751016422079581269044005715343041509813921175462923769183540138426886273,242134509401041593361304348962554319711967690690108028458407785548821440180448197804507961734389115,163463617800534157062919919920819818146777253715018648725514585799845441475400598900384390103455816,125260430027780929273983748709542787849105107257052512982231243016517816846409193790251986794711360,
1025118225900666579102975297722740017069300899735178209949550168435450808214676277388157013,130003423964114190336001,524120541837724220706214585399422211519216620891134973365881043421742693909388180874418503,790166127556893636208211286353313854916160731154963536346795643215103163449452387473188641,
3871059209347501046502199928745002286774261944508650463027683066150182295150262599,130003423964114190336001,3125042020076114174441412024233916858374537563395351852461097360284419359771134795,1478368294752456509765352516575043743075090490282170031776695172439334483502469164,
12752246546297428330249473508428352599574487279597672933118750682960364265637,0,2412368483946454288984857494527815509293390349922443303537357827769174692826,9939355004162451307037403707578839217942598139862965710672739008528273113135,
34340790604661522281898922585064933322741659733130418048067656073048431,0,23816833545536188172098590688849957336731797075283084830227031714968025,18001424450335751499250128761775412180975755765995271023235511525257437,
114199790509934961098138135949375917072976507017197451274728503861,0,31811205985809289944960093279351287514855729210772945948799361318,86645370299015637038377527495488738122476776027280638764563047013,
24229247496496361343091811770889114058866274513166197601,0,8971804142838278931295141131607268598783128747624600725,5941407436456543204696659304736090394037027786189256822,
11983897403422941514040000535128807297391833947087,0,2843648141788108931191241734953892798317106388283,10667706392237351320005337035683409591038256352878,
10528454188255195243543954114445285179,0,8019339529283452116534189978058016029,3268533692779226464644779460795029227,
5667972254017399470056825641,0,4613422762236261189343660065,3009537634752315647830032857] 954314105135168782830837247059367505184542871789450172371858099630326558621743320366753935903995114942045949 (by decide +kernel)) [
0,366105384008146096837081570538632787843396530956602573747549207613562235367138360829013039496943374974376522025698428948752107305320204,905598067376671636373197879862470654932703544185321554393839528104361456450174025796174213166085216783341393460318399536052070454788504,
553291194053441210930369087619589932231853939497097835149844941770538526189402133001448215188027996674345232976459358583214650349,173029472550188823627268480728949381092725336034267699305740757830868486342988201305094271614504618234029714690868472618618683741,349173317904914911403870571231404503089405227537099497514170358664951134466228168051893384142311049726730619975280882213453975714,250892892334923436505290385635033815687962543376154576928229088798350300343143205397008599041085103870281035890690383954615252171,
2132078685388611072595182692570962558375509213836621844351343296163733238609365751814123625992651948748498425946987896813,2,1112929343042993401857111812041626800275550895120998402410133806955650425638304742663740915245382452571462505869436786216,2073872558912451130624168949853563700751013134794889808584954679329321317321247282236406401683277878273559929396348797135,
533019671347152768148795673142740639593877303459155461087836153213569657783091788509529748650657411564025744621781999677,3,123330707679817407347252750477560687484660346523598505327352119834516015746082871914019982267126763866374811683410645666,179372225379455248672949642196248335308351959617908826667388388216866036072955560342751711347556415511795309209674325694,
49624333467028776707203536847087110269596229333051408976913940010493171607092264869953532620979217609964174249,38885014520493637192363563651759030500176313042158620162665571544896843174638044799632367744119986166950950796,7263270437730215115383261718086272015837600311030019094363867284806749450323264392884738762680098204206567011,15001132876127074317467405752774851739723006494304672342761545919686432663005530309897554127448475377332920804] 1042086893489654940226217841802627124833237360828837466949777908213764868903343929808577454017688366135806548572174581893928753666825579 (by decide +kernel)) [
61999957452052575389953535576831614249919576813809670516123988916836833118657018365913471986659704648867441417414213992021557152556847638722635740422756849956223995373501000552312909,36952776593123784862738040673022506987669664099031366590673972556098730017241200293506729058859373984503413889706858261583496628662543902842493724959062958630989646157093687484345026,3093393983255063875144246604118275938607172535808715003984271506581891544142472013522787645571869755918672812437073074806899000990537091526723667113414671601622785612757891813032597,
696622577348302067501993351596978213937553818316068364176267746840679323089462763877752026348156183017154283086628252227099016006278685917822245042827902826626207444951281,130003423964114190336001,425508742742347166768499960883936283347434461653904717664382170963097878002083162359409727392873217965425161022285164698993749247449119738220734665069083016509431864743592,189256083945046404397612094561815641950307077397583813690209647698252525494777173565588210009693495591681866877031091422586119818110607403741728859172193345537788278110264,
1135789223767685100663098353447550223029677145853971137567510090018372129114249688267750012373273676632507640504450680536450038325334825505167542026790704257724571,6782189569,473526072810938921481866134061025089496251938910481866986824741473609522795664147074761548844062413609357420383046474941806699206396411152506554960228674731656429,274644867078054520790740222246585912707325029821721681003671770475526271625167042139028878018608121479505271247659981256743388529283945884044591062385217247952990,
3675693280801569905058570723131230495241673611177900121577702556693760935644820999514853196024221495862719189861230540534293642916709823733375381789663224708813,413555358216656057400388038426624000,437533592604772611167347296569211627004413494438577189288445802711754345153732802763314304970598483481807541749962109643761817526391993673546516381374765133954,1938220581741563879640250963170660042750105814907468994069907215407944883016731917503762595014624804786855943327650915938400129119555173550720100787704339507665,
7982725713967306058151657504453109242365937179484300776315147955865900820882972606106577864360964259412083187892772467941608906558907303994766372451889,2,5735063504632041784411552483828585806308361292849694172601360072684288333384728845967027579238242625844693040612665721976581577651184448674205616051240,1650806989865418421709873577559666511681364713094407388033181144837774924178662585929125538024772127013644692659331204329426291755296055239240410963468,
148975700206387580599799876446261771139034779866729775437673299980331591109100840208953846135781842212457497879971531475801798674876435784893,0,133463089670320267853580709999659285410006629652371664760170424948862100966249981945494250049930098534221522617617059340263591507657383382258,40323339651678952355363035086590181908426279476121185637397290533868649799764017498253442869980066403322973619977025568143326700355765161882] _ (by decide +kernel)
  have w184 : Nat.Prime (repunit 184 + 4*10^9) :=
    certify (certify (certify p381 [
331917824606969354305969090017323941037529606836267470772895715857139401199704245672163584964673211947984239703026,121143286558956479173533370495794767102708650343808663432918629591994111575143920330112106511811012672850005096769,278047413673445180462903637054758080187725198036923670744808767624439721503422295425071570978030714163284731933613,
502743546883657364882070711968824419143897675263510369479959486459333142238472256187748897575536375847955798177,230616297532850503086344312835470227975753554638566585498571461463986593090641995252509411644952584326702468152,483297707131299642725667912806450508105772589928755287466016946189833744012387828146625862805534912212555724246,449372856054667355050115751502814325358686901711618713454671473346830381198775342902920345137573871368851554922,
251371773441828682441035355984412209571948837631755184732841562097064648164544607640552374188522913395958661433,0,239919512166741972612388858933668461994118857145583890222004508416566532092148198040459267959260932497868230405,75501422121741318414454391723436624935650518035763608994561725912922928664971720175877856292689994393842162542,
7781854640196398695570907024317767686922264637390365717484405348507215683471350394113844966260603,103335751,1412713340518212855322614689806601339654069228045053533393521823203610156604013248617360944889319,3899650283817527077192736021498966783276023183174216546239654009274141292616016565454005142464847,
223302964486773476907910313068390627795565004282222323189008665558488091169377420190840129,0,171951748475463896993416822918379801770977618755680001631412880428192986531983243735973994,96977518190551338997648116421474715474019289231183752458584504152604390238156837245785559,
248024289493454574735524218498823902643778319807910174535583119478511271974850630061,234138261545455990936828750319677698530373050491629556009612050201376410113695431829,242954926943494171086138885937687060921352853505141115887854535924598693455121488105,193250083169121732444747198664210483429428316952837105108373220382776253149974569182,
31642587400592322257979950316245114029669202378780286239460343153627,0,26102916260384382867145443724383207812075842577884186270618985695606,12571834966398486797825590710901438684632072254675493015663133812492,
28184139790980852792647026358784965510682655365610266290231371,0,8300272717744887386746110239381459805318981239590303183086834,16681957080969157841777122389703330280114843896892920632828708,
244654109586207547604710213813091033059709377062421,0,207885061581901778870270740811690538684581864040638,89414906126982557255184321466484038128708148364063,
1130235234595323670117804174793921787704683807,0,651394495370879794690808624343618940822446775,316315952229831526895954680159936556473397982,
383020096438391389506871042226057325349,0,171565482047833647070659494431569049017,155188447415531637695953799775472864633,
697753758006832825176102535687,0,16876673849424026666147541936,261103136760406588769038864572,
11114445244537728127007731,0,9300347738978526765124523,7982016299442287473798605] 488666727570914958665372732033697335407868540356132079134339586393732749579786202281627496291897603242071184963921 (by decide +kernel)) [
0,2811414643929225987707855973538581474748626495410623377651605414336994668564647897441483909555552698230187903344904581556185753602901350126,4149689342522940826697928170748311696141584554313862004959134843878520758205498255850469371967128543977512381812221983358528994726827091332,
58424904269316925939854054610386552100788519956930157817691151997309528376764862603386227603889488255997648721601829639983712057930990003,0,40194004484997983493895846889393943297228695016716930263283742480039911073407197618620424052941424697376654586904164112198188008425911298,2475823623945486391054849391152520819313932938593400851954008167508126959510656298092048828942059409057970486392283105411977749042255499,
10870926783992946338682532402983912264978640597235037382188589737675448393752430995194034486573198195315621911032808984309843521,8467021288988258049361145311623409017049137723772140148544083305721171783408481839944961573887382588011781203669249289476134409,3467271151915534916821535886086570413212401790163141497837940260927973365202397117904755016835340831651270908378052712838918253,1968254994514590332434774082554716261505018649185764958669357654020308581291000822920770822121489915162448682632536722875765953,
5435463391996473169341266201491956132489320298617518691094294865881481038588855394478412587103085902346195039067605651353407441,471867431109297414997322253480550734945333220691037125502917336950874407825530192159950373763891249744652240964707678044491330,856682447655112119840554376234395115385823594947765529240942999950225158743321974781519567099687833408170085680061176461418354,3867774568794641510983317144438459464663829567779663156959383049799574718164488138515558698863777827784204456262758622862563888,
108817284228946484825522530714727790043294982303584203645792857098937852072238088180259306156899058248725419357912098421,102208063957046249915375384646499516224832500975258598196805778662780535391911585636125467644883501203102748219098866602,54956075567984541604712315686323169263716235587735842314774526321422717554571396794272387905927308712373785354769527097,14211492678209996318491474265319858307295394138443657813233344459598890719159592684223942762263364802327618806881113705] 6543589278163495705263654116363293835288314235176177675581409023698665420455443167438857902809728371542474402059836293558825772959977681541 (by decide +kernel)) [
2246728461377674452127229762086609522057744721567330072551956756526543265780732696606482740109033380367235895996026267425676082162066512995396924894582983829887181167659339442875739,890344221377284352485704301924343938394809319480436513902363967142692985928320910611957495420899607074448854672602975127526163718368931707944127054294511949918630941224183752310974613,53102020955801378937000192120672273316097862946574624060227282419927144764974133448438730637174886295363552593634104249828816485452337906965781876798548573624970408646215297814634411,
32958920002109370880134999736328639983125032958920002109370880134999736328639983125032958920122783187871737550420341537139343672928137933964156185161782187181839748219275297231877,3,4055089103136652642162322352415662826540684014048032042219654062641957845517608112664226487841853951348633599893693125413200054955980840737007826135840988713968146672983573292301,15389910709069297324109859949647106775586842026897663847972339544492183638689553073890619933108201292456195906059280240594308552711657638470902792949735498614976297676964409580047,
91552555561414919111486110378690666619791758219222228081585778152777045357333286458424885912448381378828522641486883651841088207008349805901244650687186602367621493858987437841,36588524859947771480414189201740675445327392972004760563440807488478209660254357705853067241492684544078787780766532989650585669780852231426299765129521368804807997191905141205,85742090462009529513579446446101332189258333219708542429190347371065520279954383330511298888642372003686995515272246229072055005157974017982471119335738477675304212149132054118,40848605302703230177186527391006530628276908725798463486246504901396436697891431949933178255868661101791090424472626370675163133186715941460486285526920273639643558349527408793,
6630274600957319684847048822856077928702947237321880387650998616246872912107194277803641059952720138182372070946055398065359704429604544076461205064936357290577984990883,301056001,4507538882412776386628294001796705898497127469731742545441162702745626789753882052309869980820572390951225941954888595496414687769434325057652084916555296102021557143073,929107276244245128743136622958313354126179365769297796848636470398914083004590889723221026473337761502627785758273301349765960354989980140199654345692945375853595219931,
2952714181372034565820186033292319978158295005468000090827526037717172651927592559938507695088399779299950808093340235348814015029395443424312387072184833481,40597467958414951928358035033513960394949257017776083980144483345284858379228037191194067462530862667150928258569233489932597582985076246172911520123187723,1215942432585288197916384752882656936606069214187084946495997579182820936600853349506620447372487862377174667738381930164886271492071896694735743364897723585,2374424425896931277434423489804981590664953130898119865007369884241231785300099309437126171125670707537098496202036336420957237531074102601183156956029552939] _ (by decide +kernel)
  have w185 : Nat.Prime (repunit 185 - 10^37) :=
    certify (certify (certify p327 [
84915276956232557467010581933622604276284351861796614319347851709082027996905538542781361197880111036943573270929949,483067527606763291766264186648543892864591293898624017064224112062397871213429829188176554910786255573921960476494896,146276605817973517618300667475121171787923146684956024232274652665949728408227000021045652931793038060177760051033624,
19300230325820051114696365566555469286148569085414115703728892141907821482876416712909894086049098563390876198303,5900319878349542987399326533749539714935632175863442106980402737004156666840619691089458847017688843331199757381,12942115222707923039392059613751629224369713848475316329202498685713532660593467721123790863130956672924451944144,14022953880665173836421081276265835677377912230753211636433085166871230122488154111983021415519140910144141826576,
17301545604302240914531974166088155861224292424636196588038768801107002552221772861747724193484905585141,4696555911118848000,8826582775608213543805798841841077837849751889142962551593370232586367138427526549839835189228408102295,5413544482986393981336961037056315389335662526013581673627728021742465217522392762759045380692341836192,
484243050167107449350308113850321077953683586985532246957770356648668612771283343771049100558371,103335751,119829456094314393838340079865303085692416583003190659289275312027884381435893919462726630428562,330883142990774122788727445428473407764587498990751244618507978300815587000521076390118780746442,
10586183948852322032168734669768430170313618467646319052511619565943371916886467671308787,1214022729618809569685986537632136087412663546858022850744006628510535593641794352814769,4724968358542126322030213555344190651563428335463550503058157757586760677165122370261220,2157363250186151064926501619266777247855642576343621477061337298791082931196939784512954,
153422955780468435248822241590846814062516208268627827879225710940902831421300170111197,0,65458296224050017116896743033367252293456592777500184476485532852719806773361207723273,63877737164389278992366453095725569392162457753093313773695795590756169483163539645695,
370992641519025325515833849737171858182243096942022566210112727962601430967,4705719681025,79785303267896955119064495866351471632255309219665998505404674953346007352,354228928299213999167545678355911992237817003371612860875767590447394280243,
6403789542981220722097584912820892244491239572888845292069542202833,4556223675505342652399330213155722921373776030363024014626135485538,3245651303167068525690819545594736661454725690762822174114383883543,3081853711594682949610960069961143095142910860694193927854476858810,
330313588640904767220177691897709241150036697744668261350750389,0,163315969257596751553495363867516450286277236641097593376739201,72080587896462420760727317683303796388812915904083716592591761,
154965052732351115449224264519902152208646686104338683257,0,190686581157171252734107862402589146093482822116959824,72712624363017030320817406445538993573096024797915676486,
116115090700377219785066499132345603600343998019,0,67092408472752446493487823314436086112424220438,103708637941363428164783368336564424862999046550,
9229166727302377420449089406342629854801,0,5603839128754958189835754722193167319780,1669822359381920223146242488907234443956,
19357614398645139918682111603,0,15554676020465720157013854068,842572534215184731623700809,
23796601128153308449,0,11865757780254098883,2045702665102882588] 519021793921952814576414662815809680043107319844956399504670935923278173026948864082971646285152726272255725612899929 (by decide +kernel)) [
4859331671463014970500332168870974040104102290496346210883629718375520684464816923108927180769048607296650677884785336301916082771444744075905554030217,4325806048426837101617150147249488683065290073158881064151421793863412735918584534177450284632523250427486569309456588037719561960802900602281136410902,3862903910733413296091820877287498330113042709491868732776970702288930031772838098132623071635597525695261924359621724292870589124658796938156262550855,
4523980756402226674671856703933350479046925866236786492666148821299766588194634397216212171688741685020740521971952169660095231645174506058519,4166098384729827112573619118349299547209612766778880397432457221064020221329089201358218343877692221989272549178464290670963594343699962666997,604389882476121541731607234286457552013847345111992194427316742001360115617899534482265367740558091900737690666925116472933998098766148121523,3569491365924694026329183654358859616661383315054587809684203030863760925483402413577807277990286390304702874049657383274363039879492809041283,
1274119232157460479934890288104072236178021988010945106087254112473823030670553199061386655143901129887365763027622208606527767007130081,0,217673303171142553785862434370102636160218946377326897888643192875080986931897729888514741775562074064474255407116412235734403315126478,573877133408003721131312541060334474634162774612009712932424421588246287965374394306646901675591383923740907748973227956480967661068107,
28524205967526203992452992927914216803483970359338790769393169886135363477930020819066066398520245573033405823133732265718728649323,21764980584621642986326973564850793767983132607521867365514303158753832969186013526765472178525462000296151116140129954085444092102,11976554996320523212664570473711793185096244286964165690274350702775922711500131900328790556978044598129883475311763229095863536149,7673660960076287723200993193051127761953545078601123663096306213685674832749569966838900089579386425433630836194602042880862186021,
1083717505709037476835553815959410611930008083836268962165754109137479434394881550290096306446514217050909683106547253621,3,780856172343005401910764604249974038633786284131488432813850986059472508087358974397321086269347046320667458858716132618,629440922828166851322957363325239722299863563665042108893166578644611553663919880712621447603295591533988030379821677302] 9233877632583486284880212232039681117908816651419273162104665953385831423763800336754829214023209148075510401924329291340948940352276064516620946074753 (by decide +kernel)) [
0,1296030266172201768636622888724646331067239550710165325324647698241873181484196481892260721156885071615777139793228497404379740566080355454931737417206086906277220645998715088699628100,4618911234371996529414635304619656867436911288002342126720650398891511429368484496658111530323736696094266487275083848929056190417378583699912678651023560390524560248220088151097589502,
3125292312496603197917855254399263031070374800993105386388170618583169357058927417805046578293955114710679935014145288200080927388622761760515481243497426590770052505244178203317,0,1373318966119206169997276242352464076186335996454637217373831583956885215788715620700907980041207278134427169205602716032594092163064721638365366950242801347604203995542516248844,694646839968835478016859199635193946856270317117742673109203331593090924389341286839801571248814410754070176206934634667716657331431150868412734183108082333842898594199068104412,
815516564503598209837307623835305176650494388045633837556587597811770802763257119788108790017649920125452201200956542100237670086473359530831394481093075748567000826003,402213022384993067016835616380867653711632881600025122044958369394506046535689797974709847662680216965651701003425662548126106685156687976351663126029577867868842482826,86221354942297350620671115603050074412375564333388860410227179655581348422091178293796543444891456650528331293629615580586108222195948998266336566135633007010814491473,65662605519436722930425521783999047179759646512125034790159430488002159628983838597950370255120215523693301387134397176232385656219805896120465153156809667812074955776,
7050645016766691657437390842240281487592892527421124921496380847407989159736818382598617770423744531290805295969322657085343998375670790507341834311794276352317,882663752471029650849714591709822207178594701879236327668549898463190645663672990228830395811083252301968689274305760676775041056513767069018855572153504890902,5257978455709917145445791063588653853215477510360494761680967637770070922386928685365823002030690272421570174127207460542834350299276664149396051525846301534241,8022348882201579941260216855019540617363233037125665388920099820286433439705135214632965698202558318444908985904960490916867125974879787911468381617593010587,
55551007837622253489839356787950721605339440974938347343221670375569161845360286081234505285175168320826165062867981401673195509268464120836999742335013053,4696555911118848000,54664165530415054893956145752400667852903351109109909276239889680617085143751066923479556863743168497188167109442082676426458109229594558904981110285414948,51227407106974992307869281750130738230734490491496588529817094281592679064837326158549333627577002865774278171738444497439839926500733499758216200723133749,
73871021060667890279041697856317448943270533211354185296837327627086651390107296351051973459558586980831501666171408620584218382153873173443895667332143,103335751,70951743796819963671887283011307430285584603241094375095600106982711172976625083195715587843057935842717917937595795652632813445438178512319175827480334,70007720701039900627015846006954441918962440691901311373457162853682363038557614969999198138558161468662003775379064817741780795962656637988018041279228] _ (by decide +kernel)
  have w186 : Nat.Prime (repunit 186 - 10^161) :=
    certify (certify (certify p359 [
2776942996599365970209110713154925361154128047674577709045394337763395949745004096593732518036547840341848161942569803108847045348,1641933021172063851250628906844790346260512751277428160059930783999616067094232251491190400735000275824521993062741245268619027225,3319058959532967226994391279114256644227605677149915193942701102218189990711988330381058241061478513389457374677050665765311185733,
199401974454397392035936819575977708732636788855822709260465203746338418726237781006034307213366249129817279329479209781863597,0,33849193453174878807178566207760775452508733688646273979926838422533927222613763086874383824802079416338647396009036179004110,83582819815333579113633348780588251039524240940400572838659635090073205277248364582312676670280123324724385176842013073657203,
1696040144876095644999354418798975512864505433261180972363913642410111928166225747479409199259403163282994342490288699,0,1616007258399871501201821480042824819776069400415168662280920829893037202211345137767148086666996680836305347604680283,1272746686079954323633857424827968981876393555472663166251785857687922090390228562826459151968280250223954322033402927,
139384443875922423172422468834878842119768404620471975458377304434295357844073469948202307002757777355315091,0,100712069005277732858098742530261236388613619995391867501589955201082567069098889291250073665324860423056821,84850136426383603391740616770982157564295317800584841651561220803555729949704198932399406642214785990386506,
133776380278900910166192502185675977991806237025623751594215787372957287618135731716967495965457,0,113102085017840247646312917243799425708556820404922819385051465213661074259699680907235682970798,35950534001084025689146827421740088583352804661344622686615336266255098900643612939184885927351,
130612043318579309262899927592214144251822451455227529336453687464808093486080909251,0,79374075373138150453229073345373701109066598868399397206613397103765751982049794254,62930178407865258751362376349575238239854519705286682402490443578046662371150055217,
256488836923817101186049625236444101016393413134671165734371157171746789361,0,137433346303385462228135272646727251268641576661208603486084885742044213363,73674071316042897649767456955156532660885435742012449174484922529508142673,
36516064482320202332865835027967554245172135028700552580359402677397277,0,11497743501600855135189825603144521979562740187159526377346352030626322,27101322642524972192353810779334733132737059189194247674355106523380147,
9245448826575815409215786834420399138135294535152686443481,0,6567464055255927202870429348905602036740411136315605695630,6676120437988668367896237366954169087158780003956845019553,
637749108544927599449250661126598784114868545875751379,0,293790604197934611784834125382755818201479613540480564,479346267864926446612419232951910378632295219645733151,
6470781519850238793532812897921785068424287,0,6398071388892686938164903721295648334038118,6130154941472403272063912025725372130090572,
738336549503678547869491044060051791971,0,517584026035970435539609476923369383172,83813933733115355981839148431412846869,
6790058282482795005575777721049,0,3275510918427779285781321742694,6668409892968633069191290824571,
11788295629310403856419294289,0,3396350250197589197927075653,1216465393895147077082683774,
77847529052160899898121,0,24015155004007280608067,13324056638428078996182] 4251848301291115590382280803818572683306014248772707629560899539519770098924851742037834880709636639853821645803704237324739754399 (by decide +kernel)) [
9156193488058532170951133407280502901465886546526326703944464584573436951723129651724707697519869065483832877543633107866883508656033559550048200244,3579607411003394288082852288156843128569615183704268111756958200697147797951755364971276419868305036430012141458179171511165897580642961376633656520,6463984020656046744870907476200231226047189216266059038618250389162504377159998627815534651281070947217113481297291946404928031812146800650240801081,
140075384158690716696044520018610391296624143408769181812648649975341452610850739367904773715781423245182621205315294456345606968598486606020219861,0,76309432904417698729963324639563968785459078268370835000488919335771206928029790098604270237861563725943588671452129996426687594559384404401061232,100671301287444692048571425845865763571729116925273810298494203373718444220590975937460548722169607759494260347678272507274053173585264931181321354,
61571597432391523822437151656532040130384238860997442555010395593556682472341067010634328740109854790122690509292245829135098434282598532588259,301056001,60835040849228017225470343606065852142044166438233565569240095653717200714165182442128129905756044692362492690403718460805343480530590314545862,40264803609723132831070166544126058398929379289236742925885797106685516025233288865235610542408307623463626807821522525861845445745521338081114,
4073206894912369368852369275846135352016912060110522318504898345366745288135843185639320819393016070421743693088060581155501824005050577,4705719681025,2750202386263869445423633662816566322169725640555095695408646473951875626347912129459014101795648282067125131515107049968173224658863262,333969647275168202325024179960165305018322629418640393379547896728266912299821109029804351292497384364010538389587308147485273601337873] 13307161495075618086124229401767987173179293623833072272201621747657437997802641483296085613325887213160432816226194432824581222815776094161757531539 (by decide +kernel)) [
67566637988979025638782598777401956379036838953826261886170819025489426441620837045322174202839842207251413595331052672384588297868503395441957411775225754657570652967459258867970214897,38429575345176268502143080690437483973588294607007779175121050829314394176080807554702268533672198459503028867827820074980907002563333748561352151996505158041194362079188004555015333359,110794635203037815092434738031822318333733618518866125546493885898779917421506630025592966106886471347877669734027516794262871490581916740936454748487911300670293243677298645608766243384,
507660355003742963344170034303107623678366000745662509107655685512728825190164582160585859053957711582888999842870300747795088479448051444526055252859216685272142665381684901,458364107419031341847667001352645729927288078253450154127287924567193991949318914229524705297931877047526654441225917057757265432400317755020944490558175196036649414197303946,269546981039655383398353071092088692643715686562318104460357716885503011852098751448176878357277975753036464150657412391119686104154104849213928504352289185870186457581684820,263888979079304080294513507361991884224072217096047945764400220647051466033268028751094525519399540332703579740506588162409164595468204924696702019461250821970872524803018959,
11560911289658148864156404867063905967457535457231888751975282210349429704242203863512958751683303709707331971439289562312049116844736069533346299228262998316442409891,4705719681025,5523990281816573764678196153249845255318511911234756718441841577651006659761352534749052290301316214840030677046502465394336003422330460159329155047074634337758017167,10883112037513531717001261081143662007483436182146728623362019304705429962486811834888621493182172125007183760270607940905220914684914598791509108889648183442156516560,
235936965095064262533804180960487876886888478719018137795413922660192442943718446191664754438999513817706633262181463109382085122688240528968816272628256652495401041,101675912017951714289916360322115173018300356172877401313824008606568165732979163691257989643148180217724834363093187530859726542464738859193709373535913573594015025,155784051844711206591450937701161717918361063372562241558903404400886016862896492665571923712739801835619134416782000555829982021290864007559500323640870535614340919,99409663606809193022724913312123573164388628600920728493829768942205999178908008239552654087708436873793080329049541874130655299162269990527770676703440993473698213,
26704838302640740526470275811926800195110552802895457101998758926442441888896582207432929171487173574539236520687695237969300181587427377971405816145418149,23867837039655466015916085705840620049396646127616144976271534496514286575787939816872767726335054373486781034761850984951851179662417203268082829527198771,15535510523511904340945436067666500637302814835105638132804496297202698595851797129711071834827848369737621226106525871334039108002073998063740018940946985,10718305372958797675733959131339857179130795893843498406130477853117836403427802842669849057364139576376626141761215161715125134656769527668219810922094429,
279450391396587979808608817437127730636765166100494517716234056700806197954173948194668104358110598394100371341177357336460593817942381923242309540297,0,223492323730497853733985325753326430778366603229749693232926576085414349237857777309288573096978195526780198452021208785197804810594889131643759615468,117959459634835529387277249520906979751301689445786289240396419632844807609450378690959678220639722405261801536765236034380722158835258263926055145356] _ (by decide +kernel)
  have w187 : Nat.Prime (repunit 187 + 4*10^27) :=
    certify (certify (certify p330 [
111355093106622554189927249641849673095086880002259458098571862573231666510680065458499145331397525490515340327005252355631427057201,233395241160148867316135706784036500085531556845364487766874254654521588219246021172350110969270383485851265584672588987559908026739,287090951948425262384011394321566669106809260493268224656419232562365874770595517644969877831453705361781291397847705085829337529145,
2439077487171995881613926799373719571558838890927650384104049190256445118629939255638195009499500388565886777819399452271763,835760317660346616877457893518267494024432158644160437563776009689322571485433212586112236159282528453008198737733866061518,1608236227210787496307504142894246763725686822583964411458387663072906559451564142942519111501501758190056181203757051662774,1333647230408449076773191845505348007863009843931562012105925850708938593583656109795101350476347190049616552558350336185197,
337481587047238660298765864681224549761323640591792874516292649558951564630215589783715752340985150118111113,87487161939241084230210302175366048029561944548365270174227518582574918426219271733097718231080929029252775,322938153194746907027397749427917169403377227832038215394024951344458880542922323746091836574362736191506820,283660673048218356002816313310370222374851519656520978417106159048840866777418169400197908875634197849985136,
28349092208655371801133325542708620073871721838976473191016280338190372021145582729736475836465373,3,28077889996729493362549797767557717031421602433991275381526286246743735466308009533853079602995147,9547653014412156716375584378600758072094681465746391605675115328892356848238509225699380392455515,
17286031834545958415325198501651597606019342584737240242665575645491395107682987951352996691273,3550835542945179277638545524541457345978442510865144679809110154412752539407744198831793962715,12588788671794109764975286471763070965293115313375959293723173543977310880768754536209269765455,13186689461149124064726416833016756084376638732884106034078841115501230651099934736381486951262,
157788372960292449387735490923502972159516417634311190676248706100761668924385237817517611,0,7902238809238267770754643026236680273207507334830233873303122296139807255108351746511233,7724444791649687992385118457645787180939268835029391462465706192252460209213608020866226,
9591039615522346236996798592025812311875042805148531935300103843373125165303603,4705719681025,4011192955826922568441839990312886957360269491928052566923651932657971121937781,3453378477036968427437912629925541371046691269396713594677619872845408864775655,
160435964230116684169548597029931801540334905025074463933616464898917,0,17674476664503111763484947440145590586392482199652421466262043896013,86251508468822379686106691077190663552173860932983081354447758882709,
359873484353129127560252173017777585298545315142844722245901,0,108441041193369239094505624036828264754797643164625182114263,83060133309270652982836550904066448992243661319034523387896,
569229126231594983265506148282159169757114742198764767,130003423964114190336001,10836582137206973874122996788197040016629159549308501,100478784901692179462612560264841810722113778530866644,
142307281557898745816376537165563985598068054768995117,3,126791121887184981437522780431731084384310924578272926,52575874563836141843595649185313276341590506419850490,
248989508166567934397531260188248731821857,57903512932830553760732185068825920976910,113330527818269697867383241472186326837859,52468307596654643497249022459037800116577,
12968203550342079916537358139764976659,6782189569,10401491012178364393578812051915538733,4214449927315702557808615273414762393,
92362609216587345747594614333,2,72789158655015022769620095023,89384816182868679976121577947,
29563186875476674576697,2,29339400367089050534676,19579610021760764684734] 412734058088480035257910703109126529381952077080993674789042440960541962830826511625125451433506943748051821671978047097179918269873 (by decide +kernel)) [
4696555911118848001,1418854909555873042386982403958650279147947362818772914533207415088181831730459031489935971018592194801965975150790130782428771826850323212534249319884168,1263667862459447692005782866719951748171271007195735615895366900318294862369548688741811328176455684029740780282774494501742768089651074157249716789525407,
7062783918141388279115538024916078903587069260629168862386214404755910549905777127714130085387524802603532160740133829919804255328388064251541527611,348192689773592587196989368022021976384560838991929862903070777062211355522369715008931018594662035074331803216726653601898555363623305854069284170,2127235970909442544365114373861951288453448141425742610552604794932685237228410050255320734149816602302984815576325217278895843732502506506107084847,1964277833000937147561213838995862385905018439393177467668965024109154872961093282881792162185755032821674454169486495367437048992848341863382922573,
9153723122368387103153339629868877171483095305873270728556801872476312153772181244595414107181356109860936991769542624115557267905533150564361,3137687656001213533146410935045188334723056974160891814970235246797005898724023680377414574635872202168741161465966109648298381988926464991205,1536230627963885705012434407092747833785920865037234423257680949843385344206391656531458881519432052468552324246873240014659051634647837820620,1157439565334247546755713520492274393323052969451148674679456125799368538339382919398470473615323850297623638149791146665184290921271077263958,
9515304701006639400367296912545610365367042937498202420537216083655210293640712783216696666484152467568703374081491441047791742786563007021,2,3486703372506710395951157073259700688899881170616676928248685851677565582986662907535369609046607540043075041758703954954608924010981662390,2668055041756016469737007477584459005952287147226810179342137634424145470768580957377522968520567576314949818436886182406913541557448881489] 2307912963714979589354863475939852019404050209365054138330805667256493646303341039188448516953867628208940233319000145809893607710477477508950140426421463 (by decide +kernel)) [
130003423964114190336001,482434758130297221948712461501932903951442890525023292488202171398462527976755466150298159478877540948128257852046535572704521355645100915856393608168792838499232511554550046129562001886,606969849603740631226297452155413009164229314532558476267717319460157280633615721672483372453649609423655649311242237152362019451050779949282932937751397539413978933155223437034405664154,
2395295866800495507810825003237411417974908790778032510377027519797441354861692074364053827670107324194376987457832637242428145949223757683417555784242620964730302551066721319,1775957429970965642766703706083275189230477457910004461017169060397945561280866413053528877303237185649870242823374330522686274505610606594333566743561860945805056423044449679,2267177503072946339499771252815572505793547092214315402809666961877988317856324099548682904084664265792024760786002295312686867228030646676818650334569271350787552467850770795,1740001913797931337415693501759210831100424355877061059563151963029280469881555935951359295692826242221854090072395091421021792897581065469708407119855516770093883203249107399,
46063382053855682842515865446873296499517476745731394430327452303796949131955616814693284176627397161042522579498024827143870542200815566633491332405040542616097136130425129,0,24642235585136676627989168280096888749407063431979879670761376479599067366020998688092203431594678988447668924401922125988846012430717602219173177350323889908204087811423273,20952127202338489028532229380313520327948362900579385404401104437403941275689019859757022410340414202299976113903673550486724406844443702028309454936435991542006566709952900,
15354460684618560947505288482291098833172492248577131476775817434598983043985205604897904057605161005999923261458267862841979394120705669423497981478496927974351164771798667,1947298608422847303616846198462083786919685216683625830482481009270220338241148685629559044808630837329343175745043984725429123055650170061367553611113377451454331699079650,6917116953557999307003126862017312516342046539696814766274142237898507008824498390802781632608550047287524568518856518008713948386427969031385312631720852217561560546357914,6059778766686088498478528691688964467304460382461796567380107562099724701028910505383190571753399704747864875454853942985939381144719775528954426228864470104578875930674017,
504632750012112957159933233059161232890935427369675994241161384119334244059066145360954633018915756103596454829950255044783807610155086919063556175992314550795872662927,197554450554890346693224579574447948336873195661589366157914772861648458537545011859729828631824124755719017658547568375382816977953464509896287442138238949188525196454,390174965535265964816964602769312115345119127082498965966047410346062200564432615649856772232727825738238722498762071529335705820403983564092090585401934211528823681775,339625067808950237172606638402995669666501464096147635488096904353706899118903809029220798876439464525265812109299821763313587506580607441328146928857932370756997761069,
610196795661563430664973679636228818489643805767443765708780391921806824738894976254357076601274774189034624407377658627581464921878198542588413398129154142580219051,498685910838830221932055175474877327970510920091002021140054590497597736354074364575413839179652001303841420184694174053334118725890908389628197311488618761922252051,149644552885883565762571939277378044391298033725944995821077643346186220010274146724237144630096866727256532233662960088916820326838646089635392064022572917981462284,41938856067407827168508549361891942301956467053470161195742832770267937809578344962603365218636114000946237593903767795690477642223002326822597416486378029983498285] _ (by decide +kernel)
  have w188 : Nat.Prime (repunit 188 + 3*10^17) :=
    certify (certify (certify (certify p368 [
218083614214695914530854097066171881362163705266185671404596074964961809958899640877137662485695128393455504,71539138302075167011665466270978210238458468399910925620699281427770503221026412575496025621699780727187530,149995927942303825264106233025460790406449286398844161787874798809620771998468403469777942790634663835731321,
150920197774155204970529505394578290547265381335488531221168669171776329882713114770448737773,93078322220992089430018738483709605504189018823266757925844914058963481939337819431359715661,34503746985932433597420584643461058534364360145161070272987658816192607515181152566671322572,34436962447735107892915451470165849339503801549799264253276549615710979240009815253472133581,
61025790671200007185655927481859808490897651067747469628267249681774856303873563128509,130003423964114190336000,25701354445204942598004338030876638186441156155839376469065913389374107488301820492170,11413914123255542743759308211125352006102561623462516964815949342505712695456812926646,
2107171391567970967358030713092082748900164309328180771782567466115071654168016653,1445718539590543212035817421257281339637304378154609025767439445216593923808974173,827562065040125344721458382779765296208699357035638230193656549939937087338688704,939946117881428655883861636080772938422697119524400666646759236022262869390474763,
4029008396879485597242888552757328391778494794486060784480310152533627089776313,2,3242176903567844474806391882638190356939545502122975209756166585317803890409753,153381543379947918239545755251834118723337297214140386333293980922164873951152,
835869191461761841543267103411730105245820562231179311993644603213769,666514362039820520655423456478461050229760614478294837108925443717306,112452067259033703626015517670955358536628534364028413997557018200266,554914149883605981771927384465994196313786877181697240394841315927775,
7248588285148168625757144751109643577052477,3,3799740405296671898142546704972341128017106,5731233689567382698606239020549337678552410,
2608118868880761872222251047694779857,1820790774455962862349775737575090772,2079870943380116260126728153162371090,527995844970532634848281987886788437,
831588728393310553278528241,0,238469525278567176956220980,53491227257239980486969838,
948649192842504528637,0,447756864820168989491,238709051464237326772] 262631183472009774733986508965899721319295244746029304942224098333787071283934883237410082153938004981477487 (by decide +kernel)) [
0,619528889231890467714093432299716323664633965554711023540173409544225503038774366063133326688640869677379171215741392226680520534,1252246611087028429202071278075397915590482000904728540354735424732094462132663480848037215599154923824130206743401775489008104388,
738967961933584635500575052181886024704035483455397245667230649500032359374147995403059626893425065030027583960017087803,301056001,34517663118864322852874636828706427871348773088614643317829377781594465265603031592587110476808664359687852070982450185,229724486565227471756985102741263658928765760286113677941134441725613816343171631381548395647506773736920334051767684353,
48845198026858265944125746883513893769847806798845514227870008153208763280250318282134638499176576755737208123513,5950508394218804097912846446750189170251479382451271823804148540761486098543494561027150476496841813306099462546,14770753209460561349747998307539183117963213729068980198377799141061661892008124205287782160539632263854150202742,26441571129717383073820883821071728542383773086199169391461943182906853447987823992952949352712384854450175542564,
16808395742208625582975136573817582164434895663745875508584710793053088124529452953646981564736709661424789913,4269933291205178602011652569977488609440278097099907777833833441499919994674447589649634077083173562165934019,13800183875431877132509133913370315712275897147866270519618165075864885936324702385976594719871006002193278534,15848120636459287464661744220595894057252527144808197728380226538719221413912214116573558118104708327027049154] 1454446262801934869963090971612785333060138900626046214804959295203268002839486274488525108643156385619232564258351572130508117561 (by decide +kernel)) [
0,75124389523508000591388418850443714658812230884255866643715484423475378571763676058305182105457506368243377904885044732809181492094608844865289447697041825,79181296212576631055752675337065026575583188765565072783375211331391408563106704004666184108901320463853434322308198921356501410629320313458272684348168347,
209679107099204400607429508250810807872888162434758099358497183530334407472086486438627200702067879464437522971219909980729684877493363468427,0,185915533527181534298562951440399018496851798105522875402540042695261311819255936278098412893914954311792173088726575672678210890169904662956,30949857180633337222721013857780844053552486013213481576988659384245279308320079613970863684581303498411886395372624850481025136899998105757,
2588630951842029637128759361121121084850471141169853078499965228769560331563533536555659317978427202487731792523978271610086484305105428317,1872722733526440318010555624105095622831240922823970456491121570550964430535913989745475110145185852257548728703260231381875879089125496031,784015368976417927517657215492718974398918560958590544165547257122346246138354324310832987125842998084684220285742584005254451161068438813,1452837061782100151769680008681145191793302385470722467944186881732371987675810767586049781182600713844788512389124892695830667100286050730,
28064995087026135250807803388240305786728440226480187760876494560421077030996538920835354212317283797629368495923513755269885457704939,301056001,8035611560832616696551490164596426333839539612959850749771805472044506641795573311424600438130157334463937790048468816892418217968157,14368995438894642572875658055949812355545248584090527714359145279401499861076677924952014223880598347979120197397931092131321171133260,
69813420614492873758228366637413695986886667230050218310638046170225874560557627226075803591789322601709005774811917992692783628937,20204396140036913947529700917750629626183224799141047473126299935401167651387941481234704364495290385859898711351667701728338941157,64962811470843249899633010726013317722985971393914806117734542786221151293348258609566934277867881666693690543865408253627208174664,57348414531792096542279860707253231512776137535121423200832266574715870376005654725755745151609079220832621952002787368122857922289] 157569691276090598374558030418664290019852702317395590747028691379061333219086284833178317897119216759787645970540062892161853068385621441260750996604976049 (by decide +kernel)) [
3144087317382553341271180729329537652046678622162790566513096121635639344516558734419124275715281577709647263653105171080985263991325681556449745577093853942967788148021736217639984950971,2059136055433895760731567582101652833141729584340347985179265735044446171542701108859572727234816507447156362227209002664656908315154222298193130390222707140564282237833508983143440177798,10707258321059628193415909060609340328368199232411288116366396853537064868367903435039554333284295359538483803129499886183620856219453688128992157527409746025806311360259246876245245677136,
640816143440285547673516991240043319171296563303022729748607826928375979647679284336531005888717321184010265006416547198169320227520642744822559789302135293839825240367496386166135223,474968680785621890889853964018966831460972201325478459339609105104599427054397276579247007523793911959041151778169997870226409121283187148888552191255835693616388490897623655045171125,143996001608805691593336753670116068522685821636900737178049009981968432993798749480905257579255372907614477178940471626277109550024500252919479349035187018378639763991740036755963179,504052254786785844270787455820318533469265091944179871919593655441583601263154519137702877409335854996572106419765389175751139022859039053889497192106904331093076789520287580435506959,
604543531547439195918412255886833319972921286134927103536422478234316961931772909751444345216893967529426235305343786439375420766970629327035722821842725897490133752456127389617739,556035814175403950210935445287232815429428064833481587213615065216731535727335604117049511164972612320167931964395385098025660276463578425836788652290442863627699583072571345604505,252996001032297297194728511374620303497655384210522448643859323607285829833649899741575624710386272674123208358227244399341751820995963646520893679542744253467047429218721353770329,41831116147230150661385956411311429751564327438892434009965416637140213747751103826325780256878657337631332764929494979034373715427289418963281601510292773118100616541197270751582,
26284501371627791126887489386384057390127012440649004501583586010187693997033604771801927989556344614352222090258036206434324894869658488712892965923618403299440926008913070892847,8348007492632517795722887630949675414163435823785125155011152281545214121323001572193577347735820212692935047274882019957900614080025778677019082050774610229557776537067217298080,8576911587172876021447335671338414745870156066706282969766591345851400594633334051676496726512538401469491600430922076285672218507280815419534131071507807226161290127159116364486,15472821231006354351661729839821263012369815185134586703680729798564932511931458129551770004959449358449460198300547122376686746200057476919622927020705803141812054391150991639016,
70041013986268143759757917958771282103690632004806198437909960077324118906390077831850428260923828058687665975618975924765399127878738591830791549725944213783761395058511,4705719681025,49303812840852176289213524644513550171799845309544455743415498851651555311581073033346688855438874306066797768350130964898144982044424061586547609235261194979444057840465,33297544020390700083535234155246463300015694821566943840699031828107008051684655205663717615057202680544855893613418879511762422372165614172774782206790661582838817094558,
1591841226960639630903589044517529138720241636472868146316135456302820884236138132541716368200311409449259246457024264036087189589441730757977463512907168565335446305403,1344777923835001447474538078498942592731734340939862130610418749006792893537380590302699433167348068533799397509106827250582302487017505216826871358718229579460764521872,509645080802128150482129326030754734846256040736696947306624460350824311906603418001941070176296420104828043306840171051021024740370595400284388098499549664517298249512,358503285184545601455754515429410921069428164065725470988079620832315421105983119845954935219279842911908855177696077144065780851260217306079525167743876496354180955664,
1260557530208724786996464243349314320158821618539164725976229531032490665752689276996699121973794717595347288091252726293578096758619659356224347906101190181,3,405962430930072079993999448629130968514346939217778318172810289602902870163498774790311470890348021569266311869878082987889195730536618954456941136129496900,1157079768496160648717638009410480969877046712948847204028619965788899476377682437466663953652036786151416888224873512767535837308411201038034963255091292102] _ (by decide +kernel)
  have w189 : Nat.Prime (repunit 189 + 8*10^22) :=
    certify (certify (certify p317 [
0,43753957496488438623607916684177045791790663050372882030433380177509920838522309703652206285872395411935364267039629555484826061102,12126191099175800584917994204869863034972587609806526972082433405637145886202097833608291667759371648045448722186588080842412242288,
57009543069287938750271040967155995688373485749983052083450925451150237657735805839412396846133699772123524582982771888941671,26159903273234106199711615544477144431953654994981930362714085496879164362173694114857433106247086190707101719437062823894170,51239843314766404005461306574850854692343663930278370039802104986176584242970605684689829566317981671129166044961459979266511,36032358658105478118094682867855610609659749560387047539078072087532878631201648943961808648074374747633654908048926725279667,
2336456683167538473371763974063770315097274006146846396862742840692751387585685354064699438951776786062101273692233249459,103335751,673739427682055373871240700241778918260091956342276269429526120275190846088638224119773991861367910709554883853655130211,1553815539249931707576312108233638905161756299843131736457735215488569486004616445865928789306475216206218143351922844813,
489199770342581759671542177944850512465458743448778434413861861317829597110493486921435853524890625101,390004460932608596708028372476666143816737204603133679345990072235783300229027947768413934091538494979,38119965838132597276843796971642267415183537275099280363128273590672738633723543755469494264021718472,300232882958555477956753601090818747701526660534123888897671859223130751654934832787055584310090704185,
513767624372447843079773885369326328151327051735729384722605783811619931820901259158324432883399,0,500881397956121282825412050998855624020174605230521067182130748490614523637985407551963343363960,223969701051055314757684122651995626714454857410237508243520033439258484304760010045560399559979,
30127625000869219928561356614889175962887032977690088927035251341951321277897582595330471,0,23445708516967275569517426080509255990976392623152481336956243066616716991104910443519860,10452306175831641809799720328975172546432712343892206959834701737951780313875439550655382,
2840631002606950924495254059393826496478252316015486046422316051998032443913587,0,48102471200039385744000295316128987575751227863064139598244658160557654081238,2750636463648880113658103287797640741703615137377803406269878906425059644568041,
755682427048654976844980274729818119882892953951823224819,4705719681025,41847336281578498114357777783964468171077370691737662958,411696273310253248340667652138060295292157645342662866954,
82426992773552828547975029689263643831000968391129,0,32559511507090069196895942686860498504116981248624,13911482387308540613004191183292450255480996334777,
514460359924335870825936777451403279719,130003423964114190336001,204074064118800617657764992324730267960,226885634375805790726264368082945901266,
181595608868456008073162887919018801,2,110374346285902394190787537895901451,66943632853301639947316337384821041,
256781121137522634879725174693,222740880231882413220230075618,105626090209813068592316343630,180084525493786433000133166240,
29755577278411161913,0,1926443161375260579,4742138546877448073] 62816136059524123175802397302783735317221390394076075887306652561613697235066590584937417493418275653294226311014946600227391635027 (by decide +kernel)) [
925285890737653798410419198489180924285007169845578842312955129967804340588535709016613226751134795010921638724158142044735912402656998980169480595838421926,188662942998668038703799908978694174558808824613985327444907825770235820631666885842777509168209636611446761365025752827125954153042934342653150945321416071,302840790569708280586597059426681021799353608288596862016237025136411790589789519512682757830927366906699414817990682520084406103565737184705606067269500087,
2656989157178878209760028082650349142849777179438779484095819031968627676870797859360082292760598301570758566556574484674302401970326949590939506098801,2,354414587535611693024358855519336043370561719981388979578741456663605049284723693863355676293638330674548693380087293846287070980290837496804096096038,2562313475775406009920815464437301569285726822229160563126317670099791559516307140213513161902217100595700489589758750821072452591283755156985118845092,
30149205214901940470225445745397026403070274821155359069714722131089184786591136453795258680871507988393755865194893712224062811695122549937014329,18123318775330435633784571197685869999535715569423483796669398991383049090293311442369500646914507207972358934118255286476767745903939860459121864,4785641815196551316440538464803031468253318719569354759878401461950248416163155160898190528595444772831302123628220267642902340788189424716357466,12452123764988432716589271685459877336798517167933931988131677618885333222875190819218691694032897943382231585841867109299630773578200600897908304,
13907680971986819443492178170028227350438767497419625429677354797090333838979813780337278840915460177721599496461601582167844955931231671,0,4717901776257130839149714928838030021602549075510176988598317689941365589188347888398653189721362265531959423962596999981799030195612218,5013082561092133302193627179427028962265267441279239220947031908541528032313981306537969348581277094247702510618072005397467531083719226,
5716268381416695208998018154553319913867146525860922905744905383103254733180687542622391142943018143299374498002480603771276176576257,0,5249740762737341488990050130674811348041364309920081480276304154495022831648974441254498087894860338130603117270311024791762111575698,4401483324575013653509476032395692365897815763135492758005151947275040797022114501478169099954573123379774583299251096236490684109045] 925817243862351396678042745287183557429433459066724956115251758413340439494920129843739225092925125171251066086772271274780722872990966815626039656962801179 (by decide +kernel)) [
76272160324605303141458390353603822207866554739588776492118982306751907022016637474788479364026147913211180284079208749515357412909936893974376792241560543318967182411037970280889613405289,20692507694782618117330203894675377732754996966297079027657291613998953744687309090946984112167594817010092400487213208907337716733807224575785800386550374232504632496813025710500551651620,36116278257278019616054580725604951316554844839606242803852860343425812051586126391798236506535157528803084248577796739030242994195087550192375945678924613587817806867265153016557112181044,
5244946666969614786150831616714738700848109974027653498766503932755419933822619722044261181812740145060548518794882572147237663304269300250110505702801099446613727735719328291607127,5073544300285746682778619236466846597015394778670173220353777402512594645882440991991455538687066621409935701761236973884538500682923029586894192518489680895036567482213182819969553,3388060110583703488693848476349723886287939901767771911542966559025867274381721556475335901070752795695957418647174115421536567746170703659513595918968153624377815355938467513337398,3391832872595571100520109622441199226251444316001589451376948115579651950537738132068324898228681748043391348940349226423038160151797725623952232798491920140316544646901631786386085,
229447774048279224207132053751902476085922830133761472451397870981032413221165393151242888358910822830408615075385523288936663862913754336475546290877077269251589617027416984611,301056001,190447560542030624917972560923251700775305227718125237981873556813889433006376083868685302940545052054448894424263924612692563597477517881119653508359025234987481309715760566037,79903440459260596334416410529858275221427624375589468763651844683940440348352889117438630023476098170217069168801746300156368587301436609038048339685932370894511742595630866381,
12747098558237734678174002986216804226995712785208970691744326165612911845620299619513492281750022997976544876787928282308185893955146105176435023366520477103575033580598527827,7509474246140920469296061542025929024095238217272179187025187263135485257939663314676188433920993603942606447717167362876986390129623004709497273006420097774450460066894309935,12401115148276578104865424104467051171043485838895952423188016748375265597183131723719163040757913706087142239590583812273658504590738460737649067489918494533134245304013373446,7756380012179575723907456011931692913051344536121210783968522525534879622606965763681584272048919830599829092196184176422515611310124284732751862225102198847352220612886713357,
2458931049042772893166281440242439086997629781097409469858087609107428982565644216727138343731054198819657285324691381598763947658962371212919119194400424729404069524189217,4705719681025,1269018426776012454787147811727176171624858074766387611751591132386095837490807678692374677535245031105885996074569793682144862611495933547039644496529558629257966046680615,51990522476804505278271061710407191573527024603424284820949920544472140553840703783562703300597062278025050831573983760319775953420374095551608550884389127673594386016305,
43524538784801741107656079102295979145543674366314054971389337971563129008343975078683782497414688904573358099663930915672938147919058355488478246927869448098728591,413555358216656057400388038426624001,24531388192012796924918269252343716427398355480562164078402282533562742601352030777721955556737369814276677295462092195626104993205489882613769596123610861807476886,29552721829804360223391265007781436232129488194198496508453989079347931780506222024405196868229197176995473291754417706017365700631624742599592963296734295254991724,
10881134696200435276914019775573994786385918591578513742847334492890782252085993766387209207758005624424212613841880621091136326188587713833446569854123444477758797,6782189569,6276310524952388129968492276298066036373489455839755642501930671008749121181849380043685477891514568142041046449315548891943487281994751881709127867738350399885163,76555022679256170503720490448839321411291851409652959813819790768836751254353591583223482801469881371918725713763141278360753192950004673859218223575362411072226] _ (by decide +kernel)
  have w190 : Nat.Prime (repunit 190 + 7*10^9) :=
    certify (certify (certify p342 [
0,299741507986319150292600942141811691841920137930668224328355636875780460056004644788474466209053804810804944860398770149413133,58181969266384967741098692459935361840411248376287796752004114111565645142224281640173230720210091921126943186790485467913862,
91896994334703773044695523423100933592267588242095082864986820790471419252034232098158957658487556968693379755957,32834062337851573169284897437044601108027444886823272237652626762701271848793340797114467679154246071742854868737,63636387074922536470013708180407083667826503150290129716569014750326250090194448947253971997446045203162743657668,14633992801185617888847255511603723790050639205296728512931610428031528002936845816780694361478243860041088582185,
133439213384615298115647047700530664585300556294613836858902943069017189485930783557536903279594842761681,0,305005884044434236163784535494630407315074394791135610087143905471357781810752754227305379445422813163,7971391501182896561018256716405925884033479436962577309479070516119115259039849514784073502860199698333,
10134845283910189624435138974797905389989893529108207637306637608990275551436783955022774669513,0,9468909520844048711070495078849786897914308879140084607054288886328350489804434575666563091888,8729434562040305271878448646916638515240046090313465696593110129974308743331964478762835852987,
37553571752725091891621512669838131407974349533413391012855052166178360147257424055157231,33849242787290133525772241832501954162448737826559803259560597482704468468979317986786700,33056741826895742644044831736698469573950199327461542614347374506631266295466369154032017,4928052643437149254228800541634773740774791612293869538464750605447909290542952133549215,
21025861612404882865434315410999394824063819103400922998435563609982979312344121,17355197876879202121050497145718956206227343283583209678300237976077412707340969,4107781501321262052571312132639529841773599477409981315345129337776148471878420,11211921192988480489372596456176325375790925297846654578383774405630801657397484,
711841015001536459508293425973240439175772348445835006336869228714859029,6782189569,164014221839512791512212214358870406582396089543517991069401305159688040,398251616678558133638821959743410680953373193296781090048469519837272465,
604340349323519489242371195369685425292348800112442825752947278339,186545229130846439720138957020696004281558325525219285927520646112,289342770061202424348246598989383470740129334766612951142849774116,590642793172298451466570471296795442259248171481420630463348897295,
4140508566324007517521281432807278702065560236121138089730167,4696555911118848001,2222218443562163445995284001116109643989918408537313824607957,2567226946753008457998616017555391451720513058364128280704203,
5512662229187576646328379878028844195000604397348897,2465856109025129563899307591913531642620657178730135,5014302981001334941545177856811741909740413524300635,2115676135620697905342117590020930953325028216006067,
16331975152983002347375347408945723723794312377,0,11319855874464241388595918220517205712900497189,6401975972236160404226158512013020466822687657,
1341375844609807911220329040556953,0,318501781754657400156209499645102,585031907488430619195172995049641,
1829980688417200495181390740603,0,809976516184792045486672750307,1661588115481390707225137408275,
117706354178761141395255721,0,35848923707478923000594848,50228284284884431590075219] 337207680247784851827676212416790844151390475951788935031325845099175977342874381168740457380876962541219860266356469610817521 (by decide +kernel)) [
194297987710194669321667234011338690409050018065275370693890968245817286243350400420688961467658470814289445717172522675635357535658820715907739233304455,418575999032740153319711092980065943962923903423489800229285139351948495513385611310168170132860087880875454225976373606010889373435892411865095537944429,308713711802988670097958549224898029913430298303510553594145251247284072378217858622275061931997046025693462869122754172355610797537126365877483577702615,
28326230048731837472390552555840503572685761301465558861546024115921811600935270688935710552747390929893619066131885150848741135339676356612859557,16768965042946945379684279609871404693577457835446656536492642548484038297567209353334948562661477400601970711590960097759039965875802362857257032,9002410367202889860810580925118828845610995750162099477705725215548939795646106494949119388526985066542218744917632510056288364491676273530066435,12090192460677341075780519137856167796566398696982214035846296642373167479453813364084829813923080276042422252948374330771997315990528098363436457,
288442731953197807343800176732521114951384478243916325827318888394788517895442628530727007901178340562869336533234824313479356016580287311833,165038935421075996778167933459535974668802492113632788844009316060305778833674394075597353812764965488092348276595099084906091739893303225386,149441510952501583939525145380090814951943162373740253778588641729383021692013028548691940830486648507784989078425528736472762580360516830903,243952204903472048454399291291122623417205551359113620302968028806373763196628886093386323757160151136698439088188795259157705302407663632736,
468617513240346608584921632395614236117187344430201083013033526797318872680638932540517707531793594804719198538182672206476925221393,461438809211839024767219401072225237826419645435320020137783966611194534297266186895102473941503878585314465917462417562632592159163,257353793713680410847304795504016167595356172219058356224536848055942997215088394653324279572164400116602529628274165256483569164769,382077592133557654229212012419972745394767441992820396315397046782091733645771930810577950484333444042587386480166043935745870753303,
43836998432212030737597907614182809739680761873732561554072359850098728041987329091144770556749434155127052643478536253316429577,23778843381607381808424053991540536698602453738457444451945616299172737351840407604395333000606127587039274584874322444686767603,31451314261681962441008735604323415093514052691492029504339504698749107127400669296335224138459193590678978095290487520691537168,13484378278232451126644031879827631170720767167445234107280570667306799933803666175438924673173034995024471637613469358729931266] 441919441173908710171713132981241493391713504695932683456982107362136065469360110227980475177308910533359161520786022230117560461647196754639919748727739 (by decide +kernel)) [
413555358216656057400388038426624001,1041848722436347503027290586887380192801754143587559948871665676557271585157624053601944262275586708023859025024695970176234424489888687158251369098619434777850142925641374675358772930390797,950514188391205390642238099004387684375487620727171019103775718404586435990217546951736870447702365165620629561428507670697510530689264055385833651220583226211775700038813270439829838903391,
289877556879484333335536402765617414266683409994352025681760127249290408728514710300427940439681950253669500553226648388193943990419134425119585137433061035205832103190699960609527943,413555358216656057400388038426624001,108490852511322599308920142142280277136415795507553032046117090644422937943993924399802695429865593767845078795134136246300918303985295026383049608287056815550928122759228215504263871,75981952195832999176636330194111575011294902977923394316920790550621479491388810205268726037584154308767855814751903101954704340693336321434856004814147744329508934416511113069185198,
6258691529481914097407729570032330388347081138145608983542623008232369132233239275853440288628461996776518537270354685626993555987620382511165173426047353900305138795679593121217,4931922984348393496114933960278825578981706968984629077599999166084550226816687189361101341406753886205796329704204520502289253334721452371934652950077917243293062169383987236649,5084114604915491771772261691368797306736964330221742581309060520764128545891159419958042735622522194981882058694696334169385248871147703928671466889949311471645049160061714472201,2484970331485723718445846663633539755168207204143389709878592386219806458922016438227822620054313405244456401044167774289671868742535977842752020847715986205733973283319375907036,
1564672882370478524351932392508082597086770284536402245885655752058092283058309818963360106940719114472977809383068101844332549057161242408499759891357672075770826905376259458373,642063346166797280971475352354208013681995930416042497151203030994129351897588213356739375695948008871465946587594341604337753012541899348746727322986034510654619196582530180241,348885431849460584307355882443534696238773371362494467588093695500334286144630473515050739092668849644802673814186976376513974059721867229212852576948811348304825584781918239423,512299482226238998159033008925461651953939226302939797702150974363650463623948338851542205369221037546516264952227381701519423229169967844146126496523661935288414540587505101165,
352086607194077075686753463660684652809804294450135518876160160229093673055425251791935211806445141150101985222669780628548657615066003671009479708822647047686222772500087649,168062114764103468034675299983199409654846153198379404102769916500090953508881901386264094577406047715207328733505848341799016136447518383590256036114666474935453017098006593,217355187496007705382776963014070691465703646619621662210989863366225196534655188581171783231965881283027987462488789719211671551428142860018483649087678402804779392348199780,316567321826747993879133807141820887286198316824059411880222789904644743954485228800322058560753154905955593428913024477165901360188635112872238660099081882338328161020435730,
787513535289390081869973737204285142030939554035516262999355158738871274720053567701595655866878908905505349973684089134290970089790326446375404839705634661335742317,0,131495790575962456662715537831824295248854739895573534392588872151511776579983545430431716939341086812832536413825859014434119783755545215934860218852201266415694310,117402990730349053611642837049406245593946002185841479291631725207943441867184002110111734663139150381708639470807620899002570425371519022881110266339066615608222242] _ (by decide +kernel)
  have w191 : Nat.Prime (repunit 191 + 2*10^2) :=
    certify (certify (certify p323 [
301056001,217403274374679913954452042022380031364758485053753761177361653169321273002810446753394326388862742703411167939866053400250616804548,122833630952539200917185631626216237925460019682152659538291109060451020799378794360520380600243939204449966800518476697046771941736,
3497132981745548714589127601580316914276011047940796823561442608593658392403444010601301082491305249716000780768708601247508778529,0,2453267743086156621707897949653815469679352546237631933294231700450670012505206122814717084392322402203080363030729940234683006228,136415725289183629960945833984461979929268702254561664252502022544942220503995423912165510784311902829665707588070758313107836432,
209677793842340728740255141838030776457897598464405425882057513785717728361626117372695118487238999158631534321133,100861879251996737397186951431342639728873297214849493817510443383472006494078976796752114355614428598288344385013,49048851814261331040496713265944594217851038946555805688857741141315701846563696878999821825531989970186635277205,123069995670127956405083465543519263507777699296120281381932871779284953317265530065691789301281605742249362835054,
1215030386755176037203773204137629810847178527347774386520704096025994727875165868907997269462064685630463473,207441531040007872796137974474563027893483606910753609887846680141629619847051357223300411859215293834610005,889597844138937054029174138622325490522358630668496816051605049653643084183790184300483718835100317895838434,311786448236686835159540074440247768696446426717067077487045669117221484934991925071298843393221546787309076,
11252848209426799145704811231037086691531472517904613317454987622081922736209545309410460023,6782189569,6209858271125780693530888767570730839328130842592176191100318139410666263029347055284141461,5445180652139683488619134042538478753172841877163529059294812821881384448566665875054794368,
148644347047647940124986380166195973878329284609529635674537722640115605885973027,73467169904509686018737088373789096937372017504392746533983223092604302776965463,115618701600774494800937189452113026023555657315366359318753535228354346060693534,78844084308476682149406813190736688602242937859104994909020937354930774932695526,
114440445704584436761264259295170450415985796557212058918564487383949,2,58771696493505229632582872987394829510184031146983904689062039506518,48118979000650173885017808376183049684798061474706478134066688730445,
8777181830042041254296492921248059182733515064027371333,2,6948369207317565899846137221702786300096710183100466258,7573781579661298607065831840041585641459931362661536640,
10792126760408170652566569001412386108873,0,3147204864502229425333161954335452445768,1854394931351952495714506579771376743573,
45536399832945867732928595810274749233,0,41377283184257032188167730589172010889,45014191220113526179632883303568434769,
188177050142965811053641286408717,0,17649167204803778308075835439240,83148126763727899057157282042456,
29476354972269076583732000797,0,23849189363667381976758759221,11810763456834598571225133228,
1176311088484846780981,0,7873366396080974074,836455893959498752691] 524569947261832307188369140237047537141401657191119523534216391288159021507097109071493318470978716851231244305001126877144511065531 (by decide +kernel)) [
0,16330825220175425094973591964450159581237118914719364379586570570845786189261195530738510576276768005227860146826377367389623544207174217448765996523895691123780017663,3848135306541178604162745597957183554066782439843673874094362181241615087758313587715766145179397509744584352886498041652422429827245601496309271109266684709236832609,
12443086841031362872493647167382391430305143917800111024231278605888412296122943912232670304734455172199534789639827977129340839771288283067954528723086859098239,6782189569,11445379848791065923238315160369001698372691279231174229922126561075318894880208733142020337798947045037724195670435324461931012221348165501041779036096897208168,7257400807046648245333283298649798229403172289654806163251219974919734353523761231125540659081110537643370261041004688735142424966753403844862951394101791347731,
38340879254501001923081168912540918674411155678413477704027728880289635685378548726879416572455758190489962502520489680257998794391952840702274852085023,16500016225447849775823976235124541947998276854672232142559975779668403204642808438396971760801537725413772533349185408331806191035769012305614495182487,12364940685187947553660063076367924727719618946153117964373489140158910804804949497379943504644694232106593074909638040973071492256556921124034979593503,9560834169807334464330277283808047751991309599874978484328865190375975293883162545754342076392542653262790623946569148690520106029383454923794452812187] 45523518488300041292170035414108006961037150923884500386480077799508386033445339097998942773673807624976529630847909536291134379783430772087327180759408229999859977081 (by decide +kernel)) [
0,3493326455729314979096948347366110148235337186629487687454206124972723178240885914634516152161900709311755244428860958039262012914449892018645952096385042300755411844479254553378125478616355,806041799880633993629833602132557939697172469231860820610118520246358399995712112604234191244787701370684356972522483215445784509826356292027916107284575443101345468449733571944256932687982,
1972391606282390738232844813352680917077678560562806954676472450985131697869606019313145786899541217707498062350387434119727607867582340523251365353212343868095218745055049886899967079,1427986292616722577755148067854883623041085432786059873400017937312962159870224551695755242706439698000990262117223341520258463020582233689291102904257060435139546986342986171726495541,734991353006435177036357101138587861763109891790157713726115259337133101404655941138874390280803074166585869740982628879035445139544211905612931112164520335811300164916188150228185009,1155715053240718894812694040131074347365836569478483447763511933482151381212593585416537890250438016754698695022200221156773092914776569991418012551863399328947011729825743464773282310,
9574716535351411350644877734721752024648925051275761915905206072743357756648572909287115470057862542923269182081640826462388421635561532860739237911188141244803939834467653859205919,6041418743503206146237776965595618040425132680912288109667124360994045019966457656631079748038945019229411587363158539479868789766202300988577090491445704000189648606012530450219682,864583020900206644302689916458093244364104607309157717542555325024064963582423436546958193912496178512978779798824577728933275680580398195301512129451433787837322554633552207302394,1868513696948696287180356151370648827409648664064245553922919703418602560939470334753772508347677273233095387259954687316518707462535815199746775036093815598111551872168729043025937,
553868024258194675226752920386518888450796844523385313582761964062206152406350026568352835860014057696525219345467094643222301461416812192059469059008028244748422014632129273197,64278652155397053013711553949145425014395953012712077194883571568753850024457014103213427044865695304930420893109753347947682689709588091984850648130108185682430414589474601891,57029865956590487808419899818486743675288707804512266222647713250380430758301649248705452902977902222250035605819491044710551401691842515207702427180461775319461146123887544585,323716629199520847615076906965226304726128474417828153542602207514006434055772677543954167778560169860460817046146636575255362257239533872680643400786306891579111605885443179891,
728376295812800660674720566625728111376594414782152006183681244792134176535125425569085468123016320681813460523530204221296665530359309040275887155680890023667690825769,2,529656045694403148870671610158045157190583538624705731635879208116266934241695037076722903227807776429547227499119476494765267909978862886202143474977415806943571521471,384638908279427803816624011029803212709400972637805023138868098880333981069669625103556220295840507194475036509291535464511557023291378818700693527766729942298083124438] _ (by decide +kernel)
  have w192 : Nat.Prime (repunit 192 - 10^80) :=
    certify (certify (certify p372 [
55962535968265681592500337824887863985070627161965217597465982212090421276616221156398081261176415477342046892,53997769771382643820335758063856457235593646973030356502935381626073857153633768012290285148122641019772146284,34884100918761426812529589368074981884005203752466099551887336725191544073047513614130761203538624410763695617,
8041866835301921727468404405020098462761182536559319192301970949034445144058069391720016050046459801,2948896794153609560209575454023393765491413382465282149085261030925406235113551578741026183582981672,5778094762348810559765313481765278648455848476376008345253040104184056619082437269669770143560735045,7717014369310037211079173768359156916698508074871833807975615436077118517140448313456239712792298000,
1705197191933898178294317499535653346618594916417939710992883645489208618341834940151164000487,0,1433348709230233067882224609600407695011627594375233501264977976143710470508229173419110089978,713743093009203000130703104244590860021369753454742122198652872284101315423560371811908740274,
248543592483147002334336793962481595925725822435907976058462814684876929530093312748419,0,223871306782631917323515951843496940782214428462159199693658337987109812601860680455615,167369051942380671260653243176001734563102320934110125615054787441223990610509748588816,
2978843058998050072944126645268720754563405617201207547774396419855873565732681,0,824232614617122513155651815810437718364969364506046069876100426547067725201288,788178460789454093096789311604968258882821963107234273413941898161334669113329,
125419246506729969585561932468796824370639212734689023631680370129976447,114992088486346315198780266258746162666845659025819113792907602426363971,104679252745308013039395800267053834573162045130448015125852647250951949,107936424204005355969603141646601318153494085769733390556301711472009592,
18935478770175422075530907574301498406874676413645772423,0,10946787001625156706860503075983301171158180380525505630,10499467476367900955809538667178133364741936437740214717,
2515141075619918157424970568338832247028493001,0,967237564679416448561292012967873008044908138,1634221952973216894230347879254389005234200504,
247365663237246612704607438442543,0,177238691878082261654438320456494,21374931844134003155371427369755,
69798590087172159699613,0,62511914430404981654713,34575459471138867130200] 95293775462003899722759734193766825969189563972775589768042403013918073537761415579125203740185681475619143209 (by decide +kernel)) [
0,1105635586170560979121116160268275182482811531969183658211453795122865199023159231587123272657951788515479325837897009617046206088981591,1036662497791583276888592873932144358664482912667552593989034426461123957294324600550658383593350383739612256963902013759803705887632983,
2930637733610152628069074315252957973412648188455461925828280323025679890769260101380335181073778743436048684031473636702361763,4696555911118848001,377070941636992993292787923815644349696863433006498364177342420595661737307236444478774295763538296798988374735990689256034322,747546916017278111965612883539605200162298737034576886200989673207495097504700261211975224108123875136121957161689091320085085,
3209898941522620622200519512872900299466208311561294551838204078632529470987519875603954307344601227626255905401783741272459,1606545211398301144555492511045115922412865610723978007533720345392325122923893124171951098864631572376033359101725116535872,1462654205527823878119058739714024746135122996388097135118337243689038530523474567894125224230744833855606137972145011982039,441569685421952817529395243741063946947963387583151590590591079854096972156971157696864086171991391509084379696844370634105,
618001336450254259183773491119156776947671989133864950296150209168627848151487104448305569926464767477745917225828555361,0,459987553189747379552826739761513164976128197009514460888683807632532479144399481345895800185941756363377439973869456963,4240121309058668770126564311158957329204572989570660089624579031965757450868206584852481728183883056810508192374441590] 1741885107391872469127371250898543219633201943421262793103121428887950475184006581585468617355119448403616851766638819502464079091004617 (by decide +kernel)) [
109024234427951575976335548780953371751833915266245466184179787228659680622398190958439011025851495660541855472842649012770846319863476305001182120811608939641051485633712752739930144602446569,66854935318865933942466566276553880992710623632532394357821916796603156500656463176641599892822819365249770549217817541403960914673764631959468170321818048618876493424568821651893250840662287,99264597431896456096928656816620228874251253820263642503729661207893839317214956520188813134096254130041976187577303758315235545088393289008393188176304312726153931217161432161477153688734363,
153190893579425714639203796241669265046856071451693878383367893749025691073594707693414326033550889407779029282709716301567673005886004052195702985804963076552414144517975132550011,4705719681025,138321382693616117104237929974052858025666320667202678364107870688811763183058186021084100507004356787621771385043870534941801176692543850774726971077330457134873105711973278199895,7521569464485685980219489026679993740427040299907956805144738173609614077825840010798701048906228418838918774180090776822603636700209072323353490698684118269430482956181132889530,
4425329699648618859824440852737750753911633331312082619577207676896259567796683147401589378539931024524623538011005438352844862438302312156981563978180763181965759949,2620175012761554221795907466928876634512355972848449831689928717833835969868655253790910398284048620699336534390762024248482320489917057806147352033264865108270282917,1196604886821715336531920619405673925773859754278592361618882649208132575466328900883049101134157339019622689535401740188551168255871697430519325293050982491789352054,41224507141477588495377673028020015997782674518522692843479047261692675652012977523343663196292722866363473576172896729714872557009005352328765135535501078975886471,
968253689812481438770986384016203393678827217067589527512447808164838274107671554775513328011794474127295486790215492212806933965509870588585380819729,2,213349823504365403278510111787966920055591603231221283584918855812638303038658545867988572924607645558774708021380509586349868297225310432193664635351,412237397828602276352445572629421323429934758947292831902285364625932338862475722421311815371118031096294364941860146667434879294481755619549715741175,
7564481951660011240398331125126589013115837633340543183690998501287799016472055061960770057419570821686101684857951942700090685380808709212640853953,7477434662867188251941900426033448438351684671099841289640263538427864471947857911971687282563329331416602144108826256268710702064928174959138356187,2226173427099131174401703827386567105903382378739952673833166042460929412476813640632964264921078772327184053195911478148222040715852922581390641724,862581429574236854427203296053910411680006602907551004685558609561083365635240462577790858112283894399325210327836625898849776676910496671133573636] _ (by decide +kernel)
  have w193 : Nat.Prime (repunit 193 + 7*10^25) :=
    certify (certify (certify p312 [
5460110691364893908810083354343089673330912940321620353888672222708544101335154142150033423458330417169860868643589236,4822165039777765912309503118549485017186251242824197084381453432401916826670332826227217750870174805911389777386845911,2433867957414952125107195435688955312839922622551324813555191736314049037177001307078234017385510412065989382738894051,
503245239839837030162313879687858911193081602849335688558861717046766650684332822361071782537526682606095729997389,2,36981988670983215071580993300961955898020250092342088720382104931508168912944476403272145381959600857308965736800,155905068410220267087025751245629571793221362521537542843373774611139560229887633277535059269226141301794715844393,
140180668905926850776656129220567582285154540628194972889427973733890680613571408032190274401420479667049,301056001,83182092963753908188116300535209508969930551865624880096010161143423471368054640960235738219519258770971,55890137203273696900869577698532019766981912117196527470194609658248494972924417030424369625674137539097,
1173141331318885770773862532774374737960493950321460693043202687262150775869069895852621291,301056001,434736077503157623121574014895230794657898788983217634068404073165705421782355454785249868,659259611049249511757091228173369687317014104854403376851348982592911694810592590656656776,
609107648659857617224227690952427174434316692491850321677223865690610937985630364318713,431961913990436513541402561452803101659809175212448087940364790577217337871129709003506,480855504586097386256445000352913067325668477610231942344781886745952813318876241403812,332488703243273431048419951697284309200197802826409132900013059667182931422868210960281,
11018524673670932533507964659104502768729024148344205969766246646640298270461,6782189569,9954629989436476129397355827009951576944288197720506573570464466030810100165,1633454715819538396198029675954317604193861797841584978768950615840641131040,
5022874769926972817461506115601078726510492301939014727828256567962563,6782189569,1958476578963826543217203658521326218499856540994870102696678140069928,1028657491240178603103785882345066855932857927815815818801703300178506,
166366658334114935546184496566050210441050429270706673651091261,6782189568,10078037319244679105487782595466341911032899318626268079994311,84018551976473236762874845623559161772731466172461476718865875,
35985586946319235695119470907162572918303282420186139351,103335751,16869604470719759499693666737204585268834485681752322736,27917506295489896235112295288365428384147948206565160401,
13114280957113424087142664328502682934215551635454641,740049780196725778075545445401295451999184673050751,12083438136846293885892268320022011300162008391750640,4839336454090396962498187256752695726076371348417276,
130265913583960014522879257717864767109,66399125216957023824135241776704539245,113844161090701523040950089335491004736,30053422634983511533471207798384855062,
374327337884942570440073706650328323,103335751,63310598252039681392186787540293197,161327632812056236605585022375293344,
1520750417462598900351069731,103335751,436737278107536170992357221,694344066111513672659811183,
22316793774341225191,0,18347389812913959188,4470581568735275525] 11637546171296231322503508467781737321340012065890887797923592305585259946636016989128124702457494702279587227632401053 (by decide +kernel)) [
301056001,2270550173092464477922191565734171355744883514945431406018357021205757471156247897105738748870952963214362693483479385841407795629216859261982984,598178741300777020945630383039926714474511849904970078223208656820390836636933326636187709980390917381327666033144291350577085820200919704897419,
1478066492651258786748226180824418088991585616825977066145491063231074883291298842849131288505026530483810310723801545819288304060679114768219419,301056001,653654518104633788914916788580094986724653425282584428555067891878985730613631746574777346025973552248207598236868029701461132358268119700632520,237515980162583342039182549280176883974339165634034416303813296487731156642487491011596590802876628135537449805954133954269646459261074402895284,
3572124406448044088250767756682129279448365105989146513699353429208597076164263636199836321278801480052410966289106509265715671294309647299,6782189569,1454215940995466819873544840539760185279053896445911640827895089150384941696178143664525588191314289725255672256185046178748400990952586062,2207442279999297979792421646067527745698569467691289688905199734502781247186023927127167252759136257095931994364553392219435413816925792772,
3886431573323716478186759236112497286295598279379499403049726818463196277367798704203979708135239475564902099271929308335166380181,23187757854223646617283253824494871093238732243134792244831541170759280671148619069505414795961017368042415497335644666500209721,2399237831035493180445863433746921065554719890092856178499542465194926286903469150653262596950226051132634937868765716573040418312,336800206777785813552470509819512715845634555827105298666737799479350560345881205201975300992865155228247349590703152380531180507,
1943215786661858239093379618056248643147799139689749701524863409293933695663633348471708885689495040607329875457630364103526788561,2,361850836142908386509550390939668440937574078726735675365781340416950923266028008450839285277077771250285890170372345514645212399,1523879685956808045971091456965510599517193198474833334483383226130729997342359082098848017858727700162641009675745359536048312367] 2956132985302517573496452361648836177983171233651954132290982126462149765510000900226069560844213209020604733042841051503619825988911596588338251 (by decide +kernel)) [
103335751,1071029170358232254030970177242113653044731066965745937673359875252822987296982805043056439655220214695773136210072863302021106061898458138708965923242216120413790503503593632448291189218796449,624386747643614378997152885348090322857339471253014787463361427064894047342757907555699314363119882471456022008745632078585557543086850085348261943749368526250265613091938665660440773858988652,
536250536250536250536250536250536250536250536250536250536250536250536250536250536250536250536251523455158354745594917042383622268180596484583848778996327240057651413041991309556494476516133,2,217691734701284500586618119604631085952616711916588175932171589474499591217371941919246400689591493216996656988828595229064133304765123715053258567746430380878782513693411207479324997751662,481304328149133936566831804610895631107044206720597120516817817175101592448001818900821465458832555635628920203584935370591941131111254359142152319820284983383999055742701560408385582026632,
134062634062634062634062634062634062634062634062634062634062634062634062634062634062634062634069827353431745711480972061977125619335893459334540502308650001150235636171107637275181552998057,113848470467471267344004056960850378192626728802693918145070702314632667165809740559873649050842010818539990555524774648897797246583080576393872589973250221800705378183982636279603460502161,72238356738710931907248884424694521563108139033131562943193285351942811739056713986056794691867239262099158293695667122543788444866681255601510434108378014865805636806903835502241257953876,117723221303443234424493019640670035070596758836722373211277815369187598294870612386136090339023799053854464004351092624595387232138303083388037004679601109119302164446141986075936566508690,
64511768673899587978374922691006796902012083547088449871816921440987543766764566430759042072845024425470888122992244460086939936165228103440582269476075112078496030029638934869,130003423964114190336001,29287471654886461252241643013003357769498732642234831238371834163892067138929778990238729394345773530794669610142692465364310453303454363438592118045974054968526028769304383883,33361363884496027989621591010969773364217475486142277578006233437612699877008606868919053112704978616033415389180977923445004541054719369959920201847921036526342734515680781168,
2608327686649399101539438106618962394453243987671873604973797009703131191798995933803381392966745135227504039805629198043866523798231504137616979112577003594642048864317531,301056001,2155027344431419939614223838541081172276067156423317210361065648384932826162277263124711580340053011089816919683640229909266565837827988555805904755628647745662897119523770,272924889649501456039345207226292724701958069826394666065364884730563060645445447255033377434022381035197314402092068949374666716832789631876505734281711588716894980500465,
267453307137711143591437353525135869301671369263059977809120048065690357915342472737145246129638728916976207243670697375122014150281587108822067568891967658881,6782189569,70956253856103532300435386972310259144546324221252364708611469525195216663355260144944486141532931940610632828849847913293344663659270644056094669571216696512,40405672498810123929192942094679117052067671796567401892027644345296014933148005654427325370524545048858062952883766654062007015894445392310255754488911425623] _ (by decide +kernel)
  have w194 : Nat.Prime (repunit 194 - 10^26) :=
    certify (certify (certify (certify p384 [
229275330810162490632203488957298102789216249053154908273064826994296573014308126275607824090979726752,54584408883428729843880692781258835213332387583962375753167381793529417451904733893290783811679937380,233095115617486450843893510635436167579448902401968435030963928308154423744220090037104820176178723404,
84332743774979116194312156084276088147429431636613169160893062088447728129367376581184469522146653969,3456437868559866678719425827881852266715043744565350486991688281489915103671346993764004911237976808,15176936408201120755670267469798220465165923335033458295889532102282993197839309542427340459789140571,42118314915406170831197982825653449318564772703938250722815758676720952896769501332069903939634995453,
173380472669780564362755758869976434781312507036092452128604907398663099957594399650953,0,79297230280209295132108090911439116634345753905045161389199675080512204740904186679182,75717006881534410473412588512743366207625459228915367142909702547682941747186433998231,
1111413286344747207453562556858823299880208302213712575076477271577302029156820760739,4696555911118848001,246678865033025480580391557662250136972006517366358368057314072103191586183115905130,638310767281553106059890461084405172183485635768191706887863738424292777862089517563,
974544376001581145109766509235721613582260168119194644777561432235299770021537,0,851572288806662820583246522671817511322704200109562195494991420994533330848774,946106248697302254249013831197179515878677668440364914266393333255778621132229,
1588956598078049331834174187727639749140287128065345082907111470896817,0,1064808897350184053159446138985612746098311529709847529596651325776521,457589029409059775127433254209845280699591129239283689889306068198070,
766213156570357842188977780221580541260154229184267176481741,413555358216656057400388038426624000,114149760403223985705397079089449852291750437163645984226028,533138791330945998703648558407266629413534017108045639395321,
3516658894398124858014135148188755765223053646291173591,500817523557129438601198451879555388228629661555221248,164072272303411116572605277202599496405395391361909133,1299896344800942856729665729607566373583118993502128488,
349325409198184648655422185813622905915747156164693,197026865476045052765475184971270288564261683388565,284592557185938342923178811829769641571138844641529,16026340006691076724554545274650322247404114276110,
91160075469254866559348164584038586016769019097,0,43866714096948408539912873597609344111348998261,11100347860974201856022956957469241327649316836,
47905251225541994003451348728698438921,0,27467836851715013523357602135890361737,30920290408668106509473991690707883354,
2638900501470653602210919110489,0,1271778154911388281627791807113,1074141550250399948331537630433] 337330975099916464777248624337104352589717726546453490197819728699199049187928900298207546757510391273 (by decide +kernel)) [
2,7828483985499660114065164905008443854976797330351002242785161302577179567796669889386403674556416899888278700250364825360690,7815063064191085913096238812467672023068457009442836611708045954979110038937614483537235346345271239774639811417073859895071,
1611066521589628815393407223748082641503512943578722220499381449279471316085760719410593380460373048922403065731002857,0,696780600405047970344505006719467101535604702068502147374469257025633088065474553076704426476473424997129499349571971,1124223027651526155112043357006156276640579683183135828922271085679563820377084591574059916584108313016798523451887046,
8755762789693431759758265293293880575818713310239746102566691803402459983443495505519334628631024986661179,0,7732492659372436597691743745974644936150034801529953895168137940223598106760680889132259390778630780250579,5368079417640952813089750548282520947906460096764270978558524671463494065369927101009566171832387690327458,
104235271305874187616169824920165244950222777502854122438052494193351861471585324084529368187321563845351,55368143850464920119529581335337182948252310056106161723304824507413242734224334878461730087518782347211,79320006398032296864187190295266304026192105001763936443254841145509273013064334824373880095329494837489,42531500064259539199758959056235028176828328205435646526785661290787326783720293097792641632988202482942] 17580196321431224898637537849808192500317275760246666520977884547314294093585770448256146737254510432942479333110264649909549 (by decide +kernel)) [
0,205420639532594523588674320522330813270025174274078378526645858399491649794050097663862669487710037536393709598851211703345782864583842363006660525186367,682800965401383287358967185003280634382084142181491589502279969821177027884979870185596561117636440319441749314916950571270801979758715035144218853080671,
20253284461269854435227035727734395462830850726356733241024612901191267026232809576998369540078147553939369102693971081959852249384777945371059610590063,0,6050077386540358733657624224086177161549331538620940765909063043679566534539928350209128574913908457810577483031063404740072599238597424400592810945639,19770330297453953944904339732374525769007382333669545442820614239290884477300214982476243224663250177005421767045487290206254805588661477167187944817493,
71348250573483572064497829467052562558598897294192229381375874780966919199762751704330657743575752191738646549535753719718798471019253046411,0,22050495450126246178927788303568020813895837124958926225955596917381740278817510392822213172752153170841313610616702949739248024494051656720,326416340576069896824766751678571807540925786648521536889748065414474670282602255194923926234460653929477227026843581061229123762937566919,
23037859403772545064416477063949810319211784725280022402769090985136229817022432367831379084649890291245118820905251667370882130790928363,4705719681025,7459035008998154907294453848261222684392085959462227405953896011046162823607982065667320715601071710983798954269335071017331053783187844,19643519101486892568131586695487833953693038768295761687803498195668649793527348010709750904720363207261496617738784068554465888596869820,
225992087617077967298893252606407729168948555785013119380515111536439637081003610143275416574964234991888690544593263856648104936523,130003423964114190336001,191780861946935091689071418090588024596703227435641931090687761462652290978542228525825928126995955185756086624591725510631707447470,222366105337738709490040047765260907553694952487198722467396279718510686176480343008172893306663203558458417452777250169488412361032] 1154437214292381702807941036480860541381358491402333794738402935367902220495202206417807414252626051101850112677292760494678911097421175383351871901725721 (by decide +kernel)) [
130003423964114190336001,2495660658142228869180256251223907562814606460879181995041378182662133966816038795799659789670857198963168338525666261134729617185791020350621625688280342194730095345392420689045636707559547804,741719780032634771612161252704503486811070308186390291010423792838742220812671013779537965213620500116567360565415452930098069484210585506738879267491987518959888966963770635521218884806302403,
38778853890973252285528701199236056578347826929975084586375049685406547809479490833648411521197477372937884277899328931610542032302672504527740164322136790709241704648492317948585684615159,0,7097461357596081062420031310295160166168878212754401845991091495434317618923370014564310148331170603177044069799702835256260577226718833673393673429290568494985746173787665224404307273949,15846086054236572987820713776156764713730701229487340517240244792703599642942897816175571059908909388384795615598524568518449752453370055223129277979244279556174431491143599045579049651779,
119687820651152013226940435800111285735641441141898409217206943473476999411973737140890159016030329901151502323115388441601965447513890680790847929775021698752946740096302588947025832783,0,66690974952403059869571577235493237644476655278305474600135608082599997632563874812050328642319473386449752455656858501671631246477766578921009991428441698964386963504835813839280421336,32661359168436305898927513911828009805462618889111739696538515930930811128805357414173294962596877885731811127936791925887017316666370273569912876136053752398428018686957179281779489853,
163507951709224061785437753825288641715357160029915859586348283433711747830565214673347211769889113041202884892325514311712519085742123781607146371449793580323966765166654316110577417,2,59133022367367853928589536882920490630812536728764876587836747342555088903406033578881545177506192688621168839574881620557209108427425040434621990206918162570784043726478677757810646,108250861822175766691354901256381189114196202647362861965664675313875756071238133049985769093821919911239626306780586937066235505963408305653599747595726999573046654711504487028882049,
647378085943714870995968261317806692926253863372110330232558746105197583607427729644632338934877122039948662472667231550981536469569270989535668082990338255435543116141152157,6782189569,207808037462609407007754018390643843378077312057217318803056308298492353848387831063718306080994526161563563120544512419394367235440689536072718122606428672707707173177415170,189152876375629619128247615157247394103113574926508876399484088345108126556438194506721590440793794719916154630797705298551430520195417603059870265903957550081315371755353988,
215792695314571623665322753772602230975417954457370110077519582035065861202475909881543873014187147770822276261406220109648120985698910929075398631812823181272385579425852457,0,157830794980154608137301619671785112435107358419278984438654414515895374769090812372832038366843737198664268143286471029921221067075585891691912051592015972750052044451749860,24829105489467303966936973897958664949598079766867625454834133154520729720942164763721603276318127909266340219567041961543335297215899014785252116389801719886801121600398255,
10275842634027220174539178751076296713115140688446195717977122954050755295355995708644958169570857890198025775905744256250850375339760981946508073686876284585763673811826063,141103530343608746977166524366884564046591528459198936253533471060232236803474009388728885179943376133132497619613705600698870461808695487730008669699731501836101501314880,5222490405684318415533432121156890092490410018469946981343619485191641347568800977477031633585782362489281989291298383438889334776499788287982905303456461584284768742320906,4213095031047685195293982319165808130476331586792412457509425170054664977379851170780146446486615768533678435902541930793856284770734444618135295096137150746588287754810917] _ (by decide +kernel)
  have w195 : Nat.Prime (repunit 195 - 10^151) :=
    certify (certify (certify (certify p363 [
5538201521656123584202694418192101456665021735863860241892027643463511890183847937378069410719911041445,316068602630697356033126604349077134694533903247286254033413574422992201404397058400582454678632867546,8646247468523133759809781282759405316234155021369548525773470595590194176190506910141888787170771395372,
20285943865315094789095348805186172755133399898820315135735923429978359424092426948820995221,7962546863215374007640596026042779952658925199856585959964709696186373001214565109970506996,16838998361237805689714541792011317216569909923389389105801169332191178868056090052961876628,236197552817527815123464560856313432519154170598233033103894013115161220125716011524443386,
10142971932657547394547674402593086377566699945380441170035916518199503166791290737592973961,301056001,1899319127956196364676754172035559692062818681078517598210236385369499560117183917830947871,9174057523202569674476242314553356221160127618978910778818508204012501030954935147997106563,
767639380694663537207112952246641856347439726960439419504340881999502727994817,301056001,205902231430582193586701042350646615612673134969319476597834201820133369896007,501000570971346189418132847794977687574981443217062558148889139497805106881116,
39422613284658694939831407849704112811691338991458859823978279956627,301056001,38937571768049076566113740332275668884227113778902919959090192883002,8152866867160608940880977815088052879065404766120639292648350360058,
10679521980739707625952392476907176248483888117978002753,2,2548424405587979493254375395160282095567911393183552497,5804652757211992075651750836346795016675467194084665009,
29704601717836452565391968326766315944059635709,6782189568,9500821722716902788996360513781443548507500568,12528661252643797033907295739000559169340590885,
16366171745364436675147067169665158484332349,15818265382714683657023173085476988331754342,2711678569088049179685722343337709467526263,1231753697471394075964664572518897711270479,
1636617174536443667515255026113368659616993,0,1430598979031034943109756363088864559253112,290743891565751324826113325026675529354278,
214855201970624467415368620965913799,0,84889214151403527181486157827786002,85806975120187804801815866066428221,
46390821915549955872631231,0,10747463766605947174261145,3832121322073172066494478] 11955284201673655791219628810551486607362445297757470659660992750987318146659436384009757175890679585869 (by decide +kernel)) [
103335751,259136851765475123662628193987093175983842113798693027276892698538535069718863804441992187791716546243689149765174114451030864710543407,154548771577277154017661614980095273402558916853379282977746502917928328805914114364862011603466525815434453269052527479877712500425109,
8703900687675527814290176762733945232224783295372346708830804336957504550251986884315179579992457139356702003970199674632319309333,2,8179001804333609180432583434990616943210890690526948642572260491186229754562996832466704876482046714777214395589457023414330061832,1275699938245210558762533910550526074186257721497511898124658893952654917429941414090331423434458077768357910610015832085344680476,
2487566284796973523199838751749939252589946031798702773828571653580553419653679094971806746181364393751263855115573,413555358216656057400388038426624000,606302151900724841771864952293103183197769077303533451483826733384219758825070948411680508632596985147126597195430,923957220734020878502102411501822391150178110016801689618134706318179432681541381927668176939555858335401062421104,
523587936181219432372098242843599084948420549736624452499824505101204012490908611509534041234884861836414943989,96114600994619922647272604841808609531512949427910279422994151459006332728205168503030924447208130773936348781,232778172251344817927737925261690843242082789390586900779121585780199019032812361683899623317904042866559809778,170235337315631751395169079570172825061266356013015978346935689495476879666482253762433639593854516981255042208] 285174602131000993307403351454214981588612799889579567568132473296058328619010002215009010925861947771607932561101042416106670756945157 (by decide +kernel)) [
154108023620927947506357424328920837847037714798580402746648494971324076357683085673948355223680031500582698262059871747055042879983251406748381990774873160248725504060707,21266525607111976442827795287615699749700961641757125853927290371991294244976686324986076332128462410769974866110644104157983489208984344611640838076909987367984269710170,48158473815088906992767730846345078087450758722789500871493852996971622126120275498429576373045179725060871445566083946293251564758441521009283427052557965365455768147010,
2609775248140918049859057988099183363314601689568767244187624102629272187510029244005857040973167873390312319950918248190000386524498732873430530065751910662042373,130003423964114190336000,984051741083573418224736781355657606050969317714716277946641725683060873720834311593007230338725154204557853637824284713140804789033613361244410757450388230665223,943797297530631071899485537284411734780682126469881176054203126195275578372597736665980532247303032788967605768179588816368813268795821189782975424158536910136115,
430727058613784131021465256329292517464037248649738776066615630075799997938608556835299335664337149217617022212255608050065640581468237897628155789285737447473,198185065973692479405861658587786624526788788564935429334224903607412238490661031206366817277469438255471296513510242314842373115551676709477504899748256281619,269082259965989424336252335034702202383433325191323705314564433067097545213308813545963847805265982485086771868496560706895986369176354935790070071712115052638,360793562783557707060740639602254131909278828696230231725694085096252820538570085367428015393871868609588126249647749589672548792257346725992618152074539296830,
2481459804404762316909665080271677974496474718982851572022385823226430534596605111236824330607975001033635174268431651509221654411071545028047627,301056001,1029770500324706587018757004018411013796467240488815654589589126843156928431227215842327080614364792230883233711728106112289355093418405636113146,1810564065068898136892350815899543677357234148835360915159594585868809812994225505073988553134946212572295660321420952220335897077888839188128880,
456279363409601589291845362326743970541780479823327308109011957273692716664250140491474389954307207330671801262205525161585229144096065937,2,118109534625272422671961975467455084142113405249540605262197536751530178297732568325965675920734714714087845416705490663467936411676752893,4661488915826435897288903420916551283900799316958031633546726657265141653834550315164642583556968057341262829724440342982158228228387732] 188773692493204941548722897197386493362211164796508165666738089129451370730629823455839145964457204382459874160609784714308214682457861007957028315761547293020802134071281 (by decide +kernel)) [
64084639240237642656948009779221955895062579476959444185975709723357157701013634359345467192904571151232368378228945822457574608032602391918746035379271465090011603609861365189291410575393284407,69330531841189680584588931422232604947967278973084226553429453752230756946669082701714533245081984620636519478984914342203754545336074567676303788866720766306647217187785727279508958829553528605,58426657374793463323129752436455711814113123943838997033738787655558693003380425689376268898887120995708224283415328088901176553538605834219115149696449609537920842534202507239117644699651988934,
42136254151053077690993948728268858965406637184772362257849267832020620471511425750948107854652837762959610700625638039496034572191095296673691669105324144532163074495901741192623092887133,6782189568,34207161032107981494348291795366245254586805436964187354098484268380377056569883505158873223327097565429710249976796420960066813632466972974221305759202855945417749628522096764890666269052,39208997373917563787687385756937686002264280450737468828752099430828977986098415511773591148618101783125391553926239017443469516270385009301318591864201740658472516980867156261555335497408,
265007887742472186735810998290999112989978850218694102250624325987551072147870602207220804117256131845553008655100518593165345056759840832048622267985739288201999152069220754261670258957,247459804194623644003670543699412927836751498811441077967703872071484935436238286717945510066453234647138226599493058244644371812485067388320285556350395409878550448082884882026570353420,151346275776427566506432781801013345287809845307895540855440064142412564608720222518998376703929906414804453705605999498237639322167963076207337045201195163527313134812714137870101024222,198307617699914460416899218637059443171942961317292147254029457962960424547906495328716786464650133464909300173165054683149443033669405252837368157098332072325125921185937508268920688553,
854864154007974795921970962229029396741867258769980975002013954798551845638292265184583239087204928389393770950288695454612952576902514289404937471462228682929845349449947154320682653,310457936874654898526967781527600489171578294806505845385486041443965565797707330635002785434839916096826976818289653967045748975996773940538124829111140541365426242212911866703875202,76940885669943082442385031536469023576776898010923726360499208241947595316945092962657943161830899512814733184900650750236224160652645099213035625300206252766393067639257678537985550,483114522804979205176498774238695850846641720120678988114262034095448858365080288827107250328069239159287876678710358829579591348843602533890280726240826217014115737334175320752809907,
29517770588307544488172748255551583051064095119988293739926589371863949643945038679071276513849703633902199706652258980724308730866717909477154352021050981129656892094099195018171,103335751,26255223750460369543623848277208722814667426997792448869415329957597193131781433734207682244405055708992619201427577370612153044322375997506905130545171696828465443052272092897690,20724951199730644277042058258733884797638689519194197871697047827800262419288851228877527523098224559162581923959566450293815216836856618297504049665404488713491006411410667345665,
127231769777187691759365294204963720047690065172363335085890471430448058810107925340824467405102806516829833616280272855388558103868040562551688356330992931310217857610626949119,4705719681025,26884259400061343191706416416832092349625796143009689639228423217453407323418869953766859800966897470236094066410347851064095811516187240700102218377964159019803697495426104153,97781602032225378840674266595457256689537862330343821389227992871539852735769709084629309640083241277812109654618522943057157948247149958301144041308496093920175592804991886188] _ (by decide +kernel)
  exact cs w119 (cs w122 (cs w124 (cs w127 (cs w129 (cs w131 (cs w132 (cs w133 (cs w134 (cs w136 (cs w137 (cs w140 (cs w142 (cs w143 (cs w144 (cs w145 (cs w146 (cs w148 (cs w149 (cs w150 (cs w151 (cs w152 (cs w153 (cs w154 (cs w155 (cs w156 (cs w157 (cs w158 (cs w159 (cs w160 (cs w161 (cs w162 (cs w163 (cs w164 (cs w165 (cs w166 (cs w167 (cs w168 (cs w169 (cs w170 (cs w171 (cs w172 (cs w173 (cs w174 (cs w175 (cs w176 (cs w177 (cs w178 (cs w179 (cs w180 (cs w181 (cs w182 (cs w183 (cs w184 (cs w185 (cs w186 (cs w187 (cs w188 (cs w189 (cs w190 (cs w191 (cs w192 (cs w193 (cs w194 (cs w195 (z)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
