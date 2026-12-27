import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
-- Credit: @ddanila
-- Adapted from @Kay0k1, proofs/OeisA231577.conjecture.R1.H1.R1.H2.lean (35495da33836).
-- Uses pos_of from @PieLord757 and the interval reduced by @John-A-McMahon and @walterreade.
-- The original license and credits appear below. This version replaces the
-- data and certificate format and the whole range proof. Changes Dec 26 2026.
-- Every input has a positive x smaller than n. Check the prime sum with
-- a common lcm for small values, Lucas certificates or PARI prime certificates.
-- Each point for a large certificate has equal coordinates. The verifier
-- computes the inverse hint from the denominator product, then checks the
-- replay. No primality assumption is needed to validate a hint.

/-!
Primality certificates for A231577. The Lucas checker is adapted from @ehsanmok.
The elliptic curve replay is adapted from the A072849 proof in this repository
and Kim Morrison's Apache-2.0 licensed hex-ecpp and hex-ecpp-theory.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
The upstream license appears at the end of this file.
-/

namespace Hex.ECPP

def bitLength (n : ℕ) := n.log2 + 1
theorem lt_two_pow_bitLength (n : ℕ) : n < 2 ^ bitLength n := by
  simpa [bitLength, Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)


/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving Repr, BEq, DecidableEq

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
  let u := (inverses.head?).getD ((Nat.gcdA d n % (n : ℤ)).toNat)
  let rest := inverses.tail
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- Partial affine addition with explicit inverse witnesses. -/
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

theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, True ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  unfold addWithInverse at h
  dsimp only at h
  generalize _val : ws.head?.getD ((Nat.gcdA d n % (n : ℤ)).toNat) = u at h
  split at h
  · contradiction
  · rename_i hguard
    simp only [Bool.not_eq_true'] at hguard
    have hvalid : (u < n && d * u % n == 1) = true := by
      cases hb : (u < n && d * u % n == 1) <;> simp_all
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨u, trivial, hvalid.1, hvalid.2, h.1.symm⟩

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
  replayBits n a b q Q (bitLength q) .infinity inverses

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
  exact replayBits_facts Q (bitLength q) .infinity S ws rest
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
  have hrep := replayBits_rep hp hn Q V hQ (bitLength q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ bitLength q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ bitLength q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (lt_two_pow_bitLength q)] using hrep


end Hex.ECPP

namespace Hex.ECPP.Hints
-- Fractions modulo n provide addition and multiplication without modular inverses.
structure Frac where
  num : Nat
  den : Nat

def Frac.lit (k : Nat) : Frac := ⟨k,1⟩
def Frac.plus (n : Nat) (a b : Frac) : Frac :=
  ⟨(a.num*b.den+b.num*a.den)%n, a.den*b.den%n⟩
def Frac.minus (n : Nat) (a b : Frac) : Frac :=
  ⟨modSub n (a.num*b.den) (b.num*a.den), a.den*b.den%n⟩
def Frac.times (n : Nat) (a b : Frac) : Frac :=
  ⟨a.num*b.num%n, a.den*b.den%n⟩
def Frac.recip (a : Frac) : Frac := ⟨a.den,a.num⟩

abbrev FPoint := Option (Frac × Frac)

-- Each division records its denominator and preceding product for one batch inversion.
structure Trail where
  prod : Nat
  steps : List (Nat × Nat)

def Trail.record (n : Nat) (t : Trail) (d : Frac) : Trail :=
  ⟨t.prod*d.num%n,(t.prod*d.den%n,d.num)::t.steps⟩

def add (n a : Nat) (left right : FPoint) (t : Trail) : FPoint × Trail :=
  match left,right with
  | none,Q => (Q,t)
  | P,none => (P,t)
  | some (x,y), some (u,v) =>
    let dx := u.minus n x
    if dx.num == 0 && (y.plus n v).num == 0 then (none,t)
    else
      let d := if dx.num == 0 then (Frac.lit 2).times n y else dx
      let top := if dx.num == 0 then
        (((Frac.lit 3).times n x).times n x).plus n (Frac.lit a)
        else v.minus n y
      let s := top.times n d.recip
      let X := ((s.times n s).minus n x).minus n u
      let Y := (s.times n (x.minus n X)).minus n y
      (some (X,Y), t.record n d)

def loop (n a q : Nat) (Q : FPoint) : Nat → FPoint → Trail → Trail
  | 0,_,t => t
  | k+1,R,t =>
    let (D,t) := add n a R R t
    let (S,t) := if q.testBit k then add n a D Q t else (D,t)
    loop n a q Q k S t

def denominators (n a q x y : Nat) : Trail :=
  loop n a q (some (.lit x,.lit y)) (bitLength q) none ⟨1,[]⟩

def recover (n inv : Nat) (steps : List (Nat × Nat)) : List Nat :=
  (steps.foldl (fun (acc : Nat × List Nat) (pair : Nat × Nat) =>
    ((acc.1 * pair.2)%n, ((acc.1 * pair.1)%n)::acc.2)) (inv,[])).2

def batch (n a q x y inv : Nat) : List Nat :=
  recover n inv (denominators n a q x y).steps

end Hex.ECPP.Hints
namespace Hex.ECPP

private def pointCode (p a b : ℕ) [Fact p.Prime] :
    (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_inj (p a b : ℕ) [Fact p.Prime] :
    Function.Injective (pointCode p a b) := by
  rintro ( _ | ⟨x,y,hy⟩) ( _ | ⟨X,Y,hY⟩) h
  · rfl
  · contradiction
  · contradiction
  · have hh : x = X ∧ (y.val ≤ (-y).val ↔ Y.val ≤ (-Y).val) := by
      simpa [pointCode] using h
    obtain ⟨rfl, hh⟩ := hh
    have ey := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
    have eY := (WeierstrassCurve.Affine.equation_iff ..).mp hY.1
    simp [shortCurve] at ey eY
    have e : y^2 = Y^2 := by rw [ey,eY]
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp e
    · subst Y; rfl
    · have vv : y.val = Y.val := by
        have hh' := hh
        rw [h,neg_neg] at hh'
        rw [h]
        omega
      have he := ZMod.val_injective p vv
      subst Y; rfl

theorem elementary_prime_step {n a b x y dinv q : ℕ} (witnesses : List Nat)
    (hq : q.Prime) (h3 : 3 < n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (hc : onCurve n a b x y = true)
    (hd : ((4*a*a*a + 27*b*b) * dinv) % n = 1)
    (hs : 2 * n.sqrt + 1 < q)
    (hr : replayDone n a b q (.affine x y) witnesses = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have dvd : p ∣ n := Nat.minFac_dvd n
  have small : p ≤ n.sqrt := (Nat.le_sqrt).mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp)
  letI : Fact p.Prime := ⟨prime⟩
  have hp3 : 3 < p := prime_divisor_gt_three prime dvd hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic prime hp3 dvd hd
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep prime hp3 dvd hd hc
  have hz : q • P = 0 := replay_zero dvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  classical
  letI := Fintype.ofInjective (pointCode p a b) (pointCode_inj p a b)
  have ho := prime_order_le_card hq hP0 hz
  have hb := Fintype.card_le_of_injective (pointCode p a b) (pointCode_inj p a b)
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hb
  omega

end Hex.ECPP

namespace Pratt

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2+1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2+1) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

end Pratt
namespace TriangularPrimeCheck
private def inv (x n : Nat) : Nat := (Nat.gcdA x n % (n : Int)).toNat

private structure Jac where
  x : Nat
  y : Nat
  z : Nat

private def jsub (n a b : Nat) : Nat := if b ≤ a then a-b else a+n-b

private def jdouble (n a : Nat) (P : Jac) (h : Hex.ECPP.Hints.Trail) : Jac × Hex.ECPP.Hints.Trail :=
  if P.z = 0 ∨ P.y = 0 then (⟨0,1,0⟩,h) else
  let z2 := P.z*P.z%n
  let z3 := z2*P.z%n
  let A := P.x*P.x%n
  let B := P.y*P.y%n
  let C := B*B%n
  let D := 4*P.x*B%n
  let E := (3*A+a*z2*z2)%n
  let X := jsub n (E*E%n) (2*D%n)
  let Y := jsub n (E*jsub n D X%n) (8*C%n)
  let Z := 2*P.y*P.z%n
  (⟨X,Y,Z⟩,h.record n ⟨2*P.y%n,z3⟩)

private def jmixed (n a x y : Nat) (P : Jac) (h : Hex.ECPP.Hints.Trail) : Jac × Hex.ECPP.Hints.Trail :=
  if P.z = 0 then (⟨x,y,1⟩,h) else
  let z2 := P.z*P.z%n
  let z3 := z2*P.z%n
  let U := x*z2%n
  let S := y*z3%n
  let dx := jsub n U P.x
  if dx = 0 then
    if (P.y+S)%n=0 then (⟨0,1,0⟩,h) else jdouble n a P h
  else
    let dy := jsub n S P.y
    let dx2 := dx*dx%n
    let dx3 := dx2*dx%n
    let V := P.x*dx2%n
    let X := jsub n (jsub n (dy*dy%n) dx3) (2*V%n)
    let Y := jsub n (dy*jsub n V X%n) (P.y*dx3%n)
    (⟨X,Y,P.z*dx%n⟩,h.record n ⟨dx,z2⟩)

private def jloop (n a q x y : Nat) : Nat → Jac → Hex.ECPP.Hints.Trail → Hex.ECPP.Hints.Trail
  | 0,_,t => t
  | k+1,P,h =>
    let (D,h) := jdouble n a P h
    let (S,h) := if q.testBit k then jmixed n a x y D h else (D,h)
    jloop n a q x y k S h

private def jhints (n a q x y hint : Nat) : List Nat :=
  let h := jloop n a q x y (q.log2+1) ⟨0,1,0⟩ ⟨1,[]⟩
  Hex.ECPP.Hints.recover n hint h.steps

private def ecCheck (n a x y q hint : Nat) : Bool :=
  let b := Hex.ECPP.modSub n (y*y) (x*x*x+a*x)
  let D := 4*a*a*a+27*b*b
  decide (3 < n ∧ (n%6=1 ∨ n%6=5) ∧ D.Coprime n ∧ 2*n.sqrt+1<q) &&
    Hex.ECPP.onCurve n a b x y &&
    Hex.ECPP.replayDone n a b q (.affine x y) (jhints n a q x y hint)

private lemma ec_sound {n a x y q hint : Nat} (hq : q.Prime) (h : ecCheck n a x y q hint = true) : n.Prime := by
  simp only [ecCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime h.1.1.2.2.1 (by have := h.1.1.1; omega)
  exact Hex.ECPP.elementary_prime_step _ hq h.1.1.1 h.1.1.2.1 h.1.2 hu h.1.1.2.2.2 h.2


def calculated (n a z q : ℕ) : Bool :=
  let h := jloop n a q z z (q.log2+1) ⟨0,1,0⟩ ⟨1,[]⟩
  let hint := Pratt.pmf (n.log2+1) h.prod (n-2) n
  let b := Hex.ECPP.modSub n (z*z) (z*z*z+a*z)
  let D := 4*a*a*a+27*b*b
  decide (3 < n ∧ (n%6=1 ∨ n%6=5) ∧ D.Coprime n ∧ 2*n.sqrt+1<q) &&
    Hex.ECPP.onCurve n a b z z &&
    Hex.ECPP.replayDone n a b q (.affine z z) (Hex.ECPP.Hints.recover n hint h.steps)

theorem calculated_sound {n a z q : ℕ} (hq : q.Prime) (h : calculated n a z q = true) : n.Prime := by
  let t := jloop n a q z z (q.log2+1) ⟨0,1,0⟩ ⟨1,[]⟩
  exact ec_sound (n:=n) (a:=a) (x:=z) (y:=z) (hint:=Pratt.pmf (n.log2+1) t.prod (n-2) n) hq h
private def lcmTree : Nat → Nat → Nat
  | 0, s => s
  | d+1, s => Nat.lcm (lcmTree d s) (lcmTree d (s+2^d))

private theorem lcmTree_dvd (d s n : Nat) (hl : s ≤ n) (hh : n < s+2^d) :
    n ∣ lcmTree d s := by
  induction d generalizing s with
  | zero =>
    have he : n=s := by simp only [pow_zero] at hh; omega
    subst n
    exact dvd_rfl
  | succ d ih =>
    rw [lcmTree]
    by_cases h : n<s+2^d
    · exact (ih s hl h).trans (Nat.dvd_lcm_left ..)
    · apply (ih (s+2^d) (by omega) ?_).trans (Nat.dvd_lcm_right ..)
      rw [pow_succ] at hh
      omega

private def common : Nat := 0xc7f27f06ed0cfd4c79f44b49c2506324dc87c70780fe4c83b963a63c821da4030bd2920379157c513e204047e62df9bc2d5e11ef42206518b4f68da961b6c59cc270bd460d7b8e3102afe3c0042090a3af39ea7fed1cb4f72b4aec62dc461816fc82ef74823847ac02bf616ab74d92681370869930dc1e7c65599333cbcfe447f7e5b5fb8907c2896f547adc0ce4870c34ab57a3edb722deb087ce981a1057cb0e0aa579cd3e4f8a0379555d99012f87a218a6d3554c5d9e900764ec6f3a756f01f1fb11e67152d41be2a808b57b504ffe925fd3a5ff1594eb97a5d9bc70e9c4a840cfba8bcd929496180d31b0cab3832e09b8aaae0535720f7822e33dfc317863a4cdd475ac2637407fd106c61e911568aa2ce4585536fd3a832ace2af85c60ab8bee97b98ec81ba7234a380072fa2b0e30e747d958d5c857a0cc0df5a709bf82a8212346d9df3aa665971303d6827b175bf28cd04ca8ba8b7c6b568f129e962afe2c0c3981268c8e793657e41cdcd7e6d4b23c57be5b3fb9ce136fedaea32ac595e638d11be39a4867576bcc6adafe374dbd053614aa25594fd33a11aa9b8b12e955b6dfbafe45e8f0d694df13b4beffb5551aba1e74279fea99ad40e19a9e575e4e6c12286c15ccfa4b9eee0d9121bb916b0877e610afa372c09a910faf3167b98757f0c5a453b19085b43804e99e8c6c43484cac8f29ecca3de2179cd9748483ac87c0b05c904242abd6eebc62059397ecec02f6edeade6051b2d4ff878dabf29db0751b814b3754d74b57d083c68668265eea1ddd37136ca2f9c88f72902b391647b8e7712b5e29252dfe01e308caac15769c102c32e34ef80baef7425d91d0fe6c2ac5308a9b9df94bf6ef758817e2e504c82c43006e20ebe99491131f431735c41286dc4a2892ee31a71c7204eea8b6e0cce41464fb7dccc027a089162b5af10367d4e9dea32ebbeade16d0c69b548727f242b01ad8d4f9828f1a2738deac535aeca234b5ac88eefa27f8e6b29e77dccccabab5b4055b5b2ef30d7063881fbd328cd8069c23ca5edc0f636f2aaf11d55e6e8e355d72f8b13516c7ac9b5de6496502253d2d48f980b7c0980b1b4c861a1f4046d0baf5fd2b74d74269efa80848c3a7bd600645a5b0fdbee3fd049626d06853ff0f80e12b3147f8f2f88f1487c49dab5ced0d622526f16b9c25f0645ee09c53c45b2925e9481d0bfe4e7297d0092e0d268b787c475cdf9e495911cc029378c7aa789231d9024ca1789b4b5facef6373696b6352a30d7eaa70f0b1f149d40726be8f5c73aa3157c6c313833b351701decd581a91971697c9ee27311f5fc59bd28fb458858c612e4b9d51e09b7599e4964528894e2cef273e5916d75de759d82c3af31b9c42195eecba0480f5571ad4ce0334b8008bb03d5005871864c3ce3a2f385be96d554a84550b9ef4d39ea61fd77298d44976bc4a634c38b0f6b30e2f945b047d9b16d5e3acbbde12f47350ecbfe943fe6d2ad2e32dc4f302386434eaed22868d23aeddbb709df240ec3137ce0339376b062705c711cc630520d6eeb6a3786e5bf47169ca9a18cfbbbe0de35ee3e036a1607dd63869c9a90d4f1c7faff25439925c8a57843084c9c59af46b2a7716ea37e34a808ce059f76d2c556b7db86e7b3f51e070aec46012c33c300d909802b16ddf14cd411b27357328d8291d416851a7c03823748e84a6c6260c05d5ac10742a72332fe90b1cfe68aec25b1852168372fbe01228009d530dc4a3d7bf57600e99c962d093b5f3727c8b100eb56be7680aa44d314e6d3c7cff3fee142c389570c5c4acaecacf643e67cdd9d1c2b5d3ce489e3659ada4c1e73c9eb2bbfbe59b35af5c523d914457aa07a70b9fa440f17f8d7b88cc86e1950d4a301251c8f4a761d4d9b03ca2a9d744311b2269b67f099f54cf47725cbf539a0a2265caaf8c699fa17eb1d69b1354edd4542adc67ed9347d28651686f23ea71d38a926ff4494b5ef86efde2153b694fc25cceb36a6a824ec9d22ce9a76e47e247377428fd1e5d82c86ae2d2d0411c452099bd8610570bf2eebc0f3469dd968b850fa18e06c94af9bc98d967919944326fec6a4519066b11d731350b52dab663f18265986d8b4570db00a31b8b21104936952cdd5b4b7ce75147ed77f9d9595baa188c3a14e826e56fb780fc27a9b42de704b871125a4814266edf038f74ad04276020dd61fb4030e9bbebfff022ff436cc4803c9b442bcbc8c42f99160fe52f02edfcec10da7b55ba4b812cbff39ed6130f3bd905f360d3852ce10c70396bd638563ee3b07de266a83750436c8ac4fc6ca536d00a15ee843b07acb6c6e0a67a90ec7ce0cb47ee1132127807bd5fc01bd3fd04b81adc5e5d24eee95a481fb21afc77859b2744639e02fd110991e4962c57c885ba9553cab26ebec3792173df53a0169bd68e868d32c3c8b39a38af4c101bf702cbdcd778597aa4cf65c9b38ff46f3c7085745200812377881df84515ddf98967e3090b44d3d1d032fd567d693c759ca589709ceb7322124f6484d97f63134e434af40879582428e25993ffe5f18c694f2c23b5073631f2b22b0857eda52b78e7aad614f6055b86e15c998da10ae40fbd8835257cd86e990181044078cc1cf70e82b12278304c1475b73d6e820a7a669465979b0b86d9de3405d70e072b8e7d72cd31481bec3ba47b3cf60b9040ffcdb1f8e54c9601e184c9d82c7c97e238ea63857b588b8e7ca0b886909bd1caeebd33cd89c107b2e6b6c875b53991fc6df966608ec20f26f99b638fe5c22b748e60951cbc5d74e452e79324d1f2f7503f9e0bcdc3af35ac1b699b67d3abfb1b79006a8b11e1314c8a791167cad4563fdbdab4681c8402510b4676db6d58d2dd76115108a8d61cec800c0782dba3874eeb99e01faa62d3d846ab0092a4311d09b1ae869d1951c727d6197a9d91ef007d87d8f44c5a74e6d59edc6de10be05ee75cd43dfe0bfdf00fe49cd689d542bc6f07c4aa65de9d22d1ebd5f25292f72eff7e94583b3c6f0f44e44193c06c617fb4fa06e191175271d7c769afc20653a80ce5c5dff166d445c9d773bff531f92ff9211bde6aeeca4c118c87fe2f67220728f8f955ad30c11f8528ef880b513ddd63ab0824b6147cc9e71b480df8cf8ef8f0f0b9137c7aa5c53600ac3155bbe09c2467244a301c2cefc5cc479348c79213e6990f4b44011b1d9a3b05f985e2e77d4d62d57a8e4e74ddc908a0b994ed83b30afbc71177251e4a7f9b92717784e58f70b24519dfcee315bee8e1b6166ab5960d1db0443f9c4c714c5ad26bb8164e7ba1b1eca0b91cd13316d052534edd8f0305179e31d8006be15bf150e25f2758f8dfe468cc026def434f46ba01af70845c04edbb184949f636569831c0cf61c43b1e050603e36c9e8c9f9cb08b92eb6eeafdbc3d2362ed6e3a22450702c1dec0432d8c6caaa051600172af172769459153e01d53d2341807cec5609f69a9a9411f2866e7a9f2d31a2526dca6083f5048ed69926929435f94f003b4c33af1e521cfe6cb538ab90d3674b9ee55cd9763c9ab627211b5aa848be04670c8c8643a7fe9a0fcb1a41cd376e5f3894bf7450e19a6290338189b30404d4f009a3a929291b0a22eea9976905f34e26a6286a17e062f9477806125ce3b5474845dabc18799fbf8ccf05504dbfd90f8a6f757c9e96af4eeef0df7156b2b63f5fc51744445b0c25942e9abf606673de75be44a36d0ef199d437ea72a76a6bc39208c6608e681ecbfafe9a47b4bb8b5fd60326b68601be181e5a4c67b56ed5c5256ffea28cda663cfa369972f327f077bf229037a64c66dda186cdaa755e3637f2a14eda744e05365ea7e115d690293f83da44964a628ecf1d706e5eea9681cd5eaacc9cee346a946c8aeab065b1cdb7e2ad1c46825d122e23be9278c62eeb9fb9a3342907b809a1bbc199df876db72540b21050e869202a64c3b11019c43842334a1c14e23881081978a6925c8a16ad600a82957b93665cd0bfca10f94e1ece8c2877fe096e01990dc230f205dcab7a9ca6db83549aefbd931f099fc76750aaf286f08fab063eaca6db4f153ca78a5fb6b615d70cf984823f439479d5fa376802a0e1e5b301f7d5ee5425fecf8170e973414f696743183db260ea93f7920b577e810bdc9374bbb5e30f61c84f1d3b13b0d164c5a302ed1a236feb976d7d2db9fafa8db2d5f83c62d7d3031b85a309f063cf38231f9254a061f130b8d70ad7026d46abf89ccfc57a10e663c1c2ae438919d8f63b186bd1ec2cf0252d594636e4053f933cf1c628ab2f64bcb51270de91fed2295f2fbca32cf50648fa80a35e1f3f86306939627d12e6aff80a9228214e8a91ecd07155602b393b2eb6841adab4ef4e1206eb0848c56cb2c59088f45965cb1b5740e98ff865b8632519c067ac6f19be713df73bb6c0e4883850bc679864909a940fe94dfabd301d811468e81edef7eec164b055c35f1055de1444ea5287f7668c7a77a60a2da07dacb68b8217af3c54d63c830a8ab7ff36d75c3783c03d4ed209fdfd98fee65c591d62b2a5df67737e818e691edf35a017bf4235e264da129cd42b8eb4db9d82b748b81aa84f77cc624ad62bc9178d7a8252ad9dc788f065524ed5aed86f47e32f569aec3da8175d4c8e2f58221538e393ef037a8889b05a99b94a08d90276ce26aa7974ce840e4fde39bcfa7fc471b9c36bbbaf970605250102ee18f31f8522dc131968d9cb46cc27c35c09bf1a61fd21f07382f354e09f3ba99e5ccc6f0a2fa7a0509bd3999667c1dfe9d1eb48a7702f71174e513d56794c503fee670ce48857c4c57115f44cde7bc33cd0d33ec713e16aeeae51f8b152430a59fe68d6f1535499904a918ef7b954302c3e2a84e3e7020be89b8762af644e78baaab62e9e6d4657658c50161ee67392cff8006b5b7dd8c9d802468d8a49fcce8029c583a5ecc6cee3e091cfc889cd8bf81e62e6612cdbe9d27fb65a86c94aac8997957547fde13f651ae66474dc20f1dbe4a0e78f49599e83d38e2d228e24907c84272a8676655d7f5c5159398ab2a0e0049476eab7abe4a1560f0a70e35384cdffd35273e119678f60b3ff1d244a0a6682d6aa96efb88e13c9853cff1135fc8f8db9b6439847c72b116551c6333bab13465f14d77c123d68d3f343b3d4390a8f5b494123dcd8f3a795a8375332187bc3da8d5a1b3be81735687ac593ab95db75349b863b5030d8f9719b99f7f70ee49669869cb24b96eb1ab86129c097fcf73016fbbdd0f8e38ae0bb6e80fdd0ea0d5f5bc8159bf9ba39cd6db4153b8de1f32f74bdbfe21ebb50625b5db4fe74ead9513102be8200a4720e4c437913c1afe40bd708f71f8a9a7124ea07e1643c16a65c6bec68f9c714d41c74a724d7a05b7a65662cbbaf7014c97860b61870ea6ad4c73383fb00cf9836087eb00d17c09eb0dd72255959a7e52052477cf96a867dce545c70cda4b3b5823db58938b9bad7925acb1163a40c147cd54b7a0391bff28ae646e77c5337dc5bef66612eb79b03a8f7da91897d4ae15b5b081045d6265e03dc70cbd579efc58b4869b924f076f3e42a2150324ed402abc73b5b0da5e89647284a3314cf06a3492976d3842677180d5535830b7f71e3818d82843bc66a8e5bfd6eed5266f841aaa48de799957e4062485074932fd59b28bb3f0b516293893b52782d66438b41818dcfb6198b2e425b774f5a4ff4c20191aca29e4a630847b6d27952ac199ea1ba4b6be403386e54cb4281876c24693c4ae55bb9aec32fc5224e3d1d1ea16ddee48c079b3c8f90d35f3c16c19af25e2a9aca9420101cc7e781b6424bb104a58001a5883ac8e15acc45d8ce9eb29357dd8b205c5bb846e8e9f73b03ce05476b02944d1a97666d67015aebc979d7238aef5a1b540d5db64ced0ff21db0485fa67b12f6d33c1cb265dc2364322f307d02af39eb5ab824c522f402807242b991c5ac4d1266df2775e074f8c3a07a0ea15c569221e5f94ddb953374b0553de2ede5c0bcd50b21c8e37d94233c7a6014944350a16db58da44b9488df6795272eb3359e05019c04a89c3c953bec6155a847ca895c129b3b04a4d695cc161381d2941d192eb340eaacfd5a10447fd2351abef6eadae1c4a0eb84690703458af40d0bcd6174d68230891cd01e67d8f6033cd774c4b6a78a609a13ad2831dd953d91ebe2629673a4f240a95e835be6f3e1575a44b5efc2cf45a93a3eedeb004bbc4cff2244e83f9827581615455d46a987deabf4c49886f095f0abf6fb1196b78af49a02dd2802e5899730c5c2bd6e089827c95a26b2a854ec1060025ed29a91387b18d7ba77e29be539ef3c858d7ad32243d80bc93928cdb3330b7942d508a3fdeb944c765a35890359432776614a41382b8bbed5e423ad591447f2b3772fb803d3eb60de546f5cc2e21f5ad4e385a44d7f6c66e671285bd03de0c457ee2a351ff6b0326e83b54466aea0001ad7ef2b574967fd2380aa28caf0fe0e0f21003285aa983573dd0c82c400f57d46d87fe4ba421c8e12efeab4f9e5fb6e672c8e095d3362724e87334dfbc3e06e10a9053da5c578096ce023b54b38ab800fadddbb2bb7b624cacfd33966a211d92cfd37508ccc9b3c097436647a954251790e81165c27e0d1c21e216bbab07cd7ef369984ee2f041f7bd33d432ff359d50c3f6ae02eda9a784400416257568eb458ba778fef0e27965dc8cf52285029ad3284972b242f67caa688f6110cc27256aa3762d2345e3bed3c4328afda937722d1a2f698157bed84a7c47a298cf6e7ddb5fde51b1f47805e9dd7a55c78b0e2bfca212940bc153af380ee03e285946d35738ced0d60b669d1713687af1638ce58c68859d5c7f3843a01526104e42ea50cbd121cc0bdb19b65654c0be3e2c2f3117768584aa9a6935b9651f3e6eb940e02ff46c238a4cf938446e887d29a69b5bc14f402eef7bdc74a3a4237ebbc5c2d31d7ecf255174885603a64298f2b9e369f0bb1d904f8835e3abcedd41f863b1d5662fedb441f02103d1a2c0364beccfbbfe4a787efe5241b1841b6be71c327c4415ca75c57b0214b008cabe41cf4a3d98e74459a14b0719fbcad0e91b74d84dac4e95f94d1b7d1dd84e3a16c11c4c33589e113278a7fa35728f5aa2cba835bb8de7aa050fe5ae69d7613f55f45812362ac75069f6d532aac25d54a93e37a0a943c8d7d5959c0d05fa83c60c865bc47de3b2f9d15cf95a09f5833f3e2ae37a60e55f9eb12469ac0c1e0646e6de20221a8b95baa68f4d629671629c1ccef3aaf855cf97159338dbaf701089e1f05328972c7c571b9e85da7c1af11251854a9077018bd43a7e5c69d008a2dc68f429e171b93f39f1ba1b1344bb73ff296e4358dc6948be66c4612655b5ed657c24f1c42e96fbe9e36ac83d550f02bd7f8bd43e5f53419ac91f377c3f143783a307a725ef8c3b5e0a563ae905018d2f41c44e5dd40b40295841dc137cf64bc9836015f9f4dc89cda9246c7c67a61c3193a79676e00430cce41ce1b74d0d17d20351cf997d4b7b12e9460f4cb073d240d8c1f80046cd7fdbb588ed1f3de484c51cac3c529d2f4c9dec26bd4005888cf9affb6e8b8de5f0ddfcdf4b38ff666ebcb4e549874243be1aa3652f7f589aa3f8cce423d279f004160790c93970fb8bd51dbc91ccac721634d98ae338f896210ba16ab6b2550ad3e7bb2457c1da97f0f1bc2d7557fbd3df3263496694d61162244d7c16fe453b2be849db617bd500221480f1b718474d52953ded16d43a88165627af3e252ffa664fe78899edd23e5d7192b18989641f818643cb1c6434e60da34d29f07f837a9ae99fb62a3fa1e63ac2fe8130bc603791cdfb95ef07ee2f2ff656fccf8503a37f7821cc57d5d10aa7f9e3d9d89419ced10935e7e1c177bd74c409a96106dfaa71dcb7f2659c0b65ca463d170b38ad592b61b6e74fd17b1ce34cf308a8285591ad5c01936918ad70e6a852d8db158030f7e5adcbd2aecf986d370def308bf5fd1cbcfe74b7ee4c4eeae7a8a2c296ee38a23884e4baa0f4de112a5dbeff4842ec9ec8a51647a3b132edec8777bb2b8d87b8843db0d2e49979bf681fc17659fd1bb284727d3b8fdb7476960438a8b907df62d49612532c0010f40e2b788a0f3541c682847c679454fc2bb0adb200e0cffea06ec7b4bf1e70726767d74c8d51517876ee76a81a35c89300061fa43a10c589ac253b0150938995719171e9f338f67c068fe727dd26c3fc34d6dacbd396a85b823c08423caaf549614902fffa649d0b01365adcc348074671ace84f5eabdf77714b73b9031621a19ea5c2aca5a5344db9702e701dab40602e6189dbe5b4bb82aa70d0124716eab1fa7e2f6dca78b5d077a56cd67b3ec467d18dbcfc5dc68d1457aa792f6abc450cd56acf13205ac4bd60737499eaa5bc14666613dde4f450e86c762b2f983cdf9b1c5a52a2b2c44b0c3257871449e379b941989a5f3634f4eccb04973b64aa0ee8e69878a6539f99252802e627987840f4d5d1c643c711064f6f21829b8895bf5e49819cbacb7005d0f354ba82affb18ac7824c92c95cad86cc213e9e935a208f43642bd5f686ccaf80cac1faab1ac7ddd2c5c3400ee7a2a1fb7d3d11353f49c2319695fc131742134d6bd19bf44a32f1ce262800d943dd1c159169372b515760ceccf2bfc2b9814c800444765cf67265c5d60b2814fffd05a6407ebe272ab45afae42ca900a8973f200ca0b44e36be4ba3dc8ce5005371a4d703043e53576675156c68c64337f464f436986ce06a4981ebc1744498e88b769156f438e894bfedf5b54dd2edb8ef9a0e63eee1561b70ac4524b8dc8c34d15a82524eb251dbcf5441618f2185ee90d9cae629d92a888e92bde5adbbc74e6ed3c8388b58c191f5beb3932e8ecc137656f0313318b7338d2d9a4a800bee9a5738b5b1ed904b14dc182374d9c1b084556aefce4bbddabaa43545b2c619f0607ea7aeda0182893337dbffe5e717a6724d25c718c283bc6b6b93b14513d1f7b9f66125b66c88d1d5ef036dbf2e7624170b7ff00214f985e1145214ef4ecf17c23678f267ef7593c1ed1c66937ef16ca2a1b59e4f65a09f83cf0425da6d2a0f103e76564041fad02e082d0125bc07d786885cf977ccee39bc9be9dd479afeb8ab143c980e05e8d3798b2049b36cfdce7cb4cb609b988399d7d08668bc8825521ed2ff7bc41e7bc474add9503130dba417c33f95da03caac9ae4e42f2dff90cb05ff673573e80f4304c9b5605367d96d5fe7f1563c9aad99ff82992d5e3ad3d9e930ff85049a2f4c675531fa24eed25ea22a43fab65ea1f39f5c25a6c35127e9952b51a7b234264bd452a1662ce2d5339b81c95179e5270ab7defb11d2e1210fdbe6b382b59f2e19e541b7427a482f6a340633442741b709aaf514118f1f5f637e21d1cda3c657fd5b7935d613ead8985f1f970d23ebd0ea75f338ecc2bd972351ec349ff2162b10d3567e1a0f68a1b252282b31a1fbfbd9719cbbfc665c4aebc0149cbd709c97d8be0d4df4e75cbc638da829a7af186e517967d967559cb21fdcfc1eace5faa8e4309c33a2fab5232a7f210c52b0157685cf07e35cbfbbccceed26fb75f9485e64b37118facde711de30d496a31cefb188f070104ac44aba0f6acbafd270c53a42b09fdfc553b82771956226d024c13b9e719e85a69b69ca8d2362e2d0e41345f40e0472b3a434850ecbf816a68d43ebfbc2b31b6721f0fc59f5bd31b798ad5f2fd48302f4bf62b7af76886048b64af36ee8e81ebe03897bd7a093b65892b0160c6c4f5cf2d118a57bf6674e3d20814ba2f56407e578edb3472a502c20e3ef76ac074f956448f477e3ea86e15091af97d051e5ac57ee52661c0d4f357de1af9ad8920103298f696faa8f96013f7b7f52cddec564d88b100703c08dd3e46cecf749491723a373cb28b588718ef97e6cacaba0e173ad7cf709907ae0740d851702f626e69dc71f4190e35353cc96f2f9536da02cd4cf746f7c09dc162a2c63e3a320195d4aa856f91bd915bc3a729443222a6e3031873eacce036a62703f23875651fabda626c6f1fe8979d51a2e28646ba241b08be0049cb1447274cbbf709118e95a101c24e4091841912031c0375def20a051fc91c460fc2ff2e237cd9cb85bff35e257ec3553f761cffaec249b57d1c230950006bb1e58ee8048cbc508b1f8e2e5c751bd5f004428c67d98f7d2908ae4ca87962e79c2f76854c5089dcfbf606f411eb38a13561b208cbef7015e1161c735090708fba7d902c20e711ed2dcfa8ddf1cc326829f42fc3a9943373208296117cf23c9e5b676ad8e3cd35c285c73565573a6ab31a2fe69b6d35e21c9d329691ac7d62fc68b715fa07bfe2a0721c801c3f7710ab261927d9f99bcfcc0c978b11b7fefa58e4cd3a182472d334db74457b2884ab00afc327a4bbd21b3a69d568afa57dbbc58235008f3ef3e9a981d37652f9c14ff26a8246f85b0c2f56c966e86576b6a6322c8b662e32aa3393a0d96952c3a7beaa1460de1c18d7dd268b45b3459bb210fd9dfa3e4d40cc8c3fd41b73ddea4ec63446bb721e98fc59145d43abc71f2260243064b11aea02849c8e3f37cc4a751dc2465ee93d641be0a3fa7b6b581442d3aa36a3daa3a81c6ebf43de1f321f5907f1f7c58215c97d0fbe230ab4cd639cd76739739f4784ba3ec46f6c890456830cb7a3dcaa736e4d8a2310aebb23ccff2a08c6306ee413024ce762244360756434737218a2e3e367fe6f7a31c23e8b41b75323ffc037f5d9d8dfdc1fad68b82b86e6413f6292f55c87f46e68bd9b25c85b38c23e9f6b2a36cea00091e05f85ff6206522c4274ca5491d212faa415327e74ef129766222775f20bc58432bc24ef293726aa423235e5016aca419091a41a2d0d5e909a3ac3755ef3a71ad802a7b1ee7f25d92fba5e96d6521752984473020afbc3f2c6e0bbc8d23b653ca82ece4b5aadb62a54b6d8b521b2dda24ee66a86fe2c8f46a65961c08bb9ebee707211eda270cdb3486cbfb91f035da334a6a99bc48b16a8d79ea38bce18afcfc1bfde06f66a4b79d77c85327774684d27dd530b8ce9b13cdfb6f94361175153802abb372760c7b257798c49e06b7beaac836f4595c9f32baee8a47e3fb655f3e824f11d3621af0e8c939bfaef3ed28bfab4dda7b3ba6f429d70133f264b3b053e11fd574f01eafa5dfb1fb4df88ba9376aab274df842a36a9edb3f3e6ccc703ddb3b124933d224a0f09c36bd9591ac4a9a8e0f2e7782585e049f5c309eea9186add0dd2a05ba1b6cb4178c0f6e79c20071ef9800823e1843b22103cd742f2c573e84b31de5cf443aa6a5d8916e705b1d04c5902d67530ac66964a08709088c064217a767b826f10da8192604897d11f59d2ccfc6c82a43bdc9d3678f9335a736a99cd3f8133d6ef2297e4b7e7ca405add7237d51ea0277d6e128aebe76ee9836aeeb1b08a8f26e10bbfebe80b16771527c88b4fcc333e3946c0b6d606df1608e2cd8b66f565d0fd821a7e022a21fe1633a12149eba7ad59c4f93020d4cb4920ec76f335cfef23566a3b3a69774b748b75213f2588722f8d4a215e98ed4e8bd5f363ddcd50e23d9fa226af96c11d715cde91a723e612b8c72ab5985c94463d0dafb56ec1db27d6650ecaeec8a1d00f606877ff26b8887a128befa5ad55f976a1f899b5174894b79e81847e58652a3e9df04e12e905bed96d5e4e45a690c8354efe3f7328dd53977cc4b7ed57b38328e9fd22c3946db3a4e599d01be4c7e408130766f9e4c6b0036038d9139d8dbadc370e41cb9a62b1ca77ad2c7182548af3052a3cdd86dd1908a49da9768048d9687f2136728052bf58168835ec9d64c30642df94a07b0d501428d51c96c8c4fb491b8e20b48f8fc6415ee6bc42621c30ac3cb1752f96af557a093f935aa6bda3b6d2c8b6dfdf6c655732d3626e686a3d4a2e232c9d72a64d01039872024ed353cc543961e8e86960e254c6b90b24b6bd499694a495c51ad1f4d7da1bd8184d7e8e3bfab345dd8332b7c6df5fc790f5b7a5ae445434925fe4723fa37c2505d5796adb30515dd892fafbee053dc4f2d0c8c6227718877ebff51d6e2ef12930852186f5e7cc84cac5abda3fb47858a0f953b630f2a7e4b6e0bfa70eaaad47703d0a0503ad3d31af22ca19d4a22f763a5f7c1e3cd32219fc526c925455569ddec0080136efcf9ca85ee02edfd65a6399730f252a03e9f0992a9475fa577758eb7da74ea656284842ccfba254301501362850a748297ce7c4fa5482264c1715087abfa7c89e20e622b4750b383e00e3278e4929333b74cdcbc026a744780944a0e8c6f2787ab55139b27ebbfdf8af5db06b72aa0b91946559ea1bed158038f9fab965ab8258c32d6ed4d42bd219058edfaabba4b280b251d9a9cd5e8eff6b094cc9b7f20eb95832c126525fdc4ee4cf3a6da3ecff14e2be8b9acc200ad1b6bd7c629d5bd1da6da5dc1bad8f6b8b70f60e4ff997e4fa9541f079369a813b0309e5fbe5ec36b5ef0a04031bf782429d2d664db8ae9e27e6d106f46e1537aeaffd7afb5662f88f06ac314de10731e4e5d5f8de310ea91a8905b3fae5b2965bc0059c8a722da95110573de46feb93a22e6ac6bab56b8857d65b3b31e0a9499c9229ba5af64a199ae0d9d50ce9efe8c096c2ef8355f29f538bcacc38a820ef4d63592c347546c3b19bc3dbe058164487eef6222c1e730fce4585c4d6e675a65e3119b1737427524cc3829e16cd753ddfc3eded31c2e7309fcdac4e9334eeabf7d31c938f6a00ed08d06a419c408d20886549ea83610dbc4f1933a9a39ae0ef5c0c5eec5a756cb21ad2c992f922abe2ed9275559f35447e456c1e8051e84a64839e8365a777d4bb2ba56e74e36e92793b57efd891f6cf80f77b3837d47319bf6cdecf144026dfdcb7f9b97bfd18964c47a3081a90f1b440fe325e65e74a75c842142a7218eb7e53a5b283aa7b73ade8f9a1144c9c5d80b2c6e5de9fb30eaa7276b5eb33517e82963c86e7bf7140b14f11fd575de27d988e06721344dd54093c187bb4c9193d94b2be476ee3c6d71b78a5006d71d430a4cc0d0628b2266526237ceb3ac4021707929f44559e63ef38070791127b193f98c02d432fcf63d6b9f188c681cc04a1dd95fb4db5c7adb9b19e840dbdad2a82d012e4d9dc1a855bd49852cece7453a093af24dd799d89e6eca66014c5395a57d64c265771fde3225042f9fc935806db79034d3bc719299e04204d1c3bb9e205eb0977916d5ed6d233ae1ea2704ed21884edc06c779004cfa7ec2411bd0148fa20839db654354cc430026e3dc237ce858e86a5cfab7d88983c0ad28bb4272381920654ca7c924c78ee3425f42fe5f4fc7f34ac25dc1485f7f640bc37b4f7c8f3f8914bb05c42f3fd9f5b9cf146931152575328d6ae84c5301159e7ea8b8fe806f69055dd8000a91b025e871a6732f2c84c1fa9d0858b258708d8db1270cabd307718e7264dd7636459975bb29c60c9e285f9b0ad07ba32d5d155885ea2e6604706515526ce7a96883b8135201a05452c02fac32e4264c77d5cf21ba5f7cadb9c59e9900d1f96d9679129b77dc1165600b8b00c5a25c319e508f93fd8f6986675380ec42f0360a40f7e9c055471d60eec5a6d1c86d2a0923521fd3c7bcffcd31165cfb3490f022422de8beb81e13f2b672a369c49ff6d901d441fa7937123cbd33f20aeb0c9059e68b1d013bc373acff65e4b4bb4f080ed7276f6f3951a46e21bbab1a0ab502fc0a6d3b837155f9cc65d45e929935ef3e44a1843c1a22643eb6b2fb821002b651b878764baa804e46a2dbc0fed687944d16d6c92366b6e53404e74c6a2edecbcb6b4022edc833eedac6947801ce8bfd738d8cc020120f8d1889731d430e078127bfd1662658bb1df1f22a00eaa06abca57b3e785f510105cf38bbdc0cc0428240a60b34d36beae8e1d4c8e5af543010c140e94cbcee61f9c62a192fc1f2bcdd3f624ec01ed209fa5b2caaf3862db61ebaa0bf1345b530646ae5aa49b42efd1fa61452971bd754289d1430c19c7c9dd326a0da2039b63d723c009e7faaddb2ba8cf171c914dd0c2bfab2f4439ad1f2dad9d6431350bbc4a7f0be92ae6af08923fbe72e72de5a694bf31201b98c15d37e4175a31d2505c8fcac3f69e603e49a577443c16fb6fcaf8cf74ceb2423d75099fde726b48581ca9fa1cc77d18b905edad757567ce5a67b7a9a13502864475aa91aaac56712b7e7c2e1a25b7b41ee23adde38e7eed9b26e342433c66ac7a089ea0da9f2bc4440f6c48ab647a6ec19f41b120e22aaf5bfbfa601ca3070f57952def6d148eee8c9097f3502ae5fb2ebdf42566d009be935ca3b2a5a532e8fd49153c0c03745640efb34196ff81348b280974fab73c4d29407e20bd23ac3859d8dd5af867838057ad9665afd73abb75925dc3506a82fbc11e11c0790d7b1d3ee307624aa744220b1e40a15889876e674aafc9b63903e567576e162e34c04622bc0afa4c5bb3e191f261b6fa66aeaea4dc47633901e0790c7d943115f41c9ca588f561612a9e551cbca4255f2778728d29d0e6a2c52a88d44ee1b6f3d68bfda273d224426ae562d640f02895b49f9c00c5699ed246ec08e10a0fda814bdc8cd09ba06669146a6851d8b49aad621945c53bee66a79e54434ac4b8450bf45ee4165e923693d427558fec116a455fadf40fa14decbdfe2a84b7d1cd7b73c8208fe2642eb858f860e4e782b01917836c0dda7b8914061a4fd2b8a7ba7ce40f9e37865aa1eaa5de4bff389ba38fef65fb42b0fb01bf85af22e6c21bb85fc2ff722a5af8ff89d2bbebd8d5014a9578d9a3cb00c37482f93d8fb7af1b0e81995c53537f6d9eda1ad8d039e89c389727e5b3d40b832acbbd813f021a2ee174d6806868d9081271b5f4f2b0b09b29a25eee0da00961b4f343b2c106bb9d4e01b2222be2e48685a1080db4a4d48ae4482c86683a9e989c2551438e84ea049371aa7b85732e525c917ad5393827555c914dffa101cfd0cdde4297bb33d9474fadd2a6113099057b5849da3fe08d8d337912619e282b0f571d4d41da4ca05121dc3f08d37da40d8fc138874edcefe2791d4a3927110159c252e78595790fd2a29e35e263df623fbf8c00e4f60714a08ced737fb61178ddd2f33b1f22c24e2fe2b13afd1541ba565fffdc29b96fbed3eaa79efd363e8d2393de5bb26d8630d59927beca2626c6ebec34d1e40f58bf4ee4bdf501fe411d3c7fd755dd3f76a08f539c8132ab26a6e30f4016def8d350bfe676db258227b391ae9299f75b2ea16b7b4669f559e1aca526ad1ffb4b7c517294e4786cdaeb87141de97e59c7179c7a320d852c890ea92d8608e1d95f60be514094aeca61b1976227271b7a83760c5e97572a94ca599776abdd63bbef7d0276c7203e05c0693cfd498a685f2d989547edb132a870a51f4512041864e6d64706872abbbe198e403a278556c7de802017ea8d78ee3ebe2c18d4fda8c082125d3189622ee51b392070e7ff65a8bf2863101f67ed58e62871275d18ee023f16f2bc4f14c6a466f9efd5a2e37580311a5758e4a6b1fa193e4b0e93bdfe818e176ffa71e6738444543fe7daed8f8be8d10218e6fcbefa2688cf92f5512477024ab42096bf660059af007471a8d5598683ae9e1d595868ebff428b7d5164cfc9fb89a767a5f357a51f5bcd11106f7ae010eb20c5cd3d33a1e842d1641bcf042b4c4f474404e0c01d09b61c76e22f10e68069198119fdb05d6be96733bb5d5c996aa3f8a4c30af7228f8172fd8df5486d778148058e6ad62200f93c723eca34eb8a596b0252c9271693fe0a1524209d39ff385055277238572d2eeb452fdc016af84d65b7153f9e0634a7b781ea2e42b3e144fc6ccf6f17aa2a326ee5d7565cf60debc85e2d8837c7c512b9daff89b1dbfe2a93c968c3e1748e90e4df54c542d18a125cef0419e23e2df5ec54fe4c09229c6b43f4efe191b6fa85c254e26c470f014a4966c8c34201270612c5e144d82c70c7de6f5df45e88187fb14f58534a790d311485601b85e6e16940a3512c4d55df52223ba68d4614bfad48f1080dcf0b0fd9aead15939e57727c96ca38d862873eaad81787357d1aa46d4cf123264c11f8a2dc07ddde8e9311b0f71c20984546bb3530dbc2ee2010424699a45c750b04ca98023c3965fd5b247e11a5644cc110489fb5c856a860659591c09c99e61629354d79e2e22ea0f1bb11d359fb725441b85039f990488c8978bc98cd6839d59f147366a06c486cd41fac23a0f6de7dc9b2254ca3b682eba02612614f219d1d7b11e927768076ffad9a2f93881aa35324b2930de834abd53f60c35466e4f21af083845f80da630524dd66fe5afd8d9f3af115e50552867792676dd854b1ae9ea6f23fd4a87ee07b8674fbc677add55f9692a2a020bb2d1d57c838dfbdc9adbff8bd085a5844e255c2f51b9b1a9b289727c8dbe7629d9747c08071918c305f2e664d9d10837b5becdb71ef010dbd43fa2aa966a7a3df1c3fea153f9d6ad29f6b8d68a4e8fd7f6d64abdaee2fba2168238ab3a45fbcfc4342f42013468d71839239faba0e02039554592156f1d3d461702da082aa8dc0a02d9b8550e0baf627257708e02984b080dd78a63ee0840842e53559c7941c8edabc362133b592eb430aad5bc39ed25c7a606947c8a1456b4046468a0cf9d9cf98e9522435b78a01b1ee56e5d72fed2aa4c6839ee7d8bf2ddc3b8b6734769193d2dcf6b6666a768c13a2a04e536d4cd31a61026cf6d7e151caa12542dcc949dc73b9471b024249a1c2991fe1a91a2b21c562e078262f63f1b9be4c8546ab4fa988ce0145f2876713f233bbae85590ab46157b2031d0c4075da7fcf5ddad41c1e856421bb2142872f9551196016b4f771320316e84406c7e871cfce262142224adee405bdf9a8f733e6f87e7894fee9b1e0eac481b294d348090b5ca61bdedef484c66fe642ab62f500208e31046c700580b1f28dd70a6a5c9efaa3e24bb2d851673f487cc334b5c3498a600a9b3e079222012392549f1b209efc344505560eb4c8fac7582d1fd9374371d9c97edb4fdde213d2868d5160dd8a98d81a57b712a4ee41f4904430a97e6db59a6e09b20a9607c7351755d675ffdcd3207025922c9b6f8aac3a93757b48551eb5487da93b31f068bb7aa22c83f2ae749cf653564570d629e896be5af08a098ae0ad5d3a72afbec42f0057031d1f344226f62988a45e2003502f34dcce344cc566d70ea38e1de4888d67440f3d5e40638ec3b965d6c45e5086fe31b42ee651014dcbe821d316045308ae4cae3e3668798449cbcd46a8dcd77b27070cde1ed07628f108d0f87b7b0e89032e31a75994cc8ea5b7104a21aee43c84116b14fd48f10cf90f0c3b1366ef3c06c59629d60d4ce5032a18cfe67c9fcb1be1f1464af12148346c6820d754750a8c5ac6815e7ac4004dac52b00b9f37e4fa8982e73626681aabc89ac0f05f4447cf7ef63d613c7bdacc19e2a722df8aabbac0e9375bcb2ffa37758b166d549355714cd71a277be45a66487c87d4aa56d2aa6b2183440d456874ade04bccc427b5813e471e3f43eb84c5a99eb23d14341a7f7632176bc03b4419d1b3c3fed0f4cea21927071bc108ad2fd350bfdbbecb6882f9d37eb9f3c7c533b82bd3f44dfa23a6351ed31cd9236e4cc01c566f07f83949236765bf21ad1df5c8bfc17e14ad7bad292f6c3db8ac5f80dbf17a51853c2e858d46408223a34da22859e92dbe8a03e812284063b2baddc7f27bdbeafd79759fe52e37321f2fe8d649286aa466dc4f212d99fbab17b83182e35329efd2c235f2d29628858c997be8e1e81fc9a1db09e57fb7bcabd163901b877bfe80cb8150bede19acc26dcd6c22ab814b6d8f75e29f522ed7d062da998f4fdfe38f3007203d0af35799a3d2eae5d1681fd4c059aa47bae400aff9a9e9ac56912bc1dca58e931b9895e1a03dca67652161eb0be9f5742e31e8508886b963a8ad139a8472818f3e586de863d6761a44464ccac858b587d6a6dc29bd3c6defbb87fe3084702b3418c30647fdfbf6fe9d3e70450766b97f277cf33c8ccd1c3ed9d4a64f28e4dcbebcca4109614e78aea8511973cc16ca540f1e889bb613fc85e9e1ade2f0e1352d034becc2ae64c9b4b413468df85f83b85fef54a1f9660efdc3c64666c3861cbc02735eb8a5b10cc0057f93353673133cebe60520d49ae8e8085efc9391f29119f455a2f4d00708cbe8a559cf6cd24e7f73bb4f1d29f690469464fee1f16ecef9740efb0418c714ab5902f8bd2961211482d7a04cc9650c1f8009d2b8a75a29775d135f1833a6a7f291e9a1ecfada64412ea52070c40d69a6bef2cc1315bc88b22755c8eef745b0b7a27f22366d5a368788fcc1e5880927ee032c7d891757fdc398882ffa3c8f9a2f5ef13b4314b69665a7615419cd14e010fca86695f935b547e509c3758b656a6a2afb4c50569a469351e0fdaa11e83f0f28a19dfa7058b113b2e42c68ba76e1722ab850ee616bdb8d7f12fa5841d3929c79ae2d726ab4e99fb68cdb7c46d52a827db5a4ed6be586b2fc7b391cf5bb374e2bd661d6cec72a083d41de9a10ad8377361f9a0158d128537e2f5b5f7b276807fa2d24106db97a74e4d119fe584fefe21b95c0ff1a6b0abdaac0b3d2d2128e5cb3d29af40fbdbf132b981ab3ed5c868f9b8882695486f4ef66a9d335eb15455959cdddc9b50b5564a4cf6724e4d79115e59342b331ca9672b468045d0d520e1d8868d11da4e752e2ba0ef57560479386dfdd8223edab6c3da294ac3025f29d7bfd4619c722faa761f7dbcd476d1bc3bcf1bb95d9f7ccaad5eed11280c597c93c4382f566df0095dae5c45a5a6b8fa05e7fce0190c82768508c8ad7973f936c9d7cb6c4cb9be7067a6f395bb3492e650b82db285839e1a90d8033087bbf87d462a66607a53bea1d3382d4b638b239f1e4c021638161b82b1dcbc1ddd324157c867a2722c35dda8a6c29403cc422c147aefa60f0d5bfe937f93d7d3200a740dd0f85770465cdc870e3e15f484ca6642793c8828e50e5b87f52309b056c732bdfaa139e416f72328e1a279612a6121ea4c7f9a4bb3ad3db1ce875ec6467e11d464be85bd761544261620b48f9217bd176028cca02759b3e30342357cc791d02198119e802a1d367da7c9de97ba61e6e9b6f9bbbb6bb328df83785381c6766b987ba047c0ad1d3df798e27d7505c756e51effc1b0fad2542aa5f76632d9996bf38a52d638518463b0ff2dfa5cef1718ceb852c080ecff10db07fd4c3cab891d40f63c1b3a63767e62accbe107434ffdc63f6985b158783b11a56cb808d4429d38daef0802adec94dd84008645ad445dca205e2f5c3f316bc4baec78a96d9574d06137f8eff3369bf6943d39c0eb95c49e6b7f07fb6a8c2cec579e47830c6dc787d2e3a274ac64687d875cfbe086ca72ad0a38b922ec11dc6000728235586d87b0fc9d2e1a8d8cd73a1b4cabe16750ace51845918d65f612374a45ca24083d7330fad5835147e29c266bf0f32eb8e93b5f3650ab1ade1286e44b4a8d4e7ee5664483203a75693c9b0366e2a7e50e296692ed5ecea3675b375804a261ed7337cdbcf60db29397473f0a39e808cf9afea0f1647919aca04e8c6e36367f7d3dafd21d1ffdd05af0c514cbf7e193bbcd6161e76aef9f9400acf4e04cb3681b26d13d14204fefabef845f36ce0a68b19431559dc72a0bc070d22e55e201cab9bdd219a3b7d19047d708d185dc56ea21bc5c952ae6f727b11e13081c3c91b2bf0e25ede41259a6eb8da218b3b80d495820ad894e49acf1e4543f0d1fc864cae1728afe0d7179ade579b3f07ba26dd85fca856c5c2631c68d6c761528b037a81137290627c3b89d76805a0cabe2648aaa63da7f05cc6e1a14b69a634fa8417067671681fe7fed584cf7b5e440a61e97babff79585eeaee103d2344de2d8a2b68b6a8da2c3e523c377f72d244ed4cb0ecde6744306a76810a2555877189381b2f78a96c81b943eef68fd69699aaca154cb2d6002b992e6ab2bab2ca124e1db1c58a53017d172e39cd7f5e9a31a2054e5cbc8122e2114f992a9bd591b4db24c4c95f6271b8c72afaba34db98f574763c008668b610e3c3029b3dd4d908cd35937c04414a6badabbfce40bb04962583589176ce63490c2aa5fe878fb5392ed88bc4b6e503ba509f69f5563c47da92471cbde2f72cfdbd88874356a5848cfd5cb838e37ce78e50b80c8d1c6a4244ffbd5fafb5b8012f8b794c2121e7d292920cc7f831f793c04e9f3307c9221884543172c96027189819d408d6b10a2bcf30e086d469205db7260d173ca797b9aac90a0904b48b7f1c1d3441680d8d54d788422ab68126ce5cfc5c491f90a2fa643bc5bd0c23403278c36655d99d0f707a632b685c468c9b04388a23ca0a8163a1e8b4f4b955b731f83cc683b9fa842030dd4794dd565c5f4112c01a5ff516132ba8929d93b93b94df2dc9b53e2c4cee6b372aa0deaa8369dd6df5b926fa7e64da8e10273c7c0b354fa27a88c93c932de70840a495b0faea94b5e54edc82af081c45f1600ba06d936c52d50db7e881adecedb8d608aa5a581caab2d5cc3e00e50afbd08bd7ce57cb315c12372e702a6b8d3586dc78394c366f25d0305cfeff1a002825c45ef1cfcaf0c2e7c2f86dfab15f500aab4bf164ebc0317e2dac49a7b148f7179dcc2253c8fcbffbb755c6176f3baa3d2d7ef505af50180d7f4d4e46e093ec2024564b6bdf788359e08a2201a9485f2b35a4487b7f88a5e9e67a6e3011d29fef696ad255ab98e1858966504683bf66fcfc0d03ede6492d1da319726dab45a626e9d30bbbdbfaaca28e63b4bbc16e2e4e48d19b27effe12778592e49441112b1c448d9d8089ffe7681a61937581dbcd3f69f5206cee1b6b846452cbe6b1bdd9e19b6c485820cb2f7525a19a08ce1a27ce00e2be93c597abb8c72bb0942e15493bd1fc53c1746ba55994574088ae1ecdc1d0738f9f0c6f6e482186d651c11cb6cb5305bf78745a977c0b0dbdfaf87ae11a57d8a26424463ae371afbfa556b47e3d0574f918210fc75cacd119de1adbd4390c53e2655ee421b04a65e84364564955ba5e7cedf053985d38235ddc542d783d11a406ef30e427d8d555346003b771071f0a1999d097fc05d3ff392e940856e572dd4b35ca8d51a9bf13e19e2be80715d549775a1b114303039db3eb6a7cb97f40a2a7ba8e52c7255f835ff9fa997895da5713069c82e86060b8a7b05455fbb8395c083e17003466505dea814104749c7de9d0b8991dd6352eab82c1e760d36c6f8ef6a297bfc8beaa030fa058b57d1ffd07c44dad1e1c679e303e3692a9c53a525a34ffe15951beefa0955d5af3ec7caf5492dc7ed4be9d227ba0723f61fb092734991eda99abaadf694c987c445f8ca1032be8a9bbc9904452cd639dd70676bef0e9a2573df374874a1091fcc5b3c1000ec996aba2297de04f747df6b5e3228731cd575f89f7a075235254a3c2b820840c5b278963ffe0a5646597da8ff8f0909c03167a30b6b92095bc2f900c4f37abe9dfd06706d5fad0cd002b7450f0771587f9fe3830a7628cbb02746dcf72fcf3de5c6958858f0a32fce34529eaf5039c3c438d84d2efc1e22ca94da999ef1cb5d9e3f62bc8a2e7ee3cd87343fabb4a8b8ce513205e017c830051c395135e42941e83239d197a5d64ff0fef12695ba16cfb6faf82c0c0893bdd7d1d383f5504663c018f20cac8a20d14fca9ef5d59e58c6b73310ba618e53dcd05c505e0f28ccc2a4e316bebeb96b87bb0d2ea3e3901a71d86be7acfe24446bc3a7a54f9e1f16d7b1686e15c84efab416820544a313894166edec345392be7bdd3104f752d4daa88cc2efe69328801d340051150f569da0fc15a8794700a7c4ed554c3d350af7e0a3af9c5c0cef257dfc2e377f65fbfea5b76a6ec33b520fe08aafb8008f9320e5c9812a6d1830b64783709367d0d41c445e734e571f1666c18be5e10b753980769cafa19ec6f4aa3336ba73b98dd9b8003d3a289447f23c3635726e38ddecf2d8d945dbc601bb7825a5287657f327710c6002554d03d7e4533eab9a7ada2e7c174dc68a965013519a5e45b30ef5b326e1d20c092782d389cd78a7d7afc3d61aabef03902a676aa7d3971998f7beba955cb8bb3e5155d33d8915c019257e6ab9a779fe761c01f90055dad7bd0a560a67b546ce8f16d5cec61a207e9e364470ce25b5db66dae23e9fca0e47d34b5d6091478bb12b819c61d2c36c39f1e511319e7a757015503e54779842a396a8a94fd7a075a3cb5b0992e0c85c7ef380ec597ae8f6e30a20cdb5d0c72db352bab2a098296726f35ac0399ad61675d4bcf1d2fb7bf0c4cfe113b8c2b0d810fde56f6a95a8154fb45664527e8a61806240adc6a66427b2981e6a22b8895c0cd72e7e96b71c3c5beaae584053ce43633e273f1f16e4b8e7aaa7da6465f72cbff81350d7a62d5ce3dbfb3973bb6d1f422d6989dbf9e06563ad90147851acaaae748657602d1977d1b3eccf4e76e37ef2b86b96ced433e97a4ef3c00d3de0e83ac509d00d502e1b1322f79dbf5508aaad11fffb8f9f821f0831220c98dedeeafa45874d22574a750ae4335a95b3443c4eedd40d4194c8e33cd090d0d07682a7a042fb73b34c93bbd167bcea0bddfa02a38eebd95561868468a97757adeee32e0a169b3b2c1538967a0a7d31d391f5b820427748f2d36b2eb402c179a8ab5a63b42a6acb7d2c6dbbe4b8accb6e6e8cb60aaf0f42ad7d4632717a475c9cb80a5487947f7c4a4e11fda319ea075c703d601c3e6bad545d7df4fdf00c26a34d584c4af6a1eac25c5c533a21e68fbb0cde74eb7fcd9517833cde22cc50b82bcf696bc5f6690016a6f07c08f7a6f51793d9fa177e398f7948a117da585dd1482cd3de2fae48474f20feeefd44d201f103a877305b177ef47ccc01972b2a61364a99d50e087659e8ebcef75940c3b1abba6f22787477dea2c45cafd1c8bf4e8b32f45cb1528d3e8422a30b62cad3f26e68bb1b29bb63afb7f4614db9060c792fb720f0d0665379112aadca8f57712840500d295e7031adb6aad058790af5969fb1a84cefb684ede15a6ece48c9d547ff308b95154f690e4a7d0aa0c38585e31b4431a280a8eb1c0af2f2ea0bf7a3a659cf6e4d3d220d6e9e1e11e52433639951c263f263a24da9fd3625365e81ad745f25a05620b48c1987e7425673b015ab6eba316915968e5974a9c4bd664d23fa3e499f49d0ccd208da84ecfe9c929c6de695be5a6b97ff0ed9650dd004bce91f1102574e7c81c82c8f7ac005a19b0e2efed1c0c29cfb9150ecde093c9c263b6054737e30dd975420d5537385e6f41c28eb909b1ceef7a63d585d4421a9d4c6a43ff0d78a372f2b7bb3b9aeee4bead8e660de23ec1a2cf7f97e59fafa6d60c5d416985bc4f012aa6ff138e8e4909b642fa14bc359684a6cb46c939f3431861818edb92a7793dde39644bd50b521073c8f5404231ff7b8acbd6470776e2fcea11647db42e7737ec89870be129d87a168be9a72cd5f1bb6cda0dd89be3d7cc295c435677c80335d33c8ba5c1b0e336279cd0e954c1b6fdd4a08d9f1ff7d7a9d95492048d86ce9e5d8619b927e4625a536f0f3540626ce90173241e3697b681c0d1c0eca9e4e26e9e64ca20289b8f2b451d7cc0628d89b68c52d6640477ed19aace306eb7b8ffe14a3e7ff9734a64104b455f5119134ef2d5e2455c29f98a68bee8763bb2496413dbd0f1cc56afaa9ff592e35377843016f626aabcac4a53cf2212d2049104b6deb13ec58badb615d60681a34c43f1fd2fd0e63d227aa8a34e7307068607f3cb6c0d6fc79ae014f727206fdc5879547c81b85433721a6f598cad02be2135eea7bb3c7aac6b2f45d7e8f4447719bc7a752546b4528c96018444aeed4c9862adbfab44b5cf77c2f05e415def4ddae2b6b11a1977b5ebf1adafb9f6c2f60c62341938e63debcdb8c225820821d5e337fb0d5b54b7aa8fee7b6ff2ed67eeb210d227bc6a1de85ee49512c398596f2bef32dfc3139eb773caacec7d6af4f027fcd935906275020de92e2df917ff3400c85da283440348578ab1f5d9f4673e069937537778570bb94adb90edc8c4ef7f0209d7a79380cefd946d7ce3126e45925139f0cc13bfcba47624ed2f1b91decdda9b901d5f5c171fef07b9ebfc2ab388bf27af9fc4d761504a8bdd099d14b123da7b652899e339705ca03bfc7660cd1b07381cb80dbc8fda2bb5e85d6ef0d67ef8ef5350ad7b364cb36d5315380ca6fd580d70d11351e140f42c8e17dd0e0392a0191d8ca5c32b96e002006bbfa9a4cdb444718007cbe4017ba754db3d099f3713f0ad8de090cbd8f39d9ce541103baac92ffb5711dc621c2900392be6a248259274b8a56008231caaae156e4dc31272964f6477c45e85dc2397c3707bc278feba7b48333335752e1d360866eed9fc4e745c62b96f46d3c6690cc359402e1fbb5787b413fb50b451f0f4be29414371f883c65b07df8084c61a679d52bc3d69084b11a4408a0d80970c8e745ec24b5b6b3218428143e5c7e24ece844f54f9729db09f3d002a102f1545605ae86dfae29fce05a5ced4b45b8eb0ee39663d60b6feddd1cf21166fd348864ce62bfb200d7a456c2fbafcfcc1e75d78faa99507d54e084d6672f0f1773e361f1b67e82e4e58a53c1bee45f0a98c7137342c969ff1875e86785c0afc88ae1839269ccc05827d851c8dab9bd4ab67cb6de1fad99edbd2fb36454fefa92afa74a12f6cf5b7866ca68c8459f960f0bc09fcffa79f64cc4f2dce7379c4520e1a6abce2ddc0f956b28b7e083b9ff1862cfc3f0c19e1faecb1fd71cfd08694bf34b73289dccbdc800dbbd8f2b9eef6e389ca6a6c9629f18c39128576b975bd86dd54e0a65dba461f3cbcecca756fb2e4ad4c61f30a3414570965f329a8670b01394b3237d222ee3a348bebb55a6e897c2d39eade3b3ac094663ded20f510ca5580dff9f368d25e27e22b39a5db34bc921d395ab291af24d4f63d713eee1cbf7d9accb4446d88b31c7da548b9f70aee134eb2d87199dadab07e53e7581e9c1424d0971728c71dea40dd58cc44f9d8689644cce54e20fa3684a8472031489daa3ea6cc4a435fa8e4ee6cf05c72cb15dc4d3a8b5fbcf863f3fee5cf828ea815696b10398085c74e350db9244277813a0f9833d67f4a2f64a186c8927bf3afc15abc793031b2cdc320d447a96d8ab9b6317854114569d8924ed0005ed2fcef2c57b1b8e0770f9d36aff2aa750a029c4835c34e8c15517b037c51bbda7919cccf75b91be82278979bf8cfdab12a919b594159730f57c7875b35db710a93bd7b943a29a45be95139225f484b205d75e570cc8ae1df03b16961f51a0ba0a1fb2b4aff86b2cd2b55bcb8ea2b09f15b50247398d8fb0b6f1c8d21cce48bc1556cdaa227f5bb3b0edc237995f4a54e236d20ca5d8a79a10e1b2a2e307ce79ac44eb692911ec9f55886abeb61270df096287a97f277398b2921db3dfb29783a0eecb6c193518e7f8cc9212c01ea981f6257c1d387b7fad9afff2de749bbad75d7ea7f70eb278c6a51fa920e7eaff011d5da6653925dec2d822ad326c272f0a71586bb9163dd058d4068e89aee085010ad671c2d4f40488350e6a4c876adf137eb4ddc1ba49407d1c258d6d25c578f8dc5712f5fee38a160cee03836fd390d4c480338df5afdb7847dec57d36fe1e5eff8b29539e50ee9ca684993a259f56f42ce6fa8da1d03bdf108a2ce05597165979fba48f5a75b40ccf42cdd73877b70620a8b46ad31fe020db084f08573d55dd103e18f8f85459657acbb8c39ace5df24c19f0e56642bea7711ea0417c54e3df6ddd15e3de15c21863f5c1982ceffc989be8f3228a11222683df7c31dd633c30aa9892a77e6ae42a7db6ad2d0dc890c0f8c0f88f1220f9c105fbbc1beb122ae25af75948a81c3f7b4cd8c07c0c125708a0f65984fa459fbf87cb75f89ae8770020fecbcb34ca53fe1585c5d8500c0379c2929b1b17cefd5841e5548c057f6ad6f9ad447b5f0424d10359fd724e4395b014d1d2e21ef024b33036e643ca529edc5a5f1e514418075668d12b3b56192793c0b8c8278e517f08a62a7f5fa545951787dbfc5ba9ad4c4d47697d9c19a2773b48e3b1725fe735888d4e2398268b3cc687085c6630e45e6d11d23cf8a60afa3010e63c7853e80b7c6647a76116625c6658b5ab492278f073dc7ed94c0d02c12344a2d7bb670de7070c5689ce377b1d2cec16b6519a6b94ff50c9a5a1bf5babe4073ef84b079c0529eb90bdd9843f1e6709cf570e678b46e5a9bbce5b73c930b81aa3eae160b9ea5aff1b2430bbf0e402c21420e7476700b3a2b0ac4acef88b4e6190d240e8c533ddfd9ca6097ec545023de98281ed58ee59d29b10d9909601caec9e1a56747ba9a0906f619b2769a79c6601bdc710a4bba7f9469f3377e1a5d7242b6a1615e17665a306e1243fd6516c8741f66b0d24e5592e44e4125a12b8cd82a453183481466b45a9d29fcf99357d57421364ee7c93577b0e522814db0545c499b14f543e7a5f100d8daf1d1fb56e18df720bfca3e190357da2b1be27b50efa267e24113de0f5616a3be42450b3814075a64d54957e7879b619d9f80dedfdaeb75c10e1bc300b3dc6bf32df449527c9e7c31a1da7718cc6c02eabcc65ce34212645c40c6f5bc126efb98992802bc470a05a67c63582c7417712389059faf547364fea10d0e16ff9fb69e97a7f3c39750d0c64992c7d76d92218bff3663e2567cb20ee47d8b046811ef63444ac7c2640f09e05a50944d99520ef66a5d35b2afe97f96ff0cd412215e16ab3e9f640159acbc67fccd8143a25426d9827faa922c163ac636d402b53f8f338f83d697ecf6d4da32f9a82b0059a86e27d1d3b8e950068d1a69553456b65b28290bfd1fc7a31fb015c0f0d8bec867ec9a59fc7f143e1c59c0e63e9bb2e628df7274ff31bda20a8199d3a1769a73f12ffd728c3fd3d073f46d2d374ac8e8921db96f466f1aafd4197300e97f163c73719fb0ce14151fd171ccdc107e6bfbe2de9680ddbed88c9d0614efe3a8f095c111c3eef5d4df0a95c668e0ee96ddf695020bebdd300f3afbf5563e61b18dbaa623909e75c00028a32d1fa3ba3c9bd825f7d57c9f55b177a865b7732c5113f8eb34de07fe78fbdc92353b6da68b5670610a54b803dfb0317206b540bb828e39d5d87be798a1968d9faaecda31975bdef465613cea269f9117fde2da0c08939c89c635740c2634d2a8eee12ee7cdd4e30ccfe0ca78b7802bc6cf9dea7cdbfc0eaf7c6ae2a4902e460dd6eb70ad4d01989a90795bd50ed9aa56e6153658a57e387d5a792b08408d11e61a941fa7a1cdfd87a2c6f3089396da9a7b54d77bf0ae819e39ee51632306d5ddd69c16fd2476a25798abd04514d0effa1bc144469d5c3f82084e982caf2aafcb8b48380281c3d6a973fb137a48beb6b2d6f5e15152f01897ab5b824688b2b114b5d82e649e50b28dadd6d3d16dc22497495d04e714f3e97ff845fd16509785d70eab87f04bd24279e0738d49dafde244cb76fce0a6826e7e4ef8e04fceba07b252e8db75c1321279c2d1628dc96eefcb094d2a55b96b47e056e5b3182d3586a8d35f75669aa3e74504883b6ffcc6a3dc91ead98088f3b13c1a92b8ab5099929eca90e8c06c2e8f136259433140c83169b9fe87b3dd2d22b90c7522829afd354fb1d708164511d1816ee32251737e8e589449c0f7431638e661f736af1f96230da75df0415966f49e4148932a5f8fd634dc960e2994b5357deb67b707d8ebf8a6f51b3babb4c7ebda0d194049d2578fa522de806bf569868c592ea822456fce0c45775e1546e63ce54752116fffa7a298309c3fc725ad331dc4424fcf47f85b671f2e5515cf061367fe481efaf23144cd02837a3555029e3330928ead9ca5f9bd8adf76190afd977a8bd520195c42cfb8b6b3d26690c4004c8cd5e432de1cad2c9234c3c49f896f3018d8cb92a381a235b50c630c9ee08bf2dd1277eaed2f5c7db1d55dc71ab66eba7363cd7a40f14003a0f0927fe73e0da7b51dc221585cf48fd3c74e9b6a106e9594dd84b1406c78859af24a2c45d1bbe9691fef748244982b161bc093d3d047535a1705d431c7369cb76ed1118c5ecca5af6875ae27d78b42309dcb72b52e613ac067157377f26c2c9e13eaaa38a0ab746235fcdad01b78c3cd7f207f360339a28d3572d24628be3d887b79f6dd9994caaeedb6b241aecc1e4ee8a2e192f5cdebd53581b82ad42747ecc8ed5efa9b46ab67d1f2d91448965b7b00bfdd002746bff1efc6d1d9b2e2b9c9704f1becff9280facbbd6f1db102e9bdf7fd5481e6675628e1e68d84ac68b06683b0b19daa8245b616be543523c9c60e3e39bd5a12ba4168102ecb73e13ac1f7d1d91155e269458827e3a766a4b5b364c91583034a6b477b0b9b46709d3ddb9704535f1b0a311cd3876450919870eeee7fed0e67feef4d037a0cbfc96626d506f3486f16426e40c549542ab2a02fe379e0ed652cca3c2a9f49424b2d057405508386d98ab9de2423950b15ce6eaf3b77d6d235e19eccd57671e1ca70e017d2757f49e1612b31dff0bcc55e93efec37a5445ce6f4fbe3170e83213b772773bf079c6caee71ab2105da89b4ee4c7319606f5b9d5526020f1d1802db56a03c2d1f303bad11097430634bef4475d8cf8b060f4fa85c4e844a4db04452815d70b5c0219401fdcf8a3b1de158ac4e781e50c1f02202be9adf3e5add44f71d71036b5ad2136ffc13826bf4f074afc3ae89e5813c3af6a3dfbad3d4808840bbb833ab186176e25fcba61389ed35b8a512c5806994f835c15cb1f5cb21d92103b5252b8ae623ccd9ad4eaf90e06b12506290bd518387c9b75ff8287c2b880397f931ddffd87218d88e7d346f00da5861eca1b2ff0ae9ce7a926d91b498a0bdc77eede2c49ca4bf6036481eb6098eb435648dc6af112dfaa0be343b8aca87a0c00214139465e771a4c4aec8b7b3e7fe840af89ca117376a32b6d23ac500a09ae4ea1d7b7ef59d20979ff485ea820fad776ae7ffc91b7731df9fbe2f373a08561078d030b4b9a20b35b9919721e3aff2e24f345d9c6296d56be2e578ecfd119a0c3e187d289e39221e915fd2fa3c1e0a0bab8d1cc1e17b5bbbb478a8f3eb48e0bde9c07c6cb65d44fc2806446e30d1fc180b29c2f6e4cbb64308b21e18a543a414502471928f9268c1f24c7f237a050d722f2f21c574270cf0bfc58fda1cd3c3e48156570c219d8009cb0eec6a73a4f52c0f2e49f9ac754062d4118d649031139943173f148e70ec6b7e8530c7bfe14c886304e3bd4a6d601df665923e1c7e4a4c92c97ceaca78440fce2481c8704b760f6c599acebe951423aba7e8f4866d4b8dd82f41c01bed9e8b503d9b784d0845ee62e005008a7cf2a0af37f40a968e881cee097fdf715a6c5b95c58563f0dc4262ccf4591a34ceb8109b58ffc0145be4d0ced4572c60d9079e7a38a139b2d62c5a2fc1ba60d81b5eb3145235f26417272f156213836ee9783c1b00a3f091fa36cb39e11e059c1ffa510aa92f984920bbbead1464400994d5766fc14fbbb122c0481867edfe7abd892ecf92f7149251a2b79ef258c3bfb5498f426a50c12df8e27771698157cfc631532d12fbcd7a1a6079b382df8792569d19905a79e16c01fe85286f558e4099f20b1d3aa52ace8bad13564b647397266ee5315c2ecf1e0c320d6a965cce3c5cb681ab5301865c91bbdf8c0bed28c446fc922b5c4c617331b8d6224f39e512e3d281129dc0c957a350461efe0a98faa0d42182bb9289bd4375d50af274e3b11f274d4e564c2b5ea554a9ca22750ac006df8fdc7045f92477f72befca896c8d6d4959dcded8e6c75832f6cb44eb7d441de5b3f2739510f39a7abd7b37ff9b0f54aaeed6e0d36e6ad417e7667b9370475600995fc6fc1877040856c90268fa6a474f22ebd6066b890facec77c88707c39e99d747ff0f26698185303f8e8129e10ec4a8641839b150b028c26993131ef7e65e31bdceccaa1b40353ace2201c8b5913bfd38134567c67703540743b0d3d02d7017caf6588f9b491617872d6bb527c2fe16ac3600e6176464125f2ec38f14de1c330a3910b23b83f83372fc2b59c612de0631d2f549d77f6f3825283fc6e98af7e98396e689cf68fe43715a49ad3fb066a8954d8fc0fdd95dd6a0feea120957e66bbdaf6acd957c474c1c972ace7b207d3d7a8845214f822517c57719d1af30f2642dbff621b3b230316b38bf4dc3d74af093f018b819f194cb2d498f494db043408a6d4add2983cf904f082566b0a7e6569a940532afeae132b7b1240d1fea563b9d456ac5e91d4e3f177031f23c4bfcb04d267a79462137999ff0a3136dd198906fa91785084605560e3c3497c6ccd12b675d227ae46e4f1575f0b0cc1c7728858e6789c4aa31b0353f263218414b58218c387921d54a39136ab1a0ccf23e52a97469797e76a542c16dddcea202a7bcdc436b615ac9af61639354134eaf3aeb3b7fda067b948080240ca19e9d069684f89c9bcd3a9948c4504de311cc644455909d87bc2a8f0b0c852e3527c3012606c785bbe0aa0b752b961496ccdcb2cbf48ffee57864ca9256e223008c77e9b19edd2e71d3e74a0dca1652ea2379fab858c3064897569d3b5a15b06f8c6434f741bee4986ab948f2e9114171e81839d585c69ad8268d82121432618883fa64ff36b4a6a3f82d097ae2a0c1541c190997840e83b404509c539b0f8b456e29582a0c1b4bac3ec9a31c7fdfd2838947bcb168cab6f4b02f1d1ba1e754585d04240c1a861e5393806d44943e7ce73a3f41e8736b196c4c260968ffab7dc65bae73f1773899b021fa6ac5fa52785e32e921b9ff354c0385aabf27f65e932a8118de2df3ad68a6f9ed019bb2e14f9e9d02ef9eba4001bda4e0e2f06e37ca40f2ac2f0d86f13e45ec23b95626eecf0a57af480315678d1ed44478aca495b6f88249b71dc181f8f9b699cef9272360cb285bc2795aa61ee52bcfb4313a7e5712082c33bd185038e94940e6a7eea96d790fa65258f09afc1a215614bd1e42136a5c50d1740fbe0ae838406db478b6b9e624a8d9122129442995f90b9a32348b7b9699cfba37708d38312b141add8f74380dc9043eb364f7f4e3fab0a0b134de431ca1c6232c755935ac371fd5ef3ac5503282fdadc6b3a6c1cb0297d67cf08e09bf134454f3179e2f5d8be986027d054a0f74e9e894b7726d5c49411dd61353d896cbefec3dc7bdf63d08b01a8332b775a7470c76c0df796c32582ec69dfc72011290fb351e97314ca6ec0e7adb79df337463e8a3b6804b5902206d7ff666e12970d85866a95d03d28e88801cb3af3d7f41e8793720f8275dc53dc8dc856fa4bc27b5cd3b2aa36620512509ad7f23dfa955a9c974c9ce9d25f20e5f5994a8949e683626fb54c7b80a716bc174f0caadbc081851bd8e76042c19b2cab7f945a8dfd6681ea60cbd9d7a6bd206ffa106c155380e893f1078386857e8e4f8c2e4c6f14783e0232aecad3c4a3d1db62ede6f7c4f76449d7bad6b42075883060cfbc6e14b5e3d7055f297603c60e6ebe89714466b90430b52c31ffa95cf05974a07b5762169603544f161f00bcb76ef5207ef4c8c452a2471ce1866d0472c30efa37cf57075731b1828cc15a8c3daca201f3b8ba504ae17767371dcbde7c1f55053aafb5fea9942bb9343db3dbc9d11d6623259f42f858f08e9b66b3e0c2113332dc75f7fe80f794dea349428f6920efd8bf36804013a1fb192a3b3e39aea246bafad5ea5a43162a8ba598bebc89de096abe9b9c1b2035239237b19efb319fe779403f837a2562670c4f3e284d87920546aac8eacd6e1168cf0f30765df1668d7d94c454282a9fd2137d3af87e4ea4ea8d762c88b92de1caa9f7728b4e489f3ed23d25012d489cc7e1ff44c63dcf6670bb19c21050c7b208cd7cdb41cecc8c3175852e70af28c9906115e82db4eb59f64c6c92a244dfc0de07992141a1ff43805264d15268b2a98f2d4a95dc9bb6b3eabf78463607961a2fd33cb8d5750dff95969a7edb1fb609186145fdba738b5905314a01ab95217494d8fbf0277a4a44a1afff00a65942ae019fd1163570d4726a2660e996655f785ab87ea1c27704e6bd7e720b5cee380bd7b32479f74414b3d1b880d28bf1cc73a557c8754cc5949661006144a12d34f9947f17321add33b195e56a465aa4a112cd254f4e51a0722b33b7ece92588f1e5cb722c129386e754c6f75a79c5b4ed6bd0ab62d7dfeee3276906251a40739488895b30c02572ee38324f8fee1d859c2f17b51d8a2ad3d30d307416c3f25b5dbd1400bcb9be87f786a53e5332b3c07042464b1a239ea9f3c366c4a2398a14f66e69bb68aa7fe0b87bdf6fe12ba2914a7f87c6b41b74e8337ec629f073369199bffbdd60f75bf6c520ef09d240322822babca527842aa9ce050895360c500e8f4fe77ccfcf8c2e90a843d6d154b4fa4cc5f9ba9d8aacf6936a35c3b2d02ad57a8a568c4dfc98f84ce18b29833f5e0408353c63cd994933ccb8546a2cd7094af87056d90fe1537c2e01fef25af04f6575cfc9e0591011ae9b14e9d51c657951c1bf7eabca74de9ccf9bfc65cbd738be8f563ec059e681f6e738ef3594a0ce32eb495cf324570572006d9b758ca0070947a573ec643ba097c6c99f1516512c5d2f27b03c1f92be1e7de8cdbaaf79cfe60180739dddc7811bd262c32c0c1fedba53dcc8fe24bebbdf9964d74281ceb59a407dd6656e81e9b13aa88d8ad39c7d83a24e2270a8811313004036fc18ca8a8d324f48092ae14ca00544f95ab3821b839abc9ba4a273520c5e909ceb945b92dce4eb71d5b37c8ebcceca757b5d9c84d7c7554e28113402051ef326b347eda90b36cf97ac33b25f39b8711bedc1e5f06b7b36b0416a24b8e53523baf5ec3e69833db66ccc99a38f8cf76bf6a7300ddcd42db3de4d10798520958e04c0800f184f72afaf57e5b9b1889071d892794bb1c13cdecc95b1f281fcc27e5da7a9fe3ef5abfd78d350183b6dee481b0bf745c9de466bad1b40f3fb75764c52b4052309dda29caf6567a3f1c699ae666a4bf87d33d836abf579645b760b0cb18772543f2cf37363f14fbc6e98d5b37231f7207ea02e7689f4db913144822650dcf8002675f398e6f934a13e5c8ea9cd77a3edad8437fbf50836ca1b86cc4e16016b9406f88334e0000
set_option maxRecDepth 4000 in
private def common_cert : PLift (common = lcmTree 17 1) := ⟨by decide +kernel⟩

private def common512 : Nat := 0x67bfd02bef01d7a4a7d3018fde15ef65434c5d2ecdecd32bdab805c5270799e540c47d1b625175a57f3c30c90e4ef05875cab5f03c844a8a59e7e290a90a92b39d2dfacd20556db05bb29ca1b5225b9bff9ef2ec239d08e783d4661600
private def common512Checked : PLift (common512 = lcmTree 9 1) := ⟨by decide +kernel⟩

private def smallOK (p : Nat) : Bool :=
  if p<513 then decide p.Prime else if p<262145 then Nat.gcd common512 p == 1
  else decide (p<2^34 ∧ Nat.gcd common p=1)

private lemma smallOK_sound {p : Nat} (h : smallOK p = true) : p.Prime := by
  unfold smallOK at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · rename_i hmid
    have hg := beq_iff_eq.mp h
    by_contra hn
    have hf := Nat.minFac_prime (by omega : p ≠ 1)
    have sq := Nat.minFac_sq_le_self (by omega : 0<p) hn
    have hsmall : p.minFac < 513 := by
      by_contra! hc
      have larger := Nat.pow_le_pow_left hc 2
      norm_num at larger
      omega
    have hd : p.minFac ∣ common512 := by
      rw [common512Checked.down]
      exact lcmTree_dvd 9 1 _ hf.pos (by omega)
    have := Nat.dvd_gcd hd (Nat.minFac_dvd p)
    rw [hg, Nat.dvd_one] at this
    exact hf.ne_one this
  · rename_i hbig
    obtain ⟨hu,hg⟩ := of_decide_eq_true h
    by_contra hn
    have hf := Nat.minFac_prime (by omega : p ≠ 1)
    have sq := Nat.minFac_sq_le_self (by omega : 0<p) hn
    have hsmall : p.minFac < 131073 := by
      by_contra! hc
      have larger := Nat.pow_le_pow_left hc 2
      norm_num at larger
      omega
    have hd : p.minFac ∣ common := by
      rw [common_cert.down]
      exact lcmTree_dvd 17 1 _ hf.pos (by omega)
    have := Nat.dvd_gcd hd (Nat.minFac_dvd p)
    rw [hg, Nat.dvd_one] at this
    exact hf.ne_one this


private def getNat (w : Nat) : Nat × Nat :=
  let length := w%64
  ((w >>> 6) % (1 <<< length), w >>> (6+length))

private def getExp (w : Nat) : Nat × Nat :=
  if w%2 = 0 then (1,w >>> 1) else ((w >>> 1)%32, w >>> 6)

private def pairs (read : Nat → Option (Nat × Nat)) : Nat → Nat → Option (List (Nat × Nat) × Nat)
  | 0,w => some ([],w)
  | k+1,w => do
    let (p,t) ← read w
    let (ps,u) ← pairs read k (getExp t).2
    return ((p,(getExp t).1)::ps,u)

private lemma pairs_sound {read : Nat → Option (Nat × Nat)}
    (ok : ∀ {w p t}, read w = some (p,t) → p.Prime)
    {k w L u} (h : pairs read k w = some (L,u)) : ∀ z ∈ L, z.1.Prime := by
  induction k generalizing w L u with
  | zero => simp [pairs] at h; simp [h.1]
  | succ k ih =>
    cases hr : read w with
    | none => simp [pairs,hr] at h
    | some v =>
      obtain ⟨p,t⟩ := v
      cases ht : pairs read k (getExp t).2 with
      | none => simp [pairs,hr,ht] at h
      | some vv =>
        obtain ⟨ls,uu⟩ := vv
        simp [pairs,hr,ht] at h
        intro z hz
        rw [← h.1] at hz
        rcases List.mem_cons.mp hz with rfl|hs
        · exact ok hr
        · exact ih ht z hs

private def table : Array (Nat × Nat × Nat) := #[
(0x9b1841b59549fc50bb57559a63ec1ef27a40c3362cd,0x0,0x0),
(0xab1c3697302e9a9f3f2629039df5e45925077e16026908f06b9,0x9e62b99e40d31cbeb6788bab3988b4dab5ecb34c2a9704e1d8e,0x812c06b4dc75a17160100654e3bd7e5f13c5da52e9067e538d1),
(0x290ac09973b69252722c8b95d7f368fba3f52055accc894da848ff149162c1,0x0,0x1ff805bc8199a2a0b408e3c098b6957686b57b9ab33c09945b8163ccf1d4c7),
(0x3f738cb2448045424adf978c329624eb0ea11d293268e57d91f34a597f771c3c6742981b9fa53,0x20338ab3eaff4a65061787455ca4fc0b0f55623505075351a2d8ac65685a42f19091c74ccdbd7,0xc52457ad7d3e068ff392449448f9ebdf64a90dc170f1f4c9223d6f146d28c449e420b308eabd),
(0x167fb2d57df6138edf9884368037e91b30f1f4dd2c22ab31a58340a546cb4d5cc647ba8afdce23e53,0xb4c90d853161eb0de36e5af44b27876c755017ba02b5b03eee8b7f6ee69a1aa9a03d4002348dcee3,0x14eb85b03cb6de8dc51641b9baa46d3de0887b1e89bc1b6a17f74d248a489514bf0643608baca4566),
(0x11a7b9611a7b9611a7b9611a7b9611a7b9611a7b9611a7bd84b6120f72982011903be297fb12ee7692ef4e78ac9,0xf41173660ade356e440a8d2987be56a7f445640493b6928654bcf601377feb8ba26b2e7f9df5b1a07a81e12105,0x3f826e00898d62e2b1b2851ae887766ec20c89eea7bdfd8c0bc20200a18676245845f5598fd5831b6b56ba0dba),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000006a48b435,0x1674dc44095be8415dbf3b7d78ac986f84d8252221e853035419ae63112f3cc98eb1204d2138ad05abb7381eb934,0xa8d2cb57b3cadc0d741bc78ca5359699b9dca1c0626402da0c4369cf8c3048d5f64bf9bf6d5f9848439ffeba96b),
(0x2b4701a464e0f8c1a185c3dfc606b5acddb07be6d570ea795,0x0,0x0),
(0x6af23f8a735fa5577d92c7c44d57619a299a316fde0d763bd50f30871,0x0,0x5795a714a09532f40c95db102fe1b9102c268f642ea320aa06037faf1),
(0x41c5ea3e4876a2d424d22dfa72f870b56de24432918c4ae39e97d88d8abb5901,0x0,0x39807a4008c75985b96d8091c3fce3f6926b591cf07a58489c277558be92b50a),
(0x10a2ceff40d401af2850292118945681e3b248705a5b821ac2e76b89714a0b2638f,0x0,0x53ad18c0d29c4165a852ac923ce519b7e57de63accb5841198bc6d5bcf14218974),
(0x31e86cfdc27c050d78f07b6349bd0385ad14a707b8fd92bb05d008ec58295afee45,0x0,0x24062682946bae7fb36f047ff68c4df70ed8b274449867d9b0bfc75476a800c35a1),
(0x122c42ccb18a6899c27d2fe6291104f38f33456341bb501f55d77b6f3110b3466288e41615,0x0,0x10652f5cbd6236d75158a8e27cd404ce04b491238c38aa7906ec03e0dea55b93a2bf89eadf),
(0x20000000000000000000000000000000000000000000000000000000000000000000006a91a6bd,0x1336e35655c36bc860d3d1d38f19148fd5e36da3d95c25775480eff95110de17f5c698c66f32e9,0x1c5cccda1c3427ef2ed9b50462d5f5f7e7499c1562ac0b0c1426d34fa9dbc6d2dba2525c9a7934),
(0x58ba07bdb1d110c9edb7673fe8b7bc099d7231ff95aead5b,0x0,0x0),
(0x239e0c8cc0bbd7ab8333acd552301f4f3f83d3ebd8aa4dadad320c4ad6605,0x0,0x1f40339ef28937f63e1b20ddbe9df343eecfca8b930b1a98bd5aa6e7cabee),
(0x12451ec05cceb6a8c8f7cc312825a1d66fade9199df55a14f064a539b51d6517649,0x6acbc311dc87d75e3eab04a3312df8b4100dae48d1b6d0a83979555d42b4167c5a,0x4b619f166058263c0eaae7dc47053acc3a5bf94c23e5b85bc7dfd81f4fab292e12),
(0x9a1ed9f8e71829f00014e41a951f3cda7f7bb6b72967212f51a7b9d8ce92e192490cae008677add3,0x58844856864108b83fc4dc2ddc2f3aea35c9d5b0b7dc9e701afe846c7384b84a57cd4d5c72608c5a,0x79e2ca784711f7d664bb0a288e6469e88a304015bcbd76a324b5f2f3840db4270e1d0f85996f920f),
(0x201667b6bd1980f5b59d59765c8f5e1cf7e20d5449e06716c5c85ec8d1c1080bc8dafc87624614e29e3137,0xb1cd890653580b99d075b5c6934bb1c31b4914e6d5c61bcc17f2f35c44893bb91ffaa3f4816a4078a2475,0xa9210434fad970a82377ae6abe9eff1d1988cadb4890750c79b0b0bf7a029cb1cfbcf36e0e8533b26b594),
(0x675b2f24922135dea2950415c363379f0ad6681b7980b02a81d4aa1a3a838f8ad43bc454a8621474495904e4089,0x3870ebf5dea60f0cf35c36bb8cb99bf66cc04ba7e3f234e9925fc95ef10947e9db2ed92004740032ff2ef1f76f3,0x577970059ea24c878999f0c2a78a7431e2c6bbf5724be5339a225dde85d6daa7a708a06c76dd1eb3f02a179efd6),
(0x87a7addfffcb96b43563955c90723900be3968a40f78e6ecd22b5bce5c7dfbce4ea18fd106754024436ecbdd00a2d,0x0,0x52db4e9dc37ec8936b58eaaca146d3d5ffb912616bb0f5fee1c7de7b1601c1f8a3df1c841f935aa84e6b624f5a426),
(0xa582a8c3f8140dc830d316e5ea8302751c76e46009da21545b294014cc1e760c93dedf41db48f3dfa123e289b81b8c1ee1,0xa445beea0901031735f299f90580e051847bb4aa9a73ef7c27f3c93b5ec2c59fe6f6bc36258a6c8d5fa9da9216efc860a3,0x8901b6c4205d7caa7ed559f569e14ecd6d7a11a9143b03959619b68c30ab6abd710ecf6d821884db88f5cae9c8615a451),
(0x15c59a2e5d3177c0e1261c55be5a79cf8e33d92c399c94097703499042b3432eb26b977d32e8ef244becb8cfb5253b148e07e327af33be181,0x88f94207797dd5b4874f12f5aeed4ae54ba9cc054c764c141d3d467e550bc1ca48de06c117199acb1d41cfe0e32104920772c52d0faf6c8c,0xe4309648bec9fb0bae20aa0ac13d4484c7be60dca12fc46eefd454a57e65bea6761831560ab2fe0d8d29cb3a6c038cc802de5648dfa181c4),
(0xb65489a76f6c198644868d2300d4ea44f43ead26a1a90aaf13b283bc22b3e26213a9fc95e60650a1069fb3578e9671bf51b1c4850cea52740c891,0x69c13848a7cf46cff7cb1cbc394bdfc081bd1ec0599259bc4e030363abd6586c4391e8868b90e9236a4a00372e9d81fbedf7b537163d654e84830,0x96af04a67ac47e3b2de789f832502247a70613feab3a4086bd6f18ddea56390fc536cdb29da2ec909d1cfc2be2bbb9f3cc28f74dd02f1e36035fd),
(0xd312d3963af862b8db8848b719549aded8c52613b89568109f0410294d66eca5c04bb1423d9afd50d03803e54f54aee4b368ad1d951871a15cc21483f3,0x25e241c78ade3de15f6bfee60efdff3d079fe958aa99fa28a078b266afb4015d4e69f1d89334390ee15f9ef5c0bb82d01808661e754b83f45fb573ee96,0x56d76bec4ff0ad0d25f59449e041f9a73dd39fccc2273460dcce60c3eca2412a0130122dec6d283cce22d84af0c1b1c365d427b7d5a06567f6a28b9e5),
(0xde939bc7ddf2f4de3ab911c3a238161a379f3fd25e6d9a7e8d9eeb93cd5e9d91b6943be6d7d5988ddd58341ae8ea12284bb203089d5d1bb228aa5d60a06e70c4dad,0x27b2e7ddc644b4da1b96696108b86ad3305f49a7702cf7e41838421c750dac18939bf591e7ef2a9df5b5f147ee8a5bbbc3f7a339ee80cddeb2634c7c4f2a9b67683,0x1f234ead47f7d65fbf70299d1bcf1de1a7afc90326c0435afc446c981df7bd89be3ebe6108eab0f1608d99910041b035e69590690d0435f709faf592ab3ac5d228b),
(0x1804adaf715357ac7b16388abc614d6294408f43137093cbe808462bd30955c0d94c00d7abba1a6dbacaf8b809e805dd53ddc9d9f171a8a2367efb38f1db5321c770b1,0x15e51c77c016fa3ea8bb56919ded21d949f1f3b9700de8857f0a7e50e016a9f0d8df3c1a81e184d71149545dc8d49cf4efbb9c12369eefaa77aeaa5eff1bf2a8c73f49,0xc2bb38e6bf67e49133a14bf00046bcad6c9889f9e810d48256796a90d926f5196ceeb555f61dfbd4425de71418903ad96e362c7a55ccd97f1b2faf8346d340ce75d16),
(0xb99daf9929d0cbaaf79f716ad75f2def102801af27ae8621af4049b7b9ed25c1045188f4b58fe6f039d935e4fdd9585f005fd0cff95355e262c2c8a0a7b38757a26fa3a55edb,0x8dc2c60324b0f34243d668c184e9f2503663103a68560b6afec77404fceeb92f5ad494e4e212e1a9e4843f8f8330690915081556b9429500494fd55227ce90eab17b4da01b9f,0x2c633399c3050c9f9454aea2cce76daf6cca301e3f50692274eb134b1e01f543196962f83be0a02ea8aa02103d6fef2af1dada9b415a8935919b1b8543b225fa2e0f35f5efd),
(0x1492d3f2dc670ed2932f798c0a87af2d68a5a4716977209049ceb75356b205f8cafdd498132b38595b53b6c6d738df9635db262abc46d6f793e96ca685a859aaed19a41d46631cfdd6f,0x0,0x2d74ea19af27c484b14c32c5c26a3407fa153dbe7d838ecf4803a47ae78665d5d7bce8cff9ecb82199a5928d3670c4ae59f95da1571a17205da69a7f265ff638b4d9f6e095b153e5ba),
(0x4817d1e5842a79d2f873c4bb80ae1dc6dab7fd6a06dd64b99dbf041e862ab927820056807bcd481777b975a621c94d36142ae7c788b8fb071b65310689e605e2c14a3e60e872535a0a0d4d0fe27,0x0,0x331af2b9dff9312d710e728b0bd0c67204772363cf21573b73b2245fedb647b98903d8f636070fb0236298d279ef059c5fe8b4d3486077631def8fc799befeda90c19f38462e826841727963ed0),
(0x5009e9f8b6ee844637f3cf1f4709ce71005d1aa91165154e8ee0cc9bbf6638959bb54e091ef25515a425222c94ea9692b5f3af904d2bbdae9f8f2c08a2a5ce2a730b448ea1a6dcb45e429e4395aa3099,0x0,0x44672e01548c017f467c3a0f06ab40c5de970cc85a1a88b7748fa1bbdc774385f43db5dd819d9627e397ef10052ac6d0da7c0fb4e3c04cd13ab449714b0e1c97f8cde4a55b5631760e702d3d3345f125),
(0x2095392e4ec032faf1d1118634943ef9426ce6d56963cd5f7dec056b3b37a5f2ef661ba7788818a1127342376a8aae28eb37b039e1d2164e25439fc1c81f72ec0b71bdcb1151282348bc1686b0247f711c815,0x0,0x4edcc2978f5b220eda00c67e99d1ec008abc74704642c288872a259b56d00e9e373d100b2a33c5fdf56420122d7059a8af0660625eeaad61e3123368777fc3f9eec0aaff2a1f68a2186e3ccab2b0694d61ac),
(0xeb7455e51234046647d1bb92bf9405d15a72d553ce44a3e73e03c068933c71c336d8ed76828ff97a754586be7f97943742a3d27c17802373f4e54ef950c5852b349d2a54bb032b985450c64ba72b92646db0434b,0x0,0x8cce733951b08560e1eedb1d2808367ea1c010075cafe670fb53de8f5bcada802289c1254b65fa9f4a381dcbdd6a7a30a2942bf93ab69f9dd285e61de4ee22ec7a0a5780f3b9958c040b6283f0041f9c3b5bd225),
(0x167eb1cd51d1baabfa04421cfbd76cedaf5f0617e728ae03c8967fab8565f5c2c2e9263e530943a6213a8683030163c523f27f825595766ff375469860bb45469a0822804a865daffd9c28d35f3a634dea9dc2244d06f0fe5b47,0x134d0a2c86bae5e05de18aa45019d32a94ad9d15fd949d714cd0debc67fdc4c0ec65c13259c181ec17206ebf933e0c4ccbb988ac46d28ac20a08fceb9927bc2c586870e88f981d06a061a8c035f390f4105a2e64b709483ad93e,0xc417c85e3bdf65de8552fbe7c787c63368e4bf13b4b8bd6d344342c8a9f42658fbf3a7146635b82c9739beb41300dce43b076cfab59cef73873f87acf42a7cdaaa3ed6190dbfef4f90ed9afd7dee043fe744acb22aba2ae6843),
(0x1230aacc35ea1a5dc1676e4a3b3eab8953f467853a5c7dbb305948c13a8746e7f7a5460d77187e35d15e7d014e703aaeeb066e85773b9c7e6095d659a7d6e41e0477a49cd775b8610ad87389b2fa279fe285c5e9d7e1bca34c40cb13cd,0x0,0x437c51692cd3807d7566ba952e2954419c5abaa3a705bf8e6ddd1bbf6603d012b7a4f7adffbddc9ac6598240b1aebc024c5f654e08d1d48370574d9cef6a5d88613ad298080beea72ebf0b4ad219c5ab47c8895b40c2a14fce424fe15),
(0x7f3e674d6ff5e2cf7c4524b23ebefb37c59d0bcfb44773a2354f7d79a25a73463f2acd778edf2e4962f1d9e8d25154d19815f58917e439012ab25c0d44b2d1ba104a00727e2d65c6ae4e48e6d2bb3802fdb75708ec011a244e540c1bb7b88c5a249,0x2577f8ed3ad83640340cb4d3638091727fe312b4e3be8375870190efdfbbd07dfecfcdc2c8ce0ee3f65acfb0a37c469851faee6c052783f0988c86e67716d2d1e93cba77daf17c9e5239e30dcb392b74837ef223bca38016916e089923e463f4908,0x40ebbb562acf94735e36bdcd3bcea7dddd0e2a2159e42913330fba7f059610ac93e0e18df12842f79882c9dffa02e6ec7b1698a16d1f6e39578b2a5ac6ee99af61a1ff0d5572a36fc75adb412d715dbf4acd86f7cede0f93fd493881996df211418),
(0x2a37c4664155a4f0b74b30dce3b17d79d120cb1b39e074eda1900fb18b4de29f1e95438bdaf72c6b79441e3caf47dc144a5919a5a6804b0458233afdcc117ef541ddc7cf30cb70bf987436f270237f93cfcb7154340d91b48c799cce115b5d0e2fe445,0x30bde631508dd00bb12071615b472f2599858b7eb2c154b28bc232560644dbb9759688eebc4e38d6eb6def1a255d88a2b81c273af2daaef7aa82510781a7047d3d591c1e155050676b487c67769a928c9fe2da945243f3fe1269fa11427132faf8fb3,0x15e61e6b7bcbc9ade8ec70c133cffe68135251467969ce21ad7fee5819a5393d690cbb0e98baef927c4c6a14a6f27b86e681b7055df26af7a0770653034b38ba19460a5d0456aaffd8e82279e206473a1f60cc9757de8aefe12bf2c1adb6365323ba98),
(0x2a06c9b366b3d8945c068aa1336d548f3ecd2c0f974a4f85f9df9f8f5653454333fac8607db623a8f0946e359ae081b5f6cedd3f132e00ab9cd72770e1b05b48723b4e53df1d1ae7228d468def72d4aa8202cded52f9eeaa67cb7f7666863fee9b8a4a0e43,0x0,0x17c09a1a2fbbbc73211de4db102fafee572fdc1fc20eec2518beef14b5819f7d0db935fa2b959c9b69367d6e15625d27175c70b1a66e3054a9ae3147430eba012ceb609417cb54ffcb8552b6eade29eca6ee2d9527e868788d2d76d0592f7da80e1f8ad68f),
(0x516d26cb96fc739f724cac9853a3d3d589ad855e351ffa1394214525b741563234b5e43af390e517521f9587dc12fb508e30cca3a9bd99695646a178cf3cbcba0a21cb7c8a335b9b6b434b75415a7fc3235384963eb205379833cf176670359b98c6e0b6d37,0x34a18f1f81eddf2c464dfa7fca4d32f5a35a03cdc933fef233c6bf12884c6c3b3621912525a1f971b25c81d8ff9fe72216a2882c80b9ac824ad4a57be22441a1a09e1dabe4613b3cc1803c9c3bb3bd76256e9d9237925f123a4f397efcf476c2a604e72ea33,0x1ca7a82ed00a022199f4b21645161465845d3dab420e55c4c5725a1ba412f4417cb3675fbb2e05f5514c38d2bd1289b5d02e61194276edf2e25e345b1bcf0a0e31fe3933e8e6a2ca5a2dee89c285e74adedbbcc702c2fb8d00c43aa6921f62d2d917776a70),
(0x2717c023b72ef7936f4a3a4ea18b4fbd05696cff39afb831f7726d54668c23edca7509b8d2b4bad18f511a7c55f703b495a5031689ca1b5bb026f36a7437f70c925c4d068b9322a3f5f91fb3d3ba8d7dd085d2daf6452625117a70c803c21b3edef00324a50a11c5,0x238f9aae9d49d5cd5f4b1b0726b9bfd46504d1e4ae5b822295b2864b45e9c022eb8b6c5c3cc44c6b4600eef7e2a53b68a31742394c51f1373f7e531187a4b4e83529f1334398355caecf534ffc24eefdac1a04fec90007597b1b3a6d9a13afc15f15324870082955,0x18cb025f2260f3da04a39905960838a4e7ea436158b30e82611c72d5754386bcae8fb29fca3d3d99d668ade61c8d47021aa7bf60ed2fd48ddc813e626f2ceee407279e9b50909f180a046552827403400d66f2c5004eeb71b1792c0899b902670f6d95fdd3c8380),
(0xddd86c773ea6e660ecd30ebbb3e7f7767f0b7add00cdd1487f7b28b5f3e8e76edebfcdcfdfc1b546fd09d9866a5e853df1b8143744cbc7ac060088d79a876d0382984b90b9784dc72ad182d1acc5bac9c3a760c566504270fe3343a37d93fe69187883a3cf2a5fb033ad0a23bd,0x0,0x4522d9450c14a755e1df67d2536ca4e7b2d1cb477d72e48dbd31476720b1ab26516047eb411f3005941c51655ffc19d9398c31837207799feaa52a24c261402f45e56d9aeba46082338ae053565434e67c324f1398eab4f1dfd011a87ea838fcd47b85ae4fd8c5a25220511b7d),
(0x187b21f828a9eaec32224a60369a590ed385044ee356b6584011573e142a7389fc14aa7630712041156c5641153cee3415ec903b19577ca43c5a9fc0fce5c0de4602da7aec5515a5fe7efd9f91a937b6e34f619003ab07d355632482b09ee1e19db4b3d73429ada5343ed9bcc17b9,0xf47a2cdd3be74ee2c19f9355018b93f65e547b18dcda2f09312828f3a4f3641d2c5a92d9c56f70e1225275bf98f3dc960e16993807819b947058f8864fcb6bf1a75b49cd039afdac1d0ec5568b35e16e736e2f06894c392e25921c2ed6fce8b9acec72fc2e6eaf93718a97b97da9,0x3f08fa763e3ae1054d25c76a8ee22453d878fb7ffb504fc0f962abc22c653853c264f7ffa4daa433821589f40dec9e25daeaf6d7e2fb5250131b6483ca47224c0abd2f059716ee4fd405092498c725a793a319b0e825084a98df01444066c594e9231d08295da4c4311c6e3d041d),
(0x11d10c4faca72f4c94de26002c2d1d5c4025da7f8ded007edc81c2366ed21bb564e14321ab101d5282849d97be27fd4e690441e1435dcf6560a7996d499f614786307b2d233571217efd906b5a83fe03465dbfd1bbcecc89972b82f73fec795505c8fb2e12f76d13aaeb904d812fa797c541,0x0,0x2edac12fed4d87761743448e856d6f0d8ea8b46ebf6449b08576574795f61d5046f7d6b801ffce28bbdddad153fe0f02edbfb045de909db8b3f838749552728bb82794e13e66f24b019f83c44d770e160bcdc25fbaa6aacfbfd174e2ad7b169e18ec920fbdcdc3509a10fc8e5825c712897),
(0x34d28cd6e27b259e3f0067c8058b7eae06c15c240c06b7abe8da89fff527c6fc512c3230a1364971801692bbc31674f68c74edf22997841b8eb9f7a6aff6a467f30a7c3a665681705f6540b68c730ce3431af04be42ca28f9d85cac99d208571f18567257fa446e01c1658ee3d6162e6f0fbaa40327b,0x0,0x3000d7c0d4559df0876fe9bab95773e7ffcf634da322c2a1bb2a7eb16c39d77fbb3d8c6acc67424548720d5140d1c23d818dc6c13b120d9f4b8c865152b46f4350a324526af9e60b9aa6163ec5228bc70db988acd51e54f73a437d62b6077eee393a4803ff3929573bfc47e271e2f27049ae569fafa6),
(0x63245e0f20bc9a2eeec746c94f483d17a8f5d26c38026ba34bde8c9ac3a5545d7a6a2f837dd3e00063245e0f20bc9a2eeec746c94f483d17a8f5d26c37813658f29786ceb6615edf982d8808ea9581ecff946b4ba97b22dfa46f601cda13000f0bcfc04d2a8265aed34d6023792db0b8dc94ee8cd67639291,0x1ddcf8166d25d5191d0de6a71702d3c44bf377fb4eebdcc1e3eba012a50b93b7cc61cfa09d2d548ce07dcf5f5e63c1d2e7cc2743f3ab3f2b976fa741eccfb80e998b3c1720909ffe71bbd9adbcf1ac47830533442a835d5029e51da132a1a455e6562be200af66aecd51bceb7af56e529cd8428dcd7f6d2eb,0x588e6678a728f4b8448f220f08d40d10dfe35d8de591ab13ffa41ee718bd45ad62009ce56ebffb40f73647d3682ab60429d0c306ca1a75736be02b7b09d9f6f8c50870f592eed037834085cdfa565ebbb28edaf884343a3b910e19d7b3017b9fdaf6947f2700e238bde8d3f04ff07d2d91c15c666c53e3ec),
(0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb17db6dd0d6f992c3372ec6ba53f881b78b97bc9bee2326166713737061fd2bfa4f9394658c9235052445632d145e77c4d95be1cb93f0c7d86c4ec6f9f9,0x7b4d96a7e5851b04a1718122aae4ecfadbaa8ea878fe21382c3c7799eb2efbf35703068af4b14c35eff1be4693e41b33f59b4b0754d7af5c4174e924d94e8dae1e1c6abb353026d017ecfb1d89664450999a428a34c1307f260712e27067ceb8b3dee2b4b376e49864798f3270663354dd8d4ee54d78b780ca60e,0x4db79d65f15ab25115bdb9af5b5fe31ae564702d25e81de11a4a60c5cb1f2ad25ac43b0ca1df6bb8fe45349e35d57b41f5ac2db499816649d2ca679e8d7dbc5d181aba537b3e4a56444e5cb66fe991a0d65022abbe49b7665f8e481fd49d310abe8067b49c1e3f4cc8cfdcfe372b8dcd6a293ddf55aabecb914ef),
(0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068363e83,0x2b506a7c3e4ddd15c2b29b6c660a4e52baa1fcc7f8bf4f898fa394e2b1fc0b86b310d74fefc3916a0d8e80a08508ab70c5b7f8a37cd9f4ae76f283d31e6c29c817b20d39cd9c1790acf20e6e09678259b635d428970fb13c8f769a0fe922a8b9558eeab86c36482f19e9abb3fd18ca979abc2a2fb97ccc6bae55d,0x78d48edaa297652bcc65d6c57dd9a8f6d4b4ac6f39683208f6116a79667bc24769453864a17331c426a1d2ff0099836604239f62aa0f4165e8831b4b65687ba8f627531ecfe706fa731f190be20a6cb348067e7e9c75153b1c9ccc1e70a3aab30231fea362341134106f217edfc256b899592b3758ac93ab102d7),
(0xc152602c581ad663d35b88cfb2c765ebda2a2783941c75,0x0,0x0),
(0x3724b8267c0a9e3384dbf826fda1990d3f25e54501550d431b6f675,0x357cf62f9672600ef3ee0019fd9a49798a15a02244745a3ed8478bf,0x2f84c326f0280120825ae8dc86780adb3c5b43f156ac6df7bc3a429),
(0x123c80ef2bdc7faa1cb2fbd6d4a205d4bbf8697faa0097548397a1d82900363d,0x295da44a4741377cd2de590df0faf81a380cc18ccc7de04f483a5ba533e68,0x10b514e26569805943e8f7f3503922778c2fd4e6484d2da23cf16ff86996acf1),
(0x2a406e3a227f3f4901be2fbc1d65e3c2853efcf4a39285747b3992cb72a6ea9d9b1,0x10e5ad75dac67fb1b4dd503a1d5dc051de6bf75f4ce5f63fe05b87c1fb25c8802c6,0x148e4e2b265968a1e5290005103adf6bd35ff2ed4d116b3e2fc8fa0c1aa70a068f5),
(0x4dbf3a078413810ea12d41c361021cf865ac881660d1000d2990788f2ff5d4caa074cc17129,0x0,0x32fcf3f7c9cee62c212d404c2767aaee03afd549184942593e5dbcd9ae761721a2d058d4c89),
(0x1418f793235f3eb3751fffe8ee5a98d721e05a6aec9e3e1875816d5a6bbba1f7aa251fca1fd1697,0x0,0x9af4519d4ffad5c43415d936d08a049f1aa2157de43cbe833bae31484b1e57de787f028a980b99),
(0x150a232e0907b5a3de9d7fe7d986d8013776dea806b86fe94ca47ee505d36cad75ec80b9293356129,0x0,0xbdd5230013e7b79efe6defdd975cf40f8af53337f6a8ccb08441cab0a9d3a02cce141c2cb69619ca),
(0x295fad40a57eb50295fad40a57eb50295fad40a57eb50295faf4f2ddbf13834ddad9e56caefb123fd74669de51b71926d1,0x2446395287c139f94d8aa30ef91ac088052e0050718361e9102d8e02fa49f96ef0fab55a3fe434f5ab5e851d049e4abfec,0xb8af07a9126f367765be76fc489fcce54cb37fa2916c9108c5590d911f44e1d2c3724316a52f5632a289a153054dfc327),
(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a7f67c3,0x1b05dea1d552ee80353df5c638b16e6f159c39f8c8c6d53aecc8e5568fb90115fa6b07e28684fdc9cd70fd810b941b985e38,0xbb847e09ca2b859b9817e9067b32338eb4c3e2c50482a16cc4cc4d32f2d0d33dc7f4c8d2017cf178c9d1bf9f223d3e550e1),
(0x2164d71efd132e46299e1764dbb79b5d6a6d02db6070dc249,0x0,0x0),
(0x40000000000000000000000000000000000000000000006b9cbcef,0x4ce9945e025a888a2528ea86ee63f46c16b148f6a2bb0e83dc80c,0x143e6ef3222320646826e41025292d3f169861f9689f3e5b11e13f),
(0xfeda463bc63e150c63b4b70cd605a47bd176dfb6f0876ff5,0x0,0x0),
(0x3b04c5aa9d31768301278413be19a129d84f4a2c49686d242dfd85,0x0,0x1ee880065a27bf7c36df66bacd8432d62cf06ee154948f179485f8),
(0x144e4777ab4cf1a347fb89a0e3e20d80eeee81a5d994ad2037fa86b70ca5,0x0,0x511650060ffab26f83ad1e3296f27ed566e7a398fc6fd611601ac9e4580),
(0xbf215de16c9131b93a35147dd8d1005d73b844f0aaa5293e9c30e6950868a7fcc5f,0x27e78cd59b42040edd2b77a20743da33d08218425484b2e2401af852fda33ac2da3,0x65a90446dac259ec3e6cb27b485a27804f4e2a1c278d919d87453b6c6308d5cf8a0),
(0x227997bc02222c750604c5033714aacddb379f39261e88d5ddfb46118d08f06a62c366b,0x0,0x45d061ea686492fb031c96d8a735b9da3f6594da41f961d316def980b80cc454da29e8),
(0x540861da45334c5d3eaba037d6426055c65795c73556a04aab98653d5ade47e4b45c0e1f,0x0,0x3dba5c89f8795070cd6ea9d442800abf053b94ffe88407e9bfcf6a617b69c0a7abe5b19f),
(0x4536b3af30245a8d32dbea7faf7c45a2540470d1786c1cc9a031991f647f486f53cfd18cd45ff,0x0,0x2e2926c68773d6df1c7a2dcb3ce7a912aaf974b20513e659ca76cc6a3b8236c0026d61abf202c),
(0x200000000000000000000000000000000000000000000000000000000000000000000000000000006c4c2555,0x1ac5930a3d127ef7c2d947a37e9b3bfab9d9395556b724babd5bea65fa80b2903d31a7dcbafa276ba688ec0,0x1f54c7827585a1e6072f4f22acfa605b462221720dd60be0e21c892b80afa3d44ceef6bd8a5aeebaef4d1a66),
(0x2ff254a0836aab632c800e8cbf1fa7ef1f8664aa66a76906cc3,0x0,0x0),
(0x61ae7c96bbf1b910f6c1d6232780de2be12d1e8ca9db336792506f730ae899,0x0,0x2ba490a03098a5741da4b84f921281472305ce4e9e183fd745808433b3a07d),
(0x1dd09106c5722fedafa2ea97379c0f3fdced7ac2eb5b6e5707db6d327a53843111d,0xd2badd22cde90368b526bd57cff288fe0d1b5558bae373a40c147ae88d68e8610c,0xedc290be874e196986411843f8ff4d769ab5c323775c8e2a5ab8a7b8f43a37cb96),
(0xb87a8159e5b2888eaec00b87a8159e5b28879463571c693afdf98bfea544701b960f,0xa341deb2c4ec3b050b7e5db6df66deb12ac8be8f0e6f979968a5cb6f34e0a106d9af,0x285a8ffee770235c442cf5abb757c06b978f3ada412f911a169f728678e064a05cd8),
(0x40000000000000000000000000000000000000000000000000000000000000006f349d73,0x9e3bdd5f5a462c68cf18b0839bf850dc3b2e959b0433fe969c48b43e7266d639062212f,0x2d3d63e3deeb2f7f1104b31db26c3bde6c4582977a39a3e6735f41fb3617478a2796b4c9),
(0x2012a6ffb085ac7c7ab20372c5988f217b65e2e61ac0169,0x0,0x0),
(0x400000000000000000000000000000000000000000000000703ee16f,0x0,0x64eac1ce77a3ce1cacf80cac1a9fcc8e50f802da0860ba9af08603f),
(0x1376940ba1fbfaac313a52d158c96e5dff80e790c8ca7,0x0,0x0),
(0x100000000000000000000000000000000000000000000743ef22d,0x0,0xdf6b2d6e7d77532bf46d8dfbf1f0f065471a6a17bfc41019e2af),
(0x17309b7c464f848f426a51e0728351fab68a7a5f63071975,0x0,0x0),
(0xb19c463b96b9b233001a30cb5b49248c61615a354c014894a019,0x244b4f97278f7869930c50df293126cc625a07d131d11bcb49a3,0x7a56943f4f2c783eac9eaab0338c588bbcf6d2230f724d9df9a),
(0x4000000000000000000000000000000000000000000000000753a1b83,0x38828f82cd9172b83821805fd2050962feedab787f6cc6629c3cc974a,0x36ede9f45bf7dfda46d33c58818db58ee023a6e9dcc73c62164b574c5),
(0x2a7c83028a1afacdf28cb7e75a0c01259c74a82a8b85,0x0,0x0),
(0x1c3f8f01c3f8f01c3f8f01c3f8f029ce1db87746644682965a5fc11,0x20f8116dbaece3413d8a24c4469e17676f4d025f5c263d78fe54e0,0x1a5f62e3ce44431760562bb1c1fbe0b81e18d20475cd82930fc0108),
(0x20000000000000000000000000000000000000000000000007559b251,0x124725a7de0ef728989f7c0fe226c41ca2f4bfeab0e4b0017fb4ee8b,0x14ec29f9b4d5a44b5982481908f9d3859a477d240500638121b053a5d),
(0x3d9c388f08a6c697044bd5aa54052d3876d4b42c07,0x0,0x0),
(0x10000000000000000000000000000000000000000000075c50829,0x0,0xbc63fd2ae155c8f667a5e4a46a1a0f208e64d8b07075a2d6a4a5),
(0x61f9fd84400ab374a05e351cb9bb8b8e321528efe9,0x0,0x0),
(0x100000000000000000000000000000000000000000000000000075cf9585,0x0,0x29a77a334bb6a38705a7514bf6d8901ba7044ed992a05af8f470e7cbaca),
(0x3a2b681374f9c19e095cf499798fcc801cc0279025,0x0,0x0),
(0x6f29bcff9dc4c3a71bd4b9d8472be9d36b30afeeb861d16f027ad,0x361fdcd9fc3c441042e89776f0551b76bf5bc5aab8987f9caafaf,0x15ee83238a5848fdfb26b25ba69d00c4dbf157c725bb7d26cfea8),
(0x8a0c4b2f4802dc20c435da92afd22dc1ac1b11714603635140feac0d5,0x4f630053e0d2cad7284ada50a7ca33dfdae708cdc44ae47f64d41c1e7,0x797646e4b0cb638484b0c9ff7d4bdc1be10b6e5ce5af83609800a9db8),
(0x61a869cf72fef3bfa9d515cbccb52a8330138d4c7e3fb2fb0e376a3d65801780f5,0xb7974d8054d991633bce29b5ab3ed5f9a155d0526a5c8ef092f6db68931d25b15,0x21ef9a3f6e42d3ee49f3455d586fe34604868a648b0f2516db73235854be03b0),
(0xaba0a7d7157464d5aee317d5d8b4766657cd48a1ddc10d88229586d126109046c1e07e5f,0x0,0x8f8c44d9be90d176c8343216b41faa80d56f6810c813745b8b6265a224c41b560c463132),
(0x208ea9d6bd01e460c8fcf43580ebbbb5ca07e1812c0923bfa4f5c426eb9e2f6a739a32d5923,0x0,0x1fd41bbad60d325410f58a8a3241de073cb262c8e26257e4aff1febc47cddbc677abbfd658a),
(0x265805066799ba77fcb5e99d0355a1929970481db72febcdbed43672e04d82f4e3e56943d49b29,0x140dc98daabc6f895fd2a87fe3a040bcb7e2681be7bd9d62e4b5fb7a490597efc86456cc73442e,0x173b88cd1226eb6ada8fc7ad45d8388555ccbdeb2045bcb835e672d2b97cdc1d346a51576198af),
(0x36fafdff8f71152bd971c22a2193e89c7d3e9b22701d7e94864695a7202ba578080799c6aab5dcf9358ace5a85,0x4c434611116b4b79f0d8903fae8401cbc284ebfb7c8352b42a76060ef8c0b7b3dfc271072b68012fac2b1ff35,0x55365ddfa49bbc13d6e3fb2b548b419329f0a5680f7bcad8317bbc266b87e67fedfb9cae033e1f53c97af0ffa),
(0x1b7d7effc7b88a95ecb8e11510c9f44e3e9f4d91380ebea8774d88616245f1c805f2014cca54f2c0f4752fed117,0xd819b5571f6591235753469382d8361ca9a768bf96c7e203be8d8b86123e87a8444d3cef4050a84f4868aa7445,0x1a6911335ebfce3c47b318e21a1fde99ebd3920c42cc94d590fe6cfb6a88839fb4b0482da1cd33e264b1a799ac9),
(0x1a7bfd443bf8391f7d7ab3f899f4d37c2f3c2acff644d1411db71b8563a9e2f4ab5dd5706fcea50c5a7487b8661ac599b0ce3b9f1921,0xab981da98c1b0c9e34d2191ebc6c5d1db6359778ffeff5ce99820eee84b1a0f6162b8289bd81574c2cccc00efb8f45a2237fb936a71,0x10862b2dda36ade07859144331bea764b876241aca2dea963608385b95243ec884a48aa7200c198e9afe41a5f0384b19570610d0558e),
(0xb7bc2d09600a0c4a7683408cac127b2d87b16902bc7d6bb3be264edc4dcbd56bce57b099358a6639b236f1513fdd9d5a01bd913b2e127,0x0,0x75c020812b7f8f247e8c4f7ed407c2f33aca20c19a20b717e6cf1d41c4e156cdbbb9a4cd07bc29f87e18179c23f1a662783e51ff47428),
(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075468cb7,0x0,0x81e3fa5673dde817f47ef7d5efd135e00a8f5eebabea598949c19862f70d2ada4ced0b71ed566aba9c14cb5597268f44173c8dfbc3077472),
(0x13ad360ab4be1e79ee72cae2127e3237fb140bf619,0x0,0x0),
(0x4b57274ebc8c9d84b60ac5d440f8347c3c51778f31247190355,0x2169481010f19b90250087734334130da22acfd481a653d9d7d,0x1d71b69ea7080388ec45441efe4d84208a1cfba42803af80d34),
(0x2a5e7e6fc059193e39a8556449895657213d95c4a32be438a37d1c6a50fcff,0x0,0x2495e3c53660908c459e4a6eeac7e83fe8f567bcf4341a49f609b8e9eaa37f),
(0x17d5271edc321e33006eb008695d4090902b3acc147050deb47377acdb7ab6d,0xdf8f885ff84b44f1510e7a97f5db9aa7f01287b03e2cb40983cdc0df4c4eb4,0x16bf2fcf708895b3ab8dbe96a46172c8ffe5090e27165fe7d28687c36afad50),
(0x54c69052dc3c0f9fa3dcfad03fc93b72ea1607a4f154622d8c9464569600b70a39bd,0x0,0x3967581e7d142bcb6ad35f3d0cdcef42f1bd5a6e591f267580773f368daf398cf8bb),
(0x38a9302e29c568bc3e1283846abb56441929df399af2a6c8502125d2c9fb34a7c5f4bcf39cef95,0x0,0x1633b39121823783036e065cb1329ed80cd493354dff91bc80ff0decb53ca53ede073db60029a6),
(0x1457f032fb8853ab632e24bfa21647d1ba70e2bd691ee5ffbac5c79a8da4b283adfcb1cb365444771a2681,0x4cfd2f3c03ed2de427a78eacc9ce6adbd4a346f8880c51c1306ac7174e0b0dada13e1f76e63105cab22fe,0xc34f269e4d3b6db9655e6c4bf6235dc9d817d093576e9531a4aa799a984023af9f72397f37083e9df9420),
(0x2910111fad728c9439540ccc555a7083aa2c7847eb2f1ce23ebd108bd7c436e99527d5b850b76846e5bdce6631564753,0xfca2567a8798711a33836431ff64222eac31465b03222b2c405c725a7aef6e1f8b81f4aee3f8d4299415ba81136797e,0x1ac0470eeee0f656eef3023696a60f89575034dfd1a9d5df944c41e8f6bd885a8e7060991963b344eb02f6c2d76f0aa0),
(0x278abe8b3f1a5630f8bf59d4e4ea2204bd8adedb3d19bee955f71a646f6055dbe5230be57ab4b1ee56990a4958ceb68621ea26d,0x1277df328eb3d2b1390f0ebfc0f93413730dcae777948500ec1c7705df18b39db4a40bf14959e27a3f3affb435374ed26ec1693,0x20b0119d5d2203b992500096a9ad83dd767f692bbc6e5d0f38549ca36c8a2aab79d501be7f3d42e3f738e18a4bcbc7deacc572a),
(0x19b3a0c8ed7da9f2b62f700d81f3a7ad64617d4c7aaa70e6fa46cbc047f0c32decf4279dc919504aed8f4d1d65bee5772888c1e2db1f736181,0xc8acaf5ad508e603c5097e8364bf345b44c78466d0542ea54abe469f6388803ecc5bac62eaa201730f4ef02b868ba490530fcebff06411386,0xe6110b59b4ce8c6de009119a76f1106ab9a8ef2c7e6b19d3a4dc852bfd48caebcfac122e9da3fcad66b66a0d09b76c9f123ff3c22eea64dcb),
(0x308d44acd33449d3a7e3dee692af6c738c3a7b38e0530da9756493796a39fb251bcc8de00d4e0b23ab2fc39a44c68dc1e855273671177834dd756ea5171ca46d,0x23804bb3727179282a15a2adb3a222a207e88c10709e72bae743748b386089be2f3c304cdca820d6de268bb65cc0a80ffd707550d2a2f1edb588a8ebe764d662,0x130269d5661bfeaaca6e5f434d9e7b95bf919a5b7b120cda7c5d8628fc57728fb5b57142e7fbeb3b1c6c116605409f3eda914ea3acf065891ef34476ccb07efd),
(0xb435e8fe06321d6226320f910c4635676565f4eb9cc8e53e92659e4df1635388bc583518ba7db51c65917aeea47cc1aee1cddcce5dc26dcec13dfa1d09939384059d,0x9ce146e8ec4d3ff133c5d69162a604accfa55083d3279bef3c26f67e3cff4a2f4bc8ae2a25dc07da41c5f5d7360c04c600eb66d01029997ec4f6f91bf3d5f27e35ea,0x3f7ea628d420b38d0d5ab0e56b714f484e4e5823f1d2623dad813a7d9a72d706f235b0c596a349104f5f03a9aafec229bf93d9b3f6f9406962b744a757f946757e6f),
(0x141a62a173e820aae0465c593515ac725610f6433839cbdb902d3b5deb44ca4980789e4ff2d26384bb5dfd23703580a350189cf5f19e6cabae5597230997de3a39301d1a3198f,0x0,0x88246f4b9ce017b7ca9c3dc49acb9825bdc131b3aee6628c988792e2761aa2a5a1ef61e147b6b3adc9f958d2bf7af91418b6f7d2f1d35c7c5b29037b763fff87b5ebf66d79c2),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075f221a3,0xceb71e7785f939caedf69da6840b7b12b4d7de1b2b1afbf02e569932d32559f75fd1e5b28bd9f679807fc1ebb4c4922ebbad5abdaa502a885e62d149d51bde562657738e15f0f0,0x5355c233fd38c8f64dd2cda200ae27e4d171c07c4f8ceff1558017061162bb03f671b9452771f50ab2278e1db9421eaae3edb038c8786f262f292e4f57c28f00c98c3534617fc5),
(0x10a0b88cb874b351d51299129a4d08c542b29720a9,0x0,0x0),
(0x8000000000000000000000000000000000000000000077508ddd,0x19aca9e3111b1eae5acfb7427c28dd06fa848763f33ec3a39402,0x5fda68e53995eddb466ee78d1eca3168b4a20da7b0baf780eb0e),
(0xa5ae7a0a9a445875c65397b6c621becb10416e9d0842b8c85,0x0,0x0),
(0x7a6685e91537bdda02248174e6e76ad2a6060371c3d89ddaa2ad9,0x11c7f7ac7104e9d583c7bac7aad5c84ada6330cd79b372f61fb7a,0x26bfa869c40ee2e3e2bad3c63e2b5599550e4d9d780ed9ca3836e),
(0x820cee47a68b39b7a246c98c3540ab0dc5f63358004d5817bae489,0x59527e30f76838ecc2ecbe0e1c3d59dc04b3a2d9732b9cfd591920,0x2534302cfa5abae178891f82dc536a3dcd4625bf6e62ec20f2754e),
(0x188b10b7e59e265477cffbe945cca924ce67639f48f335f8496a3f869,0xb1e71c1abd02ea22c75f6ed01a1776c1026b200be8d75df897062d2e,0x47acb2f89b64e81d86bce053a03b772f81aefb693569b098087921cd),
(0x49b5cac9fa4100d82165b6f29560fc4a7e3d0fe05e4dd26114436c48914b4a015,0x2f0f6b238049d96119b0a45bddff39f9c4a9cd4235b1d3df871daff09d4a560f9,0x73ab69c84e5d0346fdcc93501da33979c8e97417aa451b3577b0527b53506315),
(0x10fafd1e77681748e919bbc6a6af49ed42ac8abc559175e3ed29830fa78f747642fa669,0x19769e8caec70cefa586f730f353941434c3602986a2088d9371b1d8707b9e05f1d2c6,0xab25dbaaf2cf2ac31241017ca236383b0cc88cc8c0fefe73e3174a3267a1bf61b06b6e),
(0xf83e0f83e0f83e0f83e0f83e0f83e0f83e0f83f02b5b65968cf70499cd99d18a76880990095b,0x32092f4242ef370563a752ed0a770dbbb767884d2fba391414b3fba1024ac9816322ded7b8f1,0xd3354ada7f40a2193a5985eaafd522501b2607c65fed1ed373a4fa91bd18a306ce0db1060607),
(0x10000000000000000000000000000000000000000000000000000000000000000000000780275d1,0xf347a58dede1937f390ee36ddfbbf2a918a2b25559db08577613b7533a94ab621cb30c72e0fbbc,0x2a1ad0be38b8ec289d0b643f21cae349e50228483216682a14b7986006ff1313ac5a18fd206198),
(0x15cb6bebfa28fe3e8d79e847b2e255d38f351bc2a2edfddc55,0x0,0x0),
(0xdbcb8bd4d7c01a3925c41f1b57f3ff8f1d48488107bfd192c565d2d,0x0,0xc0d0c7ae19d370ea39fa6b19a83804cedd11578a1974a0891fe9d54),
(0x3f88d66b865d879484eab0fde76cb13b4bb0086c8729514691d067295,0x8c0a3e7a1c5bb6e03fa6f72bc13ed381281c06e7bcd950ecb33eeb6,0x3609bed35a12e5d52f371c9beb835b8fc188fec0d32b0f1915837c8b9),
(0x12438040847309a8209bf65274e513dc6cdfb669aef293b1bdf7e7cdd63ba579,0x70521e1ab7e230b67837b4d43f9cdf4f1595faa0c6e22df665e223eec6f4cf6,0x10ba18c249927549ab300a165eea4aec3c88eb8f67a3d3e9e5bbe9d998db3b9b),
(0x54552bfbd8de1494728fcc2f6b47971b02756ee5e1fadda5d80558b7dc472332d35fd,0xd2e160d4204d8a4e5e4abb0d90fcd2a18b446d29ce4c8ee94dfcd75ce11c6893f915,0x5141ab3fcaa6f296ea60499cc9a091b504a9c254b0ceb5b09083510dadf484aae4abb),
(0xaa5da465da2973369c836901bd77cc4602c2be0464237abaf747696020ec9845061322836ab0921,0x82dcade64cdcc52484f66a3e47b075bcabcd47d711a234baa334416f3af584828126e1c8a8b7fc6,0x9c802436fd30273617821676aefeaafcf51285c867823595f2bc386ab410eb8953c20664667392b),
(0x8abe726b5e1fa16f9258f8808730d211f7746acf8c7fe6c654911bda3c275204df67e1d44550dab7ca7dfb,0x61f7f501b7b4ac3d6aef75b96e682cdcc435c7f77f04896e9bfbfdb8b2e3701a64a3d9d461f0e5db0e4948,0x6b40454e17bcec60ee8545134813177a052ce7ce51da0ebb668213ba02987bb1e2b33367b3c40b027f6362),
(0x455f3935af0fd0b7c92c7c4043986908fbba3567c63eef3d41cf49b171cdd5493878b3c9d424a2afe3f3c2f9,0x109877011b92840ee2628034dbf6392901d22e84993bb96188c7449120179f41bf70cac6138c5a2b1004f9ce,0x358428445e88d15408857d39636d995f22081a2256b47c99925d685959a8aeb8493051469e85c5f30af07dd2),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000078f31065,0x10c525c725306079440a8d2e4ee472216a34dce06ed7c4f910eed2316c21b6515d93e181b474d559cfdf0f598da3bdc,0x1a26add56e291c3f404d82e62ab4ff5e7159ef7c15f86351ab0e9167e4046103c913ec2a5cf6a950405b805956dd156),
(0xaa66a98fbd54494b926d07ba8fb51a7bb6f1cbd021c572881,0x0,0x0),
(0x60f29af6a69119c8f48f8676b345766c3001b7f98fa1d9c3a013a2ed5dbd,0x292e04e8d9f38dcceb43713eb427a2bd36f36b685e4f1c5318ebcb83358e,0x367981d51af7feb78e4776d9475b418d73c0cf6c60e315ecf6fa4baa1ce8),
(0x183ca6bda9a446723d23e19dacd15dada30e0cc244b7aa153883e23c57591,0x0,0x2dd83c0874a25f5c381e97f29b8ecfe47cadef08f5113c4fce213dabf214),
(0x1c0620cb4c25f17416b17cde4fd21451f9f4d7c5cd147333524f81cd9c14d0d,0x12ac282ddf4ced1beead07b049cefa42bd4dd2b80a441cd94fbc2e32f84057f,0x2b49b3a702bbad3969144639e2ed58399e93f6a9c68f5cd83c3bb9d34cc1fa),
(0x8474f700e5eb573eb342e832c546f40b3705a0af2e62ef12ae320298e930d5629,0x3159ec8905a3469254f95ab8a1eec4a27d6c3c00e9e18aebe40cab11f98bcff65,0x3d5e10c0696fef98499c108c7fb900e8c2127cb6d54535df902ee8a4fe0204a9a),
(0xbd8aaf845501e7f444dc79ecc6b42c301c6d14b782cb24c6242b792294855bf959a5d,0x822fbde5eebd30afad56a7efc0d14a7c4fd694a1af387dbe7bb351dd4b5f78d243067,0xb55c654a30324cb09ab19f0551b05de5ae6e0da54154585061002013efeea16792648),
(0x2bc27b64b4cb25888bf18b820c22b8ab077d7de3058ffd55de181dd129abbb5d14aa9aa26e5,0x0,0x24dc4e26515c36979c6986f64dd71d6769b574cc6025394323bdf144d5ddad6b5efa5861dab),
(0x200000000000000000000000000000000000000000000000000000000000000000000000007b071b8f,0x15f55b909976008740a39f1deb9fdcd7ed614a77f5841777920f0d9ef2f8ff57c9631a954aa40435cc,0x1d76a4eb4bdf06d1c74d861112f7f1aa64000b4a07f37727d4750ad2bf8c9b50632df172d3ba8d2d6e),
(0x7c4e7dc963c92cb424d737afc22bc75a1ad63628373b9,0x0,0x0),
(0x40000000000000000000000000000000000000000007f61b111,0x1b43b0ac7621094176de41a8289679289fd2862bc2b9874302e,0x3363a0a88c67047492cc1fe229973cba48c7ef42cbc7f854dbf),
(0x15c4f36d1d1a2b7b45508b88981e81728e1f99bfb3a17,0x0,0x0),
(0x216f816bb5b31468c3c4429f8927a91e6aa4558800ce7e903bed2d,0x0,0x9cca1627efc3a56b42f3a357d6db11f35dbdae0ba811d80def740),
(0x2c2966d0635d2754df91987ef707963629cefe1c4539cf6dc1c164fd9,0x1c3d4842ef69c210d41f92932fbdae9e24dd9701364c5aeefd8fec7b2,0x16320c36f2ad0a1d2b9e808cdc2a9d17ac9707a047d81f2dc33245f9e),
(0x200000000000000000000000000000000000000000000000000080f2f2db,0x665393d689980e618954235bf3059af1e2cf6bf569c06dd780c105554d8,0x14b1b71bcd50a4dcacaa4464377d853bb7a2fc19bf5ecb424b5ebe370fc3),
(0x230ae88fe1a7e1127872770078ecad7ba3c6bf97fc6c20b3c99,0x0,0x0),
(0x42c4d1d3eb94b1c235795e854002557e441d4bb831423d52b46d75e1df7,0x0,0x2a7efac1a3fdbcee1407bcfc2bb4cc0e3e54f373306c42af16102cc6dd2),
(0xfa2479eb2912b2eb0f575e2f1b25b457e56a9880f5bb3223c3c7afd58215bc7a82a8ba15,0x2f9f8cfb71900788a7844fe1925fc0b5348933bdc0c8e7af2c7ef692e1c0898ac34d2f54,0x32987d9fa35217150f790657e67fd9bd679d4c2cfbf259ae6cf04f1e96e717dda13a2c7f),
(0xa8372a2d17001929b4c242382464f72ebcf9025d25625b495b3b208c057214fea7bd3f2e62063,0x507e70a00028db64af3927ea464911df97a2498c475e02503eacb85d1fe2734175b495289a49b,0x38d92c459c0b8879fa73a8e63d88461923c44f768c49972083841dfd94a516f2844c317199d62),
(0xdcc8675b2e302106bd3ef6e9afc4846d5806d32858ddbb0bb411d22bbba27d41cac0751ee3dd95,0x0,0xb893870e9e071c744a0fa3ca6778f0c2552909478be641805a637782204c4d4e342739c274bf53),
(0xe4a697aa6c3af88b9c55581663e29890183caed9101e18e7e5aa3936307c8cfda26257a27b022dc00a3129,0x0,0x51cbc724738361e29869f0bb573bd8f9806441e273645aa2cca07400c89c160a70d8c8897b9c275d565e60),
(0x7b9d3917ca9d4889912c16292092ec074f380f8b95a34f9120d34d5b934883d8b2fc4d253227b69e227843cfb2afe2d,0x1584672bc9076ab341da3cc61013898fc20d6e2fe5cd6580918978371b74e3e1ac92e2a1626004b5be6399019b4db5c,0x5e6da930dacbdb108aadf3d2bef0d4c49ffba747e14a4798c297af1077f91fd93e818f9fba8a4fd8c3558e3a1987f1d),
(0x87059b7c9cb00c5b4331c7b4ac347b0f7be79bfad75281c8dc23f0abf16a07c76f34a0fb14966246e3821227155aeefb55,0x15f4a51b9c8bb2a00e427d43c693363cbb2853fd8ddc0489d0bfc813fd3dd1a6509806fffe2bc22dd90ebf28b49dca3a2a,0x8284e32eb5a7e8828326988268021f167353e27b795346216605c4ace3fc85d91c22350db30f8e7d4e6dc80e8099276dba),
(0x11eebea68ccf61a41eec9c85fedef8580e74c2b75098f53cacb65a2d939e80a8bc81ba8a9018af90ca116785448895ad9b91,0x7807365bce76183d524406f1a392241b5eca144eff8a4c01318e2d6048c1aac1847ecad8d35ce69a161b404c574bebdc5d8,0xea32595f4fb5ed770481dc85ba3b7307f990ea5274afc5ff5f373eb6444fbd343890c33bb527cdcca90c7d1b974c34574dd),
(0x7d87368dd9abab7cd87847a9f818ca6865315303342eb4a8b8f00b74f0f9cbd0f25aa9da102690ca0950f5bd0efc7a798ad9,0x0,0x408f4a2a0e1f4bc9e1f89c7e5ccacf9910edbc72e8d21414d068a85b03df8ded06feda0634dce1fac192e6f6e32bfda5499a),
(0x38dba8fdc6ab601918b2949950c3361bc2d054394e30850641832e3043e45bd36d2e6c64b8f6f093bc4d1a05342bf031dab680a41,0x2ef2d6a7a104e4a4d1630fb16828f0cf8c9bd01062b69d4e63d6055320cfa006de294526cc66b2a73c7fbc9c832c58a0cb561de56,0x1fd9b051a068b7d9b2af082731c61ab05be14a9ca681c59cb796460e2c2ce1b540d30516d06793d937c90c6a57e615ff7de035ae9),
(0x2389499e9c2b1c0faf6f9cdfd27a01d159c234a3d0de5323e8f1f11efcb2fcc17dd4813d75b6001489b784cdaa31fd6b791aa0ab11,0x16e60c7d926fcffd897a93cc2c23c4c1e9ab89090b77f280817f9cc3a964492b37f7dd1911d3be6359ce849f8b8641190fc407244,0x1aa09d1d35aa7be0c7319299a7c1ff53602522701aa0233b9c9702034e31919c403d7e73e94631d14baa5d18c4a6ff494a5e88d8f8),
(0xdd61f44f23cbc93dcc7f2a8c93db59fe60270ad2ba5a7db2d6d6d6ec77ce3448b119db0a1633fcaf139d5de855c57e2810b48466e8b230b2f9,0x7e8de0fb8f77222b00ba3ff4f049c54860b934b447dc9a607981fe6aec35c263ee1417fcfd59d68f05ecd247859e75920579ddb0028d49d4b2,0x937805e5d92d913a599e9a8811e8beefc54b6d14ed7c57ee9db1763180088e9beb29e3cedf89b1a7929bfcf7cdc8ea1f944971bf95a554434c),
(0xa609773b5ad8d6ee595f5fe96ee4837ec81d481e0bc3de46212121315e6c5f0a1a7ea449837967d62a65d6403ec6e77484218feb8f815408d8b,0x0,0xce0125d4da94fbd056be7d3968dc2eb4b053944a86fd482c14929ed26174be854599eb5bc4c1feac278ba6a03ff2b6c9cc9843145fb931a493),
(0x43d84109877cf7924e522af4056734fc4667498161730faf583e5e54f107305cfc5a30d6b10d76d9b2e92099790f6e7f15e37eb1f794c741599c8d5cd,0x0,0x28aa722358d91f29960d0ef7a5488560bd2569027891be53b738e421ad5d3d6bd5252481af7a8dc30f826a6350c671982ee31521676995b6186ae8c2b),
(0x53d423dc163898a5f665e6b2a2ed15a7f5bd7f02acb87b5157b88fee541032eb827c31939a18b93a6eae39e50ac2d3c5871e360dc518bd3e17528cc454f9,0x0,0x652e84d948aebe51633d2f0dd660673316350980cd432520b067580f64f642c214deafe976f1ed30d49ffcdf40421458209d96c388e8591bf475cc71064),
(0xa7a847b82c71314beccbcd6545da2b4feb7afe055970f6a2af711fdca82065c9e18233c3acd82bea528f02ad83414247e6690001b1edb33b47e104a563d9,0xa0e5d19d478e2ad9e381b3b162d30290b6d5d210777996bc694584c3f35f7842bad0896b511f46ab36c7b28fb4640ac847fea0f5ed210c021c70187a7a9f,0x4bc9fa41399cacdf2927732ce74a2dc4bebec3bdb63d96db146bf7c045b226c29e993afc07c14560b815ef00f06f97764377724f35695733c025a30d2e59),
(0x2e00051de9335e453c13ad1325e200d4ec279c008f8fa90af5eeb7bea649e20037e2ef62828335bc8863f0f2b5f01df6da79968b146f19c867299d938cf0456903,0x22f498420d50941ba20e23b6ca2341fa1c80af57073464767b03430854c48f3b29a9a24652ab0a7298ed5e6f8fd7382ce50356882d74fadcef67fd88b50bca4cf4,0xfaea3657841940ec2601520a1dba1ea7396bff5c367d6ae6e289dbcb19817e9bf588b712d8a1e58d196a04feff78d3229530a67ca229e6689c9322fa4fadd894a),
(0x1f05e0136b09565f46ef284ec8520035f8e3aac6f611b7a5ea09ea5bffcd36ee8c0e48b7c0650046d999ff835d2822198040aa639cbe7c3b80b4268b039cb92406f025b,0x12287d3039596a0219e5b1737be12a8674a1d025de84915b8b6cb3b7bea60607e9d65e4d0cf9e5050a9b59ebc8418814e1f98f68eac5d4e4e4177f0ff5c52d59e7a9795,0x1ee6c14a9574cc13e7c093b245de7865d0095703c1a227a97d4658f53ff9d79c77d14f919de2d63eec3c6546d9f875ee5359b350c00ac054d021d56f2b0d7fa25f39d9),
(0x2116d74116216494fd7ba4210f9f9e6391286cadd88363be4201756d0275d5002d7858723d33ef58b999ef7d5d22c56afd16a18af385561d1cda97a1a714ac256d4dc4066f3,0x0,0xf7bafcb26340d11054b1489eab31e8e965f9e36d987dfad258d137a14aa81a1b55b551f4778e4bb54dbeabe8c577077a28a098f193ac994cb2a5ba010bf75f183ac62572fe),
(0x15d0697f38579ac9bd91a4a45c6770e458621e1115e782e78d8e4b8e71ce27b03469e970f51f0073eb21763129c7f6745999165a5f0e42985bb43d9bc79b5a15ff4d3ff3b3549075,0x0,0x98df484f7e39372668b2299c8e62157ad2f5ed1860d4930147bd332358b07cee71bb437aeddca7ea25e279ec6615769643e8e88fe8ddf26ab9f50a22e9198eb1a438e967c28608e),
(0x11d7ab8a12b187972a91f44e7fa48b92855aa0dfb18e904e2d047744ce8dc2ee5b9ef0f467ce4f8569a71b35cc7af397f95bc9a286d6ee855e992e25cfecdd8baceafe82f8d47ab997b7,0x7b326304b6f867300b2c6eb57ea4f0872d274a35f3e291eb25bdd1c96eb4163dc770a8cca4d734bfec670194ae205442f8c56a02aa4e54c41ff09e009bb2a8ff6d26fe1c2a6c5501a65,0x8f3efa107a3588ffcaa7807482e3e9bf64495f2987ec281b83e96bcef557cfc93a7cc03d5571b5b4c17be152ce19bc28125955b19ef948adda7ec04dd5f6634b7803afc08dbe42059bd),
(0x121a2821d8828fff5b6d258dcce74ec85ca66c45891c427b07535718fd83324debb179886789c163f1c6a0f57a966006781b5c81dc184a65c7a14db719992b603d7b85af57c94ae4c0d9b14c9,0x0,0xd2c0004cdcf54775dd74fdbda04a3927951fc43732e260d791e40721bb0e6dad6965f4079cc6b6ebe1b9300c5bc05b0043e6cce3f95aa3f85024157b13e31dafd6d783f878a5909800dbeba0),
(0x1f672b63a88dca92f4fb0dbfd5de523c6dcd416d74a6152aa0968c28fe73055a50f3813b00f2a5c364acae6b2add418cd55791c9a8c56ad8a59bf9820c09d2bbb6e1d8c42b6fd0fff63521e169822ddbbda3eb,0x0,0x1371afa93eb094d451180cc6ea46766c5e9cdca9a6cbf9969f21f2537dc93184e9ef72c0abc157ca7efd78527d899cbef925e1b1995d263f802fbed44226ff5598dc292ecb0bcbc7534c0fc0c24be67892441e),
(0x7d9cad8ea2372a4bd3ec36ff577948f1b73505b5d29854aa825a30a3f9cc156943ce04ec03ca970d92c5be6e93f2124b29450a87ecec6fd6bc0b0e5cc0c16f3da81caa38c30dc960a8393891f27fc93659ba37,0x0,0x686f7c26a4c56e37b1c3aa84baccd0a77d684a9125b40bc604850a491570b3d1c1a406eaad74aebcfcbabdb3a8f33f8bcfc7df6c10381555d7446ca13b6e18f37c9b6287c0c8682032b9efd945ae1a67586d55),
(0x319ca529a2244022e2d597450bc04b72156547674d0b398d17f3cf7eec9b959b23476f30483b9876dcb69e999ec1239785b2724aed547b7ae64f604e222d3c52af44f8fd679e22a013e219c03c99ae5c1e3ed431425,0x0,0x1650f382dd5580a383f5840a1465f77b35e74b63014aadd797e46c2b3eeba89d032cc279fec89f5a8b165af6ebf436ab10267a45375799e62f037a6ff532d78cc5ad699bcd50d33ffc9484b6f9e3bb79efefa831877),
(0x12541a27360af4ce468f1f243fb77fccd18a5937aca66f3d13380782108c081ab1c5ec2ce2d99616eb1072729442cdf0c9c37a3270914a0ffa8d4847ef46b1714f55acd4b5bf2dc630870890be7fd22e239a2de56825edc0dd6f,0xead792d272e69e6f21fee9da29cd8be865c31eaa2df9eb3e9a4f7659aa4bfd2c7d450bce2c4e350282d672d982cec2d6d6be14e3b15ea9365e7bb51ec74f0bebee365e94d82369a7344c23cec24c448b4558ab41872fafb79f,0xf10df975eb97b45445b3ed488a9c409d58d3cebcd6abfd16ad7db8bc27fb059ded00e99d23fd6f25cdfd9d6df93358ef982eb9d1c7ac57054885e6d22eb04f74c3f4298821fe2f3c70d9eb5a9f36bf96d44f85c17e0e6e25ed3),
(0x4dc3e20c4188fa21f6dad78d55eec86f6aa6088435463193266155093253f2bfde1f6811e6313013eff558f8a662dea7f8387725291f0771ec6524de812489f3cc89082bc45b136bcbd08c9cbaa1f014f5e08d51298da027cc34044d983af35b44fc97,0x39c215d4206fb9c818556f60b5808841b2ee06c08b9472dd7b6491f6bc7c0bea5f7ad880f56db8699bbc4e12e4c052c81ace7226cf50fe962048c1a2d506c4efada52a885009f6bc0c0f62817c2edd7e8e3d83f93089ffd95a895a747862f6e1cd98c2,0x4cecb5b4485b726837fc021f75d580ef755af459cab56c73e4608f46470968c3237f39a002395cfa18bf3694507e180b15d06dc9b13a7fb8315068aad687ed0aee908ff1debe781f6c26365a457bb0339d50ad1a2b56c1e2c115809c8dfed7e6e11b7c),
(0xfbac7110aa17cd82eb673e98e89b47ac94a6568fde69ab70b9b5ffb44360af1df25ca44ded7a301886158670b67af9969ad28b7a4b023cf7faf751f8ba6de701b07292b2f29531fcafbaca7da6b5ac163da3f7a25967390a3c0770a2c7f1dedba0b22e781,0x247a0fb5d2695f067bc9e35295f2bc37c7cdf3746bf0eafcc0be3effe482b92bf0c28a2ca05ba5d4b935cd9ba2c34650313e3d9fd14ab0f204a1de9a97c789e7eb01b2bd0530c53d6c99bc6b556bf457bb311d5d56b2942fe1cfc645d845cc65560286e2e,0x1968a338e2b19d4b371e1026b70d3d680c6a4521eba17a577dc06f858b39be3a5f505ab9d2234dd7a827acf1004e70bad4dc26c2e09fc046cd45d13e88a62addc91e75c080a7b50b3aa14e57d3f54f4a279d68f0decf97c49b1067984c63cab06f3dda2ee),
(0xad068dbb74f05d4a01d6fb091feac146a6325b82e8e8a5dd7fad1fcbee527864969fb0f593440110dc2ecc6d7d748b978a70bb9d9e7411ff0b807d1ed36de2e6a5e5c3d53fe5feb3b403aacf0fb80ffac40c7530ac41e124b645f8067b81f87bc3241dbd5d,0x8068f9e415848601d17f67ad2ac28bf264dbc5c97ffb7be5eec9ab042c36bf7c0224a22c811e5dcc3b725c0231a696ccc9aa14a77fe1a655a42704784cc19e42581ed6034be34b8e8471372ff5cf32d306d97a9574213b236286abf9e8a099365aa40484fc,0x48a7418f354013092079c59802a64d71d691370453c93c9921e008e99d3e9e015ca9222091fe91a0409323a8006362a53a2299ca57e8fb98449129ed79868304ad48a7a7bf72bfdc8205ffa2fbf79223451d1664c5527fc5c61554de8608897ec938c9ebc0),
(0x2856ca25171855cfd403cdd0b597ec0567993783ba2ad5436ed72dacbc54ec1f7b79c4f290d057bb9d454d1afac29ed7597f9e4fbe60d7132ff54a166470d4385a0677bdd2193c09f2db085cafba5ec4aa9655ebdb15f921f3f09ab3e08850b30ed843bc4781bf,0x3d9212ecab25ff5abd8a9927df2addcef39d814f7e4ccee2185d8b0058c7334b5af4ec9d662892b495fd817a2f7c0ae890861a58e45f1f6f978fec336b0b95e3f740c426ea09d305463657aa0d527412ff4670c32994c2c6dc489def4d101ae5fb5a7bb9c2218,0xb32709d2a519dbc69c15f8fa3c08a55dda16466804accfe382e9970d8fb48584c2361addd9f9ea703644cd01e8b2997f9a8341499adb125ac86888575a2d98bd4feff7b8749b3b44aa6b75425a531539adf21983628946e1f81159bb19916f9460f358297a702),
(0x19935eb3da0f86cfff4cd56a96522d3d4139ed697d758e2c7bf35f4e677bdba0c9da2935467e87cfcc6b632dde028a934b17609057ba0fc44ab007d4d82221ee76b6273cce316e81a80c0b10a1b35b24e5155d87b675ecab9c4339c5ce25232cbc549764c8756ada17,0x16bc88ebebfbb31540438f0740eb78c6ce28b7468f03c9d4a0222be09cfee7d5696b03a035677dcaced0de8d2926b0212a18ce94f8ac6d6595099ef1bdc0276882e1f880fb1d0bc511774c5fcc7dba7f2dc2c9618a0035422ac0db7662530a3e8d1692cf2a3f024499,0x5c7d20c74ef246dc9d360668613d4840d61a6d3cca7947f310c6a8260a68b5110a81fc0f672d55a0bf6b1a237198579b12aa086f8739644ebd69612632ca139a8aad763a53a00f89d5a9d3f8b0556c5219a00d0ede5547afbe091c2c35bb8e79d6530bdc608a00c9d),
(0xc7b661240e98ef63b1537215e8512f757c7c168e95e78d37c0e8cfc5e8b4a1fe83b87ba9544ca94a624bc775af8df2941dc8bab1f3908f0f4d55a33034c17ac1b1ee7166368080a5d8bd25a374a30e387de53dffd4a890bd209ab54c994dd76476db75a75bb37afb776d7471,0x9f02495df42e7ea114e9b5062b338ebf14e596ceaf5483b6249f244678f47d1f5daa072ee501a400f1d6cc0886e8a857ef18041a457dce8867d1b0ae9bfa5780789af08c89a9a7e2c67d45baaf10091688b51a9bf9791ab05c6f9689196ff1e2306b434f600422eeb20d2d3e,0x95a749674096c9b3b5003ddfd8049c285ba3656aa07a2194c5a4b2520d6f350063d12bd04b0ad828d2f3c55a992a6a957263139fca2630350e8baee8b95d337d24b880e217e1667603e0fd33c61e41bb3b403b8ef3890e547f546cabe10e5072e1f29c737e1214bc66c73459),
(0x144885dda97b88502002799639983ed1eea49a4a7b398457a997a51a19a25873d960bc8f328fc9318dfbb241f3d46aa30b0662f612bcadf9d1b8fea7b06a0830105c683afadb510a9f5fe618a938742e2f70cb2287af4904421654be76e5a9718c38dbc258dac16fd419a5f251e1,0x843b4c1cf67ab768219b35a00c01cf351e98cfe46a5e140932547b77a7cd88616083a93f7f03060a8aad76e583452c13ce39903280c05686529eca80499ea3564204ce940cb9d0f71aa56e80e760dd059909a4a8a847be41ee79c15ef4d4497778bbd11cbbd0d4248445f9f67b3,0x73f5c25a3d2ffd715d965d1dd8ad4b086074b1f106c64e6422768c5514f55f26aa376181700dc7f82d099da775ee95bb4f6cd31e467570719b04958ccb6064ead9927f6a4e127f3852a16b47417e6f42f2a95043b21dc5dd8d21b0b6bdc200cab02f8f022e6d32480eeefcfd3c0),
(0x43fc0082670e2727523455a5012f4ce6085c3ae289839722f77aa2c4aebbf8a7e42551eb39ebef221de7d0f5e3209460bb5616e1662f52b3eec02257fec5887ed94727ad1898fce3a7a68af933a11ee5d809463b7f4c6c9c0b48cfb4f8edc7eacaab5013413abb3a1dba3041e79c070042c19,0x1f40c42390d7bdaf26dc18980182f2592b13f77539f078fa67fd705df2b61dd0d25851c7544aa81a12806f9ba32e8641c42fe0df88e4f6288efb50bee36e18c438ce514937bd1649e41bd8d222b61cc1fe0e8d7ec601c9a1c8468ec75c4853783684b9557c3187adccb4762db3316f032a873,0x6f5b8f6366b1d246aa1d6e039ba80ff80b9364976899100a65a200e65e9fe9dc16b2cc3a533bdf873acfb03d335b56ccfae8b1b789f1c7e31e4c7ac4d25044322ca2b6df27960ff98befa4827efc24d7d9fd531eef2ee8da4d00001bc232307d6febd20d0885883031ea1cd38417ee42410),
(0xcbf40187352a7575f69d00ef038de6b21914b0a79c8ac568e66fe84e0c33e9f7ac6ff5c1adc3cd6659b772e1a961bd22320244a4328df81bcbe3acb0fe1ce5abf175ed3c24d80feaddce276989a698d956b3c7f29a2dcc0a9c544e7d3f818e95902e8ddadcb3e543d03e284a7356a580b397b,0x633ef1ae161aff8b4b9d91e2e4d7451e431b0fdd01374a60fd7469356cc700c5fb85e9bebabbe1325399db379a2f24e23ada48d4d394baded4d0b76832ffcf29b33cf585f0ae0bcedf71a9b113a44c4e685303a9f7e7e607e35683f51a01182c72abf00aa919b109d40400717bc993e63d848,0x8821cf121f672088abee36b4e2d01af1c722ba87624b8db506834482d64d9a7bb44fbc1718ccb975cb5485d3b53cd9443cb36e029f5c92f293985bc4be0f58da5e8d42e1cc111185ee38c2a40d7612f42c27482e155d5820fc5b617b4d821bc13b0a67fb20635d84a4221a267db3143bf9103),
(0x822014fd98beafe31c30d9b97e9f8800ff1a8059605355c5568dc411d3af1b3562078aa6eaf25dcb5e1b980ed3c678e092320c7556b52e1d140d01eacf4d9c930834bb1f154ed42c4892a80db11e4469e9f95b5be026d679d696c6caa2185cc5dc00a869b94c903b40858185f209e3aed90e31f47,0x3f4a786b21d9388677619a999bcd3adae82c44dcca44f2486744ad65793d6cc8f4ec098b58ef38d72bd4b4d2c6f24bcda67e413b3c87f89e515ea30b0eb17613c49bd4af0978102be744f55f10b853dc7a330a167defd31638f3a246fa42d68168b2113293d6ae2424dab9fb447be9a22c9ff5225,0x3e6c32445db485aff84ef794d0cfee815a4e15f270166b65792c86064bcafee5ea55fce39876342a30cff015726a6521a4c51eeaae9b1c98e1d59b4ff36de5d29099a20bb51f8960ed892c873f5f30b2b89b163b30882c6d637eab0ee542e4a5ea7cf9a2181bad2cb84cc4f8920821a96caeb744),
(0x29105247c017eadebe192d7120a4a569fa80d3b1545d0450d86e9837f52a61e8d259abc1e923f057c9885ab5ebd6018cb43a91bcf657085796a013d4b38b6ed9229308f35137dd3d0a7d32b34934d7a7e2e38acc8784cbdbccb477c204c1e165fc438fb2ceba94ecbb0cd29ac3d6fb0d8f91c9157c1847,0x10690c39693f02734c70df5b8f004f9616cc50c858d235cedb71a339499722290127501177c93eb37b4dc2eec9476c99372d0e0cbc11b9a23ed4d63236cb5dd4714fa87a6c5f4687a8f589a207dc0ae5874d8a6261cf87d0d5eb1f6bbdf4a4d4bb6e3ea96ce8c070a4657c8e199dd79c7ee259a11cacb9,0x6027670360c50170379f29cab696f58a505cbc235795ea64c6334b72d299bfb43d434cdb16babaee36161a4bc9beed70c675a542376e95caaf73c3c564c98873d7bc926f57dde8ee01f30d8460989339d446ab2dac5531b21b6f46d9cac2b4feffedb1f6971b54bfade53fe6b1a03257e5e76fd7119e6),
(0xda26b51d2c7f0fbf51e5c168fd6aaec302cc649e102e26ed7dcb88a946712824dd7c6076268eecd25ea461e674e0e83b7d77263bdcae5c5150326952b009f0a678568f7ffa1ad1e9fc573da6cc6a7fccbd2aa3105f238edb2705afaf54541c43268a80ec347b2a33212be86af6db3719eebf4ebdd5fad25,0x8a84b0d936762da2132f4bc095cfc7bc2d7b3b0689b5d7b3d267a017c479577d5364b60ba4d9859261767f9ead787451cde6ed65d30c46b9f9a19dc10d057e278e0d3dc4f6a2122c2695281c529eaf0cac35f2144607fee38ae4f4f38d3215c2e81c45abfd085fa7abbeb18150cef6d8d0fdaa190eaed03,0xcdc8a3feaf499a11d2fc78578957d426c698d2ff15bf3cb9bac952f574f3b455dfc6e46cead5e0a3a83285129b91eb1fa779c234d033d9974d66f9dfd6c64192cee99e130e92bf0c5d55b554dde27da62d8a8d668b1041a8e447cc0c7808c57232ec9988d6a852c568655b97d5c3797d53c47d022a81e0c),
(0x4300a5f7c1b63d1932b4784da8dcfda0c1da43d3e6f3cbe451904e6714d1d65f8fce64b6fe5660112b962bb94f40c8cae86e54f9b64a62f5da0528db32ea9b25888881899904eb1249733abe3e3d863081faea2eb4ba7bc2591409496630fa8cd3621bbe64729ff86348dd5559542ee762d87fdd2610a2e0e5c53f,0x12537d534e8d20c9a73065f5c2007156ad0bdecabf2fe019caff1d5a0eaf7da3af3dcdfda68319fe9fdc2be90ee7b331ac42ec1ff0e83224ae87cf707e07b0a1418469344016024ce89c5fcc210fedad92abcfb5c220d1d15a1ff6668f5a380e747f8e5388aae30f1279d22bee20d82558021b18b388c794ef5186,0xb71caf5758ab5e9d849da1cec2f1b09dcdd87eb972db602c1465887f2527347549415d8180ad3e5de7726f0e507b19e2687f350a93105fc1cbad1c9fb90ca999031807aba37886bc20420a3b601e0da6eb737037fcac15747aeee3ed1954585b3a21c68674eae4c3534fc50349faafb78ddfcfba6136e19fd74a4),
(0xdef1123c264eadbfedd4b922f6d480f17bc48d1bfd4046f60cdc56bfc1284c7a2bf0d0e15ab9cada61b546303192219c15edcd4279e9f6d2e59496f78aa4c6ec3cf2dfb8e23bb5cc14d5f1231576b716d643a5ce6dabd2ebcccf21eab6e20ae1140f95c13a63d9c1ca1a6266bf5c5fa70255e17d3b4ba6926aad496b67,0x4154e1391826abd2dc8773146fb6aecd76834a09e9ad44c7807e2886b00726aa511d4a4ba38f6107e42b0e7566f51a33548e02d8647a27a45b1ecabd08fc2f6c086b571f2e81578cbabc19e565eda664ed473009861d3427619cf1b9f4be9fd43b66aee479d07a7ad85a38a91067277bc37e81573e7741876ab4db8ddd,0x4c520a2f8220e34a0d479a0c3939de35757f62f82425ef20a112d4addd1a9a58747585d77303ea94fbcf965e2659833d0f44aee106635397a312a180b2acb9b8f687c456e7f8818c3d324136a6e70ef4ceda115b8907235f5343892c4d0e4d26391ad4ca4ec5c777a64a89ea87559153de0de837d42cac90238532efb1),
(0x1a095b35831bf14c1a274b57cddbba2dc6b4a8cc220bb8950c016411f815ad08e6a27151955d6aad48a231921ea028c4a30085903433d1ec0423223cb977ac807954c7db10ee5d0a08f2e1582b1e1dde57803e75bba961786bb24a056de820170bac18edabcec9a9e7c386d5a08ec2f6e1dcbf4afa0733f65d46306ac51c10b7,0x6ee000bb67b008ea1019053babba7c2dcea1c2107f440786afb3597f75358153e17c57d53c80a8664dcaf8d3d324ed72120758c26e7c77729c69042dac2766cec6ad32dd9128129d5b22bbcbf2d749122b1d9fa06158b56566281e9fcb6864077e11916b10e0d8fa75260bcf06f319ef1b7fc74008ee3788cb6cbedbed4cd43,0xe33f4a7e60a860feb0ae7c1d3770f60e28717b7affe59fd58dee3d955b8f5b770370fbab81d54bce0ba11a165731bae87120a4a2a06148a2d587376d90fb02ecd964d45fa63575fe72e6c5df8fb2321f70101448ff70be1b607a1088ec5553df43bea98a1d4082ca35e62b02439143d676b805c6627f436abcf25b46b0de2ec),
(0x4fbca753e18592f9101856bce670ea2c308944f12843e54874c4427707c261eb42517b09d96e16b2ae70b7cf7dca7cda333199099fdeb2e2ccab98d9f7fe80495b156f1fd5ae7f247a98f43d0dc4533b0a1e8f792d4d16c3256ca3fe0408c285246aca54913d9665f05dc12ab1c57551836dce1fa3b05511861d6c00bf1cb9fa5,0x22fe730603e6819c21ff54fb2864cdff0d838f98f8bc180a4103f9dd7679adab85abba4c47b5b7ef070621b1aae2d345e1fe415c3acb4e164484146b966904e9a598617eab4e44562126590ec49ae2df31f3163e61bd949d039e93dcd22ed75ec965df7fa59178c46c6b666851e7dec1682486688a05cce318006467f54a13f9a,0x2e53b8fae45f35fea0dbd2ae3cf6dd5d88b8cd9c81a3e514ad706f91a6152f62468fb4955fae6c99941eebadffccc8b26aa543258705ac772b64d97ab7fb3b0a4b442c2883b2706db3cf196daf2462bb651cafc4946caf8b91245b8d420e57c4a1b488e0988dbb31db6bd18e6b6aa0a565006125d23e3d3c9da56694e16c05a4a),
(0xf92d8ae620c16b4a524c0f0e5020dbca17acf7719dd42c826ce54fb3f83f71ff2f3ea07ec77806ee61203e686918c629dffafe3e1397ef04bf983da926fb50e53de8df5b8097b5503b36bca8b55fd299164abd35ff0ea1456530a30b0b9cc46e338edfbacdc304021ea862223aca22cc83e1886dedf4b71475e71c5a7a8d0323b981,0x715a76a0f19341cca9f9e0f964352418838034ec8ed76d30059488d0730ccda14948f8f96f9eeeda83df082890db2920751055c2f4e9d4ea92a01058675222e50bdbc8e6390d1ee9a508caa8a6ee4af8c67a182387a9cc8786ac8ed6aa7330679bc0f16dba7938aae321ea1b2c28b7e47d094384ddcd60745ab82c22e83e44fe104,0x2c5720370017d85fad8a7ffc0dc714903bca081620a27f74111f1a7ea642308d50416eafe8e8bd68af46e97509cd7f1aa58b712e112d3a46b12f4fd00c060d2fd5bcb11ef6f78b66eead2b243dce0f206ea8079aa12f19e722f9eef85d524579552617c114dda87a032c975494f59800f5b8755b3bd463489ba73dbe7b2dd27c6ee4),
(0x1663177aacf160a3ad64d55a4932f3bf28208a3b352e0fffb7c89a292b4db33ded3ea06b63ebc89f6ab9e59b617139cdc31f8cd793c2a6796d36ad8a328094449888f904f08b10d5784346ee8ba0029d6727bdbf9c2dc6f2dbace7ba0833602d7a0b68a5865e82cef64bdf1f5c503dc1e8b9257439a30dd9904187bcd5c21dbf338fb9,0x11854f46493b4bec95a4c46bcb85c47a48f362c845599f6a6c42e25b78f8cca7ed92d6f8fab48c0298270199925d91996e09be3de221ec5af0b30da4cf47e78278be047ab6c717848aec5d774bb364fe23bd409748f7e73d04378e728f6dc5359742af5a4f371e7ccfde824aadfe4156e9d6f60b3a9c2619c67b69c55448307df0e80a,0x3a37838d561b80881fd45ddd9cd6961bb6c6a94e9ec2eae02f93886c390029996c3d2965b239309ebbdccb9eb53e851513dc1e2df401976c5a6ef9682af24df69941e541d7ef8e0035a6fb3b0ab59e68bd7924a08bf8f596f32801378dc0aefd72ed34864616e4d8847a6fadf4cb8cc6a8473bc5e7a601c692e5536f7f32ae139b5e7),
(0x3afcb8d3c3da7868bb3d4df6e4b63e32718143f498f2af35d80bfadef83d5433c29d6e387b9cdf716958d17fc405a00ca1ec4d941df57347f84eb0f01cb51be81682c2ac40cee921e06a3aa85ceceed9e0d6ddfe43cb41f4e85a22e23c22c8ca3e75d0c1315c4c404ff94dbce5199202f6a7079f2d8ecb3fbe99e8e89fab8bc4a14b0a8b91ec3,0x1c937d819cc09a7fc5d9c955773cd9aa3d3b9007901b8c398f97e98411c00ff445407c6f3c9aa89d568b675cf9817b3acad0bd383c08b129a54c62992a99ea2b2849a7a582fd36eb168f5473f043f78533e8375f3abe1673b37541c4b538967f7c3e7becbdeaff3436d22cd2b047f63cecf385688d25911805795cb24413c8a50dff999ad9e0b,0x4e392f3c8525581ba1dab5cdbcaf6f0cd5805e14197070bf36c896476dc8362ca63f19165da416b46bba902dd6cac7c812279f61ba867902380f01b4d7f5f638a2f0fe683215ef97ad1c2cbe565eab9a3fbc562ea1380b79feba54e27f4b08a1fdf299a56cb06cc902d930627d61b5c164f8e9a395b31228bcee121ff6bc252426929a56557c),
(0xab93cd146734de309270a760deee6015f5cb814bdd4a16c75bf588acc28b5385b65aaff3e6fe22a6ffeecb0fe48a64b3fe9538ff8ecc4c5c1d2fd405cb6083b62a4a44836cfdd58b9aaa008095b4f51420c8379e591bd577cb4fc869985ed90b1f0319cb9d08f3d06930803eab4b231335c02e2dc9af620151fc318d744ac74f9c51477a11eee863f,0x72919882fb6351bd1fb9a89119d81aaf80e2a18c31526e0efc78d8ce6f2110df8445bb52ff6ed8defa8c9939540d8676eb2ecbfeb6db60a0fb806ede43cf792336c6d3e5fe246a79c0966d8ae5ae54f086e9dfd34c99740dc8f90ce79548c72a1ef9f1ad481c3acf134652858bf7c71927e8768e8965ba2e8db0c04a9d4beee019aa09a8907e51839,0x4d4f4b22a74b7e801356022662b0e056f683696fae2293ee2bed3f975bb33407280d625b5e63b8d4ce47a2cb5dfa26b2ad085d138497f9fa11ba288b2718cae8889ff7ea23b5e3278daa7a7baa9200391f35f3cd3c7bbecc054180a51a2e2f7892a512001c774b06b640373f94d2210d146fc20554cbfb50474efa07f61a6f5501e5ca0d61903039d),
(0x37e69f080fa60e3c7d23506a32d04b3ec7701fa9babf677a87cbfa44aa4894f8cc5f791a783e4c184f1b6b0db4fa2807fc6e2a5f819767e368d5d50ec16239ad70d2657d0f61bcd8322d58b1cc30d7bea1b2cab64681046e1ea651a088f8cd4a7a71232b7122fc9827301fbbfe15b2b48e2fc67b5ba8aa06fbb8b37ed191d6d5eb91e195ecaa1d978e3680099cf9,0x1f40bb231dbb13bee3aa67453fb4487b334d75e1d74922d0f150c878491a0d38841ff71d291ab4a68ea70a6a058a2779827d02fbc4660451e1ef2f3c7d32144b68b796edac0c7bc4f0944e570a4ca19999364ae0c8e9368dba379a4a32f506550c1d7edcb8122bd8277e320c633d4dd25e830a1f0150eb00586cc0a48fb9291906019f1f13cf6116bb9f58fd20d,0xb95300f16eb26e4fbcf013bb8c6dc45e3c22915116a12509db3d2ed12807d23bf73365844dc83be68453a718bd1e7423295cad0cca797c8d1f429d6b167948ba1b9ff4e03efd3a09af8e84d68bdf6a5e8737c57a101a4ce31aaf5719d56d56f0391bca37752cbc742ee58b24becdd5524c4e716c81f4979366da7afd8283a200f6dbf409be203fde96d6cd506a8),
(0x1a6b756a41d1559b738e7829e8faf487f0270c5eea1c250a677d15cc82d0a4b4242b214ed413455bbf272fd4eee7f87a623c1af3ba51cc1ff8d48b9d64c289cd6a21d7ea1e8c8bcdcd5a032487dbe97c407dbc0a0b2772336f9e2c7eb612a0ca660fb0a4547e73c9e1e4f5bb9843013ff11b22b42da036e99b09622a33d5165a715c6170570a5dc17551e29f3f00c9f2f7,0x19b8596e30237346174c0d6db9b827f806094439bd0abbdfb018e3e501744b8e95d81f004293dcfacaf0d149aeb53eff76de803d585535021416357ecb5c1da364174c617f476d04c799df41a019f1aad433ca34cf202af02f61ed3c60d8ef7787c14b972b8801ae4a6de1e317b25cb395067685ba53af86c7602dc079568f1abd83c7499935deb74e456efa25cee765d0,0x8494aaf21ef288ce8f1a73ce27e7df73a155697d73a26ce18e51c74896c604c5b4f101b857009c84fcfbc7c065adc021ad4621c50ab1b4b7b15dea1d6787203c3b7b54a04dba7cb68acab37b30b09a7f5ccdb6390a64615b0748771d914672f74c29212829d2cd10f75f8e2c5f13e8c6fa729f5788bd3da97dea4aced9600021048b47e04c516c9b17fd0cc47fd873349),
(0x10c56bb8d4249118d71318dce21677f049620b259a7ec0c6ccf74b2644964d64dbac7725300eae02e68a13140c9ab9bc9a11dd3e5b8abb770686e40d5930187d3c6a2e7d636dbf5341f67f16a22107fa727dfc5dd545e08734d9f33fb571ced62902a3c6a3969c357c722e91837bc01210835b94c6bf899c95a58dfd255c11a3bd49099eed0b8b629b05d406cac4c2b38d4b223c1,0xc8316a8bfd8dec60f8a3f03016dd1802b5ea4f4cb81569491e588de26b4a1185175aadd6a2eb9adde77d672d3d8a23c6705042894580f9f2f86d42b14737e94aa3e11538a6478818e2514f5091a71ab5de7d4a3402fb9cbcb0a445245c3232676ef37ab3426b9042f8d51b15a1e26ca0e6c80df2ca027ae6836c669f1bf12d44d84c18e2fb0bbccc4e6ccd11b4a9a5b71bd47622,0xdbb868e82527a5852f09c06ff5a8d685000807c131769add60aa2748473de95319a3e156dc0ebda79fb8522fb6eab8c220312c29e14f2735bba4be99cef5426b972064d6678e1cdc92ac09cffe029b18d00614d4a411b4cf000290b2f9d81c3e52001593f3a248722ddf726c524e79c9fac1b5032814a997843bf4f6da730741b0a0580cbad7e47cfb3da90476a302f5f79927f),
(0x3e2bd8542a6b8de11549cb2ad21d4a9dc008735265b7e0a0f5d0b994dc412ce6e25655acdb266b10c09dd8b952b9928827243928295948f03b320b657b9f4ac840f59e56d195d63fa386c6c5b5bb8337ccf5f63f5fe2b6acb7cf6cd272d0d409a9527d379cc929f6116e7d83c4fb1cddc301fa23a456fa1b55efe0fadb20c7622c10f0532310890f5d54905270cd04caf2c6829129f,0x34df82ea3f2c4fa61be2b1377b34d35b8c173c64e179f6c32c751af0418d854861d4fc997dd14ba20c85172ac6ccb772d17d1ccc55015f48d2b49082fbe654ad25270f1e705111d7f7988e1a73a5a6d75e2b9f29a17934997f1cb00f9c0296270071e9dd92316df7c7dd811572c734f1d504a2dc5b730d0b5a76ab95dc54a49e39bf257a0deef9995ec0b63f9cb667ed9b89a807973,0x77792d29dace86b16f38d5bc2afb69c6856d7226c141c14f36a2e04b034760b8d603b9d31c784b64ebdbbcfd1b82773d9b5497f706bd67bd0cf147d73c0e0e60715b58e333bf404de9d8fa1100127e30471efe985cfe19acaa0f3e5633d87b99772dd4c5234409e833ddeb643293854d74bba26a1c46b7e7e976d4d7de7f943548bb558aa6d9c267a82a2b4930c65e74f6e73dafc9),
(0x7c57b0a854d71bc22a939655a43a953b8010e6a4cb6fc141eba17329b88259cdc4acab59b64cd621813bb172a57325104e48725052b291e0766416caf73e959081eb3cada32bac7f470d8ee2f7ec1fe0a52594145cc5986d5d05b59ddaaa2aea5705c141e80a95f056832cf2e00fc7a085c4ed82a447774e764e4d238a35a85096e81b5ab52b495290a96cd9ea7a62baa7e4c4295b3,0x543ba2bf2daa148b61b5926c434afdaffc05f96a555da719264f6a359463fefbd065cc038e7cebd690fe4f6d997d00659654a9864f56d5db03e2ec5508f69ea39205b7366a98d5403d5f47557e4a0ff17cf2b71bdddec11f1049881816130666fef4d3f506bfe0eacba2b226aed0f240efa95f9121272f6a71ae4ab3c2155fe6f262d5d3c028ba1cd5dc48057da37684f7e451feb8d,0x6b420282aec089ae2ab8208df981db2acdcf4980c9088dccb43cf699a8e453069fa050114c072503c3466e93f71a911038f9a794334123d1fa277d99ffb3bc5ee48ca7754f494bc2dbfe0c4c03eb05a8d9dcd96babf8ba832c8050f4d6f36ebb6e37e83300a65a1044ad50b014dda3e0d9196540abc3a9a2751fb20600cf1d6135c7bfe367de2f6992cea4c42c8f098bd13f6aa9927),
(0xba0ed4bea5525d98c5f5879a572582556b9f1c26d678888ba2616993d2707e4790e464b4a706705b64c900a5b53579cb3d5b5c104eacc5759d681413d9b5129703599c5c9ec207a76c3077bd0b74b06a692d0fc427a7ca81fbf2cd50370c5ae1892ff230941ce386eeddf537ca60fae239cf9b274d891cd43f4c1a2a86647f116cc1a08dd71ed6f977ce0bcbb0b988b666dbe4c7198b1cb0e5f,0x3f4c09621be8364732d89b3ed547a3ca0c18e554329a4a1f99e05a7635029a5e98ff7c45ff30ed9055f3fb9684dc94b36b8f4efc80051c1fe9cbf074201464a6cd7046893c81b1604743b753b38a1f1c35cebd54eb063ea8b31dc075a40a2aa306294bdd991466ed1f3be71388c910bdd7dbacaf43d21845aa7371537ee59d6765be0de1185b4969f2c21daabc816083403d07ab59a19b0273f,0x67fb5c2e24972da1d9cebfb81efa675467f114022c8b1294e42ece42026d7367acaefd622c85abb30b8bceed37fa7c99ba532579f34fc43d444fb0a626896c8101d5fd2ba4657ae537f327401cd9a78cd67bdbb53a3a26448e2eabfbc2cd981784eb4c94e06740239c4bcb209b4a93851776ce5f234b1d9f134c388608c0b4b353ba2f357425edf19eafcf762b729e18d406cbebb7a5f391c35),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eae5fcb,0x3cd7301d9cad832c58a319062bf5be6d62bab2be4f12c244bb283ef8d5bcb9169a2c1d81f8ada68db2c1cbce083b27cc67536616dc62c97eba7853575d6c03f18ef2fda606dd0c286c1fb80d3bcf9c08c7b7c7fc11beab87849162b41ff6cbbf1078079849d31e4665fec7375d6ea83e8b2c4183a0fd134e8f391ca086931959134be44dc1219881b9e2a922e7146bddcb745762dc6484fbe059cd7,0x2c6a85cd9f56ba388f1df97bbeaca8c8e83c6fd396e526c20f9d47384bd9135e076d83798755e33983f1683eb0a0652004682b9d3102d0407c3cd4b59c5b5899156c294c1ce12a0e1e0b48a44eb32682508f89ea516f01268714ca2a853afebb74a60a3e0d1377f17b1af496120494db456d4d613bc751a7febe77a460f127e66eeb030915d1dd777a3ece11f5361b43c75edf4da9bf64a8816573e),
(0x3b2e0c18d11269112d55a0ae974ede94a87dbf0db49,0x0,0x0),
(0x5e76166d65f2f2745efb4a6eedf4246d860c8b1768efc7bd315,0x0,0x481d231ce94274625df669e9480d79a969055bc24a9e9ba7e82),
(0x19ef2666b27a92f1d317e2b09519fedcf726e46d0751f45dfcbab14d0723,0x0,0x4394c25959789e5d5a385e4d3c66d1af8b4778f0316798cb678d46c4a36),
(0x7890bd03ab485e0bf85439535e747509c0a6af4f9d6da564fd344fc85afc98d9d,0x0,0x4e6b6ca54c2b730b617e5b451f2e7f86910e6ad784c1682224c98854193af8a9e),
(0xadc18ff736ac4651be3dd9b1cf4353e0330fbacfc2fd3f17f2d4982a5d9d5461abb6f,0x0,0xff13211bae5a126c54c64dc7cd97dbcf712f51fc3b1e07086a7b564a35016c547efb),
(0x20944afe5a404d2f53ab98d156dc9fba098bf5639e80981877875c2d19cc07c8ff51f5,0x0,0xc2dd3e30e135525bb7d9551fcede7e13f4eaad163de969ddfec2be896bd87aec26df7),
(0x400000000000000000000000000000000000000000000000000000000000000000082e9b1df,0x53a5a39691768f91d3110d31077d81ce472b06e673ddcaff78ddd0356473452ec46a84ade1,0x1f43c553c999fdecf5e19f080b87ff815da4f6cd8dc6a97f38d8ac1a4a1c1ec463cceaa86a1),
(0x1dc6939e302faf4777ff1c84369bdbd83d14870c905159c61,0x0,0x0),
(0x7a36ce658847b8ae97c65a4bac6b040cb31ee4a1ade56686b3b9,0x45d4cc301ab13ada793efc2d4cf7e10ec9caa62959c9d93fbcee,0x5129f65aa5cf89c3e7760163bf5f314a2e5e86da9816393d10fc),
(0x28b53effc9c979b6827c23ba6c2526027035fe11141458bb535e33f241365,0xbd614260be68911f7b02657f8f18f957ad654106cfac2d032bad8996fb38,0x96ca74d98a36e869f06296f2180429551731af4f89467fca7c966e08f50a),
(0x71a47178f1565982f9700dd293c3583c3ed9edc290a8e00fb0683c654dcd49107870867,0x2bc09e4c969529c6f454d1f6d93baabe021ce4e7f07a0784fc6ebf001f1e493c6fe7f84,0x171daf84a16e02e3b9e1023fd76e56070b419f17158026a9bf3d9b805b89cfd32517b75),
(0x5f3db932444066620684d3319a22bf87738b9bcb8cdebf7a668e6ec73354366cbe7b8469f20f,0x0,0x181e92dbeea3c9f67faa0ed9cf1e19062031292d9e7661a2d1b3bb5162afeea4fdbc729731d7),
(0x426ad60f5a838edee3347b7cb3de23f24ed51e7a29ad574d0e6d6c5d0db63893476790ae3817b62a1959db,0x0,0x3a7915f0c21a0d0d8f8771cf4d187d283050d63889b506dc95e36c3d6ea2092c7c15418ff0473d7ada18b8),
(0x11b4fb9197e192d6ec12bdebfef3f91559845160119c6dbd7a354197c5a20f3b09dffd5b8c53841b6c794b17f,0x0,0x6e493555aa9d819e9ce46622eb4bc71a573d688a1bca0cb43190798fc1f5466d8980cf7f8bc93c96b3766410),
(0xe8c8922fcbfb4bab13f41dc3bdb2965391d6a1750a7f45f42793a86701cecb4924f5ed7637e59f6c0b282f700bd9cd3,0x9f400810df379374e630869749ac1bec884067602da98f7936eaacddf9140ea0f787c129e0f8f86cea60a571c249913,0x41437759aa88d86e79ee2c07d3c323de2d0451d6ca48e01ea4918bd25a6092a8e8d48d02e9957e5e08ef497919746f7),
(0x18c46503bb5b28dd3ff3bb51b53519fbfcb67eb628a1aa149a3d2fd1ce8a73bf4068e18954b77728928b9e2e9bcce464a459,0xc0e5d627f2c02f624138b2c429d6a0b329b85f90e41834f96dbfc538c9cfe787d3dba185e6ad39d16f48a09f1c05495feb6,0xd308d52a2ac9fa7f7f461740e7c80842060418ba079b0d6c20d7c578e195fabe3714f025ff68799d909d4f2ac7f7e1523a6),
(0x308f91cf01290c6f4d93f216843acda281ce1111484a7969c52d8881ae54f270387173be004f8a020aa65f62c1b7941c92b3491,0x0,0x2e86d7c7401d8553fc449f725b98bb3b47f359754aa24d201568da85989dbae800cf1446fc8e334bf890433fff959c0cc419193),
(0x60b852747e3ebc32402edc3e3024a6a9fb9c797bde301b9892f826a95ce8c8a29138d64f46f7d18b4ccbfe20a2da205abad741b33e5aab44081,0x2f2a758c91c707254092738f695d238e14e58a7d690457e5a3c596d841e584ed76c30ac82d6014148968d77e89cabd1b7c4aa72d8c45fe204d9,0x2f3fea8d45b930fbc8e2bc414d0ec982a97eef32eee04ca23409358691ae483b2cd6736e774243532c2162822e9c0bf839086313233dbe374be),
(0x1fe87d850c3ad473b6abd926f25f062915795b2262fed5716ac0d27607fe34b6e1270d176bdc8de301990e917cc3d202a4c5e2b7f11616fc7aadb1a575,0x17eb4d20d821cc3acd0c0b65a4705468c4f15ccb5085a431f3d902226981ff7f8fb40abc799f4c9f909b72fba70ec4e901ef75c9076be1062d8e671655,0xd95598b600f8f7a700161d20f157a168d4787d7e6d85e9694f1e1fe54981573580a5ec202ec0cc9e9df48753faf835d671ae652dbe79c15eafe669b0e),
(0x21318b137848f3229ff7a55654027a189d26ce9e359bb96a8c5db6f06930a23bb051840fd6c94732a48a72a4d77509c2d86672dc6038e323ad8fd7540804b,0x0,0x20251ce918e1f1e44d3fec8a4bbc98167f9ef10be8ea63f2b20dc911bab2bac15e17c7c0ff79699391bccf991081757613d3440c06f8618bce06161cc31b1),
(0x297dedd8565b2feb47f58eabe903189ec4708245c302a7c52f7524ac837ccad71414a70407437a141815c30f2ff2b8eeb66a119c01dec88a18e845ee5827af,0xff31fcce3299ca3f141aa0756a257d23b2d81c25ffc6c132423194b1fd129c10d5fb7946b13a091f91f936a355653ab9b6adae72909b1f0ed0bd5c5d824fc,0x46eb24a10a362d6efb1b490113c43b40f558f75ca85b8ab1c6d6d307f9ddc2f5aa4b6785d9a598a3138c27ca6c0a41485e43fcf394421a57119cb90178191),
(0x234bc90afc327b2900ff475f54e41f72a79db00ebb8c4753134f61dbfd6c915e337660ac210464fa59b4b10f7253fb82ec490f35089365ed55674fb6f7999ad50415,0x751647080305045ba03947e797a842dbcfdcdb4c052116e7cd84c454653f67d54d38da38aa6e841617f0b895e935b33f57101a862d9657987dbae588112b80c349c,0x56268dd8479d84ef0c688e38fdeb244f54ad12b60d36731354bed5efeeae95fea8796c109cfc9acc9fbb7e33a2a0e3fe0415ccc16103d12cb46cb4c088407f753cf),
(0x6f296dead8c5fc61e363fa87fd1b740ad8645fba662a8ba16390c1f316e32cd2ed930ad6eba49a2a414e1ec66f48396ccfac9d2cb1faa57c3dc2d49771eae9208f71ef1,0x0,0x49ef9c0153850fe4b345544b2225ad76364bdeab29906c334fce87a3344456b37f877acf3b64d31d026dad940ecfe6af30d082f7e34047c8378d67567bfc6f5d5bd7e8d),
(0x1bca5b7ab6317f1878d8fea1ff46dd02b61917ee998aa2e858e4307cc5b8cb34bb64c082ae4786a4220e0d0eb7969cd546fbbb9ff71d059b5ac507f1a9b92dcbcb3b341fe5,0x604b7fadd69ed5798e339579516be89526cd82655a211f14292ef2a762c9575677f4cfb87ecf310ad7cc0bad8c01eef91962fb826b227d17d11d7030b594af0b11d2c7ea7,0x78ce18cb7d63415e894f873ab5727afca538df78944c396ed51191826ac236d331defa042fe2f53faad4be9e50cfc55e55ee6567a2fafedf13181093c855208ab4bc484ba),
(0x26fe6b63aa6c6b492270d928e5e43a53b1ea2da875c89a9cebda0e58d29e4e8039805a79204260dcf1d7c3024640f9c4a576a1e7d7bc19b0e032db95cde76615f4699816f53c79,0xe22d6660c5e773ffeeacedc5bcf4dd42a8db75009e33fa5daad58f80f2b02c13234956c44078c5515cafabeb6ae74ffe15479e54317694268d04c8a4d3690d8d1489195263400,0x172c19e4953ced4fbb5ace202902afa026bf1119238f3342777d232f9fbd27e74d5ba19130ee50359ab9da4357125d4df39c22f7256e72f082c96363449cf17acb5eb8a64c732f),
(0x52dca433ca2663fb692fcd76e884fbf1da11a105fa4a488d752f5e7cbf9066d07a30c045efcca234e07983bf57b26816c47a16a62fdea4ccab125f52f0767ea8d9ef8be93389a7f,0x500a5aae506e01e6b053172c4b449105dcbfaf7b844c8326225d4103ddaa45ae4708de83ff9bf7100eaf33ea6bf0664cc7cdf41e02ba5c7f29caff63558ed327848850807bbf8f7,0x45c4c9e933978448a2b9b449ec3bac5e22bca5909607562affd98446965dfb30bde5c04ed99631822552ba3415839eb9a23e5e02621ec9bdbbeedf55fa916281f9a2f77dcc96752),
(0x7c350b5853833dc208fbe632b25d5d0fc346b91fc6e6865abaadf0ae95b4e187ee08bebd9c18dc1c3497797560e2ba1e8cbbc86b019f1d3412b2127a3fd4ee821cf2a094b7ffcd5e1211da8d,0x6c638be4f3c7a79d181a55df453ac7939e3b8783e3d55c39bcbbd7ce7e9a36b35f8e565961a45f3e8eec5281e1df0d45a7c3c1036cc7a586ccacc23b43f6d5bb930e433baadc8bc7c10956fd,0x71b6777aa61766314ff11631813850b9d8c12ff5f253e1289995ab1e5a64a28966efbc7cbefd82c7ffff1188ce3bed36cecae3c546b3dffe3280a5340ad0727324ae350dd65774646ff48a6d),
(0x5491983e569571c4aca0ad9928ce1e38b75db753cd2b6d3e868e65e9488570d60e3f838986a7f3d48c029298a732fd57a8eca9043a5dd9dc3285c8f77ce398958b4afb0793eaee2cd0fa0730c4bfb,0x467219f62c751aee5939040f94ff6ce3417c7a9de8b2de0f9f9c9387f7cb7373f2c0cdf27ce0b07c374f054c5162199fcb1ba91d556904e8392dc8d88364d452bc346844affe9331fbadb72602027,0x410551342065b8661e070e05d79865dc04bdb36abd7eb275c44b27af8fe92c9a4a15c118f7a59fb298928f4b9a860093d2b00ee962ca188d1b006956f310f8fb93461293956eb891df3bcf2e4544b),
(0xf3fcdf3118c0524025b77e894539a57f9020076f827f1eda35144393302a67920c4a6b492067b806ff5487e4c864b3093fabd0aefb1017c0cee0837a902e79b16d724082f48e925f0ccc49942cdb9b6681291455,0x0,0xe3bc11f3974193509a5405e9ccaca5dabef585e78489b8eaf1913243eb7e597e7b83162607c7c141bdb521d6fed3a7563744e6f426ec7c27bfbe014555e62601527d6dec0f9cb48741659403bffea169dee7d09f),
(0x81bcd62dfb4943bc5c0e3228bdef4720748307f42b43d847c779666ea3fc8c5288c9124c425b26bab884cdc4e00435b0d77fb7f1474f17d4f4193adcb32b7ea9db9751d8104e4c7ae588ebc1e66ee30612fae19840b,0x40b7669724f74f44c7d950d335b9d3b0d6a73a2a0e95ad1592cb88061b5ffa1d5cef6ccc01e7afbbab17b0afeea71422d61f7fbbde0126e78b4b776e632047f7c6443c9c6a371b0b152dbbfcc3ed57c6e4886668291,0xfe6302abfc85b5d6a45d3dc54bb88d45bcd7eb320777c37e8ffe7d1cef390d5052e61aec9353251098f5f0a3cada2f9d2b9aa2530895b60a37c5e186e8c02f2d87c6cdcc9fbbdb554d6f93c3b00d16f46ee852d46d),
(0x46592cc7016eca55fe6eacd1d45ac2e254bb4577e53677022e55076347e47696b8065eaf689648ca6cc1d74c0fefa11ed46ba4cb95d7e961a7e574a9fefc30c93ff6084df8a37cad0c9671fce80e9921cdb4bb4e8521f605,0xaaa54d758dcba941fa6c3b3e0f36124ae1a1e39076dccbba75186fce3186edc73c579d14d9a98e7959d56e832bb26c21893a756a69b131336028569c536061057984637bb077b5dc8c2ae95f15929530ffc33f797b2b386,0xeabeef38117011dd96d4edcb74b028948f787d38d633529d24d31ba2955ecef70b69a19c6416d1ac38300166aa5a44e7fa77816ecf2ccbb2db686411648a55bd1242388f2ba5e86256e15cc70fd7bb5197887a6345b858f),
(0x3840f486eb8fb63c48b1eca78e08a4791ee8d60432aeb44cfd1908fa1a7de61e40d2c764780823e9bda990e8ad0c651acd7745e6f76d7d91b4cab45cc8d63ad96b964a6ea321fa979268990a182e5acf2eae98c0e4192d3ab09e9490dc1d,0x149d61cdbf428aac7f8250a9b60e0e5b037c2f414b0c79d16ab5d431d0118ec41e6d2e4ca489c99df2a06cc3ffc54cdacb376720bfec98b9ab2fbd53227cd602762b241dc6e14848fdc58d2ec4da86d50a340ca114d2524accc8b2f65501,0x31a1a2dbcf21f4a28a15752421cb467483a7e141222b06b8674aa1e26a09f4da36db1ca0d9bc563a0bb3be6c20cf3608696a8d58a1cc4f09e1702c47b2b7c50bcfb674a4564ad528334b8393c7be3671bc959099af18c55e517f55c3e8b0),
(0x5d81a82bedbaba2175ae1096473299786d813758ea4e8df9c2e557881232c593fc7edafb1052a427f2d763f0733becbdaacb751f5bff94437c550a3779f6ef1c43ad2fd172f127a881fcc29d8e7a86625c73d6d67953322edfb510e1d9861491eb7e83,0x219263899b8664468bd7aa8fd070baf61edcc8b4f71024ae8343b06ebf166a52f224a74217ffcaa378e42e0c977cebf15973c119a2c136a052b3a302d461e18ea23986daca013df50e4759957f326245b2015702d88a6a3310cc5fdbae061970f61614,0xe0df42a3d5a7f3a5e59737bcfb5024fbb0bf836f4eb9c2dd17f4d5e2c44ea7606d22c474375a05b10e9949b38d0cd866cf472d6a57f85686ddc777980ddd3389b5b0eeaf4b8608d8698d4e7591ac6c5da81958aa016f028edf98f93f4a50555eb425d),
(0xe9d1a82b20ac2d508d092ba017b6c9fd402ade0b499e404aec5685f9d4298f4885a0a1c94f17f65598e092fa91d677836266364ed58c4dd959245b55e0f9e2820380167a794703b0cd51c15bfc9cfb59bcd3eb36be1a47b586b25373c70eb1c7165a6ad8f1,0xc20561b849c1074ad5c65171b725eaaddec272ab1fc8f0fc6c6dd21763936c25dd1da57719108d9eecc6c68df8b137ba7da8004709261e2d1d7300dbe76c04fb60ec582c1592b2ce4b043b33299d65413fcc0dd8b93c7e63820ee91e574afdea5a7ec20224,0xe36feb75b13b1102283e356e49c315e36ec2a2a856e97981401e17c6c6508a17e6b04ddf389b7de84b38583dd8099c1cebdd55b2ed4a24562d513e38ea7fdaaac1268ccccea816564d0536c2d43e2c4beb6948906a2a17b63391c3244d5166c089bd39a2cf),
(0x6a3cdcb5ad2a6d53caea4716f91f18843f4a7f79c807dcb7369b6b34fec461df58bc160e16fc1eaf564f60003d545c0d658607175f2cc3a9d7b52e1a5b4c487b2f65129fb182d89a15d3839dcb74e0823133994b8673fc889a526b0f2018febab2d97470f90ef074da3,0x52d5f1bf71be1d46a0e3ccb05885c2702f6f19d7bd821895fcff1fe603bf9c222052740a8eaa8ab7ac2cfba39b165a87dea9022c737589251a71f3465e3c7a3e2a23b5ab82748fb3b985a74c6a3bc46e5f93db3793fa74e28b2271d2985c3dc69018e4502cf8b30ad0d,0xa12696ec8947eec1b1da994d1cd2d913ca7ab7ff153724d81a5c6e40fd8d26220c23984f255297a6b0ec547ecb84bc88ad0ec5f6b4562e3c216397b47bd7c3676843fe4a1f2da203abfe461082ffd830376ee927ecc004d552c058a35ca9b6a4b3e495b7b606b0c9d3),
(0xc27305b846c2f7baae166dbdfc58fa4f8e17caf2562ee3eb16e2d7692f8e51635bd9c21e29f1d5e9cc69a8267040b7bc4522205ab732fd1edca71add151213fe9fcda3f98455b9e4e9e7dc5811aeeae30aa19171152ca82cf567b59d7310f51486ca82e6e1d607eb06f08b,0x93bfbec0b9c3320ff5462bed1fb1ac437cf5c24ba980aa464a9edd150a2a94af912b88fbb08b8316875c00dfb662885e5f7d12351e405db0402f0c45762633e0dab87a7a2114d3f59f884a11e34c49da67a8d3139f579e7927ced67f899321de38e72042fdac6469fe6578,0x412b31fda822fb30b8b859288495135d84658847b14afbef98f3a51b418307cda5ea571c502c89613646f05930fadf4046c047c36aedd1110e651cba8a490e222d61bc46546ecbab5ae635c63b25cc4bcb8f42ec38c8b30176f9ed50555ec89367dde717fe907057747b96),
(0x3c5de1443f5949fee10b5a38f2ba2a6bd8f446d621dc63b0eda6d082a1ad496b42ede556770f1ee25bfc74a2889ada3bf45a6fc1ea80cac6774a513e6c69a039d7ccd89e276b2e2ad4e114c36cddb400e8e1ad9cab8c3f4c2f1eadc35dffdcf95d1aceedea04276a44df66b755e6239b9268b,0x7aa2b77aed573cf4dfa0aeba94bf626f47d2f6d689d43af3d0636197aa7b4f4ffac2c5de620f0d6831dac36c84a0c92054d16688f678dc3815a1516119e543213f025ad34865d73da9e1a0375c1c93e54d7a86851763ac783fb3af00d403ac61777f87296395beea2a32f2d356e58a4f0823,0x9521eaeabd989b73e66d76703eb7b0c5ca39deb73d5c13056a780937b7865a0232d7ffb5840704fa746f14473caf7ca06edbe6579a617a969731d6697d7e0987f982bc3fab0ae7a14a34d0455bd93eeff6eaca92080488b34eaf9a75ffa7651600b6aa99562b38c059af0a5f5aba3efdafcc),
(0xad0f5a1c165643318288703dfbde3e119c4dc052e5c9a860a40e51b4a80cecb75175f466a2c72cb55dc6181619895fe65601c5b67b6a7b99569bd74492b004a408a5d7cbed4d832571dcca9240e7e13cf538aeab5fbb9837ca174b9747c0b7afd95419b51e28f615a4a5f0688be60b36b8c057c3451b1d4b3,0x224799a22f0bb6060ccbdc19cdb0f0dc7520edec6493fdf8fcb995cb8a9742517b70beefd3ff1f9d637be66b3b6a1e7d699d5351bc3fa7074110596dcba67c90e2cb66f32dc0a148561d41236ba4279b5ebc48684b958bc54f5637cafd5125644dfdcb72238a7670788b57fd3a608bc9dc528c0363d4142be,0x65682f345016b71260cdb22b9ecbed4f2e2e30601582318989909442f0ee93250b1f1555a32bb1860c1c1fa5c5b5ccb10495144fe8aca2eace67f190a85363db9b8f93461490e380c95c3b5b5f765fcfcfcf1a07e6147b136645b14cbd6f4e99aceafa48bf33ac981eba4a5741a7ceb1d04d555c044cce567),
(0x2b43d687059590cc60a21c0f7ef78f8467137014b9726a182903946d2a033b2dd45d7d19a8b1cb2d57718605866257f99580716d9eda9ee655a6f5d11d04c06a4a86fbd06791c5b4ca03c239bf40bc0b5a57b3fdbe74603fbc63f3b4a44a702789868784cbc6a008413109a19c2f48e18c4837e1de658f9f03,0x2a18ccd4c5f4593f76ffacc180710c507ea5083d51bdb51c35e60fe1ae86ef6486ed2e10124afa2e34f861090db3a5265f0bb62a1b187381ec056a21464ad00cf734139801b6b7b2181b7850c3e7dc977c330fa434b68d69bd0f01721fbc92be0bc3a3fef87dd226f09e7349f9c33480bbb83dd07845107a49,0xeb680b4201806f572e33110cdf5eb49b432a55867ed439e5a6d9eeb7469256d36650e970b6734920ac63ba22e7e08a2e07ad45ec2e27c4eb55ddfb5224df74b083b50136289932a75f1cb3f9605cc808a650c9f8220c3c7e8d9b2dc4bff6a6812377b707301156ff8c7104bedc515e460943eb4e2496b20d6),
(0xc90a9f9e950b94a1a4c6c04e647e9788209cc35799129eece8b2e5a6fb1118312f16f4136750bb8a1e9c20a0f3c941e69db9a1f27e3fc58e74008caf34a65942b9e4ea284501a35340a47af5856828b657430dc84d737bc633622c4f8eec054d9f824e5edda3b4c3f40f92800103b84e17c5d1cd95adb599071b8f5,0x0,0x35fe86f93d4f555aa3c11dcd8e911fb02c3f093563e339d031610a25e4e449e8aa763bd7d812ddd3c076b7ed2809ea2a72652456700985cfcd476363300796143193f9d9fac6610009bc484d24d25eff31626e8f40a8ece56a999f5a78757656b96e4a24ac3684e0fda4d1e35ff174a675fbc0982a646c948206010),
(0x1ea09e5128b4c3a4a01a474bf14f4915bcf7e1c25851d636177340fc703f9aaf7e2c7f2ef4bd4c920aa9c8f88523a90a220747abf13bb718b3ac156eb10567ac6a31766eb973ef7fba0f1b65037dedfc6863797d60aafa7b11a462c6631f73b4539342068d84c008e27f5536ce96ef3993f07b174786507bf8d4d22b9,0x0,0x41fef81046bd8e7a37c0416617d1a87387865ac5307de018ef07848975e502744a61db06b8be3ab584b777a79f256bd8d7f60134bc3481afe1a8d587ad371a225c3849e08b606e1398483c727930fe3aed1398251efe969107a27c85b2077a8c399ea3bbe9590ba0aa00f3ed96ba8d0af7e293bcd06641fdd7c325c2),
(0xf504f28945a61d2500d23a5f8a7a48ade7bf0e12c28eb1b0bb9a07e381fcd57bf163f977a5ea6490554e47c4291d4851103a3d5f89ddb8c59d60ab75882bba9ba3cd6d327502daab654abf2d1b96729fb100b27c98ca227ed3a83a293f960040c8678961a6cd62d3c7d02fb6ccc7fde31d32f8bed5999c62efa4878e3,0xc1b78052e1cf5cbff7c06b085bc3a1d8f1c6f1712b174c85a0474d83c7525c230f1d37e54136eeb7ebda79e69e55e1eeedfd4e8638303cdf7d1b4706b271c811b98e694e0bd724d4e322f9b4b218e9bbb96179be75e62e5e792f25b8a8424195d034dbe4084a0083281a54609cce4f114149b6b5e0035f0ee80b9534e,0xb591ecc7f737816b04d87a43d707734a86c8492869f03a21ade2a569976325399ff00e2b01c5224628ed82443ff43187029b81202f620acfc09d81c74d62ae301a857a3a6ba8be7222f03565cdadcfc3e6c299f11b08361d9e851fc404661732adfe386587fb46338e68c1e786ae5ef6daeab010a4599ce8eeb5731e),
(0x1ea09e5128b4c3a4a01a474bf14f4915bcf7e1c25851d636177340fc703f9aaf7e2c7f2ef4bd4c920aa9c8f88523a90a220747abf13bb718b3ac156eb1057ee0e833495cc818ed97b9e7c6b223b45df85b7250ea73262b30a09581e0d4cfc5b4ea9187ebbba41ab3f75908955083e41733beea6d4bf0c5f6497191203f,0x13bf28c8009ce0bfde1156c602b7c3b0a1d6669a02b11319cf658b1a8d79469dd8ced4eb040d03b8a3f30e34887dd7c5e5cb69650fe4c96fc77c0f34c75ae17fff5eb549faca67a3aa7d66107d5f5d9beaa2a8a518c1dc1691339efeaf2b6e09b9b49e963615fddaa75f7da42ca0cb47b4e7ea82fbe47a461caba647a6,0x1aaf923548d090711559d068d56a7679cdc663f6f2ac9fe195aed9eee65f922d004d8d80e6af40ceb6b15124d7fb5013721f14c670dc3ec5a74b13bcab13eb35b73ab2475ba89cab0f71530e5bbb20f7ef5561f3b9f640bc5cf8149c9bc1ed124fbd9460749ae91a76f863957c630a38cbdd2dd22d0a865cbb59b59ad9),
(0x50248a449e6401706670c34fd80f575dc1d921de6adb2466ca9cb5ac8e386ee3f648af4cfea8d6bca5a706c14d62aff363caccab0bdc21bbc325ea95057641228e71e75ee2fb54c553867af0a724b52c4f26ba0b12cd2d8c7dc0ee97a5c6b1cf3b2ca60941f2877041ee5c63882013aa7f232e10c3b6cf639494d6993d641,0x1b1c532b93c7e6321b2970cd88dcb315b1485154a88380156339bf36e511fab4e4aedcdb1d1f4b4ce92516b03bba9fddbacabb5eee3d8afff5c42fb3cdc96ca91a54a2454480e6744dd18928834ef394c3671503a67d078ce808f09d11577a9addd4ea32a11a71ded24e198553d982cb5241f5713ee00fb85449c4f7a882a,0x28bacf49263859972c138cee0591e747a1917d780e9d676c7e00c0d4a78197ecc4ed39adc15a52d6ebab49441a437021bef3b1f64f80eb32578d1214bae6043af2878f2fb6d77eaf8c0df13bf34baa06a78e25ca2ea49bff4d24fe0ebc34cd68d027577448260fda1d780782b32abaff0fd3ccaffd9ca067f77985d6198e),
(0x80a8849a6e6543f93189a39559419fcdfbf567b5be1dc13864b4e3e9e00285eaaa5e08fb4307675d404b60da6a33001cabc848163d20328fa31f5d51a8bee66d630c68f8aa4a4b1a78e208e34eea42a7902ec13bc150796f4563bcdf09fedd579807c08621e737894bc1c108ad68f8dc4efbe27933dfa974a14d0f7ceeb706b26db1f,0x45cda0ac614b3114dfec0c1750ae781334044e9c6380fab7952909d36282041664d3447319ceab90d97259cc9ed3f769f418241887ec121d2c7d9dcada50080767d6412aee555a04b5bcf3806ad4750064a5ada58ea80d35b3059d7e344780495fd5276e565a184700b992d6a49e61e24fb306a871f3842283ec89522e3b2b9b32fbb,0x36bbee343734eddb59832c9b0d0fbc80f5e99cff179a6710be9c1a1c60dd14a6944bf6d75ae6cd3a796e99098804dca33c96fe2d8adde735d4562810b4a8566c43832bc2d738bb819b7d43595156d9902584b83e108cbebf7b9ec4638f747a49c8399100a164deb898950cde6201c3da2d8a830f4325c5ef39b70116c52aa12339865),
(0x101510934dcca87f26313472ab2833f9bf7eacf6b7c3b8270c969c7d3c0050bd554bc11f6860eceba8096c1b4d46600395790902c7a40651f463ebaa3517dccdac5f887a9f5e2abaf3e6e2cd47cf32dadf51ca3ef606ee840bafed085cd48fc5cfaf32ee6609ab0283da33e6692e0e544e27a8d5767a82610649e36bd563c130504937,0x2fd5ee3296872c29d960c3493f4a0e210d76612b10f79c49511d85a42c6e5229a9df8f5a059fa4d62415e396c69f9bafe22c161d8d1b5e0fdb0cd49ccd4f1823e2018588fcb42fd27a39d62d79bf705a0f35a6643e068b3ba59d0a97466e439625e4a1dcb113bf11bb730b3c3258c5973cf5146974a62c64b5c3f5e1935c3845ac080,0x82c6d95e755ec110ef4105acb3d6ca67bf5ff622de8b3445a982026d82e67273540da81bfa529f47c1d65667674cc4120ea73f3bad0847fd6d83dfed0600e80d1798e7e29bd30431d65d6a1645f4b12bfa57f5b8671f8b52d1d9f60e55ccfce8bf1cd68b5e9b3c287edcfc8b1867e8ccc81325dbf0092a2dfb98b40cbcc7421bb61b8),
(0x70a4734a75478516e03a3c83ac8a7081ab1b2e10b3daa0dba8e3855a681def42aa2cbdbc26683b61fe11bd346e877bc9f018e8cf0b7c4b889cb94c8235bac6a803bc33f0998883c0f1646312ac1c83a518b6c31c3062346c38699e9aec5da6245a59877765a7aaef268393d9e56e25edf67cd450a929def369221be43ad6ffe22939484be61,0x743b70a9e6a6245a1d2bed969e9fee6edce619ea9191b2619a21666ad437ed93b081d4fa491cfd9e681130c4634b0bd1707d391fffeb3e492db5325e205aca0860525d01f978de22b7db3ccb5fd0ba01ed58b6437f0febe99a350a1bdec53cac0c2f4a5a3db4de7f427093f58ad831ab9a4c67b0144c013ffb2091616d4179726ffbfe16b3,0x31015e1c9cee0ac8f8106404ff2528270cac8a694e02ffce24d560820ab9f5ba9680468d5db75681c78386e93d3a61b7e75f15907e1d022d29125a31621549b17848a497d7b2c27d67509c03b24676da8c59883ac2fab132706de5512e1819ad7606bff677f5fcef6d1d697af2717834b031c2ffc5d4fc763112049f8717b7674d0348f5ab4),
(0x32b58a9ee80bf92f5e3d925cfd95b4b72c269da98c537348c9722b71e0df1f3d33e0e7a2cb947dad030ea097f7a4b690c58fd2a348eb9720e7e043fde1ea5bb2bef81e3215e32f6924fcbd7ec0baba7f1804901d2f10f4e610d4ce0e5d6b42beffbebc6753e6558cc6dfd0e71d6c833c56d9aaf1d1748ea2e9d633c2ad122d2f5898dd7adb0b11b79d,0x2cccff12a8d3f35a342f8dc40872622407bdcc929e23745417f150b91777190d0f428c14dd0f84a24125e5ec4b6302e172597e8c167fad753c315725656e24a50bf1eedc009ed1c079a7c3a43641162bf7e5720949cb6f6b3d1bfff124918cf50b511b8a2d480a38ccc0fd452f19eee4724c257e3fe3611de7ae44d245fb5b3f026a344b223ef4b3b8,0x23e4cb990b786c4ce6745d5de293d1d07c5830d4533b8c0a8703764f956f7e2478916175be3133c3ad6e61e55a6112cdbc338d3abddae7ee8fab20e911a5aab43be55eaf4f071833761c33f4d047032dbfad3ea59c4ecaa73831ff202831fc12a016fdf2ae8a0733957d1783fbfcedce4b7c015b6a4f92bb95ff909f778be0687d012fb46ad66e74c8),
(0x34de671de5ef11add7399136a9555e348b4ec502ecf5c2a208ec9825633696c929a4f2782a5bfbb23e649bc341cb66c947ae0a60802f1dd0bedde0f51b363ad013a1269247e216251d1c98483aa03999eba9d4830f595ee6ede9b2b4cb6a075c2ddc650d4a4e2006ffabf60423b4d666892b62003033441c61d34880911ba5ade2311d56c80033b477e857f9e1,0x251b50e9b95e16722793ea49a40d9757a95df73a2aed13edd008f62a5206b48bd68472fe613618a7dad10e544e894e0a668c6ef6315f14dec780aed3ab4b9389606c8cc8ea3ad578404341a092e078b10fb5c1680e0d885cfcf0199686a7ad45479e990b7895b9165d45c11a2237d767a399168ba5b2a7c4cf29f980d180b7ab08fd1b7009831a01c37f2c6e72,0x2231616141398b77ee852cbf680a3e8e5617bd6e3d9a587f3fdd1e33ec14cec63c77b3ce26957d8e94e18a57d5d167025ae715533ed2e16bd6e8189021b377124cc14e87a9ce8fb7848ee3d897e31e0782642056239a35bf6c29e9288393dcbfae79eeb0fa0fa57ba6e6934d73ebb9eff86e41c8dae59659b061f257a70cfb60f790fe8119793ab209033b26aa),
(0x602ecf77faa5f5c756ccb55a45451a66f56fb42e79a5533d7468821659d7060e4ef87f8af13624020aff63a9f54483dbc3c9144280c266a497d726ced542a6dd4e1ece75efd0cf9e2e99cf3182deaed2eeaee865b44036365d806da024d7fa3584ba59e04b4ae329b3a462daccbd3a4e0fbf789ec8055d548057934d63898b1155c8ac8195e26d654420668d5611d09ab,0x553c59c7602c0a308a657d1c398e500008920d2c8c9e09e76337f982df4243549a2a3eed3ad74a29c97d0c44e7a7fe336df476eed9e0cf5fede396a891e26e374ae23836874479eef02184c6c7d6ea7a04115b56bcd6d96b444636372bb162bc2a26f25c1a83869f7d3f98b958aa31d7bd75ff5c42119278f2892de9dfdc94c5ced17cbcbf71e3b8578da3c7f978e2b7b,0x15cfd0028bb657b4f9904c73b812533759abe956a403e23518dfe62d7660f27ac8dc4ce6824c0ae61e674a9009729c950b59ca560cfd294fd0e0f7cd6941dee606dbfa632bde29b1f257091e94f63014b63212c98f0bd1dee36b9a212eab04e89579562dfe36723698ca10f6082ccef8cf3c0dc7468ec31b9ed3b89fe6957fe6d0f9e733cde1014244a7432917a9278c0),
(0xd1829efba269b61ec28e7e6cfe809edb72919e5d370a12520e5bb012d3181bc9355d1303e4dcb44db2381eb60348caef791775613f2bd42878de0fa0cb3143ec714d232d8dcd99ea599f9776c9201131c8c755ef1853520c4510de586a1fa04d889e9bbece95d76b46f05e9808e7e23168fb7e54447f1d6352ef55e027e330197a3745463a41adc2f938f477ff90573fc7d1d7,0x18438478ab5fac0a250564211c7cf8ff09fc1d8505fc209d56ebbb0b2480291fe59849f6e9dd6979e3854a9791a9a4c00fd7e30ea33c0f0a4afb0b0a85e9773ddba26632185b39d1fe6804128a0a1766147fa36817c48a38bc2e815c781b718ae6f3d59ddbf89892c22a7adcc5beb560a99db63839b0abe1afaf084e0cb04efe71cb29c99b65f59a7235e697ffff9976497395,0xa4f3af26d8643c72d8ad018236c8ed8b60838c07686a321535adbe1e2a54d4338ebed290b0dbba02f2306eb6acf8cff814043b8ad96572232ec6d867cc9e8e2662655d353d9cb4044d40be6034d6dcdde1cc16a5b5d0561583c414ecd1ab3b833bc681c7b4b0382ce9d427f6cf9c1e395b601edc68fa2506b5baf1f09ba911f9f4cab7d9995470639fa21e189191a0fc19c566),
(0x22117d81ac011895afd1f84391ad1caee820f1176552615e4d9c7b7f426135230c934f12c4a55e0a1c25dc714fcc1082eb6fc92be5c3f4bca31617d48900fe3d09ed3197571d6eb824a9fffcf2ef9a84ade811009e934508383128a9868da134a8e20854ce357191562251d0eac68ae0280eb2e94cc2983da48b09223e836ebdb71f51280a2964794119133dc3018ab12a3dc34ee19f,0xef9f56de342aa57b674eb89628e586dce7b33cdfccc04b0b40ba7da2ca86385149df5422984ecf26d14fb83846b8e66e20e5b048710797aed72f2698dc51f5850de19ca31642d43fdfef01b3da52a6784706a3ce59ac0437c330397efb4cff95c83e5222288bd66993fad0da89ca8cc1c2cdb8b4dcd94d5cda7b3acfc6fd2db9670d66da7c135060f98e465b2a1cf8ec99b10d16045,0xecec0bdf2604b0a8f804db1d6d1b81e71902c30842dd6d606e252458dc64971455bb01177c3b1f056b89e60f4127f39f6958e564763a3ef81c930574e72684e7590667c93439025ca7a9c326c0dc476921fd0f303e6c3e869e4623378ddaaa9ad389de8b7f79622dad0088a4c0eb2758f738b568ff2ca355b9af6d8c819208defe3347f36b1ce12fcdded6a22877b19a9761866ef41),
(0x54154a522ef8b9810a2eb8dba5f570a397d5b38015d81ce37b0d6695d320c1e117bcbebfea79c293743e1aac6269bdbd5a9ac691d9654d12a5035a4313bdc53abe749b2dcca7da80372f5995bda20b4e2f9e25934347427489dfbf632a913152e7ca14fbad7055bd005be9f6d79c2bb51ed24f4861ab5fd45833df5761f2c1c52dbf4f25c8886359b7ed53ae14feccbf31f71c9c0d5d8b43b,0x1ee17f6126cc1595613d28807ad358963ef197e99e3b064430860b32d052bc638c2c4d4623f3c4ffb719a61dedfc134eeeef4788d38cb2081a07bedbe575b33df8fe6c01c36ca6951cfca653e3a3fa2619b9d29a42ec90de22529f301f8bc1ff25f2da49182d675c79da4fff0e60f78f56e7080aae981f7e62d209dbbeb055cb03eaf0efea298c4b6c6db28b12b05bfcfd728e1560e674aaa,0x516d41b14b38c7ae868a7f6b1b7268c4cd0d04255203cc6e8c284c13ef62d9c66c5f22abc24ce878da2e8b4a2fbf4a26166916de6f6db5be3b3243b44426e132ce18ba71033bbe313a2663c4b26e291386a4195e65650f4c62fefb555e8ee5c004085acc15fc6d615b6834252ab424047bb006e11efb51bfcb9f36d05a65a8644fd40306efed3b4854c94ee5fe418193dd8328abeb9e92cd6),
(0x1989775275c40a56f0d7b0a4b5a74af5af5d274426a262c6169f51e800df32e21cf592eec9767ad8488ddc99dae39d60424481cecbc68428699dc4a9df3ee2a69757ea2128e7fa9c70c2a1753ab50e0d5d49f95bad357269b507ded81f66bb92b94a99b8874b218c59b61f9268f2a15b886256ef50d2f35d97822ff7402767c3d6c8a4fdc9f2abd9a6e4eec47e86ce7133c1b92e0c46b79fc6f9,0xb9544c7a6f32a0a93b0aa63a1789d4c85ec45e8ee8674da7a6263130a769cebc2ca88fb79d8b8322ad94b62ee02a729bf41db0408205f594d19a602fc306ebc31522fbdd7fc5ff681f687ea64ed7fac2a7bcf1dd84ea48f2a0572718b6b4e65906795156481259dbb5341b1376ae78c7ca4a3804216727c98a8391e8384bffe41fd94bb4dda16acea8333d576eb739d512ec17b4689edc21c9c,0xe76987d7fda023972a6a7f1b0d769fd1b673f95322cf5a23e9b21d9f5f94b249fafa1e741c1387c9207b06b0ddb979daac55f18a2000ab41c1c6d011691f3d8ded823a0ce3a42ceba288c91d5b31ffedcb7d4dfb69ba46f6c6409338deb705f305d4662edc54e3d3fff944955000c6b0803488991d030733e545eb08acc5c690cd3de2d04c0db135cada91e33c1bf7fc75451319495b8df9230),
(0x8199523dcb07d53918639dc4e4a1f0bab6e68fb62cd139a5a9eeaa7b97ecb90ae357869d3509f78e80b570fa0e8a023cf24e0b84aac685d1d77f5a7ed7a5f3ddd12f798228c8c826cd80bdc41ee0a9a8289d7e0991fb2d0a9f50b5319b91a882bc4d7bb5dddaea8aa7eb3176a7cebd0f3f75d04b4b40c7c83400ae6d177a579428b3ae88d41bae2865d30864f0d2a6b671392e0e7a197213e58b3b35,0x479a30e4784bc6e2d5e24eb2c1263357f8567aa3b503f87bc0472ecc32132a1caa277f17e186402d38a7a1c9b0bb19184b27c963cb5f580a42fadf3a3713dd71dc014f3ffdd51219bdeba6dff328f07aaee9617672585b90014ff1cc60496eb824a0e155ec6704354f4ade359dd81054fa17e6147397c9e3f7bd624acabce1e51da0b66da703730b4f27054a180785cdb52e343ace7c37506e264bd7,0x70338f8c197a6475eeb1cfd5bd20f71591840faee721aff04ecd94028d5874f37edaaf44708c7c9efbc883c20bc86a0f98457bad13e5d9e33988e39b08c26070b32e7dcbf2dfcbd9c2736e11effd07502ea751bad09741ced0805fa82f0dbeadd36da5d13394029093e9afec21b15d464e5a821b2396cbfca75ff2ab8a2f19cd9526e073df785992a80869e84ef8eedcb1139f6348e48211ee5ea485),
(0x222283ad2cef94a7bcbdef97d858bdfa2e0363c58d8cb91481f756c03d0f700345e0159e7acbf35bf44a7c74918d52a754a7555857019af842f6e142beed5f95a6de4c0a9b39f362c97585f15600a4682a531769a5b4a20d130df4cf29c49f96e7d41ea56133d12a8db0b65725bcba30ac948fbbcea6144d08ff7001609a44330ee17cc609958bef4d684d12bae234c0ea18f64de32e831f8d2c54e1461ad955,0xceec6a64eecc15d0ca7fa59b35ea208e68f4217f8784ab6461573beeea9170af29e851ad4432d4b73c467167c4aac6882935f1768bc7818515a6f1e26ef9122ce6d398cb25a70f8007a74fdce8b587b244fd14ee2bac36050a163ed65fa0d034281c010d0707d682ffaaee6955c58a87783f3925b86744ddef239d9fdf206dcbc1469641d3678d56a3bd2a7ebaa6f316192ee05dd54061b4562dff92d99ea5f,0xe95e0c7a79215273fecfab5e1dea4969a0bf1355ae50832d03a9c36a73823bc46f31ae3bf734edde91ea250364418dbc334292082d07609a1ca24c7b0fb3d9c09090427dfc7692f8104a847af4d2a9e11129a83baa488a08101d7cf9441f1cd5e45dabad0ddde2bae666d2bdeaf878f1fd700a53de0b92bd03b68cce8a92633cb4b81f99b5a413d4547379c7c430efc14a025adee7cefd74023706bd2021feb),
(0x73b47dd6411118239204d0e2f396cdf4c577fd70e28dc05b438a244e1ef913ef181a5147f0bcd226f14f7b5c205ec8eab132338a30ebb10b04fc560dfead1cbf84600240f3a9aebe1a601cc4cb44ad4815cb2a5b183f8db1ff99b8b45fd2d9f16e792bf89379366a3087dad18856e016a2876a3440b901800ca711a556d7a556f9b85ab8617712790d02dfa65bb4de624efc07e303ffd512988e19917e05719e67b,0x2fe277c0ecc2f5f2ad754fd0ac830475f6f594b56e4c638725ddf2bb45ff7f58f775c38b0c72e5d3610a1ec00f4913cc7f61762114f8279e4b0944769782d46bc04d06e126a6f66a47e31947c93141be16f5a62d7bc2a582ad6c004abd6c4879f674cd7bdea95485bc06703df33ab75c3dd6df6c360f4b97db37067031cb96fb452d5811d3edfe0e0a0355119601374581a95a97f72c3c8946432583f05863ec729,0x30f07c409af69a11f5d133cf9c5b99d67a4f7ecd61c88dcb0d50e526a679fd706bd88c9a8ad7a62ffdfa1a29e1c613702214ada8b7702b47a641a19f6028485b168e97a7974ce671bae4c2170edb0622133ad635630e7c96f4f45d480a2e8afdca47b5e959257d6d278bb0701d77ad55d7cb5edc18d1433991b4525e2c4ec2d131f7e88bb3f9c25108c6ca5bbf0a3020043a67dd25d491b20f25985b56938aae7e9),
(0x104561b2212667650088ad5fea4134f66bc4dfa3dfdbef0cd57f6d1afc5b06cd9f63b36e1dda8d8d79ef2d58f48d544100eb0f3f6ee124e58cb37c19f7d0580aee9d80512243dc92bbb5840bac95a85e230062b2761403411919a442d93b991f850e89294daf3eeeb4b09dca8dc98636a9adf0eeaf739ede912588f2f0068960c52f57b4905d06719462586890fad234af7a64e34bd4931efc436449ed273857a5b0f,0x532c37f5b8aa2a44907c8692b13ddda8c505bc12bd35db946c43bac7398550bd456ee0752d32770089be0bd64d25bb7b20eb8bcacd10f9841b7749f8f8520a2adf03d412f1039d407dfc8d86850151ba293d52ca9217e88e612b979084d6e8fd0543dbb5f1b1f3ff18cdd75e7914f2403280945481a31ccf907b5659fc5e1d8093d3fa3d9905fbb52b87fb9aeee0203692d736c8105f6afc6e058b5cf3d61d39971,0xdab5fe419a261607ec1f56f7b19151a4c5a00157331a6d0cb4265b52b360a03efac04d1c2816f2cb21b641c3adf887a3180ea7426e0b1d4a49719c8c86a9266be6ca7ee85f31dcd7e0178fe5c4731d84054bd56652fb799180bec249227af26f81f6ff194a57fdf9ac628603926c3e265782637fe180878a07048072472e0f51bb6bfe747aebc40947cab5d3d599870ab4cdb1491b5b0be0a055df2fe0f8fdd9b8d4),
(0x71e5abdee80cd3c303bcbd9f67c872bcf2621d7b1f038959d67bfbbce67d2f9f5bb9e802d0f9dede558a3d6eafdd4dc7066d6abc08280246d8e864b5c6b2684c864e8237efdb080321f69c51b8179a92f4c30b63091225ea645ee7e010949c258f86365805b2e610898225c8358dcee8d2152ee234836cce3f7ad8a1fe44c9ccfbd5b905d372eee5b0f710bbcb5d5dbee1e7bbe0db97bad5df3382bb4e880c72a4c19,0x4b4e022857460230294600ef8ac084eb2c14a17236a734142140fa14bcf629e6e530873a3215ec54fe85449f7076ad56e6aa3e2fe817e906aefbf74cadc9b9b325307495f5eb8bbb7da5cdca6cb52cb66d07598eaec5132f3318157d0b972b1f1fe70e3ab21c27d817bbce96fd4d8dabe6f9589ed90dcc05bb135ad30e1260df13424753d96fae98bc8ea2d1d0a45ae767b4dbc6a6bac04150e8b6ad7da8d86d2576e,0x30a29cfd7ae5951a88b2c00f4cabfaa12ece746fe252b794d4f04a11ea541698c83ea5fbc2789521ca1926dad6890cf5b91d5cb7462e87e2809b3cfdf0c889f9706d7bf87676209eead0945df420d014a9945c163b51281b22b4623df3ed379b4b4fac1ce4dd9c2a20568c56a02bd18f02875158dd7945147f3ec290074be61551995a6aa215e711ad36bddf73c1d6c72bc63d5f26b96e17e5dd9e6c3b22349abf00f),
(0x38b89ce94632ba2dc058273cb1c518fe9daf15c1059dc2bd53ee3a4b5a330a0a0f7a6a08b585210dc14153eca0543e5acc8b79ee6d1d6b16e402fb415e22fc21394601fa6aa1f15b9d0b5029ad351b84381941db862562cd4efcff42a777b36da796150062faa125fe9cdf893660063fff5f7b4b01b84d2cfaa800b3653475a4c441a26144e1342465e14f901eddd1e0f5dfe7f89619886460857904591b2254bd369cfcbbcc03e6ef,0x382d1a38a21cf32763cc6d984f15aef9beca9052975ed11e1c78c79de892281c9cbde183294eea5fc3802db7eb1207d4f40aacb80fe9b5a5ed0c16ae19a518a74ef155f35e519fc19f619ab73c096b27f63a12630961b8c07d2402f408d3af9272a2c63242ccbee6729f94b1d0168fe29ba20ac05851afa828e647ab4d4ef81df4fb39207c0e9f8cc99e081cde31360fa1cf04be3de81afdffe4f8caaad9c08660b3238b11e9e11418,0x257e038da0f3794cef0bb92d1599ce89e96881eccfbfb5c172be90049cc78a3ead5cbbab67fbcfa5dfe3c0315bea560ad9bcc72f438a998d7059186078029997618825b2f1f4a98c4ac37196769304868da722bd263239d89c833ef43d04b1474d5e47fa7ca7e472e9b6ffe5db6dc5108f69b089aef34e435c605516eb797e251a390e2e1f91652ca9039b29adbceef2bcdf41bd4c21bdbe81c1fc06f618245da7779c4940cea2d7de),
(0x23736211cbdfb45c98371885ef1b2f9f228d6d98a38299b65474e46f185fe64649ac8245717334a898c8d473e434a6f8bfd72c35043262ee4e81dd08dad5dd94c3cbc13c82a536d94227121a0c413132a30fc92935631914052b604ce55022a6b09ec1495d7580129c9f7e6aab4ee984d2355adf17efc2480957e861a9a25a1df9fd89e25c028a430eda44613950ef42d8b86e8c371f1854c7aa07a7cd6c264f3db790abe24031a4327,0x1e965e396c98eb4e10dc2f5a13ce68bf73840107a9b01eb7b8ec8b4886fc1798788ee92bb2779d670f5c8060618d606ad9a23e8dbcdbb6630ab0b2bbf890a2ff983e4c3e8575e4f6da2b7291912e330d8b53889a67205a14e60d38a965a1261f50385fea86c71363327c15adbad14921dfffde9127e23dde14a542c117e337193a04b441f41a06459a18be19e415fd44906b826d0cfcc125460d59c233a08d07551d4e891d5fcca4b18,0x1b9c2c4137a750dba9679b3564e82f9f8af22b4badc5757155cb9f4f279d2dd3fa05f6cf0efc42a616504cb7f2fba11ba4feb7398e7929e9c63c88835790ada534528be9ebd1ffece0cae0933b8f3ef249ac0ba19e476265cb0254d444e810568eb9b45a00b12f76f38f92975049830ae3aa0bdfb3fd2e3240f27d69123198a29738a795f9694f73af57e25a8e3ddfcdd93704af338ecb29e8eaa300d94d1cd564dde5726a20348bba8),
(0xff37ab061ebb7f769bd4a58c3860b7d6a5c02c01e125389ba205888bcc7a66cc0464edd9efc06419c3edd17e53e70e10cd1a1341ad36be399f30ea46bf71aa35fd93e026a08b69de173f47518639552f8beaa533abd0d716109f517ef1f41483ac9220a6b59f5e875d7d311e435a1c9e9141b431f773b66b5dea17f45282467b2511a6cfdaaad03efd210deb4b8ab903c72a229ad6ce3e124e2c4a0f4e35ae77d0ac5640f52fe2c2d926b,0xb172e860f253340e8aeae6a023eba5522e26d3c73a1b3032f4cf564358223a0bd087ce9b0033d29a57574cba6d4b73af1a0d9e59840123ceecc7b9ae231a8a4ee51b3832a6640da9430b9642a282fce58767e192b965e8f472eec2bbd29703e3bc6150bd67bc7ccabca5911413d784f46e365afe7501f669469601ec23648b80c34a18678f3299b50734e0ce8f87b505f1731a48b026a0fc469e106532767bf7071fd3451ca0b31cfb2d,0x43fe12918317bbd060306787f190cb49ab4645a0ecedfa7f907025b626329c960da29bd9c057e8b71fca7d3341232b4c90479f741287a994df1b15a66203dd757cc9e21214e98089c62942bfa520b1b2c276c1b0792b2238353b6dccf8280c7e05c89ad74010ba81f31f3a036cb7ee462f748b32877741794d1bff8aa0ed91525f80a549a2bad1d4da96110e08e71348930b1f5e3de83427eb1599b4b09cdfac8ad31845f7e27fa92be8),
(0xf78822d19b619e54661cf755cdf5e00df7ce2a5bd22b72c415ff1a1f7c5f4aecb75d2b44dcdb01d23a2ef0f204bb7955fe6204b0c86d69ad0464d798836e108d45269f008c7430ca0b2cd1d468e3ef67833bab3d27943ee4cef7c8a8c8d505f8012d7b523fdfa3a2965c880826a55c46f5263451982cac2e015a86997ce77d32c55839a1c1167745e8120b66125eebbf7b26569cf36f7aa436e511745c730ec817ccc540ac414968e86d3881878a70b72d,0xa0dccd738c577b43c17635afe42f45cd96bce46fb022da4900e5a75ca69bf43fc942a9200273e5d7a4874c33967bd4dc13e626a47e1af63fbc03cd6983368b84ed5055c667114fbfd6b8f51fc9978dcd986a1f8f3241a664b78454ae433b94d26388ddfbda5035c57ab01f9938642d8183392ac92c8da515fe2c756ed7134c7b2cc85ff486287483022943087670762d8d9ea50e3c4816d05b88105cfb8ae53fea639c9bf93495199e5f35bbdce75123c,0x6cada39d2abc622bc5ca28c57027f3e367c7984abee00da365c6181a8279ae9c15ed4dfd19702836392dd7cd75c744de3f3cc2c7f107d071979b4266b5f1064862316837c8ed606cc7c6de8633182855ea2fa0a6bbfcfcf1e30300c2ac4ca5d1e3439e9a5731cae535b213f292a08421f03d29d4c390a9d1e6284dc31f7f4a3612a9676de537e0dc1d2cd24a455f74601ef2a3196193cf9f312e626c0ed93e64587d3ab0231b81dd9bbb07bcde39448693),
(0x41c0293fad45ee0e6b1fb1b2cab54f83b5d2c34063d38a7c15d7c2f05d094fe6e0b4bf7e4aaa2c7bd77478004941cc3ad792093ef53d1011f52ac94482e93c65865e423c254edcf5aaf7e7bc6bdc8b977edbd97c3e8360b4c7044cbf78239fe10f1b8cccc8ec524c59517c88ba12f209cc10db4d525b1a83642fb27958e53d879b1c82c0a4308e493633575a4178faa2da2f816a0e4546359070af4e48c2f9af529216211ca30bbdb7a50cca81984d9b8181,0x73795b78fecabc2f7bb03b86b1df925cc0b06b4a35ca80361530a7286ba0bff070cde3c3d9d70a05144969c27b6d78c91ac085d432923d5f46dc3b1640f352204ba0ab764b67427abd38c19af5720742860776a9d690fa363f4c33ffb56f2954a4566b7b8a40b504e8703927564b1f041dc4ffbb545346b499a13a6d5a4a33e16221d62c7be09e004d87fdae2aa8e2a78bec3cc63dfd0babc27543099fd0f24c836aba0c86b7ed030018931700a3d031976,0x18698b9898f1dc77fa7473b6a462110572e604bf3f34345b8ec1a9d48a38f396d887d2392058cb66bde32d285ac4e52b82fbffb9a2104855ca4586155d3844f22f03f406cb5f56ae39c234b79100c7219c8833840d1e81f79200192c2259f8fec8ab75cfe5327d9852fbe66fcf281c6988c169b10b7cd75e9816c47b2099aca72a84027cc15df1189095507752b0d9859747a98f2d2708e82ddb88f26e44d8c60d1b4e7d1bb4b1688b32a8d2943070e46192),
(0x4e631add1f6fc0df1603b4ce568d188816be41114d9304174f5d6eb22576b84f50afd454ccfd3190f37ca5095d560ebe3d9ca5005c08589edcb04e9b6aef16264c6973486afd6d4a6cdfd538a0fa5a36703813a0509a0a047d4cb22ae7a27e35580e9cede45024d99be499bbc9f26ad3dce48ba3193a6a7f6e1f9a5d5fb110765e0892887c88946e00eae45024fc747492a0a3950382fc1f75d8eef3b25fb335e432d5b3a768ff0cc5000575c19962ba010478bfd,0x206dff5fe9a2132efac0e407ccb4f15298adbc1d8450f96bde84ab2c134327d256ede7439f38211a8058bc644f8adee4c049311abcf11de740b5f7c76f1abdb077555841f19cbf7f69a093b06e04b283417a39c18c7132447c0350923eda25466239e259a5b9bb96ae76704e0310ade5b2450ac0676c72092de6577839b5d6bda527b506ecd664abb69d79a15a5c63ecd8746481f84d93fd78036e754d373792c393cfb891d8079a3358273369f7060b8b924cf83,0x3625df1d9dc40be123ea4175322629e00b9ccf9a8200c145133e631e3b1895b99ddb89183be6a2b1a0ba022ee70afdc3389b7b79b04daf069160bbdd02ec1679890edb28c754e4076a197afb049396e60b426ecfdc47ba86208d154444e4155719901d16804b849e3a9feba438ec8f34ddc07761b56f5ee5ba81eac4e5b28896f1f5a798ae79f1ebe43b66f696489209c3ee416b4c13dcd84412319b796a4d057cf604e3855dd5c1cffcf57a0cfd90f1516cb35e2),
(0xbd00e1b0553004235edac297b32d320f941ef372e591d3f2851de36b65079ef9bcabf0c1992da5c6713b618414150ae97519cdce30b1e1089d72b5bb910b11fedf899f0f747f479b6376d7bd2e92159450054f2063dd139d8c56038b93ea5ab6caa48debc4227d6e5960855328d14145015337a9125f5d04b524819877656831870bca8d01804ffed8877ce68171b8993159096fd6dcf1fbf5098fb6b6e8f90ea98133df94ed00e49668855384abd41593491815e7828bebd5,0x60c694de5b23b19be5122798ca30691b46d07eaf1a960e281b21f9fb650cf47523e1cf34dae384d4acf99009efea3c6f0cab5132ddecc8d4acc0eb1cd4815c81287ba2405978c88b75d063ebc32679549b34274586f864fa652afc8170a9f2e49ebdd9b4c10af13828d0874a28bd57916a9cd5541b67c90c54a1cb0275c47f11bc03d8c49264d5c2b7bf57080a664b3dc97bbaca2145bf4cdb19ce3957037fcb8e293c89207d3ad9ad8c1dfc3c7946ae9e07b18a801e642f86,0x96343bc6696e1c010c4ffaf5f41b5f702af92b9741c383f0c60f47b95cf8059729bbd51f6daf1847c1339f6763d544cb262b549c63a3a0f8d5fbdc29a5e1b0589781734c101148f95b9dd9b29005e7ce549d3145e265127f2d56c01274276f15476ebbbe6a7873f5066b6859628af1d02a1ac9482053cd6c3707f22c7e3db28b4c54f33b3f70280bcc4169feb07d1f399e9fe9a7b938ab2bbc49463fcca9c2b06c2e44947d02f0269c145a0bd09aca98969344ad71dee1e4f8),
(0x8f398f864e05e35ac7acb92ed1e4b32c0328164ea4cc2a430af4deaa8d6eaeedd283b170ccf231dbe925560d04f1d4255a5f5e4f8c31837db5c4018c13510a128a67fb3b47b14584d5f6fa4b19aeee7f44458dee94fcf311c6ecdc2ec0c2568aa9c1c7710e32df912c6dce9cbb85bd8e61002fe39bf9fbfe298e1f7d7e422f15e4ac6cd6525f0f34b60a8b2e688245ed01038c982d9e829a646649762649002bbc6619e023702cbeb53f18ed387c6c342611eac07155e84b576300d,0x1ecb263bfd9c28e432deaa7af10f3561e681f1c8a267223bb62a5bb68aca47b321cca68edbaeec4aff20ddab34b012235eaca70e4bc3dc27c20fb5a3f72882a5542c663af85482be2408935a17907e48c6f61d4816879ee839c9a567e3fec588a1b779fe84930958adba160a936ac4d6f9a55ecb67025916421e2bb67c4a4e62c8c1a34b809aa89bdbf91035b260bc846b338921fef7ffc083cd141ae6d47077d4cce45570e5267b238162420c84af30908deaac4992db1b28d6895,0x612a3e2486ee41eb5328623b9b8595d249c94f2f0a11b08dc1e2ab3ffdccd30533f358bccf12bd2127963c3ea1715bd3d08b74d5b5a4f8a75ff5588fded71009fcd27b4cbbbe9aa08a96fff683c5a2bb721b263a010ddc2c87f9a85d39b6fecad897416df4b62c9cca52f075bcd0a1b1f6f1c2017bf4bc3cc06f5a87c5926fbf28d293229a9248098a1ef0789798360eb91486590a2ac119bcdf8f9b120cf23b62e383f89629772657424177dcf9eb98b619add0d5b580c43c78519),
(0x1b883a9cfb4395c2555e2de1060d0c8937e356b9c221d727bf3d2e459d0c04d46b759cbe050596a19c035358a4b1549de62d512b1e9d0c9ccc4edba4233e9605ac671905573a0db316f968012bc1e68caae9b6d69ad7d7e1acd34c1b64c1db7d2db81856a5fdcc39e27c9e4ba8a6e9f00ca2e740975d35bd0e75647eab125f61505c64eb6245c68e767dbc8106954c970b825ee120584b86175283589ef5e9cff63374fa8db06cd1402883bda9af597cbb25021b60c880e9a3845f871a5,0x1079a3545da45f24467c7bc3f02488ef40eac7cb2b166f32f058c4ef667568b100c237fc427f7e2fb4d33769729125696a421543c07eba4708aa97456557a16727296e62c826aef927f383d2252b185d4821fe2ddef2f25c1cb5d2eaf07f568615a3786c0a56eb13224d42807ab22481fa2744f06fa93b3c7b84641a5549362a0ae6a2b6b7744f31d0f0332382ef2a6e40888d27edc2bab12baf7a6df8ac2f115161488dda78ddac13bacdccf491f3fc5c41625de44937a74a0dffb526a,0x85bfe9fccc39906e6f498eefcaa6ed1da21833c397fdb7ebb7860ef4ea8355f88e779ffe637e3900bbc90f88e10e9f3642fcf1f2bdfb199fc945de1ef39ada4f7fee798f72ff76f945cb73322e6ce51c2ae68d01e1cf8cf5b03cafcdee897b447060ecf3177ca7716f7cc9e25d7868edd4e09e1a7ee7b726477dff514387c6b3a616588ada2acd60a143e40c4030d3c788d7c0f3e6744cdad6324433a529c679196af614fe767e2452d2d90ad9170a2dd11c20b24319ee57338add64a6),
(0x18f1e97c1bf191d65d485d7a259553b8b791f74db3a238245cde790a9d76ee31dbbb641e91bf41b8b76594f54b83d99220fa5401c06d03f4b1fa0beb521984bfb9d0c7d516b0ad8a4415970dffef6575973c4d732ac6a371009ec0ce4299ca7afc1c89310358be087aaaf5b6f82a00041423e6560e9a48ec11cddb2faeb35ba7a56f25c06e859dcfca3a4a52919b07cf98c185bc4b247fc7b07e7e735b2bdd024238eb1d35cade196f937a28120738548f3b2015fb12bb9908ddf20026fb77769b9,0x1483f52ea5bfc4a7082bf62e08c1f3d50e7194b7893165c7195bf1bc36c6e33eb7cc86ae4d2298bcb3a7f170b45c22979b0c845233f3f6543cf68e612358ff934e14136f1067c087e9ac3394780fc82e269dce2e36cfa5bff5e98768d27a874116eca382c3b3d6600ea7c8af24c9f79a4fb95616ff5b232b31daf1027533a5348c6d864364964592e883bcf7dff2901cb76c15346daf989afbb7e4098519b5610d71626181b07769cab94156c738989b2d78ddde696c5086468afacd3e421fb91de,0xb2dc399034b0c414ce84d47e435d8d5f0a67d6b2c2e58a22e4b2110a0d364cc69ec95c0aafd2e96c2c28b74c800ac4f24b8aa92d41713805fd79e38e07342bcb6573fb9cf32e16e88ddc2ee8894772e2a7078683a694976d5b19e55bb8334f2d420522693be3320830c1b40df20cd835974d417d96184103b70eb20492c5d8466bf031d0f7cc7027dc5e1557724b365c5e1e092fd11066d1d3d9d29358c7f529cea608945704986a6b9f53b5c171a8f8972cd19764b2bb62efd1eb34d4dc587204),
(0x13707107d344ad94dee4170672c65ce385c4e0b82082661f2989c1d5052b96e2183d70d3233b19e538c5c04ed2291e3664d1e105c7e45a9df1a85ab4342383cbf372dcf4ebe00ced19849dabec8c0bf9edb065be675088933dc8eaa41a94b66bff5a52663c270fce048e166532585e424652b0bcbd43c880f18098198dae8fe836c600e8350ad90b68d0c676ebf7e90b41e1f3640a511a11ec73430fd8f08be8b761c7800d20f86dde0f92c1d73ad3a1141ad2036df9ca23284a4ac44cd7db992d21a15c15d4f5,0x37f8d556bb0cc96c243439dbf16a13921bcd6adfb25efea98f9a5ff33eba245f7889220c274e649f255799a6355fd89feeafa030cd415c833d4e723085cf0a8264457a89bebf3c8a1ba7514be621ac4041c56374f8e04051bc8ba2cbaf3c80d8ffbceee2c32e2c66fc48410a4268e1d6be65788b79c41a0b530a953a9474735c29ae570fb201ff8a32af25314fcc4e6add441b9c9c558f944966b8961ecb6f034cd58f44bd07f6801802c99af43f8298b2149e4b48f6705ebbcdca06bdfee6c6e9042fe3aa5d2,0x7b6f699700e49727979e3a7676787902ccd5e6b3ac7b246bc78b118147c8a94c14a6472a61abe3d2ad8c945473a17c6b7ffe7094cd39de63fcbe5410fac3b955d89df3bc60121c6fa2d063d94dbc91e9753606cc633b36b827222888020aa33a2d40c570e6c2e853673b32ee1e1ba645f2bac9a296407260b2ac070d46005c9d38286ccf8160e0c5453118a1cc86fd8c9599fa694f9133a6d768d2bc8f32a1bda986f7f0d0e6f5d1919c72a34489797244efa40484171cd43676b11fc3eb8a58e61e7394dd0b4),
(0x1730f7bf1176ca870526d17855c1d03263e5af5a7abc9c97ecd19516f4a92ace685ea8c49e3598da00f74346e8c878f9820976e1164dc6cbe4bfbc05f78edaa247c2d1884df410998271e55e4e5c378ddae979e9811c1c58f1b1e69878f66428bf6efcc3bcace8bc2ba7594529c77900b004f9c91adf71c7add9693b612b776663357faf20ba47ecc17177140bb054de8367bf2a5b9bcbf4552c785c29d9ba5689db5d4a4bdd0342ad5b074b7d7d72bfc693cbdcfb1db38862a6efb85d09a1604f77ce6f7a0c57afd73c9f,0x6f54145117bfc393b9fd8f966449cef1472456283ae6f43a82960567749d42cc2aab7b56f5e42b4276b2e5036d58fdf89772d6c6862eb229e98b0467b1735eaeb90dd8733fa55e76ca234bec05375033ef6ee06f013e510017147383dd15f59d7b9c8abe3906faa5b626df0152a61a59a70a51d6d72f310ccc0e71e6175db45504432dfa0faa188082d5abf011b66eebdf6301d3c8c8aad6854b043d87f1a099e12078245902321e2864f596bf693113cc9cbcee718bdeca406398927f9ef76e5d9ff8b6c238604a7b777,0x161436f92fcf293837630f227e4d0dbfb1439a51a2248da32c0f486adc958f9318870fa9fbe2d06d2b8d281a660d09e004af27a05f48608ce0e680812cfab2dcc3857b68b22f8fc5e1011b6375ed183e9549cb225130f3a664ccc9b9400c2fcc9ed59e0eaac4efa1ff2352bb9d1a164bc2e7ca017390e12c25a6e2ed518e4ec95a2df4d8877c039d09cc8bed10006dbf3ea40a6aa0c2033c1a90a33cb34c534c75f62962e4ceb9831e94cf408c223f144b4caafd6a7c6a3b843a4684bb3e43759ec027bdca9b3aa9ad0adf),
(0x47b4d11691b5e7a5d412fa210efac1d25bc8a4789cbcd9bcc36157e0e6332dc8d574eec6be1ea349205a53cb236f8bafac31d9b20983fd267219a3552f40eda460b22f9bd63ad182e99e03926c2a0f893e91d927a98c72335721b1d5a39b0cfe94df141d68100184c335ba622806f9eb864c46ac475ff1666becb9b168ff09c8814870b64840c414b0f1426e4b9d72f509fe77961c36abf23e5426acc644e813a51e284f55afe19f575fabbe1071df6fa1444af2de27841fc879d89dc4145d6a5fb3237008ab09e0ea861c41fa07bc7f977,0xe49fd3312bc1672dbe9837f2cfc80a7d70210a366739fc5175205343ad471357911b7ae5c907ca09becc5e86431f7842bbc446e7fb3c52bf7741be440e98c5f42a46027838fe88a27f7509c3a4726f5762a5ad053489c060fcecea77473ae17d0f2ba76c2df90a96811c9b9cdf06daae51baf8371f40c834cccadc5a1e039f189b3e0ad7e3ebda3391fe3d73342f9f096c0df748ea491e4ace2d2854bc606601d48bfcd153abe0fe6ef43f7b3e6bae451236f38e6f062e2ee5cf476eb202a94b5e01688c6875340b3c87756086aeaaae9,0x46ffeab6c464aa81845589da6e7c216b0476b5d0c6ee2cf2b70dbf17fcf14f9fdb1930b4c34893c64c80cd26a673c92b73cc7244086c606b9c7aaca414bd01c1cf91d8e08a25698f661a7794575545414823a9614bb32f0f8349daa1c8d81f39903ccb5436750cf9966a25f4a2cddfe49ee0bf202ea5546f5f64f2e150678cd2e50abcb7f48a51ddcce85d5c03112e42da1465bc21b03ed0e75aa6620e6a5885784d7a0ca94e3bb704ccdc7df9f20b42b6a751c77545c8baf8096bedbca71b5ef6e4618172116687417acbcdf83bda7f256),
(0x160320cd675645eea823c611b8f4831fd3ce810e894ca3c159f585634dc8e87383eaf4e7d3c5d9eb7ea97a998583a243e78f540a79db005bc4fcce8294ddc7f0e9ebe8427a4cd3e7b992cefd7ac5be68b8e65813684b3e4ddcff69313e66393b38db082aa52766111c72533e0ef9589277dc20c1dba514c0d871d693e4e1f5e79df36fbc26823679e330f79f455b653bae2027120e5be20ffb74df96d8018988dcd71cba125f7c1575e60d3c76a7b39873b001acec6ebb32982335fcdbaf90d21b6c6094d93004217e8258191d2ff0c726878536a7d2a6cd,0xf6955f4e793fc7ff7317b94928b8f24cd7e015d141dac5fbd5d7b0c40e471a1e48c3bb392d084b09050f422c0ae383fb26abdd47b0310bb71fa403a657fd4e7b0e07ed19d05d130371bb14d55f6d22c846883db93af63f4bea5286bb68a8ca127b979c8c93c3cefcf477147be622fbbbd263d2e1c70fcc9c227624ffa9b8de3b314300cf6466f12b9211d8599cee24b638feca90b7bc35f8fd1395be1cc43bd392f52d58e5770e2e39bb046c781b3a5e2e38a0974f97a6a7a0b227d91287db822c4246cf44abffd82ead333c363ac0421ba7e4ffdffb607,0xbb6f1b7c588a78bed0cd0af834f32a194aa498aa2d1cd89ffcad9a7821d5ab2d3dd6de841973ef44701f7ef1af2f8b9a7cdc22ece6458bbc98205b33976d53652c87f88019a3d46345613f6f26df284eefeef8e0f6824fa30c3ced1d19df983211276ac570d024d891e476e04f13e9f302266628ef6f653060aab3c6796cee07f2d914e6a0968aa2e19d8549bdd2936de9540521e87240319aa868a25463c08a6df94b1e36120d2daa88e6e5610e546f83ead59fb8ec12a608d5222a233a439be7f03fd6a5a2f3183a29c10eea1efbdb27787bd67320f62),
(0x580c83359d5917baa08f1846e3d20c7f4f3a043a25328f0567d6158d3723a1ce0fabd39f4f1767adfaa5ea66160e890f9e3d5029e76c016f13f33a0a53771fc3a7afa109e9334f9ee64b3bf5eb16f9a2e399604da12cf93773fda4c4f998e4ece36c20aa949d984471c94cf803985020acf43d785f72b005035089029a44b33db3d9b20bea74f731dc90c140d0a44273f2dfab9346f239d5972acdf689cb9fcd952ec9b57309e2f9cbf37bc0edf72be25421d0241f2f472aa8a53785f0f6199cc403b7cca5f70451d6b971cc784ef141afa28aa7c75880039,0x22e29977f6cab0c4f1bda7ac35b15de69557256776bf7a534a7f62853a82f1ddc232d451799582b348d8aabeec0837cc4f2365fafc84670c9ae51e0aff4b440605db2f378a76aabad37c4dd93d4180c12acfa05b2c110a268600062075900a98c7323dec07189384af98f9ef6e297d547728a52a9a6d65e90b7c94a0779f2e7ccfa2380922d5bcbc58993a33c979673e464c2bf315370ae5229049aee719c01c7e11d556814e65ac6dc3f14aead8fd47836730dec203edd095411a16db61a9aa7b15036a6811d7e5090af9832154e6667a17b36383da6da84,0x573422ef8154cfde0aa480693714ee8519d8a7905cf39d2d32fcf2a5e92bfcc4acfaffb37e84b8e6dec4393a07601c2155746fab3c491c91baa60e8e7fe40c7bfea745ddc46b6fafd121c3faa5455480697b02e8c8afc267ce47b127861015db36bd5843611191ad06eff2b425114943549f8f9cf9dea0588a8073dfe6c7de3aa7d1691308d5b7c68a285c7c9c7fd7149927b1040b96c4625402b97aeaaf5d65fc6ffe193ccd1e48dfb4b0d0a1fa1cc0957b9fa48354fab8662a2127f4a7d9e8b65aec642d173b66890a6d7a8616db73c90200de959c2c207),
(0x164f239aac9f1bd824406199ae272f749db5e6242f7ec066d1a02933e8b1823632ce7c3d844d211fffdadbd4dfa4acd03a0aeef8ae07c89901e1077bafc7d5c755d3aae07fdb253375bf9df03e11b13e3a84d37b8b4f622101de8b287c71b238d95b5c82d869b21d8f888e05730ca6111712830360b212ffb746586846bfbb29caa75d12c3b3e2e1e385cfcabba62e978fa6fed08c504bcc8966c47cc132b2614e05b972c816c4fc58154b5ac0e0ec075da6c7993a24ed147d24528c8554c6ebb24508bf866c906f4cc28df4c2a73eda3418f63d97a892270f06d,0xe88ef412df4a9bb9396791268b458cd2606658b66fefbce121470b6317e0cfae9c29748a5940ee188e935f8cb8b82beecf9229c493c1f7968aefe77b81d6aaa289d19fc0643559dc8c73877740d26ab98fbb9a71a35e15a0f1fb6ecec30e546a6aad45635e757eda4d2335fc82e6377a027cb1232aef9814a641ec094cffc168d2249f198fa25c5c3934b2e245804ad8df8af1a6dbd16eb59e25484bdf4e77119706289d2de64ad9dc39e25e992d5324fb323564637af4bbe6377184179f6f36575471566857919d4905034987d52525cc8a6edd6855b1e35867,0x8a09d9495bf175cc4e5fa765024d7775ae16b8aef1fe9fd3bde061e7bddc4f006fd1bb6fe42fe0809b692df9b976f4976ea499c78c08724f4f4ccd346eeb4d4c4629901ab856ac5a7692e3d7f8317ba50359547e78c94911254c613301264dea43dd32f76b19ef9fc30d4e2bd9dd159254a5ebb254a914e27586a472aa5d1e0f55514eaa5481d2a4e1746f381a9e585245b56db412ac39fa58007b97cfa75aec8b0f3bb4591030bdfcb3233d264eac5db8cba2c31c17cb7232b32b2a1096cd0359805c3458e09787912b375afec71f8f9039062e54bf4400f68f),
(0x8fcfa743d344a93e0fb00528eae419a97da5d2cec32ad3c6ccceb19adec245a1e10390638e1a32c887109398feab4b014a28fafa8fd9acdc545cda7d11e1f1d43903b845b0326c8ef9ca77ddec1d8ccf64babc4726c87a51464cd48dbc33eb1ef725311a778f586f0e820582a0e359df9c49fb3eae98f853ca461d80c5021cfb4dc029a35acb852458bbe103314b1cf2d763a5f2108814c1867fda1a3ad2eafba59793fceb72f3309b0fe3fc1a154921a0982d8dd65e7ea69b67dd12e9184993e03eb6dd8265abea9c6e64750a7bf7d13858833e07520878e0d9243f,0x8cdb35282acc018fec239a8d441e5cbd34487154588c7f4b0d78a3351376656337b49b6158eb83a476c7e3bef948b89d1eff514a91ec0f67ae0d063469183de5bdacb75c1b3da53185dab1469b7da38e9c62e2660587544d6a20b8c4274467d417956ff6b1e2aac03a4dbe840fcb3b7e7b26ec2a487cb34fe00c61e5d49bd845c1c5ef02ddbcf9a16533f24802e984e9e2867b681a9bad7c9905ea7c8b010a4dbf52d8e3b45cfb6a108c6f1ff7de5e29b19951e9b7cb478bb92ffaec3ff9e4fbc8b53c96188af6cc91dd789ffee765650f85f4fac359533b32c2bc4b,0x21a2ab7a1eef35dd284830644d332708ce1b50e4ed03c5ea026a36574287c18989cef8d301c09f2849e90559acb7afd03a5a784c4ddaa87cc189b773e3f2e82d08fefa671c31af50da3f4d75d172c22d0b8596077dd4fbcf7a9252bb9b7b6764844bb506d1fa9f9019f6a756370fd67f8f90c09070bd84dd207058cbdc34c11eb3eb346072ba839e31dd51274ae8ae59d7af18031b6af15601f4de09a55c5aead41f5fe95e09e2a0ff7604f0200ceb390f599a7e882b7634b3c626af0fa3a40f745008516edbe29209ad59e1e397472e7a660ac8d8c5fae141757831),
(0x14c9032ccd88ec75f84470bee9f2f7b57f28f777e235309bbb99dfab62321410658583de6389c956fb8565551ccec1d72fb7ec4636ca75fbd8316b941395a7f3ac3d89a2127749b0aa1a435313204559f98efd36489af9adbf291ab87c3380fb79b86018d347b7c80d18cacbe140d404b5b016965ec9ed3e83d14f0af4aa8d285f87ec6208733abd527dae06e7e95195bb0d6ecb2b0354f0c91d1e9e448ca6f0e52f337e840db6122decce3b9165fea337e9b178f0aa5f7d78fc303d30fa0f83f7f82a30e036db099472a7c234675e618c15d899d9fac99b98dae439a3,0x1107fdddabb7ae181ae4deb0b7537b410911d86b88d01b0ce7837c6f7161341027b7bbca84d3440892805d82a24aee3e4fadd3852b6735f5b2e54e36318e42ef1aa8e3aa451b701e84a841fe345e2667c2636d80ba1f19199e250052ee8d9e35516234492d606788e7e0e2a790ae462903fe5188a2d773406230f6b0a9127affa84d2aeb23fd1578b1d112bc9ecdf0d5a30d799aac5020ce344fdafad99131521833d3ae23f51b9b38f94737a8d73ae08dcfa30112d739faa63f42e4c3c53e000bc07ce50960195e3c410fefab8204785b0e577ab113940c6b738983fb,0x11d52ce4a7b9d81717d8f7f9dcf83560aa5423b89bf39f3c922ac78c8d2344a8501f2eb546a6e07c7af73177ba2449081d468844b95ce5956e468b8941e9dafdaba61fb2da7f6204ed936fd54a5b8d4ff636e8da46e2b519d9f1da608cfa6862892a9af39b2653145979b987a68eda6e6d072502d0691e8826fed717febbc7337891b28928beb2c7f6f2894546d0b5d6f8dd65b7ba87ea769e6128f7a931babcef760f95d7df6c89e8eadbb81ab6a43add28dce25f1b92192d5693a4553a85f690b65cd1e2f3ccb4a6c3478ec5a555fabd16d39252945042cf622d6af8),
(0x62a60611a37cda43e54cd31a185825a666836e81fa9a71b31f5f4c8e670bad39d1d4acdc7a6af293d3be1beef3b949fc4b79ea613e0ae5f647128d93c8f3481d7e78103835a426bd7752a58747c62926076da3c4a29786ff9e4415d19578712986b21015d2c1613e7628aa7da212aec86c1036e23130eb0703fe7783c19fc9495616da3b4c3d35429a968aa73b582975623f6483078490bfedd8b15adbbd10946b85a500bda3f1cf1242ac3290d21e3a2966a32b3cf5b04c95567d20ddfdf9db25c87b0891ab8cb62e027753df275db9b5894f6397eea0fd2a1c3da77b69,0x2d8ea00f0f0b1110a351b20b9a4c6d0cb78ee5c6bd079dbd1257ab3997122d0671155bad6c93315cb75e6ef60df2aafa660ee741ee5b4f6b092de07239c10e9eecf61f18d4e7340655775731f0d006e818fc341718a641e5066cca751a99a8a3415fbbf960a7679987b2e1ded6e7ee6b44fd85157bb03e3c155a013e9781869b488bda27b48244ff29fd070671a86333835ff2b9b4b76097c560317f6cab9130b0fad212ee544bf953c15b2e0c33c0f9000de4fb76880038ae77e2996fcf6860f572bd036694d8b7720f7c426bd5c1c8e90b17b53726cfc53ddb36a63f5d,0x49ff3d26ba5319299be112ebb7e4c6584636d2d44cea535eac6861360b14166ae6f6f321a371f883d0c23a7368e138c63b69d8b66d8b0610cc80dd8f64f361f6b20706d82e9ff26ccb95d639c95463a6dd92002af30dcc178898b2a47b31305e4434727417cadc422d841401b45e00dc7ebf8723a5840235fede76e530026cbed04bc4411b449402b2087917a1e16b599f65df329472be71b8a12c8fe16034de7cfec32aa910d32a9913be015ccdecb8374ed1d42bb51bcf9b597ba785f0737a4da9761040b0736a5aff971f8afc127658fcf9e656c38b956df5b62281a8),
(0x1228893f7319686f81728064c30eb84f9c981f2e180c6a34dc204f72fd2147c326fc2589e993811569a7d784916c987d758bf109b5a8a97bc6d6b14e2e6bc4a074907bd8bc0c688c383afdfe8936feebc6de555d7fbd03905a86489b2970c1675ad22be9497bc7a58007f66a932c2d602aebe84c93f020a6677d0e8f7f21d510bd085b1a8f53c97abdf83e7a2a1ab312e5298144acbbbc803e2d1aecee35a8b9dc5e85407c9162429af698fa20a2c7e161e66c80facfb4cf0108d3a264987308011176a33256c6dd24cdefad251e131afb85069f7ede580c899be0119591c0d3e7adf,0x6f6c4fdd0aec5be4cb5a33fdd30de2b9fd34241114fcb19eb4c7515ef4735995ac045b0efe6bbef55bfa4c498834713f4f522599b829db9109d81b0545e3baf2c28a4efe46a6cf61b1b4e007abd64f2268bad7bf1b8f9b39aa72eae75ad41184b4438abede90226588cd7719314133005f0651f20410a9b1da3b47a3062874f08221e01688a999a44db2b84bcb0d77161a4f2f99f42e7852f401629e89623efcce25f2dbe1879df44972dad563928cf814a5e21fbca18f4bda19740a0489290cfb1b4b15d1da6ee11b87d9f28e23a795445a78835bcc99abd857c458d6d5650f7a55,0xa0b99b1c1c5b4da163393f8ec96a224eb4b328459330766c7f5e02661ee2e66ecd833bff1d774a9758b06f4fda69f7f74ca569ae4d934057d7efbf9f82d840ee757ed03ff31699e4fa83dcd962d1f4f9f36d46d5be20083a74da2bd2e5783e054882780e1b01e5f8e30a7c34930b6121cb6bd66c6446fd9d4d1df57412d54afce512ab09c82ed2f35e7cc1e6fa74b88d179d98700df66a8b0f906b2c2a47de580eabbab725a6399a484796a05ec2ec8933f34d7c4933f256af5a90234d40215526d1c0527c0ed63c84238d2f1514d70f42323eb0b52e1760eed2a67ca46e13a4ed27),
(0x51283d9817c8e7e02c10a8581f7dc94eb65d99bd1d643027fdb3e0a8110255c5ad46aa97d8e18fd267c49298b3b8479ff029c933786ed55e54308a366dc2a11d4ac42fae6e7f95a9172b9c12f4ad78c7847c14af421bd3d7c01bd8ace887cd45c98b07a9899d85690343dea983f061d9e006a770e6132d3894d2b503caa53253951bf0ad4cf2b9c563b6c79888bd829c7b12d6e5eda9e8a2ce714b6bc1211585d9d8e55ca571bf9b13b1831e8b884b2d7e4b2d8df731237a58280c6860dfba16e902fea2234eb3e6c9319c319d17ded41476d0d9872fd8932feaf4ee86f4318b940383c9ff9da3,0x58e821da102d94ca54db212fc41a51703d1fbeeed3663d2808d459dc35d8688f16a721eb47d387665919fae565d8086dacafe5b714ab7e645ecc06ea36cfb3a33a4679745800d941deab55362abc319215e7444266f0a7444fc60a971570fd8ab26932d4fb4964b47b3e2bc2c203d5f06e33c78423631975aec6cfd91348de6fa5190eccf580a74a7d778f194e2e50f5582b305f986a45e1fcdf74ccfe3dc70a2ecae9ee7b1b36a6304b1bebf5b1451943c68c0328fca3c3b60c7a1c6607ff3d43339db87ac9fc5eca3dded728630655023245f891518ab70f17812f2aeafb569bcb1c393c7fe,0x103e2e059601173bd337ed1e01ddbcf95e69203717c2124cec458312a422ea1fd7d0b6e20279e3b71d8ae715cf81089f34a1f5227e3cdd06e35b7b80c4393974041dda16b38b02d12d6300d530ad89601df5d274bdf61fc8c3a85ae90cb3f1fb415626de8bd243ddd9c60926cedf11ee54001a330ff5bd15fcd051a3de4df578602c1eb707b54614b1cb7d0b4542229b7026736b13d58749e1c5bf57bbd72c2ad1fa7757d1580b75d7a7cf0ea6f4eaa528645a6557c83e7cb5fa43e2017c4cf23978c3e30b865022f6962fece57fbde9c067c7f96fee7da3349ad2817a817af0b8beefa0474a4),
(0x7ecee03da529ea4e44da0709b1348a8afcf240377dec8b3e7c690f069a93a604debe6a8d42e070b8c223250e98cfefe9e7414a606c2d2d63638bd7f50b801bbdc4d28a808ca759d8343423dd9e4f0cb7bf01e051d74b7b011c2b828e2b5430bd0ae93bf8e7062074151a0be8de2798e46e0a65a41e45dccaa332eae6f68d4fb33b401d890d3cefe18b8cd3f41c80c60616300e7f7f723cbc84ea9859012b240702bb20c6fc8cc3c4c563881f38976968e461681b4d6cae5947b02c7e65ccd34ed8ba2f3ad780b5396eb69b3bb47869a7b44d1c9803abe01c30f75ba85e8baa238aa3fd3311a6e37,0x5dbb57c195cad644a1a7b2922f05e04061cb085e31cdc82ea8c3980d6fb5ef217b6ad447f651e2ae76f7f3c382f44a8e20f4f936dba8b22bb4ae53f88135f49f4115e85b7fc865fd3026ad20d00406f6113367694c502dc47d61c1f6521ac672fd1dd729be3deb3ffca4ab53c8c92ee97da60c8baa6d19bd77444ffdf239e809db1e1f8804caf428011c6eb171fea23332a49317ee191aee0bf18a1eb29a11d957c0c1b8d64c5bef5fda480ee6b5f0b3de427cc13da122593ac6f55f93869dee6d52bc640adff8e6822bcd178ea0b39c85242aab51bde425c1a2326d720293936e2b954f2d08e29,0x168a98ce0189a9519421f391ad4afe96391246c741ef79c8df05a97d52e7000928a30304f5e81e59f9ad908959cc6b28f14e302fc135995d728ae6195b618be1ec41db5ab9e5dddb9eb1e4917a4a7f1c0ed01bc1ec4c9f74d9ec2c923b302445f884df248e79a5bf11bdc5ed96f7db88c33ae761fa65de413f48d480ee1e5a78a59934f0f547ab32cc7db51fa5aa77dfb1ab4d8c02041dd4a925ef3c07cc0e9ad4605647e192bc71fbe1cc3f1310349e25ab6ff9b36e6827c8fbef5cef0831e215883aec8db05dc700cbe84d9a7ce0a6feb0e4c82b739bfa65a4e10657742b1814c7af74d2336fc),
(0x2478e927e9d8f5c3a4ca2f00ca6e837060edec8b271e269432827bcddb937ad3031f2853878176fe3f4d9305824e6cc6be012a567fbf8206cd232586c347d7a0ae9ef7f9c94245565c1abd7135318493d218582903141ca67cc219e129ea5a10123f04f806f19c3390a24ab27ec70d3382cfdbd41c82f1bccfc8d2caba52dce7c2a99fd9bc673b53053be65f1f54ead0f5e5eeaedde94ee15d8925790aaa84dac6f3d4d4a93103a5e3212554065cfca62f5c77d0c7b0e1a9aa5e39edf22e356ee3a1948e682ec00da85ce3d842c2c4e5bec51fd9f89791fd77f41436dee6f677133b05ad5e0bf3b63455ad54f,0x43206710b156a96bfc6a8a800aad92d65f8976a2b757805362f348a082acd06a37d9de6f34b46decbef78a8dec499d121fb28cf2645f12d94ccd93db0e03f26fdded3aa41efd8eae1376ae6198e783db2c5f4ab195bfdc08c983877d03b51e26d070c3c3e7240c5010f047bd68e2af37c5360df250ccdcf47768aadd82968f840c768125d5a8ed13b3fc64a0950c874e41274baebe6d6aa6214ff8622cd44fa2fdebc166d7ed00294fcebf266f146bbd22655fc79b800b0129c8aca5e6daa6b0124948b1bfdf5ea1ca63e4c5c50194f2f01deb1d560a96d548fae4694556d90449984fa9520c6098c55f83f4,0x1db2e92ba3211811c38a01459f97e61c1c25803190e1da6caf45361eacec8fbb2e39c8623fa4d042a1f1240f9ea808fe5facc47e021db03cf61c2f61418d82f8abe6005b2a5941a94eb3e403a50af696ee77aaaf6fec8becb24b5907da392f7b7a12775eb4507a89affa886864c1c1f08215552eab7eeea321c59a72db16c04f3ec6f0f551c6d0028bb2853f40621bba897bef8f345c4a5bfd8809391296795570d0777ffd40dae1a42b7bf97bf5ffe8682693236a27209094cebcdfe5abfa438e7484dcab884079c82802344d336d1114dedc30666e7115d6b6e2a16374917a25984d87b7c9eec03669f5e7b),
(0x257cc5eec9ad580979f37d57bd25d2e4b90f59dbe0f625a37ba9788369e4f054412f47433edd4fc88b7da48085afc0023deb10ee223a0606800e9df073bb95b0a045013782245c9618104c2a76194f5a77ba6282ad913ee33a6bc069c3b39a0030feb5a0330a3d89c7fbcd338b18daf7ae91e3445482f225f6c6c2e1ab38145df9fa4136fb2521c7c62932e773d5039d67d79171bdc993088509a7c3f7fb0c0ebf7deb0a016c29c0813ff50dc1b888240ade9969586c6ce5a86fbd595705d3e0e93a93c3a53538f8f2359abf134b74aee162ee2af13fee334971da8888df2e9e2f019bbf5d3a56da8a509521319e275,0xb334455af34a01cddcea67355822e89366f8bd71794cf75b70dfd6146a1970715c3a82bb034a3bbc7014f29737f374683375b6050b9327a9d5f6bdd00b45871554251d3512c3d5630b171365cb3756574a57ec609ac98a41470e61abc3dfa9a4896bd39b5235b14e136b2b9a971d8cde8a60464342555eb14182429d19da33c55b00969a98d3ce0ff1f29d46d414f664c028639f9642d3ab2579865e7c2a8238ba2c33896add4af91a3225a8fa5ed153f7d000ed3989186c689cade623571036caa19ed20b4a705af2398280cf79afc0cc8910b1bfa9092c648ac57b414376b9dd9f74145b29f2f6d1c0fc3ac692d4,0x20350fa69723fa277a8233fe23d4b5b92c3046e777842a9174c7e8a9a5b4a0610aad8eed9eca9cf10a027696de5f7c4f61b635e67a585ec7ad61b58d81c1dea947d954985a1b76042be461e75b6e2e30a1a79653916fb9400f8953f85d61574ced9333482c866a84d1b59ce213e827b8267eeaf1d05765fb114f37e47d03c49a2bab57a8d6954c7cf462eda8f672e58ae02fc12252056a3351e2680bf1ec11e4f140699486e79e6a96a62e62209fa29951a8bcca34ee206037a9e61ef39d690dc059b5d97b664120e5bc80933969661191c37199d9404936808372c877dd72384e6be9ff4fe1777b707ffa22b839c16),
(0x15f04370c4d03d2db9b9a63a450e5ee9c12a33192ce8e51a6ada776a3e0c8e427acecc5f234df1d52fdc253183dc90a8ffdeed3e30913f6f3558addf8c26c733e7e72a1c8d5e4a1c09b0a7a6f871c35fc461d86f1455e892e83c3790955abf2fbd2c4be832e6adeffe4445007a56e983238e5a05c8ca4af886badf6aee422e6972a9e0e83692740ef5b314d9bf4d1de4c687df473c49319f8659a048d045e2328f2c93f988d335dbe85bcf78f04a2a0e2971944bf3ef656d5bc12a11a78b07f12a1d5d358ce478464a40108beb8de6ddd53238d9f9c0736c2264ce19772d87a801f25ee961cc3959e0928424e51e9083f265,0xdc6c7fb164447174336d9b32259ea477b92bb30ba15a2e85ee5c48c0f9d613d3a2b9894b49b71bd2ba127aa6397ceaf2dcb7c64cb3e68f12c76633c2a0ddb0676c09af25c694d7f79b0b143474a7494d5b07b100f3040c00c648cc8587b83f92d413624748cc7badbd5291494129fdbf79348a4f133602bf3279924d0c089c54516ede0ae5b4978d957f7a055b25c5879276c29455f56a2a758043fb6a8a197f3087562a8adf3b92176fff566577037f3bf8cb58fdb648babc6a969e884b9ba47c191e260fceee8fd41100f839e68d90d529aeb0fd538b119044fef29d0b222c104ebfcad4ce01a2459c7bb6022899a614b,0x10cca554867a72f756c5187a131d2035ba46396be4cb7028a7a9b5973239298bb0af5574c9c20c093c8b8603bca5aa873fd0c5af9d28761f70d74becab04add66ebfa550f56ac8431177abb1b12fcad658a116b6ff610f99a910fa5dc6b2ff5ea548f7ded3fd6f33517507085615fba4ccce41288de90a21b90a27192c68ae41ba340820ebca1b62d4a8fb1014842d64cb06a86abc7b6243eff6bc9e57225fc416b57f1642cc74281345fda1995432d72ebcc8ef302fefe94d115703eb6251fad75bf590e5fdd952b81d70ab30b991e9279edb42a5532732c58599c744108529b19f853f302589dd14b2774c4e761c03bf67),
(0x25d90808bab9939b33698402848443c3da6b32394d9724c62c193684fc5d9f28366765599d2306d51dda14f64510f25c5db3f15f0abf83e4759325ae29842226cef1af8953ee8b7010c38faab09a1ae2e60620e7d9a01903f8bf6a87e17996d676a63c4fec58305088b27cde4c0e924769c623d3fc9ee5887246a32f0d96c3bf263d8cab652483456cf8f1998168af0a34d39fe9716bc787aa1de7ce0b7fc7caacaa368eb5aa8696a742b531865b674c3307cd9212a739159c555afa67293ffd51c8a1a5604989781dd3ea2ed7a10a03eb20cfdb4d79c1158fcf79ed4f015fbe8a00fb1c4509853b01d9560c171d314726a2493bf,0x9e7b8ce362d0c4a59db1f504eeee684709c181ea4f6b006e86c73184ddcc9795a2441b52ec461d438ed48991a57eddb90664c529f080298f143b949e758bf19fd5b222168dbd3f0d3f92246aa627449cf316aa04f1014c1bff036cf6aec9e59e2d46c14e4a9a7bba5dee5d0d4b01d83fd275be55721aad325163176c3144361626698124e08048e2cc23e464754e48268f75b1d071382d38296a0abfcdc2435a2a9b2b43abb06664f05b6aa8762f356763ac06b5e543a3e5d1ea627a47f74562a0b4059cd457d5d10331b7f4deaf68eaeff14a5a6ff8024a4c587ca9b9807eab42c1391cf934f0d014bbf497343a8bf5b632326b,0xabe377d790853e1e9e10ed917b79cdb441b38e60ad5db94b8ead8667e291a126856e58ee4558435862840d0c906d70f8a95f87b627b157d6e5877ca7f350639a10245c9f88dbdeb30d0922a5c71ecab320a89be58a85f2fca9698e2e8113896d5bd16c12c39618dba136b654e37574d93daa7d062edf7b011ef2d7164e503e5216a51212a9f1d905e6858a555c6dedd9dff676f44d27b5aeade1c45bc3f44f9dc558bdfc83af46b9c90d30f30570337372df10b2f65eeba5719774d26b8accc35d7503b22e93baedfbd7d818ed3e0822a4f1b43de33aced639c75c671c8690f0bd72654f352e35c86c5234c951c1cc143d489bab),
(0x718b181a302cbad19a3c8c078d8ccb4b8f4196abe8c56e52844ba38ef518dd78a336300cd769147f598e3ee2cf32d715191bd41d203e8bad60b9710a7c8c66746cd50e9bfbcba250324aaf0011ce50a8b21262b78ce04b0bea3e3f97a46cc48363f2b4efc50890f19a17769ae42bb6d63d526b7bf5dcb09956d3c535e860e98b98d21f31b4038d8d0086c6a6148718ac8b1f546ea853ebd608143ebaf762301e9a898258778deb3757246b2c30011a2165fb1bde85fd53f0eae00b785c54f6db5ce0f3e859fc03c97586af5767dc8d3dd37c861dd8d0ccc8ee550c01da7fd4e2ffccef1266acf9d66ad01b0889daba92de38f1dfd,0x5abe7a27728210c7aa61851d1c9a45e88f98f148f1daa7707aaeb3e989ffb82598e21187eb9f37cb3f5b2b45ca6c93fde7c74bfb1e14911aa5c6c31517370d87ae30b3863653007130634e7404c1d124b84ae26605605f0afbd869c36672421f14f1714e454581ee102abf444101b2c1994fe0db0e29d6753e4a8fb1cbdfec0b656d988c08b683be3116c3f5b19fe93763a861a83735228182d8048e4e2086d50070ee80fc8442fbe2c1b5fa825fead39f5b4576be69c5e2efa71d3b7f073a8ec344fc644e83f07df66d3465b9c8db5255c573828ec9581ccc4511492c580544980874d9c647cdb0ce706c408737ea0d315a888b7,0x53ba1cfcdc7835af3109917f0f49960e3fd238e2540e2b02491815b39b9b8927cdb41608b0b44084520755131865bbf0baea45e30db9e63008603b7c1f76e2f7d5117ac4c830b05daec386da794307c5a54a0739e68b3085abc560a2242ab8168b088c88f4de76a321ed1451011f9b768f3f3b0a0734b92aa1b03a4ac6bb20a9e7d88354f873dc73c725a29805a2196f5c8a7f19cf11bbf92f4caed71ccf03199e3fd5f57003f262ef88e2cfb32b1921c55390461aa0b1228bb8284b231d1cac7f5c96914a4aef7425b62592287d98017574cf2890ac360696bc3fb0a46c8857d7a6d106f792a18a08428c93bcbc73cd872b03b6e),
(0x48ed12b741a998e6f5d513103aa7797b6f4226208c409bb58818403e6529ce8b56fc9613b033a6ef3acfc5f02f97089b9fc5c516cb1be263214cdc871ca6f0aa42451400e20e7c42c8fcf31a93a7d3e0521ef1df6d78914058709f9f2cc1872738d59820e1c05e62a556b89a28ca0692f1047730ca4a951faac821fb55cfbb2f7d8987fea320eedbb70f22ccd4c0e42d3b0135d269242d94a73e5d9147d52b23c5968dbeb2227f7f382d4c65ca5ca7d36a44809c8069dca1af2b5708beafae9420607710870347d563bfbb7ea1bdaf7c23203dd6b45abb623cb4d625a486fb78b615ba984a37035c0cfa953fbd5f64a7715c4332780ddb4d33,0x38de7acec93fec5068b29b8dbe0facd4a529bd392299deee4d81277d729f035959d29fa2801179ac41753f9101a5efd3b049d45908687fde53a80539056f32192adee612497551befd841bab14b91e63a1b95868c1fa82092e803483bf6fabfbb19a08d6f58fd7238032f8251680cbe81431064ea97a81a08c1c34de6d64f30e2ccf83fbe79d2e1d285ff30fa339c908d550cecffac9769d90e151f369a6ed0cd7d6f76de927cb8c31bb0f08a4791ac6f0765db756232e44385d0a12ffbe4d133830fa19d89f23b5c1928387a8ea22a65850e65cee0584eec082c1bdc322ccdf3017f7c2fc9d889d4a28df97a09c7ab1927b07b48f5076794f,0x2ea2e5cca0e145da196e5f2084f5297afcb500d5c88659c9c012165365652f4402928ab80f3f636ff87a444c9679de04023900aa9b8cb3985e83c8ef96d83e171345fd05ee134bc8d68fc1b74a3a7eb5316476a3955bc30e4dda9344e13d87d01e40fd760916849f1d5736e5c60109a54acb884d07228c146f75da4d77d8c5f6ef54b872153f83b6c1af2f62e61436bac1d9ab929226fc5b4ccbe3f8394cbbe2eaaf4c75b9856d3853719254710e75eb1cbbbdc30d3b156f07d35c96bf3fb2fd2680647f708de91982fcb899d2b5ad51e7b376fe73e561bc0e6c13670ccc1a79efb724d6a30b39e2ece4beb079c7360f6323dc9575dda1e540),
(0xada65946932fdc09070339e86f367cce7a254263150f30f5527c84ebc2e9bc643d65ac490a1b82225a69b21aa485f27c778290057e2bda019d5172068eab08855e9456397947cf8593f0074c7af38accfff354df8dfead5878874f2a6935a3f7963e65025e25cd0f8324df4a7e9bcd06e13d2ae352d4f7967b6c94a0a5ebd380ffe700c754cde0258f3c35c63c89bfdb63740581a96774d3e3ffd6633a27ff02c19c685ede07f20b6456ec81f39bb3a0b5df9337c4abfc88cde87b96238ec4dd9f2974a6b37c12c985c62a595025e2b2d8a6994ce7e765f53ece6c374df539b85c5fffe67c403aa5bbdddb0029a9f11acceb108fd73d5fd2e8649e11,0x0,0xa2a1cd57a4abcdf881092132f9d3fddf9ffd33a52aca4890fc172c05da8fd953d8cf0b6afb5b18d44811a126a82b42c1d788b27b48e3c7bdcf0125555169967718c850b66d2526c67743922392375db12863f0ba18de931956d7c37021e9deb1285bc94e5e02960a64d0e07ac909eb3c0c6366b48adde1b2122500156f31a5ab90576f00c269cf635cc810d956f2305498b049be35d2b408cdcb8122eaa4ce16503913a0bf9ad99d0f76a69a7b7404b0134336322a104c90c8da696f89939fc3b235067faf88b23934c2cdd6f2044a84aa499d243f216632c4aeaa1ab9725b4734d882f6cca616d3ea9e76eb13cf70758acc61830af9c3204916e6a9),
(0x1751363cda038d2bb6510ee695eef10239a6c0ca0df3ea32f0f37859284c22abf5be87024ebb71995ce3f14a53d77c6f768c2816bcd12365f77fcfafa1683744e8932b13f7a9047d8fbd5afae50273c346de4c8584b11286c12f2b4151e093e45ecca0d031645368f53c137ba0c02ba7cc7e96a2463f58bed4d2b47512478a6ce2e5a5ec20c65cea2f9b4e0658b93def32d8eae9c3e7d254f18a02af1a626596b0a03f7ef7312ac2c55dab3867bbd780abe5d6bec4364156c222332988c5d976f07afd664994a65cf6bd0a0511aaad61321c4728c392a1ea27c5a70dc7105788879f286af283f17f3aa0186e3a1a923c6f227b79015c9b38fdd326afba7,0x89e9988eed8a09e24508fefcb424175bdea2d174e5d8f7561eb2e798311aedff5797498f75787d1bac9603fbee57983d1128ba3a9e6de6c89e8e7c407b928d1142bde863d1f77f7e6c796111a96f7fac43e9da40ff52f28757c43d2fccf1ffbf623820bb3cfb8fdbb8d5741b9a15caa7c435c66489a43f61738df3410be8e77aae71d745fdb70ad88731831d4762afcfa74fece0ecf1e0c82ec2e02850fa6a2fc4beacc6ff8510d7ba402395d90ea5ff7ab9207057f10bd560c694ee47983626278a8465ea39150d303a15126b62b09dbebae2a899bab6ba59770c45bcb1b44360122581fc4207d488fc59c4b872d16bdd8d79f453805065e1cfb2979b,0x16e4868c7224d4996c78e65802cd9d8d4b3d41a8bf08dbf076b72eff3a9cc958cc66a1a4f88c06f3d6c688b2cabe0bb487f6ec4bab52f0c00033fe52452a2aa27a478faf499e19695f15f980a22a8f7a4ebd76aa89abb409c9d4b96f7e5fb898b27ce995fb6db5cb262dd9f114cc6cc670cd666700854eb75afa42cc60fc4589b76b35806575dc09889946e5551a009bc4862fa176cbf0c3a598f885472098a982c8ae7aff2b358cde073ff2d92205e0d920e1f2716b82edb6136658b3786e6acb2078da994619c76c4c8ccaa91ece10335c387b8a1129aef6aae1ccb88d28cf79988041a3fb118229389eb622cbfe6c3123b2a47689a39fbc881167aca),
(0x111cc484a8b5a4921b0c0e8f2735ead194174988cc9b4dfc84725bf39b6451ad571722906249e2978eda12e26171516b77f7ec06d6748d9fac7752976e1eff9723e00959b067724b36f374f5e61bcd2913722a59d2538426f4a321ab7d120d989dd19495e90047ac49bf40cb47a77fc3197e66db2f532be87eb0d71d5cacac35d73d3cd9e7a4eb2a4548ba160303babd7fc52cd58e1064d0ab3fab892a1576dd23c1bedd3ec196544cb5d1595caa045fe73bd2b4c79141fa5d13560314c9147a1c2cb8a1d2863f787f9f39bb9c594bd69316a5c5b158c63c88d5abe1d11e033e8b820489becafb504e27bfb0c2ce9181c3da1fe7563b6ff2c2e687f66adb3d293,0x37ed030e7f7366352788877e7ffb2dd60196a0cf7139feeff2e66b750b75cfc130295d1f883f6d1600a3e424801cdfee7a46544687c100219536c6b04df12e705aa5b72dcee72c8a2820430d8a82fccc035e1418c17b55f92d97449575bfc01e2bd08838c0f307397842544cb9b7bf4db3c2f0f4b5ded16af27df772c34da656fab99de8a80ce7b595f4a1650eba26de7111fc97eaa3e021109f6a281e37626c7cc13d66e3f7d0c625a1ef3323a30efa595ca2421be11f644f0f1d2d6c670baa33e8a0ee5d7029321a4582cd21b41cbc82808eb43d7c8cc3346d6f00f499f06cca56ae338a7d2f1313e60d3ba04b17e7e70453705a7bd15124fbf7aaf2c6cb16,0xac1327bcff490dde90fbb8153be59957b3b80eacd6b5100b6b4359384ebc92ce5baff52c681a59d797b4e14a0e99580171629cb98f69d98132c01c91c066c0b06a445110aeb238ba6a60015376e870227cb81a29c6b8babeae4a7d36ccf118573e195d7420de69bf4dfd21b78b8eb0ba8454c46709d6fc6d9662c928c7016c3c36892920eb81dfdaf43adcc0b99564fafb0687bd294bd9e5abe3a8b203a129a90d4051916d4b038c4f06c056bc16d105e8ff419eb011513a6ae8df8cf98e4f1bead8c6d19972bda0a420c552795f7f8bcf5c6e4a8be1e00221f2d51782de4e8ba0ac99061f775f4aefc2bc4c02fd5eea99a4ad9a126b97c2dad21303ca472e1f),
(0x10ecfe7eddb1ca73c497e99e2ffbcab21843b949dffd25372eb2f4dfc18ff30f36ee4005c83851ab27dec98579ac4413af7a3de364f0e0a0debdceaa0f26a732f8e0cc226e8d4f480ebdae4505b932da150bc08a73c3dcc1e83851f0d071fe54cd438996c52e2e6c8b43c9d67d115d21a3a4415d35b249f169969d188a2f40ebc20bfa099a59a55bafcbde215c9cfd4c380aea1ef63e7aa6c00cf780341cc099971a139acf1a0dc60bf263c63a6df6754352f57f0ecb0d739969619a689c255fcd725b7a30b94220f3995a78c86aeb0c84d4fe1eac7094f123299ae2d70e1ad0f10c98a454cedf59467eab196a1fb98e63980803d2cbe7b4f04c47323feea42e692fbc9baebd,0xd9f37f48ca2b8ad500202b9036c3db26abcdc1c58f4df58c710cd384b6337b768a69e686215f1acfbbe9977981454384eef9e1130c57e49605cf6664187f855e9e63209628972998fb7e1e983e579ac9d612801210f4afd86c114fe97c0f9464c16e8d889c36beefd56f25d1dd5bee9ec2ae107041c66375ce081e93a7fc36c8eb96619f3bc49abc32f8fb28e2a0ac6ca8b5caca12e9878ee56685a06067a8e162a412fb718e940c4fa9045164972130f4d61a3dfe9842537545c7064be596b3e5c5616414d08b84cd33f35d3e2800b4f96b9d463c7fd63d29d7179148ef698f62e93b5c500412145f266070888862366a9d086aed7327361aefa35deb6368ee4cc553626e2,0x224384fb849cd0b12a0e56f0a1aedab92c9142f522b4a64c69f77f7fc3a78fe630a9d6ba2c82cb17449e4f30cd2643d135de75c41ec6ed13900b3eb3fc7a8d55e045ad151e5b1ae8c261ec1ec4968f0336ddb11d82a9d5c880b646ae7eaabef47b5c3b498854433afab0f5264d1d4824b781624a6b3df0493ef93f3b20ceffc19aaac615c853133df5a1826d24a5d3d8acd193df776541fdb259e051133c32088e59c621358d10479f825a83ea6ea4355c5fb098b891d147e62f995a8c081e45674d6681a64a13920be63cf47fa982f244a1af204e76a537a1c4f310a3b09210ed0e1f214db25cf781ad070f5a28f4e5d451facb7b383e75271c975228169ec12b6bd1538c3),
(0x121da863c9484aafe86a980b4f5b7ef29df87c5111bcf1d50ffb8a177d2c122648cb0086304c476930ac73b0dc3a60dd11d0d63d6209d06c2e67273204375ef48e609a7cda533edb1fc70485e020386d6a8694142fe7a2478a8c47b3bf1a0236c3b249435f0b6db02d0e8e0791dc95ae0125cdf5c378d3246303342443e6937c55b0d1a3a3b45b099ab6414c9df27125412d2dec8042ef837eaf23a202a564ea97aa156b3aa26c804bc2070562a91d85bc5a5bceb58ad6245d6993379fd361754fba3cd2c1bcc3a07eeadcf40fa520d041777dc793a809ee91c935f21b966220a84c68d6fa7d45d7aae4f5dd9b9d55adb7642fabe2c7098cc4da4714d99182780c0982dad27e0b,0xfdc95717036be7929695fb67dee9fc03bfe5a636d0d762639b2b5d336cbecad3765907af8956c247e3227f6da5ad318ef0640e1009b7ba6bef2a8d77e590f6dd720fd37520f921c5f6d694ced245448111c89d88bdfe6144bae39f470f09b1e0cb003fba4477914409160a7a5bb319392f512ab8eeb72750b003cf1e54b745e55cc1249cac6c6395b65b9cec3d6c0dbdf19dbf12164ddf5331fcfb50f183a20bdd7fda2ece00dee0072f6e7acbbdc7b409dd058b91440d0c85505263e05f216ea3779ec8706de9798085d6b61f3a31aa5cf5a3d746f53602cb661b3ba983455024236b2725f757e834a0911bd804ea8b6baa2c9fd4231f0debe3e1a3a15dd415b9534c2244688,0x96eae3722ebacad8bd868dfb0a109b5aabbdc32b989e9767dccc9c66a6172fe05c028591b2f3fc84f65e8b3ac0c9045758e8996d330f9da214562495cb7d33389e508b400f6ee9a79e4823999d53084e9a4980697aaf8ced02c71c5abf1cd1eedaa060a7608c78b9b1589f70183bb4b9d600758720a279594d37e0b618836b6f966a1a16256e7271987b615159cb8a6f2e3a81c94f3c279f4f38e35644566784202c98b86c7784c169bdaa6566b5ab07530b42a9d79240c0daf43c6f3814c75844c217d2304463891f2d4ed39911ed66fe0684101825852cdb0be431a6fdbb6021df183038625d7fc4ee793a78816cc6d956cb3de43002893355981e3c96758f121044dc105b4),
(0x289e7f8fbd5017766b1f00e95bef26a3fe3326bdc5c5a63bb9d5ffa0aaa8d0b1d7372b2ce04b081ddb22ab668dcae52fadf2405da1d20152900b49e2257426e8573c9a63f186a6ef51403c242c883e8554d9c00543695ddc68a688c5067c50f6cac9c0450f1b9ff10506a274f90c979c2692c3cd0c48e96b96012ee9503efeb0c822760c82b8656ab3fea6be9ca894bf91596e0873ec407d48d7910a573fa886a9c42ea5d4c07d92a33874b615a606c08c5e63542af314ae632fbc4479cbf65976a5dcbfd679be3fe87351a484bc293fd485692827ed60575eb65a5a90a237f7b767339be01045b744c30aa1e4d5a36fdde2ed93708b52daf40a20d51f012325230ee2fb0632a1f3,0x1f648a4753b986cf54db6d1399b4bbac9522bfb649b9685cb4936e12cf666c3c0974038d68caffa47717aa8ad4c9a16f76998d94472c6cfde2fb62a76946e849aa437d4231009bb4e26867ea796e09be0bf3332ff96a6ed0ca53bf354db372adf0be76aa8fcfae0aac9e552f3ca1940db762200921f2b730af9f6170045d27bf2a86706cac8307a3b36884de49303f5942395ca2672b88bc3638ee7ec52d9dc608e970fe5166a71c52f06aecc831fcacaf4e616579bec7ce8402ac057c7421cd4bd2e4241a81644fd3d6bd168ebdae19bd83ce3d0fb37b373f4e7767756c84bea9b8013d25c7d6f865475fc1e3b51314245e854250fc367dfd002af8bd419ace6f958b5c1ac49c17,0x10264a35a2e3240b9a9ae505d9687833cb9a7fb018fd26acb734400111ba75ea91474760ae3eb8a25d54b0a8e9a2f37fc58becc91356789147b321d87e91f0c8e355b5cbacf799e48d6d6a23631f3dfc594ba950dea63f44e062616d14154039d7057f1ec7f142b1b4946a8630db5a1cdacb374a06c5046b5503a4d81e337f63d0383a3e3dfda9f4d38ad0c57377aa4b9f15a3ef5ab53b267f0cb950439a5a6cb3674a81ee8a5dcbdf068cc799ac6b364fbb1e8195b651815bd224c164fc2bea900c040487d5c19f1093be757aae5e415186929007b0d5fe677fbd50e0d311086e49fea842d4b28f760ab9e5b342733121b00c0beb0b9d69e8146c3a0cd77b36490f60f5eb3df7a6),
(0x4e11086cecb9b8e3eb40079f167abda83efef85313270a9fd0a53659d8e6fee74b2ca8485a714bc5d7b772ccd102edf271ff12f8caedd3b149a9183a7118e502a072c00490de1d4697f9873d3aee86f2aa8eb67ebb28f88818bb991d3e0e9934c18000bab7683a172ccf8fa414cbd0348db8ff40f4cb6b224239a2bf1f9c925f05e56e6528ccfa73ec4f3fc789acd129f87f1944bfea5ae8c57f88db52c6409a9000e962c98c753b022f69c0eb3f64627a7f256b82a621b0ee4f6629521f7cc0262d743dd2d244b9e26f5044b61fa13e3c4f99469be9b159f37a05c99a9dd048bc1a696f62614ce7c66d9ba45936be5cc9f1fc26712acd44c34e0f7ecce4a687d71d75b634a89430b9f2c8fbad899,0x45f33e392b9881b102f0673e2c36de85699dd1c76d862d88b8c4b8375ad453eb93b66ddc2484e2daef4fde8be6876dbbf2289125662ead1bc5dcae4d1a161cb9090bc92f584acf10ee8d21d0502824aeb4a08956f9d88c4d5c9bd4929550c38ee2e3a836620156f61116645a9a89644ed9ba19cea7659e132f056eeeb0c4444e0888a0cb859ac698151eb908c472502415f16c7cd16769bcbec01816ef3d9b776a8f3799008dad100142974acdb2cbbd8e3db3278dfc3f992b2ab074a978feca7a8f544fa294259f82e71a0d9bdedd98a647e2cda377a122f53d03de41498e4e37cb1ed50b1b71f813d3d4f0f35c39ac66c599b04f944c80306c5708084a4b40186502f941050883510e74a45a495,0x315a8fc812b32c24e83035e80a645ec7cda595ac2daf6d39683c80705d81923f8577e6802e4655ca0a30b7d673ff15389def0017362b16adc8a468b6b34ddc1e472d9b7f36399f76bd88558817b6bd6b3bb2c8bf8fd9dd91a5d8f94b05be271d065911330a0a5eead5c5de73e824517568b6162cd68bd83fb07b3f04516ac7caf48eab447434d27944c1eae935ab3fdb22533943295374d03872f808af60888c32ad80df8688328b1588164c260eea34ce35ff5fb78b0e35cc0c68720a5dc2b8f3503a0df51134c7ffb8a73d9ae854dd9d83a758b77ebb812dccf63581a7b74d71252f39418f2de8ce53a0b6d90bcea9d7c0dc45b921c2aad903e019d35dd6faee694d5cad92faa13046b7ff4d897),
(0x1384421b3b2e6e38fad001e7c59eaf6a0fbfbe14c4c9c2a7f4294d967639bfb9d2cb2a12169c52f175eddcb33440bb7c9c7fc4be32bb74ec526a460e9c463940a81cb00124378751a5fe61cf4ebba1bcaaa3ad9faeca3e22062ee6474f83a64d3060002eadda0e85cb33e3e90532f40d236e3fd03d32dac8908e68afc7e72497c1795b994a333ea2f17cd2eef099b204887ff7879103120a45f7446fec3166d2342d1e8165b632b8b350821456224c113b3df4a0ad302552c1b91983b71ef61adf11589221b8536eacf1d6ee0a4ee1ab73cb213881b125bc9a188895f13f29e735e4c166a56b996a156ec6ee319d9e09194e32c084a300591f66f346be0eb6b85c00a20a297202883c1d3a0db9d739,0x116789577e5167bbb1945a6a588e2899e6b25cc29145d68d47bdde46779c20c3f53e4b3db2a1bce77dde4cc15eb696fffe742f2466286788a8cc8f85445f1836c812e528618c8a7917e12032f80b48d8dd43f05be02fa697270dfd7f0073b294d2e4450417ac119abc46408fc59e4ccab970e1a6ff83a907ed20c9ca7c0d5e95e9167f7724dc98e53d568b614699cdd46e25b3e127f75b9b22e433bd5b669a7b35de3b0a4e3986dea14f6cefa1cbc8bb45976c296e7dc936e7bc272f4e69b464158b46384dc3b8497dac7670523c0e20bb7500eef6647a64fdb3b76b057fc69100aed415f67918eeaadc8747636097759dbe1cbf073195c78fa0fc5170d005f29f36170567fdc20f20340caa9d2e07,0xc141d3999aa511ed79fa3d90587e61560bccd50d67d16271d4cc462b0344832142ef09816a471095cf5dd2733d619d227f0a6c89dc9aedd13c9ca360b54195b06cb7eb74a5dae3dea2b23b61ee0f7dfae5e731e1fb7145baf0a7e2108d077376dd2aa998078d09fbae5c41a54277697c8bdc2127fbe3a954126f6e7bab1f795a1fe120dd6fc0cc7b4de775ed9bbc97900cbcbe659aba92437ebbd9ed7e27f9fc5785f6959e820dd598433942474cdb0141e02caf2ae8d5a8e8e65e26d49afc421e851a4d90c6902e06703ceb7e4a98d028825dc037152f02fadd6667b7bde124d577e0ee86a0e994aa223fe687e76f9e0be86d92c12a512315f27546f814afa5966ef7d6f60ec2898239f65bcfb32),
(0x3a8cc651b18b4aaaf07005b750dc0e3e2f3f3a3e4e5d47f7dc7be8c362ad3f2d78617e3643d4f8d461c996199cc23275d57f4e3a98325ec4f73ed22bd4d2abc1f85610036ca695f4f1fb256dec32e535ffeb08df0c5eba66128cb2d5ee8af2e79120008c098e2b91619babbb0f98dc276a4abf70b7989059b1ab3a0f57b56dc7446c12cbde99bbe5d0e4a459e0772ce76eb575fd9541b93deba58eb1c039dcf822c800c54a51ac0d73beefc5264a2c3a69282770cb3575f4019dc7f92cec7240c454b5234fed24d0a0d53b6e8c6ae21498f47513d1506c380c362317b253d700650533c9ba8585baee2eb460bb3a4e849b1cf13deb75c66c8c54419270ebef990d45ec3f9d304c970d91678c4f53159,0x30de4ffac601deee9fc5d6da75adbcdfd8cd2eff7465c69ac411fbef67e1656ee44c1bbbad989a8b3d9ff0b8ba2c49a2cc5c15659fbeaa938477f95b34480d2246fea116d6e894885b6a55f2bfd033973abb8f6c554510bb2133b823e4dfc167b90ff3f5512a1f6621097535e7a2efa06ca1ea8d5f7c420d524c8c688d1d15c0f70938aa73636316f444dbfb8848b81aaf3075446c2f52bcb20a06463f0f456fa19d570e13b7365de1836ea5ced2c76de06caf3d03bfcd0942e9633b69d066d1e0af5a6d73d4ed6b33874a8a2317c185fe1d72e1a76187a1a940b9c0f21b70c303ef7676919197386a1e1c523b55c2c234330e3ac855c7c891c76692e6e8bb3b02ac1480465e96d5ab36da72bc29999,0x206a9cbce324e19c3eb11ff759541d854e4b205b43beb51a656f9de8b408d6b660fc6cb2128b3ec40c16533e994d3e198dd8799c75f23688454f46d817dc8e0e6289fb5609f9f5e2866e531dee34e9e5bd0809957aaaa9e88b6c20b6156a586b2bdedb2840d59840398377436544b9cd6c3b92f70d3c83bc97086719bc03ce00b08444559408561c0fa04b9512c99c50933f6176f7abdeda8dbcb1b2659899881ca6682ecea1830189d64a786459e1075a828bc444910b5c10bcd0be06ec9f287fd5141ab23a458a0abe094418ee2ad2be2824fefdf9332287244ad3543891be63cb55557b79ce5c754719ba6624d7b380b40e84ff131b02708cc492d8e10911453b4e5bebbc02c7b42e32a1c195237),
(0x3d309d46e287ad81d39562c94bde6a56970a99139b8fd6b59689f30b2a0144f5ba3e0b922035f4289d4e58013666a8124ba6b2b6968d2c30e2d0c44fd4c447869053996e442dbcd9e4605366f80854b1c63c16de730283d7aac4d0ea39f370c968182cf25a0077a248bd5ba257d5e59ca542ac4081afce63ed010d8686ced9016f8ede48d5dc3471b93c7e2e3c9c22880d41c186337cb64d10515802de76ff6f84b7c21969e91f8f65cdd2a1901d83e7da168005c48556612f8290e21ce30295dc8720d6b604df41b9730cd0510108f16d0e29b20ac0b204717172665b21cd51151abf9fb1adb715baa85029781f0945ef096097c69398f30d9a9e0745b659774d1b46a6e8f0bcc06f6981ff52431af55a7,0xa475e5e4f1d6f7aa2996246b9a2cf64108c173025a664f58862cd1ba835675ba5a330ec32c8affdc8d94210d520c88a6f9fa4e35c421b8d4a53ece7849d553ee089d14ebe1f56e7ea7661d706c47ecb15ad908685159269cd286696e050a68c5864b0781929415abddb9b8f577f452f9990c164ef2346d951d31365e88073973a2512864501805b5a4892d60c2a8cc0a1441f62c42c8e58b4bfa24172cf8f19b3fc9bd4f8067136e51ef71804bc1dfb0fda5fa7929844d3704e1f208cb64819fbae4a93d4e121850d4bcb7a58e809c11a347fa1c425cf10fe2020c3ee6e5cca4b1ac9cc061093a700fd13ab5629f3229de7331fb86e9bf619c803890e932578ee09fc9496a423b50f5d8050ad4ff709c13,0x1b9b48ce62445b04ad6dac253f4bc71c0b366c4285be334578da6b10d8aa889f94358e2055f65501b4ffc645acbdf3c34c2fee590bc66a951aa6555237900cfc1eb5e352943575e9b537ad4fb6bf26a93177f33213edcb069a87cdfbc0f48c2fb46f4526e0917a5b00c052764458a09d392cbdfb3142dd261d83b134143981c66db7469b150bc2b0d9b4fe8eac8b3eab3254aa23fa2f966001c9c830d5d154becbf362dfbb373f7c109ff77fcace6699b8b9052afd17ac8a8de21aa3e5acf8d8c044edce700d3694c946778e43a562f398396740945d2a6c382864af0f35a23f9b15bf82ffbf4c1bc9e59bc58be3e80c106f154db602ebb08fc0c8ac7e7f537144f1b3642db24be38615528640e5e28d460),
(0x1b69f4a64ee30b12c6fbd046f0f680221521267e91d49c105096839c036c9b961ad5660d12604c07e621a65b631053d25a5689d6df48f54952cdc9c347f1838f604f04202f9981b89a59cbbd84a53379b930d1badf04a3733228b71cbfc0798aab9bbcbaffa46f98fb989dbaa65bfb2382e5f3cdd259f47632a155c0420b51a6adabc0c41f97ec9ae7200e70f654e131106c30fa68ebfe65e81c98a96cf320237e01c6fdf35790bedc30024fe67374b2f8ccff54b78984ef32ab78aea745911c86ea0e08d7a97063dbbf5e54283e207aa210eccaa299b2ce24a96c37b1c048778546b7b21db5a82c4458e8b7d507eb9b4b52d1611db866dda1a7a35e214a89fb0fe57647d539b97997841e45fc7e56683206c07,0xd0c4af4d82d1fc66e3ade8cbcf1c512a3512bbbcde1fc6baf7c9ca8ad4c51d51e59245d19eebab3492718cf7286aaad27febb7834e54b96083246cc2823e2c1c6a5ffe11afe0fb0ea7ed19aa24d7ab154e37f7c2d06578caaa3f5de6804be94ad355f552e577065496f9cf80065605ede951887f6d844e9b95798abb02f8881f5c5e24e30e284b35b2de7daabdbd066af3e8d45896be0d15edb33ddf4adb4ab5dd8cc19d222f709892bed829d5cfb93f2fb311b41e216d4710ad79da62a10d8aa2c9c3df5b79d7f69d6237561a09a5f3e4ab6d2f45b7da1ded752a3045e9d45ea657ed3a04850265fd681b924a1d3731c36a0e4263e388a5abc8391e674544bdd88f783c6fbf744e8f3af66f4d81cb33f357d3,0x6ef2303766995782e6e003a70a008ba72fcfb53ede1271b2c1e65c81bc098a94e121348d22f0af4a906e207cb59ac089b6b531774e733bc23fbc2cf35f9a8d4e4d5fe3f1c865bbcb0b348e1e48aba0d6dafa5064c064e26db967973ddb9bfc49e5d09ebfa522d1ae35eba6d5202644efcda224927adc9829a9eba7ce4b4c2f566d9eb2353cfda83837aea3cc2cdd4c2692c9d47dc102ce3e0f8cccc68500f651f5bcb2907cff9b7f47023a7ecbe42ef58196b72c4ba7da28c30a074b356e5201bb81113a17c12a0fc1076c74d1b1bb343af3ae29460a8493674d9117e217d6633f7ad8732b92558eab429f1ff7c9153ba819d5a5b342014780c29693fa8715f57e69af04864032730e18c6f3c8906ead808c52),
(0x208dd2857dad9d264c4b07543e24b82879175db64d2c79535fb2bc494410f8c23fdd692f85d25a496147f58c85a36389cb46c3af2926a34712545f97e56ecc3a425dd4e638864a0b374aa1f10d842d208be9f90de8d58218cb90597223b49054abc8f01e0f934485aac53b4da58d3a3a2b71118469cad24c5c1f95d44e6d70f5ee3bf4e8e58468f7f275852b8472cd27b9b867ac60f6e7c2e7ea9c91846d0859e057da4ed6cb37a9f577554a7fa92d92348cdb70f3cea80276f45638b0e7520ab0545e6923df03d0b61f78a123d3cb07809f82f31403ac9e04af3439e0e4e18ce60de00d40c4bad776d6afabcf3573688974c56456a2c77ae7ee0fbc67fc49a10ca7898036a4ded424f41034bf6079e791e49f6b,0x6c5882fc77c947662f78a1f92e103a8aa27a969451da1eca4ac84c1215424c4f449e347952c61c60cae58d3c83ebe720d2017bcde2f24b4907e3bf919458fe268be321c3fdcdf3afe16bccc5a0402965d4e75660aa1a2d992c80bd92c28bddf85f95d685737d11713aec20f3734c7b1b8400a34726a439e8e6b4931c1b3d6c1c5859110d57640b94e6cad989947fda1cc8b9d671b7dd71e1ed36b65a29bc0c300b34660d2bf98cb745485273abb46233180f54a0c67fc7ef180242c7496ef772983458624be01cc849448d8cab4cd46b3ac745ac30f66ea651cc97ef6cec7706b4299c575d180c0eac184245ac334adc9a8648d65b716ce16a510d4e699754db81ff55090521e5ba3c35031c6354bd14e78bb67,0x57233a29e565289e1dc6bbce698dcbaac8a3a311e32a88ff76acd9a55f645ac2d5afd38e60d57281e630718ca8be7ae0249bd6e27a8c30e1663527cf6207d919e7f807ab93f69328e7c6a02e58fde0d7e787003ee5d242809f363ed38112b6c2b7e767cda31816f607c2e598442ef7e31f70e7e9342015ee46efd647b0f31756732eaedd5233945027141b14763814a810c41fb03b8fc65533bb0d9e53fefd75321b877704b57c232ef6524897bee2cb4bc2f07fdaf23e65b45d30e7ab2f108924b80084c1989ffe896b6145c9f5547d5fbaeebc21ca97e0a90e54288ac0522433a84eb847e1b75544e1fac039ca897108fb229cd0739e6d739abb5530910c41d71f3b865eb7db4a108396bb7009a4ca0dbccc8),
(0x2ab1cbf41d7b86a0db312ae2d097c38b698ea061df6ed6b6d39b2eeea50e33a52f06faec48d56873ea9ee2361d40b0a2769a24d1fc3bc9c5acf6aa965bd13b855cabe42076ac03c1fd71e80a9e526438a62b3907c9676b0511924684e0fa9645a1c331c4e6bc8bceff5ef7069581cc184bdb0421ad4895661016570dde630974b3a37f530509f3b405aab773a7dedf876b06edf1a722b0ed78adcece88d54f77f1d7c57854d445bd51112d02a60c4ecd773ae5c93cd78883ebdd5cec7244128c098fe3e457bd53b27457335c562e38903efa525f8fc88526bdffc499266971006d4a210ca050e35a7a8159649719077d6e58ac954050f3eb86efb57dc52d8b9efde74a6fd5baa874464335c2a3a163a831ffa55c181df,0x17907c4e616bb154b077ece260e95da22c9ac4f7a9ab7fcca820032f3f5464d8b175a21bbf82502e594993a202dde440a50ed5f3089b9d310aa80faedc01f0630f8ba36c37bf00a8d9910cdf71b2d436acba7e39d21e61fb427b6aee4b33790bc08a0d6f5c06812f8e4067135c4d49ee36c6bea0ea64e6109e41d5ab081e877c51f59d648119084435bb25f42094d19999d5d14723297438ce3503a6367c98c1bec6f4900f0b7c0943785b3a18327de0f9dbd85c254d5f548e3376699c2d13bd3423b8321f44943f37cd22d778316be8056cd7ed4c627216fb6349ed8f508ec1283f609bcc1b2b2c389625d945a493648e874ac2ada9e22f0b73c5bc85c2bc0ba86aee69d1ba812fa662007f0b4e67fc69e4bc49556e6,0x30e7c7c4b5eefcbf19f8ab4f15642f297ce0f9948482a6b8387019b0e74327f7f08653eb4ae9a38ca9675f7047ccff87201fd518fd4fae107f407e894a55a17e5bb79a21358d5c7074f1fb07262155957991f27baa79a95aa1c9e9be27e8d5b3c6d13c2a4167a89c52339f98f4d7d6838b6af71919f0fa8f598746ce8a4e3384df1420e90ea878bd674c5ee8926597e94eb0680c696288de91d19a542109469a74633d72275d93b465817f5e1eb4db92a16d48cc66bdfd8dc98e71414b4dc62eda9b9816486b21da46308f07231d277c7115ff869859a3d8b55d20182ec536eef22b04be4bbd34159a0a63fc140fd310c527e7e284ff9652824dcbb91c58b18647fa7a5b3a05adad774931db8288c0d64312b6b7eb25),
(0x735deedce2aa8909284a1ba2632616a3f67b25e0777fc0b0864a94115a81200d99d31c87f9cea8ff393ad3c1b98b8d4afffb04fe69528e77e61f8773ca9aa0959d2979aeb8ab4f2770988ac2b14f225013034b5aca79336ef23b020d8eed1f8ea7db31bbce7bfac8968cdc000a7d7b3ea6f91069fffce1b289f85dbbb9ac1ccd18690b4c94dda445b2500d36fd9278587f307abac33121d8c52ef2d0d5ff567df16462c27e11d5ace9dc2a069d3625d19a6b0b29a7a398bbe63341993bf6d77e1bc41cd9b5580c2b737511f8dd8ddf68098f98488a265bd53ec12139c11c84018cd25bebeda232a678c4cf3b344e4a17ebc9f889b1f640eceab4d25f1682ebeddbe69de02fe19fedd2554333da5ebba26118b3059ee3f5679,0x3a799c82832100beafb48e6fdadacb856041416a118ed005fc53b5a67ce78dbaac353de0e21167db699f1ad71ca207990f5cd9279e36f39b0b59bced8da53c3b75dcb0d41fcbcfaa7650fcfab785726c645e914b9fb82df7f38776f8d68102abba054cebebcbbc2599a44a5b4cc146f2c8af1495c626048d1491e9c35c765109947ed944d943abd59901b8f2dd80a9cc4633edd089c6a15a6801bdf90d9ae9aa0c3c626404c90bcededb5c320cba87f64ebe1bdef15a33cdffdc783adfc00a18caa2927435eaac6fa14436fe28eda5486295afe3c0066515550425718319445e45d338b1c11d2a5ea3867bf55508594af96e53b78be59051cf5a553a5e9adee910384d38c378d8fb9180211781bf6d23e86d14556c5eb813c,0x3989465271b50e65a6fd045fae19650d619cddeeb3cb6a002caeecb16973fe78cc4f7170781878ca092eee98628a6a94bb7342d6045fd3be7f0b35a592c79bd92b9ab1752d596349c75179497e8bd1fe6761107ad1ae4772c66f04396fe5a7108e4b78cf156664ec8e44e8f5cb95e91c735a3da0209f2857481ce24390ef99d9671ab0a4f774c428eeddca9df126d1ad2617d60e640f4f31d034f94b0434d2916d801378b2cdf703f18034b99552c06de4962666d1e42046a84bf3112441c9055dd50838c5cb2b7c58769e8c049729f5bcfaebdf84b13c0cd0a94c95d7d64f92f0ad89fbd7bb00b50c44347e854a6e2001bdb270073e1f1ebc4cf3c4879c32d24b231c27ddedaee86c908704f163c07cd945988386f3ff700),
(0x910ea16fd737f061759a7e1303ae4a0394d00335e600af65743a118079cdcf2f59e38325b046aa5938134974daadc95dc72fbcdd6aa97f861d66b0adc544bfdd5e25c03181cdd57c5500aca8a034c1e2b287ea655e08b87d85add5aad02f81e7bc6a08de65b5bee8e9db883645309a505cadb575679014401e9e3acb238aba0e98ab43e7004556a66a1dcb3d9e49e0c05341380a76bd8acc41738508b12afd78f12003a5bc75768ae66ceec2b063d29dc77a3b1a67d2aef3e77be1be0fde5bd79ad5454fd8f84201fe03c642741fb0728846d4a136de5e6147d4a7c727dafe19c88d49bf5b4f822fe66a97d341baa0fcbe7a6edd6076e2118c6fa8bf3b35b507b6941076785dc1d513e6f9461694f9065bf5cf6f40e1504ef6db3,0x36fe598f524e261078b002c9604db28147497ef3a8516ccb4921e3cb94a38e6684416e4f9b93de98d3da377988520a2daf4918c4867b21d76091a7efeb21243c7540d4ed16a95d3ca4e416c45d2425c5fc0d469614c24e4e926f38cb55595c6e1b5639ee4a7930b667a85b606dd46f23e3facfd80e76a2742784d4186c2b29fccf58a547e5a3e6b7b76816eebef206728449b2b11a6774eb6a3ed13d938481539698eddb0c3a2ee7c03dc35dfc1bced5b169c32e2ffcd426a7107a43fa5ca9cfa570725c65c4f0d3ee2cd55757efe60a93d87b25753ce0eb615cbe27b635fdea50e4f0e1e4ec8b855f3a0150d9d7947fcd5903d5676f3b985b6968533e4b85ddd62ec37153072287430a91364dbc978a457addb188e7f6bd70978,0x41f7cb1ebb8419eda4bd004088c1f5ba4b39def590028ef7256a4ece2493e5cfa7da8e4ec2722a08a0b68fd377389d3930943771a67ced5277ebd837e9b7add341aef7fc43e665c8859fab12eac380edecb00d3689dce25f9e0aadbf60990bd91c9d3c8111155cce7debf1f679403d5a5bc85db7888297e1c12cb46fec15025ff78206701ff05299c7deec63ca2cebe4df5ecc982800d1bbcd7d004633383e6d9762c69c72af47077c6805890290d99c61e59246ea479c90258c2f1b87d5c849caaf79fbc27993e970e3e51792596634fad26998d26bbe5fc60200567f2f4bb4d94913b805a400fea8c6d635f42d5c282def1c3a93a662714c42a72aa69357c861858b275fdf5b30e57c78ae1dc93a3bedf40d53bc8998b7236be),
(0x2443a85bf5cdfc185d669f84c0eb9280e53400cd79802bd95d0e84601e7373cbd678e0c96c11aa964e04d25d36ab725771cbef375aaa5fe18759ac2b71512ff75789700c6073755f15402b2a280d3078aca1fa9957822e1f616b756ab40be079ef1a8237996d6fba3a76e20d914c2694172b6d5d59e4051007a78eb2c8e2ae83a62ad0f9c01155a99a8772cf6787e102fd2a86dfbe1cfdd0ddce416e43619e443325696f9d1b69e9693979ea3ea0ac24b85a23b3979c2541e5164d864585d499a07a2866a6b2ce01b472ed74b53596daa5ef5d9f2d5e5fce60ebe524f2b3640a6555bfd233e47615021fb2d16f3fec82b051f0d706a6bd3030eeb9f042cce40e3280c96f4d1b36a88730054a0518fe7b1e300387363f415092948b,0x20919451766ad54d6197003d93cf652b599846a003027c51338c65e6cff583c61119ddb6df7dc67509a225eebaaf1776a3b2c3dd781a2fd823177155d38b84cf40d598dc8a7fcff48f6e8a1b761ca9a71c5bdc785d4274f2f13ff9618edcbe4388328f0a5235eec7bd61baf66dee7c9d76b5535f3214cb53a4279ed1a20671cf7913ae97840c1b6e44783876accf21fe83425351eddd15e5acc4c1a45d531c771038d3c7e418ba35c9de8221c08909ea4d3e4fe24077a4ab8dbdfbffebc479891b0e440baf4a819060dc41025fe7760608540ad7049633d4c036b9475e22115023feb7811e5d9ffe20cafae415d666a51a74f6ddc6d246fb4b64c73ec70abea286e7cfa0ecd54c6335f036315708d251b110d1426c53e2078da29f,0x216bd86a221e2ca4a3ecee57dff2c0a61b5daff3278696a33c7daea01c1d37f3dbd68ed1393b3590d73b931423b2958f6642bd3ea3681d6141054eb96df4893baa7c06d8410a147348385305a7675a062da54209e60e6a9181c70f7cc35e74c4ce3b324bc7e961e2a70bdd410a4792437f2e77ab5f1ac809ee9d78ebba508b98ffc44f3192144f3c396760722a444a812ed82179db110311a4914611cfc0af3d04e5de3e50e014e27dd89391685ab7da3bf97068a54e8ea9dad3d7b956778bec2996a17d85537d1803b565dec184645e0924f153a2a41a8f2bdb22d5ea1b5301e6d281ee22af2bde3bdc1f948ab7b0e4c0d2677c7e36b1bfbf327af8982b76f33d5fd8c7dd7457ca7fed81a4a15dd6096206cf55699423f9253d45),
(0x20b90ceafaccde79fc4799f0ca1491324ed1ecb968a2a79122f81972bb7a2d7cee8712d5c083f0eda06659d21c54b42ce7af04daf2cfbc848121ea5b334042482ffd041b2b082ee8cc2ce6f30a23e6bce3c629205df6779e50e7f6f34876b78e06c0eb802b71bfd10ac145fa3e1bb6cfa0e82faf3c1cc09176e831c353448b78caf0a2915c4fa44c0a703899266c12924cf527f6a0f6961a04d9430d4828acf51bc9a02d4a27092c80da80f5b2a1e4692c559f2a18d1c60d07a3e268eee4491bd339cc0c2aed8aea818fbd01fed8bf799bbf18988a5d886cfa124b6458619911f08f46e4a2815f066536955ebcbfdf9b46f7bf4968ec85ce464de34aeea3c53c42978fbc24d72673d95ee42431101e7ac64a281e80e62c16395ea457,0x18111efd74386d45df6c1de7a6c382062baef7291e0162ebff80bd04794dbcd9acef3e3eeb552174dffc69d561331a75801b67a20449f5b58f0d4294846cf84abbf31f87cc14d12a5accf0e1dde5ffe93efb04f4798df08789e7952cd878ff425916ea1b1ddd22b9359020bb414640e65c80d8d4d3678513c23ec1774f9305c664885cc1ee9802291604ce0a212f390c5a0f8be9675f1e05ee2a1fbba319b52e6c7b4462415dfd3354a02942c2a82a1a037048a880a723ffe63ee2775f729da1a39451c82c3c7f1de576be1af848594c06f6cd6d688ff794d540215d30025cd259ec50496031c1d25940e96482124dbbb96e8487a7dec5fbc28e3d9d0cca747abedf1deacd7a335e05ec83f54156de0d99705402deaa780f79daba73,0x261cac232ceef02ff38d621715a5c3078571419c37b5622eaffa6d63e8001bd1d447650cf20fb50a13af8dd7df63a66909f494ce3ffb0a49ee2f3c5a875a77f3742f72b134a3e91fee31775df56a43987b17383f15270077e1f16ff57fb396eac727bee7bca8b690bb4b8b5868519ce380f486b4c2d3f1aa93f9e574180f60e6bc14969a2d3f8134168220856f4690ecc9ed2a1227613dd88d234beac667493c2ebfaadf2546343753552d2b270ba4206583a7f26901564ccb62cc6987f177232074ea4266fb2b0fd5e161949de993a2350e2650538c85aeda88adfd30f307c81fb73c5ab1095dad03f938c357337cdc6351963dce068875bda14211765a537e848a8c54c5e30b44baa10783319c4c19ab127c49cb05a193ade2b21),
(0x9a115c1456db3f1743d07fb3003318d70a339641078fd4fe0aa3eab0d953a4da4c47eb106ecb665c60016ada879dc639f42dc4a19db8452c4ed2fc311b121e1c41f5613eef5c43424eda93a6b63739a2894b8aabfe9fec43f52a2bd59b5ab2fb92cd0b57847b7fe3a3800611a8130f0ea599cdf83255c9115d04c6e0eb28d5e01e3016054a62d173c4634c46e7ff1f1ea2d5c2fbd895a83aa453f66f0420109d1557ed359e2cb49e4ac23cd3475f7ca61c15d2b98d52659714de3205e905b06e0cbbc88d1fdc2442ddc1a8dce7766b23fdebebe80867498faf59e385b81b1f860d535ae49e65731884b3e664f1ed9e848046ecf09b9e63e88bb43f990c0a2851bfd8add50b5620267b11d264eb078ea1f93be41245145dd3359017cf2183d53,0x4547cf101eebc2dba7e0dd9c448389a8c803786ad5aed644003cf9fab5e42d5a1b8aaa783ed470b720c3675d64bcbc43b4a3bf1aeb16b7a702b421d94ff507085e7cc1bc4243e079ef9a5217dd91755ea30db8d919ff78fe708128e4d59bf40db75028b0ed03fea850eb7521bcfb77ac6894a135fad586fc664c44ce458306493b0e4901879b74654be3c09137ee9bb0c170376c004af55c2195079ee117640925c8bcf81e4c99e7d6a21c7ddb8bb8b5d94665d7936661cbf56a3a322a4bad41ee8e615338d9dc6980c83d1a5ace00adb269ef981e9d5efef1c17dea0a486f96464631c94b272dd1e66d44ad2bf25750a05723649955b073291e65cdca09b7f365d83ff66747d3f9160d9fe01cf65455c2d8a3a95eb85dd36735b103775f65d,0x59c719ba6f597d58e487afe3cc4e838cf1df847bae9f4684f0480da02280d6c5e532b2869c49a987b0f69e5b792ac0c5b487ab0be62578e79ed838bbeea721cfcd0c5a26adb937a8a78aefc9564829843e906bd85e04c58d8696298f3d1b28222ec342c427ce02c1d4e8e93f6559aca3865d6d2583054d559ac092afd886882162b0968b20fa17dc8cbcf5cf859b00f92341181c0e269a9b20d8c47f1572c3099b511b0b421a99f3e3422af54a99ae26f1d37ae381131e63c98077595df293ed3f82ba6dd1e7bc62762b6ee89a7bc47e32e9ce598d5062a295de4ac47f1ca0498b85299b47e14dedba07a15296cdcd01e61186d6af034d2622073303983f8a3f692f051974f6bf810dcb1159366f25aa96be7e5713e1b42a7e86e9e147527e0),
(0x73829c04ca9cb8d49f48968a3850bcdb8afba810cfaa92624615cb202367ffbaa70c10e96df900d987a3b8ca5bc1f40359d60df8e43356aa9b6d9f3511842107e22c9e09d3317ed254d20e387d1de22309a2dcd1ab14e29d5516c7394a4a6eca6c19d3c31ada27dba3005b896e55ba4d292a0e72a877be518fcf58529b954d8fce603080359f41f2371f446606dc540954109e146d38c96e2e4b2a678b533463b19271b10189794091be9ad36f9d5abbc6b4296ca0cc47dd6a0ec0d6338651acdd7333c89f86571087ba446c5bd5f3b07ec370ba638d4938ad4d732a2004c85ca9677952cb1769690912dfb55e94f7a6a98739e3a14e5a49e953848e26bbfa07c89731586a0a8f5360d0f14f91a855814af5d3b446a27673be10c5198c3a280255fc6a2ddbc12d,0x36a51bb30f5787883cbf9a4a01506cc762f08a76e58b8b0dc3364af323cf5d7a27cd71fb91db3326429810e91596e8ee3b0c6f29b87678dd5a76cb07296ecaa825ccda2d41dabfb5501272f3db1e33fe49c490f09724d8ec57c6bca7193af68a1855c7bc50052bd95da176a5a293e371f161786faa43871042aebce5c2f27714f06b1ec1e1edfdbd7115032fa94bdbe77bcda0b9e644fb6dbf28905c75039be66e0757df644af796290e17472e0bf592eff6a140a35e2e336faf7f561334d13ebd7e74f7b8200da95a2e61d02c6f006b0969651234ea413778dd41560720770de93c37636d4d4a8baebb6370e6e22c983c18b3b2afec5eff43edc3df5b6eb3bffdfe2228309721bdc10e15380bf516f2f53d90c6a030f140d98628100805a1454c5aa929dec3f4,0x154efb067d5b6d51b6f72a4550db1d1540ce80c57a47e3c8f3d6dd4363aab183e23e363eae54d7678bd5e887368cff98215d7db71f54603ca01abc3a86d994282a985dcc3bcc4acecc3b84c2f8c4072e8e229472e3c040c1eb6b60017f454eb1c7ef39f82f18739d3655dc1caae99653e21a31879f7ed932dc5ad29d67c124bdca5e9b254f4a26210083bb024f5991600dc42044e95391c6a2fa4dbcde66d5d6dd1e63219dd46e1eb9882eba7d1dd2eb5b319747effd42183d4ff537fadc7a8f250c61d56b22efae22eb04687ca47d9585790823c94e53e8eba7102765598c3321f933864312e3473aec43b6774377bad0c0ee5a9b3eb8ea88b4ac77e14f725eddf7db28ae784fab1fd1ac34b0dc5661a44647dfd4ec654a60c68f07165d067fb5a896d8ab1431),
(0x36a8c46a7dea5737a344df51c213d470cbc67038996502a4bee6797e9fd53209d7546e0a19f1a64c304e575086ed82f4bd813ff21a5da91af62b5d6a83bc3f0cf3a83ad620bd86bb3db770d50e7875ed785d0bcb72b37785860098d0818fff4ca80f5078fdb132090266fe8ba9ed26d2d1b4cc9bad08fd7ba6f9500e15190c5579b6a384b4d437a3ba75f01a4ecbad83cefb56fa2905452522e7da91f7a61cc7a08c29577190df544b19af92e329240dba294c45bacdb10df3ae6d48a3d0f91d4e917fbebb8bea7a0dc26d1ebdfcfdb7fdb43663b2cd1cf30fd3d3419f67857bea670ee60f72a85d58bba5fee05bfa24a4d972a0b481b42e0fb229895cc128accf87b9d222739545c0b5bb44dbf8ac6ae726f37e04b236c9909c94a02d887c4777bf87d2d35d86457729,0x350d22b9c8c076b4352a6b9ffb204f047cb11d8d06bf018422d824162761eaccef3e492d3df5a3e9fd87c7899b0543f1a78a92112ebdd35e965064a2f708430f7c4c025f328dc4d35c01b750d4bb3b2d71e246cb78d5c557e0ee3db93695ef5ac9a0661070d25055c913d26e6b69587d2b5d0d79f8ba247e0b840ff429250627e0b92ea8c976f49b3638e0dc8decb5e66a53e46dec0114352ba50778754438ee911f187be72ed3ccdab1af1bf28b31fe3a154334e741e8cdc0e61bf651c66d498da1b5aacad3b054987dc3e9f0f7ec2fc8e68e5264497f004623846f1d4a8ffc19ff024c703c8d2ea25a1a032bd868d9a8802bf580daa2a24a0e15c9c8b804fb652e2bb4b53ce8a08169e54a7ce75bccaf5ed830a08dc0404e0ba7cc7ae087e26526d7297cdef03d4e90,0x26b44b48db4524eec0971ea9fc9a6fe1d2088b68bd2f9aba24cb36e652b5f3888bc15c29905b6b4798cacbe3e109db555f949e6dcc2cef1f271d7a2e29b44f658a92dd0eab723c20666441cb44ead4d552ba2293d199a0bb99fa938ef06503bc49c412ee56adafaed6a57d19f907e2ad89e9418f6530eb473367fcbaa650fa50c94513982572531af94823a10e8271b602f9d1718a1b4301f8c7e1667c14bdea241ecf2bdb5cc6eb43d8745f14afc7afe45fd9f7c1a184132cb283bf5c711c38ce5e629b25402762a8c1a09d742b6dee1792cbefd659312157000e602038d18ffa445a5dfc44dc40e0f2d74f566cf3832d00a9df132294d49f17fa81a4fd3548bcdb46d8eaff82bbeb24e428f1a03c2b58d7a193bf105299184db94e433f4af741f1dc6b6a500f0b0138),
(0x1cc4b3e8603588c0db789f3e6c51e62797d6671be9690c0b45c544a59100ecd8937188730c8c79fb677577c8b9e83fb096c58399f6ac20848dd91df6dd7ccfd4e921b31554ab92fa992336c594e42ca42428b925d5f4209256d330259f5d161e0e16db622dbadd1f57d92a731eeb339f91aa515df5407d5914983b8a9d0e61ae7f983fa1c248b49f0afc99545d6d3eb7d8c172e7bf42f0b9967b716521cf968b8c300b7c477d9ad72f68f3d0f56182f2efbe98bbe4e1010e4d320e8f2f3bb1a355856454eede5d27d301ae38c226239d9b7cf8d499abcc6b993a4cdbf8015c1743d859ebbce257cdf9fd72485f205eb3d9677b3c07588b257ea6691d2c27569ddd711ed90b17fee4ec03b1345770c1c286e66c8e19dc485bfb30b8d7454f388cb3ee1759b89cbcca09687971ed3ea1bab,0x72a726765ef64fcad935d7d7adeaa59d579a1c735628ff191506183e5e0f994339d0b75f27a2c38cdbba75846762ac24ed059677464dfc060862340dcdd5ca0bbd79e050f3fb96dc22abbb514ca3fc9f1054e4f9e13b7e2ecb126090787e68a06f8538e38da7007ab258b5888fc80b190fb188dcfc2c261c8277359945178c5dc1c233de16cb3a8e17c2aa7aae2219fee57a3c4f845dc6afcece61117d089b81f91703d46205083ee174a61eefc0b42494a6250d619f865d986dbe317392f67b89a98f5d92a063690ccf1808a83776ff9d2e382205a2733d11dc50650adae50913e3bd030feaa922497eb6818e4df609d6c61e962fef73aede8563e48d43c6d2fccf7139dee822b47fe07c9619b13cfc7968e2ba79267d39bb5d78b1ebfa66d2e643601fd782b0a5a94f2328e3773ddb,0x42d3af1363d1f15ae17fc08c7aa11c4cd8ea208e15d7d3b43e3d63acc828e12484240690553143463fcc84f09293939c3ee7aa8445150ff9d4dcea7b03bf351893d458d0d06d60118f9ac7f26f1f7b3756af56e21700176e28f8e6012681bc107dabf057a8545777f90620bc05d69806cc98ad3f66d078397e6548dd583118f15da2fdbd15d9f1e7f63e023c58bfd4e1a81db6b39582acd8d58700386a27071dac7f2ff351f90f3a83f432aa5a8d21689aa536c90df0d6a0c9de106eeb5208a96f116a0e8b9827da86e37e83f67d1f436fb8ba0514336ac65e4060764562cfaa12713b5415772ec42b8fdffe12fac35386604171eac05256cbb7010a49cacab6e7d53c3e8f870d4e4932b8eec9babb5613f508536015bea5e23227acb0bfb8fd4fd93fe0612fc51e3b2907be85360060),
(0x102ea532b61e1cec7b73d9931cee1176456899ffb34b16c6573ef69d21908539d2efdcc0b70f049d6a321360e892a3d354cf1a069ac0d24a8fca20dadc9634e7c322f4bbffa082acf623cecf23c0591c5456e8254859525250d6cb1529a45c70e7ecdb6739b91c61a16a27e0c1644d09c1efcdc4d9f446821b95a17df85816f227c5a3cafd48e599762e163f748d734769ecd0a25b95a7686c9248deaafc78252fd2bb9c90cd725590318e8dcd5d22fc29241320e9a98999e61c2e1ad89dc9d6c78b211f68607f19d0cf8e2d1ec3107503044e886b7fa370fabf997cb0dc60518e86d9ed7c69941de3b25b86cece3c648ce46efeeef71cdfdf10293cd0b2fae5cb36b681aa34336283f0cc33d799759a1d35ce65dfe928eb369b25e10cf5966172062dc4d776fe61530f5a5114f0d431cd,0x12986252502db1cbac49afb799dd31f6c91a3beb196219be68638778b23c748b937c7830f50317baef08aa6fc3da1fbd1458885a213db6fff0c11894c42436b34a4b4ddb068cc5f4bea9cb113b28013e83e1b8ca20e809a13711c5a4cc80e75689517fa633bf25c4eb71806aa9f02380ac384c52177ab4e208db27dbfd1af83847b4845a10c7c83da948fe7ea3eab35a3c2133aae542b49d29df5bcdb527c528c08e3811030cfb1177570746feda9c48d762a50abb684d249da54fb5acbd3de3c66e62206628b04bf9566aab362abf661eb3ecc1c9a856a36a48802cf74596e239e5abc4d0ed448a278a492d4d4e0d59b3d3599d7ddae2b0b95972767b2401000cb4559df119f2deeb3747ff787e85dfd932ead78f44d8a831471283b63af512498acaba094dd4556e6281bc89095b62,0x59bbc215f419765b836cb7f04fdf71abad0623058659935fc19cfa7d252ea3cd2e7ee46abb144ca870913f4da41a00f47ac2ad525aae75535fb523dbdbc70ca6c7a9c9a789fb6a1df75a290f32da3943943118a1a2f154234b48facf77f232579f0a7ee6d9460b4d5d7ec401666d3f10635b9ce6c2c7e33e422bbce7cfed0ac74e6a84f8eda0d913983f5f720809c3f600a1ea02c61cc8d8c846d7cffba9f52c5364d31152109d0ad95983c39b08e6bb36882dfa0c190385955c7f515cdf3cba956ba51924d983a274bb25dcb7b00db674db87eae55a195ebe4f3cfd076eab3733c5d94eba7b5435bb2bd9af113266f3f037afa95d033044ab37dfe85c7e42b16bbb9948b8c85e2a36464c0772c6da8e120384fbb4c0187b2c5e4dceabd907c7562a6a4b4380ec0a90d472aff8a0c3336),
(0x295e4e9e78a3512ee7c473f8ddd7f5b1da85dc9735e7f853c06f5cd0471b05248766e1d4c4b92b6b2ec7cd9c1fed474032f183e75c42e8574e3fd827a02319756ed06fa64e07e3af8b28202376c42b8db4f73f6bb7491fbba0da699fb4b945b53e55780e8e076136f17571bbc8439a14eec13a86b8b240f381e66f9c190ba980c27e76addfaa07bb64a6e72dedc3cef05320be86dda2bebbaa7f2d5e18d999863a2b196a415229002b92cad6984cfae3012bae24124c6c1379178de0278ab097449be5ecf6241f676e102d8e774a9d28bf30c6c64d76cf22427c7ad4b47368eceb566c9759371c031eb13059a946f3841e3e22c5aacce9725b42216930b559c13a140befac51631da11a77c236e3f8073e43f57a7cd9f0e6addf52287b8076fade3a0571b04ebe0128489cd9bf113e24821311,0x1d46128b11b67b6449a8e6626c60f21910d5f7c58a220de910ae180483f96c42e763093fbd50228fbe082df2734344888f9dc8cec94e2d36c522baf5f4c5c8791665076027cce90231d350d9802b59a06faa34c24fbabc841252b8700b9a0720a9dc374c6d0eb21ba0225ef1a3c56fab2541d57a1a6ef42101db0443fa24835fb79b9ccfc99a278f5585bb2691b0730ce68ea9455b35e3145c9a7a21f280bae033ea51228986d6b0521bc31b9a33832cd677d79c28ea4f664442916c93c4ccfec54d288e47ff54ffe73739f7fdc539c31df7b195b297de274ba3aba084a5fb8141a5c2d8f425c3fedd50f52ab820ccf545f59d6bbf8afb6d2dc35af14dd97ea20539b8c6bcb6dcf8d6cdbed672a815086c48adbfb06fb304ceb810ea9240f9bed58dbe55fab3b186db06453b94c6dd1beaadc7,0x23216231d5e805cf16897afb2b84ae74e6af44b71557e74526845891195245e7b3b9180ca0e59d67dcf8a6e6e9fabc4c8a118d6ec498f91199adf234c3ca6a0de91c32399edb4da8a401d55596881a9c6a2b9aea94758ed98c99e7c65639276fc6f3d83632fe238c280f10ed2f43e33fcddc199dd94d23235bd8efd56f4a75001bbc552128193b0e65b9ea2be3910d45e196b5df6c0b806c677ccba443c161fe8161b3641e5295ef75f0aa1330daa847b37969ea67e812834a41a58868b4562d7b3b15165568a329572e24d4ca4603b2781422875d82b386fc0deca6083b895462480a6bc7eb844ab728c5aa4a7c5fcd9258eff2026c0efbffa75d44b9c3de45941c73cac0232b33a103e190ef250e2f82c6640db6979b949ab6c3ebd19d04f2efa0efaf8f50434e0968ecfeae95a4185fce7e),
(0x38d91fa06aa3f9802d1acb5ada1d9156a3238b0df9b95a23c501fb9711ac92703ece51b94fedc5dfc3f2399d8a24beb8b08b425a94efbc163e63a217dc157cdaa2bcb786d5cae972e1b9bc71b99b9e1669010f8b6f5d152003ff52731c65881f2a92abcc6657aaec0495f01536eef0290039ef17eadbacdc53aecba9266c11daa80dca0b0308e223a5fb6fdbe16cf21795fe3755637af7a34c60d17651b2875c32feb8032f8d6f01ae6237391842255112754902561bb30d378d0445438d1b2dc4630b550fb2820524dd712ddc1236e714d53b8ee123923947906ba29d2e7aeef7196ae3a46f9117a88e60367bd6a4a61944bbe2e4959e10a631fc8439480a8706102e73d8203c7cda74caf468b2d15c5f659b5d6cf73c7b92848f3ee808f6be930f71811fa0929b8e159b34ac1ab7599a763da3a77399,0x28f03c5bc665077c79c260cb42cf1fb1df19e1f9e7c2c348f12e0ddb72a09c77958b82b60626a90626742422e8c9c9f46d5b9f478a71ef7a7ae46cfb4ec8800bc252ad677b10dff522ffa4acc7ec4d175f563ad850a40ac19f072cf71b4bc0613d703b3c14160281a28ef7d7250af7581edf7c6f215557f56752efb1d048d9d91b965267f42694458ec2afb9da633ee4d1ad7a359a35ffbf5cf822e84843fe59f698929671894f4901efd1947f253d574bbda6ed97cdfd441b6c423fa2bbd0bcbc076dc5d0279dff97ea0e6808dd1a934748abbc5ab98238acefbb378cb98ff6602cc74018b15cc8062cb77b55e9a7df78de2c0170de182bf89b5956470f99bef60c18645617324229a0b01f6d3b10689f48e6a0107a895d6cfca74ef8cffc7938fa6bdbe6255eeb29eacec0240ed9a8db48711e43ebee,0x2d7c519d7ad7e19f887901c6b09e543ab061ce204cb283055368635fbc362818366c69173a5599eead5566cb88138dea435d13d7047b7190aec4801ef0f3a682e0d2678526a715746e26f6a8a4c7ed453f0c4d266183447f057eef7c22d544c4a4bcf8da2c081e6800e7429748278d74b05a3e8b7c8fbeb95b0ccf68aebad0709f41a0646d734365c2691a95f888891d7d9824c08249eca77fab72f4ad80f9a73ee130fe31a28dd1773c50e1fd765bbddeee778653f1b4666a8e904242a4588141cd39be43368a6b65b3dfc8f0092612f68ffe351c8c2c51ef6e108597dc16fc7f3acb3919ddbd9d0c6fba510fbd3306c653cbe0d29b34fdd23e7a0aaac6b1eb8b8ad63d81d9b09ae97ee5487837b43e2b5e8bacca1f114ce5274d4a7ef5a3c282867337d659a09556ec7999c89633f19c267ff504ca89),
(0xe10e391fbce8959cd99d3235a2303d0b9d857e4a98e1fc4aa0b8d4e3d411068ab41d5b022b7711f18866dec59bc4c5771aaddb632e37cdb316d074ce8b1cf260dbfe2ec7679bc470c531629f2c12096756fd89908488a2edca93f0f5d829a1aeb1896b3bc67e5f6f964eba04e79aae7bd94069f1ed160f9524fb9b1b8aab892da44385e3d4a815bdb7e4917c9e649de088518fab4397d665e71c75e9a73482fd06c8af30f85ce8e12ca75bd0d688394ec087f92f52bb991ebae87e50aec19c8bdcc6b2933eee0f112e8265feea9bc43b61e95c768e26c00cac6f9f64dfea15d8da527befcb5e2a6459ec81e8cd8056d737f8f07d8d7a54c3a26f6de2f431a826dd13958f6a03cc5eaa1f6e86cd57034cae2893854afe45980b2e6994781c601bf6eb5d35c9a30858704bd246cb5c71105b0629faa536180c5da997,0xbb4c01b4f1ad012bba1f198109fa0542b3a4c06865d31437071fd023b296544d07214188e21e9499a936fde3da69b958912d0f341c70b879f6c0dd0b3a0c788d15dff34f9002f033ca287bd4e20c5b831ad9d5a01d6a98d79e77626f5ce3c5293ff31383f12c260c1bfe330761cc1de1214f57c52ac2298c7b76bed4f52679b0a57ac8e370957e0267ca069e624525386d6a1e43a459ed68d233e035c638835569eca44653dee0aa2fe9e68b5a4408b727197850468b2e609470f27f58391b63a38411476523bf9a192498a072f114804479af150f0b333eb02debb6f367f266a4cfe26c09b4a2347923e7c894ff96758c58924c47c7b91503157f3c97e9743943e61eda95f8a3edce5808a968574b06940c27cae5b3e5ebfe2538c1b6826366c47c23a73d8029ff0e3b44d6acb39fea08184e55cf1599d3aca8e2,0x48509deca3985380928ff8eedc3feb86f68bb8cb63cbc308510c00277ed2449830a63e2f7823d48f4c77cca2c682ded52680452798f40411cd3bf11d207d7a6ec23b5c5634910e65188357063e5c4f54e296e896094cb1b8eacb5432e8e252c18f6fd4acd11bfe3877b12783fc56b0f56d712fa87b4d6a14e25b6fd7fcee757a49df0c70e8e138901e6b2d250e8fa046b0757bcbe6ca2b6de59bb905f40d20503c15e09bdb02aef2625553113aee92c109d622649d3a58a4290cd109381843383c0953da9a69fd3ce42772e4a672930e08a50aba7a13c0024fd3d5daedff1d184a697515de1ca8f5a7a7f9fc820466de89ff202fd2d6dbea36faccec09590a830219a51c28e82d18ff3e723a1e35157e347053c991d983d73d2739eede9ae380e2b4006baa416e414b241eef8046566ea722fdd3251fc7d1a8523f),
(0xb403b79fb48fddb00ffa55a46010df21ab1f61a62fc95b65453a3d354610e2ee7ade7a23a4908c1516eacd4e1d384e8a6057d79f5dcc9dd259ee916be0c034f0d234f2fbe7c2e435c556f9a54138f4b4ce883df5279561158e1179ed92d92d68549ca870c06bf8a886fb42a088c781be0f7057b522a869ac4634268b0086b88f2ef08c89d22a500fa3fb88d6f8741dd27b7725a90a1d17e6d94ac6bacaac7cf4bd622bb11e06a6ead70604264c298bbb62410c659538eddd9cf0997383177310dbdb20b6b99e94073a21a2f4e7c816748c0dafc2a6e7f385d570490a08e53918f71cf8f9c5366544acbd01c3bdb512c3de89d356193235e189e09ad13333d2b3bedfe93de5161657297916afa73d970a3bf09d443869251402ec8f5177655f521eb01243ef977849a58213935f5575e976e0824d4a2fab904ce77629fac9a6143ebc9,0x24c65473422cf8bfe36b3277e3299a46ef83f8377ae40efd7460469574041cc1a5f4cfc8057ccbaec5e1ecffe2419bc3e34499db902e1b92b14c86aa4df8d2666c95845750c143b3652c0f928d254fc97551f088a6a7cf69b48150fa7081debc904b402e2f3c9f3a08af311794b30d3b4a2c70257ad0a72b97abc5ebea808e87f05cbb082db4cec6fa26fedab9534a361daaf1081d9de07d57a25bf7cbe3c2804cb82cc65f6f9e694283da1103b06f1f0ef5590acf4fcb4342e5cfa0cfcbd5dcc69b09a6477078763a56e814427172caed4da1204a59592f48534f8c1b15611a09ec3cb78dae73ae76b77ce27d5f976e989c80d0d6597402bbbce09fde2e2a21612458e3add394266b98a5d0773b32926c3060a9637aa7e3688aac58a6a8d4d836c2472203e8b833cb51d034837c0cbeea43442271ff4b3075c02f51dd6bde360c37e,0x86f7ab7e71ab4b6328abbe10ba6e2c2f14f7092922eb340794595c89cb832857d8f427c71a8cf4774de0b559fce48d49024802bec5e783c401f04ecbd5255cfa6307c6ee8701374d6c9f28b7e439e16947bc730a9ee8abb23b2566df6453cc1eb4375839e02452eaa4fed72d78c999adaf9b9c98e28ecc4144941df6c9ac5572b5c8a4f6980b7c66cd5894d594838821f0f12150e42968e64cc4d0ad1541fa89ecb6a18588c67635f21cd364809d1b449fbb00aeceea7554d43936628e0670a40e60fe753193cb0d1c6542c7c726bf1c51a9fcb1c35e624acd6be77f8cec18c5c5d97375e338e7df93a1bb160ffbebcc8167c94b790e5709aeef62f2308a9588ae5fcc1dd4bd10dc69e30e71d2539c8259ae7f46b1b68a7b299bfa8655ea54ec0088f45d0eb22641c0fcdf26a011e7a385419ed1ceb634faafcbbc2fea0967bf595a),
(0x4ec1a055defef0fd06fd8577ea07619ebaddbab8b4e817fc4e497ac74ea7634855c1556f97ff3d493a06b9d22cc8a25c8a266e55b909850c07585f9f325417295bf72a4e356543d786560d384c88eb0f1a5b9b1b41515a796e27a557f03f03dda50489b1542f3cc9bb0ded263bd748c326c1265f3f29ae3b5eb6d0dcd03af0bea4893d7c4bf28306d7be0bde0cb2cd0c16042079f46cba74ff10b6f1b8ab76ab12ecae868c1f0ae7b7f6bd522051b2636bd3ad1eab7495c337cd6fc7cecd0246484717a0d3932b3dd77304c8ee51ef5ab2b76f83d8f9fc7d7cf0c748aa52c9fc1be50b16770c1c7fc1f07374d55ff6dde2517de752628bc3a2c18fa0b0737716cea55a34220fb520671db8e8383c4bb57f6a720aa6bfc66baa34c20f8f4268bfd977b6bb0dd8efd0d2ec76dbbc1560dd529d7a018e6fe258726e7850f9d28c427021e9,0x3a0be28b7d25106b7f3afe7174bc6ab4d03092aa909d534d4e1b9fc77cdce44f9110981e65c14b4299d83ab0569090a16064c517d0a8f1b1e87cd143044fb9f0328d7b4c9acd517f7fb963cdb11aed8ca124c65fe3866524b1f4ceb83f8119477bc95ad267cb5c8c070cbe2452df16055d5a218e531ca7918263abf817c742321f0d36cb20acd4494dd382062f8d5060e94ec5f62c431499afb2347550aff54b55534a5a625ed43c7d741232696a4b05708ccb2cdf537b967128a43e20d1e53d7e4ad0b1068f047ffa8e62da1212cfd04e76b46827c27ebaa96abe03d31241949579df2c21d35a39cc2f45364bb0f97f12072934fbe3b1a7eef9e7566b0f726a83e1d05402f96621b3743524e42fb5df7f8a34d2ec8b8f5d13a932e7efd9999d7a49ad128863e7d0445c058a4520f7651724a12b4a970ddb7ed24e337e352a04b12f79,0x3c2802856a1ef42800b9e5bd569a2ac260bad2123202c21d89a08909fec7d1807eb65fd04b16f23470f84a892728bdfc121241dbc7671467959cfe2bedf116e0b24a818469834613a183665aeebfecc48da6af23c450d94b4a9010629b48a30e79b824e891faa88a3de88056255642f4f39ba40bdafd5642a4e5ea7e839d35ec579ea747ecad30e6eec5b7ac099df573ce4b28fe898114bf04ba1047fd153e3c4628582b3eb4ce25b027e06e687d784ecafbb9d6d0e30d63886786585941ec7ae43840133ca70d57d34f938c0adda0c595acf9072b4957ab833c271ef955a999a80a9da12bfe4b1914ccc685972cb06b18457988b5a7acdf03d61ef6d9fce24350bbf6ec2ecdbb409ad24418648bb051c36f7ba72a812bb3b4e3e6952157d266ca4c7f1ce109477d90e08b1252c40d1af772a28f00b0774f813cb81f20e4335dd551bf),
(0x4f419afa6a894f44a228e170cce3ad9d5ccd6308210e11234848b22ed2873349ab4caf9a6d563c0cd10504c0225168646086ecc9045634843ae44f3a9505dfceff2c9bf2f47c0865c490590dc805498d12e66ff74d9b7eac737aa5c49f256a43ed30b1111458098c82dde3c799f8869963e0203d99f051f67f30b9f0370d5085da549c8035eded1bc2dca0b155876f9949a7e72eba99eb23fd2f321b01778d4be8eb31649a0e03f2013dc29720d879fb4d2126efe4ac08a3869239691b237fc074f157b515686f62f059d84b8442f58994e7f2da96a534872192dd6d1be28282655fc929426ccda3b3f970546ff9f086dcd87cf019d0bf9edf3ab652125ffabbe93c663beb26e59469011b74210346aa2be0bf2fd642ec0a061ed9f5e1c1445545587b0df1baedf7e320f30d3b02910acdf6c80658ed8dd33a51c4a5cf798d92a7d1462b7,0x70e20e3021b648fe6cc760f8cebfbe5d8d62dc4db3e29879a91ba20efd3b7fae2901339550232ebbb7a5e8ab511f890fefa855552b263cf1a7984592008a2451e74111902bfd53cae965173e592014cc437b058fb525fb6eb613b3ff14778fae7eae04f53313dbbd2dcf5a2aff5435891904a07a3aa91a6ded4764b74fd62c4f7a5869ea26afcbec22e3c520a8761446d4aeed4ec3bf4c0555c5c10af5361873723a0c1b51948f675e99fe98bf811353924eb6e66f148a39540dba62cd4e20188c79ff8d086a5c998aeaecddebce5e35f2a9fb73afaa372e12f5d0ed38e4aa2eac0a9c142c26cc064795eb45da10def7d8c31a1ea21bcd227409bc179e42c1b495265068865530175c9fa7153c1a89ec981ea9fec6c3080d0d161a855eff95e846de9ab880b939c78570b36cde83edddf343473bfec2b030cd6ad79173a02e84ecb25f1,0x36db600602f826e695e91538287b85f3a6c8127e5f985bfd2c5a809575e097c34c1231f59fe45be79404630163ac474c1323697cfb94bb3dbe14477149d3224e2b491f95fdb1280ff66c2524587b82ecf287b80a81ef7676b086af60521584450f8638b4710231c277999a069ce0f2dca5400fb60ef4035859341c6a0aaf73b49f253f6be1c0b7232f6e03d653190a43b218d17158022166acb1cd452d7c51501f91c5301cac32d81cd8ae639fd3a6a5e294f0347eae7a16ec33fdf8b1648d229b5322eeb4f4e4dd776208ad4c798d7e902e9ed5658d0b6cc16661ad2b30ad8ca3cbb1b4bb33acb9f5edb63c9afb41f46c2b089be99d010d29f3565c0410c2b05e934bf59a1fecb45fa8a69165ed833ea167117a595740fd43bbfd5b03f564cb691d4d24963bf48467f3e6d1faf77e8dd66806a4d1c389fd68a46bd7ff84eef7ed57df628),
(0x2cd49126da437dca9a74aab3f9163b104ddc2795c2ea355912c7f7d8f1f939aff7f868c999485afd16abe7d38fd04180581a5b3f6e29616a000de113653d0f22565c9e8e020faaaecc33c64962894ff0c60a1f1316e0c3d4b02add2fdd6a607950b2b092cc3f8b8e3aad5db53f0246f2e144b9d1c2d047fde149204c9a19b92e2a47adde1c5f09b8fa273913720ea8867a2fbf03da1e99ddb187c18392d9e624dbe5a8cac3505366b3a1514757b3713eed45699aa553bdcb7a350ae22e516234c50ae19c2d5198ac0128ad3cc171fdf7f89917248ed6a14c5ddafdb584aaac31244ddecfe59d5cd700f2db7fabd88165f80622ed89fa9c5c11d7d64373f8d015c80033c489511c764737c076968fdbecad29cd59c6d4b4e054108473b73c80d9254ad5e612c6f413ffa5dd057282475b60f915d929339562752f2295ea7a1fd919d94ea1e2d598ad3,0xb09262d5b8656dba5eb9a7fdc39a6b7ff3685734290ae1cf0e17b7f2a565f48bcd9c2ea7f7e2a6f7d185e2a4817f271ebdbcac53f62754524cf0efd5c1105a06c18611ee43844cf9f3bf8291753591536df033ac1354e6cd1d8dc9dba8f9e4666325507535b4b9788f4ae75e5f25b1896b76f93b60ac8e769dcb199367ad5a654b6ad6341051699e5efa0bbd2e7acb1942afe879ce65c1338c06c06edd7fd8d9e22ef5caf885703294a060358274990ba55700b4fce5ba19c86516f75d3095bc19038f099400b8ca53110cc149dc31a3c36e3175d6d50ccb274c123d13c4ef87be844c2519bdca8cf23f0a8f8a7ea86dd002cdd5b73ba7f48f5cad1be21c2d1993cbd724cbc7a9fc4a1524a6eb8f0fe93c8a9eae64aaafa4c8f5b395dbfdaed52a000f2386f8a1eaa264670e843268135a3ef81e9357d0bafc5234df577d9e791085fac94d924249,0x286965e269a10d1d6f5bf137bc0f2754d27a29f99ed8f75a8046ef6f4b3b4c6b27bc424a4f7292a58a8fc3e6a28fe2965e2a067f61f5700745a2ad8a107ffa3f7a22e51e078c5d76744d93c6c94c5763a4d8b99e43b72c425f9788fbf111e2f7ca2c26e0173afe158ae62b686bce50c2e8ce0de82abfcb6f8dfb1644617223783a192fd6f5ad6245a31b1975a677e0f0e7843f870b72aed984665b3e95dc4ee43cc9bc9120dcba1852df4550867df02b422e672531cfd120732652b6f21f030dec3f6b9d11ae9d02c175a865b96007ffe0638cd0d81a7ef1294eb109eff328c1b616550103f0b77f16e5610cbede0a3dd6f34d3639ad748cacb79a79ef9ff5e371e9966d83f5c5d47dac41674b614ceecc0a33a17b70730a2ffa355bea5889630803c58752e9119a425957682fa26c7d0dc50baffb8f2dc728cc21ac700cf235181efcd2c53b0293d),
(0xff6cf3dcc9c1ccc9eb3ae29841373d3038808cc00a0d4d689446ab4ce751a3f039ee675f222ce8d14cee7a0ff9fd6e864b38eef722d0d956cd8c1c1c9b7322ef63319212c160ce2e2eb5c6e100f36ddb8f83c01b306665f9258e3b9738eba113de5203e536a85c37927d1468707ef1c19d1ea631a5b46836bbfd4a8827b6e06c23519fcca1dd22e33fa8402579c9e3ace156828d3030de525c416c7998c8f82d4ba56c0fc5fc15db61028282c25328103c96e5b49c3dba8f3df05b0a9564d37e9bdef6bafb61114d106cbba29f30227878a1aa284a312fbab33559103fd6b955b0ef71876dd661b5ab12312558acc6ed4d0a78b55780bb742b0afeabb8ff186ed91affc402c2612cd65170ccae37a58f082ce1fa80984ac8b406ce8b518fafd0474b7131c11bf61ac92a9170fb29658408d3e8fb7862665256c8ebe2681f27f068356f3ad8c65995140028bcb117,0x9cf570d025c632aa61eae44b0d9b516fc0220af77278fa80092b6c461a8ce9e7b82d80174acad499a89e397dc91c7d647696097c7dd667534a4a4272e8050664fe17a07a11f28d990d3f54c800ddcaa3d1c21c12204e23a9f18fcbc1e216398d0845b26c0361a6a92ac1456f87b58e3afe52dce119652fbc9cd603b5cd4a6e7658d7406d6aef1b3ef85513be4b9c445d2166ad44e4109f44b0880c3a9c838c1cebc2f36c1844e213f0ae131fcd3c6fce408b7ba5dd4d6b0cc664082136943d58e753bcdce064522ab2a7c0567a5b5528dbafb1eda5359ab0af5fce1eccdc775fadbc9bc054fea71b08843337b38dfb7c77723bc116becc0535cec97dcf00ac012b5abd33be38e0ed24717f11c138fde7d662957e65167e5b03c5c13eb1fd18e09005a91725612c420c87db927b38bec67d57c49ea5ba8355182602da2594d866dc602f01a1137afad5be1b802ddd,0xe6a91f2684d5d339f98ee718b36f8e0ee62b9b2c0749073206ee4e933bcb53c170f9b35835a06a84b257cc08d7e5a0c334976e4a3ddbcd3c8d6e358b8631fd27397040ec46c02dda5bd6d9a266044c0a4703d5ff742c2796495dbf6a7e5c6979889cb136689761dbc9a6c828af0c7847b1adf841d981e7e686dc2aad105b28d4ed1a5f793997e0375e845748cd3455ea31be08a02aafa520dca7610beab2a71c07b6c2144ad1b64f4eac7e6612b29e4561e4e2251210ab8c8c3c2c286e26cbfe58642204903fd1c5ce60e0abb3aa40ba16eb97ca4a647a8b7ea73c95a84000c1f1e33561bad33b468da0a1638d6f717ac2d58e6afb9f0dc053cc7f39db64c1050dbc74f126cd98971824c256d71e585e29625754915b3588b14d307bb3f5bacf71cace94ec3226e9e8ba19246b73cf5a67c09f3011891e49da942a3ae966e4c0e6ba7a97a5e12649b82d7dc15506),
(0x69b1672b82fb419ba866527dd4f259c1794d4f5dc1d8cfa12f64fb077732c3f85a14b285b94df9c98557a901a6e75a713155dbbfc2c7d002df57432ce561e53b72f965cbe3452ce8d3a3873ea04afa9c0b735a28b027cb1f97868a0ffbd55e5bceed4b6d237d2c029dcd62471456c34ce7e20bf088ab75e4700b580c7580f7feb7205941e695575ced1a00a511d466860c11324ee8aa24aaaffd316113d4ded38c2e800649e266d25d2fd2160fc5d35799deef1c9a2b6352582b66b53c6605d637a3358aeb82a738676a748c7fa5be37603c04913a00d907ab6d083be1ac9e6d38a7155438c7c96091f6c8d5f87a12ef0cdd91cdc3949bb14c3ff79b807c3b4fc5fd6008ca85ba18b6d0d76f6fbcb56040d6d4e3b54bb8daf66696eecf40eda82f530dfebcc81e5e1558153282cd3a11f2574152043507781a5f5d8bdb9a8949b375ca866f16164960ce2c334a07e8433,0x14f8c93778866deb8ed5e027aa6bfc7ffefaae9e0ac6898965a002c15ff159f8631460c3c2079a9671baa366fbced8609b9391b16b0ada85759c1745f57d77d8f8e4e913d62374225db8e0b89ad26072e822dece8d6cccc57bfce6df30ceb42a28ea21ffcc9a6d48a2a4a6eaaefc3b47bb69b38c49d316d283f5ba036fec23f5dc13ecc3a748b0e568d49dde38d8b9b438c12763937c03e3a7f5d93a9287a399238a0e62f0b358d9b31f53d05290dce8c70c6cfef555c8ad30ec621e672e597938def906ad6e40f021b782ed14cce47352034e8b8a5b1c132c1dae5fc3eea09629b0318817286629783a6d46108f31e9247277e130a390ed3ccd86270f59d22e68de5f4f0d5ef1b0cad8ee7e44f2fac48255fdce5152034b7407da702869af699b54b0d274a4b9e779db6aca2657708f20a7a729fdc482b2cffe52011b5492504f1a2dd95ce776821f43608c63c792cd1,0x2879c80d42dc4172ecef92f86d9c240a760d52bfcafd421fc3aaa0e1ae2fafe95d162bdd7706f6d725b19068f216738a77a5a6e05bd99a0345d42c965a588c26e6f4d53fa53dcd637717b3a1688dfb4013d286ecf4aff3cfac4b0dfcbeee2641035ee43f6491fc2a829c331a17277486eb52521b1e04c76402d78e4d3524bda2a59b612c38719da7ad481821109fed7a215c823c6082975229ae14d761dea42600ebb4520a55a3118d8993498cf14480afe5024d8c0e2bf46cafea4e8ade91439f9f97d3811ed0f1a26c50d02c8dc55166535a7ab83d93db97df77922809c143f4d915c4a18672ba1ed3456535a134da4da3f2fbe25dbc690b6e545270f64d5ddf659f0145be42317b76578606342fe3f1a2390c3d7a45bdb74eff354f037ce880fb3fefea4499d309d0906bb62166881a875d58ff23779592638044ed9422030fddc61699c04845259804e7f887d0ab3),
(0x2c2f1fbeb77d6d4a041f876db57718140d626d746e6934218e97fb8baa724f1d3623d327a37a6d20d86577eb8bb9e4acd8aa5e9db3c668e33e3cd2dd33312817b2e1eb227c8031bdac1c9b89dc3c48a8619bea3b42ca4319565e99c1726844cdbadf90591117c8f94518cd55afbc2e56f43f79d3cbff464a8034c36a0dc023e0630bba034937bd363a14dfde50d4f37d595048add863188057af2b44697d323656e04301cd60967ac417b23cb82d547b4f5911ebe1362c69528723b49bd810f8370c5649aef37fec3516530a7305aee1161603b0adbfea22daca00d5442e4577517403dcbdc8e78a829d01bb7691d6eff85ed70a81a954f8bdd82787ebe404d122fcb7a41e8c84e68db195e1f3936c610f78daa47dec4d3ba78add40bf8bb224abaf8151a707dc5d462d109c64a07e8bbb4d6c60c85dfedfaa9a2366cc50deeab19e452a28d1eea5e1ff3d173d03e938af545b3fe7,0x21b262e7c17076ae0b6aaadfbcdb76943678073294284a8869025f5ec2b2dbaa264c7862772640c5b1ca7dcc003aeba3fa6875a9b02b49e0029b0783d78d79e82e8c0e475e7b5115df062a230d007df0f6232d88e8f759391195b8f811392f4bb97f91023dbee28c178fe2742682b8c8b1393a2d96768532eaa8b58567efafbbc36fbd9c457440fdf4f54d8a5eee58ea31d9cc12c62b734d2e56f24e3b306877a46288ed798817ca7df5b60101a6bab83b8695eba3b8ef742e480be7b61ca9f5b7fa55d6cf921b8d482b5839820afd294c888cdaeec6c90982cfab60f934179221f8452a71597b6acb23f260aa065b7c0a10a3c5eefa9fadd8ca9141e920c24e2ab6a6be9ab5ee79f3af789c09526c2822881b4650fa384ee429a54472d944c265d831bb68d516bb6323dbca3f16e217d74c2ee58cedddde40145b5d672ebf1c22626cf9d5e141db0fd104064ccd295aa6655d95ad,0x1c948e6f9ac2fbdbd1a1f354e32d2110ee6531715393fada8f8e7e9d5d1b5d3c8bfa3a62eb148b38b1fc20ee6b3da03a3e1d606bee899f0677ef7b910e66eb86bb0ab2d66acbb75b0a45759b18bfbad0c4f101b08be5d084d7dd68e38ba64361db8c6799db0d17f86592dc6d5c3ebe737954e7a5a9112a945195e08c4b0d79890b3459f07d5d286f7209d5a78f8336d075900b7fac6e3b6b934ab345c5dacda093c6953f6aeeee4493afaac585d3b1da1ef0fdb8b7f27b9ff0d86dbe21bb5b363cb508ca2735d4ab26a6db4752172f9da7442408f8ebdc762465656391146244f929107babfcd80658cacfdfc23745fc449b9676064ba1078195e5940fd1879c241be626c6d5f05fb98a78c05ac7dea9a51ff65629deaf9f9bed21f4f32216fd2615590aacf1847255d81dcd19515e03bec48a1e53e925d28a2ad322f72c481ec9fda8adcc1c108629555391436e47cfd3322aca9d),
(0x3f9d2ed0b64ce36299410c796766656d7fa16659977762a252a11e5a8c637a464e0c914fec5e1e3917b09768134c10c6058036b4e7ca207144f960920117c8db4032321a4136ea2dcbb9bf9b388baa647ecd3d45a31c68fde939f9c52b9aecb402fc0f859deb89917be491c0410a90bfca0b29c172d4f74c28e805ca4dd0988af6f0c3c0586e8407763c999eb0acb773593c1b3590b101e034cacbbf08ab9a564bae8cbb0cbf840380190440970f7a79943ecaa75e90442a1f964415d7e61182627cfea7392b4ef9525d078291ab95be5564e4c048a09341313380df7e48220100cdf2ecf55ccc6339cc48395d7f9b55ddb45e293e90bca9a4309743e326bdd39827235338e2da4e3ede156d1d9d355c79cbb440367676fc75552079bfcb5f676ba8f71c95003bab7cf5acc42186c5b70a946bac9c0ed63f1fc3bc66e0ec00557ade4dda11edc8788f5ae5a47192f4da3b6cc618b5a7338c1,0x3464860d49eae8e9c380e3eabaae9b8530302ca748b9d2481484589187e940f967c0dd1dfeaca0c5957dbf1dd34162b002be8f1a81ed08deef413aaa41eab29e09d299286ced8be77ae178a9f3f1008776270d355f662f6f61c01552e5f875f32fd55c52a94d2b8479821a574bb6b542711f06ecce0c24eece6394c765f81dc746a3f3ed3a7539497abf01ea9535d39fd74597fa85945f83096178549aa3d51993cfc17dcbb81e04b76d1ce5a5f1bee41dd27140fa0e777dfbffe23e55b674ab4e0302044b6abedb3f0b11f06d077b08148e1e76dab8725f96584f20ef251177086b002297b2a1ffe8612e6f92ce671f48caceabab4a34538f3d464666d31cbc1d52291ddf81a70e7517c2c2353ce3cc02862a476684e9f21c2c28883e753ffdceee2ff0f2cee805eb8a569bc7ed2a543439e2ee09e38f8783b0679af6bca1ef8bcdf8dc1dd9d85b95f4e028ce1d24e1cebe9a655b662c505,0x113a1b8d0dc5a45375315d8385efeb3f256d7a6e888ae1baf33422e8107c7b2025d3c0a26ec8b67ce987d3112463c5597a97557006b96c8dd1cba9feb96add557a3dca929a96a5746881032d29ecc08d32592bdc63f55dc4dc0077f3c33d0d974773b6dd882962c0f7139e5d45192be48e70fdfef0bfaafc6de52d7da4e720e09155b2201db588bdecc6c4a16222d690cadbd034a8b98b104f2a7880ed4cd812fd1fd8fbb86ca775659b2caeb008656f66e2b4b75a9f5f021a9206f7a9703ec1c364b9f8b04e4bacb7934cc52dbda2fce93dc0d8938a0f319811af43fe5ff518c580e2ce2981198a580294c5adf5946b3a250ac751f6383116aad9d27b06f6fab46d0383a1992ac52c5f8dd54728b215b90f2e43cb169f487c3e9624a7cfe8702c64d464a877016cbc58fb5d193f3cf677c7eef772c5dc287155037b684dcad3b6394b78d43a2d77cdfd5994a922fad6fef5f11f4e406d411),
(0x4028ab4c3d8702a302a9b8e5fa134c217849c299aa574923da0d0558729aa289f10867ec3259b96f9e90315dcb0ec45a9818928297b24f2924a0263a797aac73aeb9c8abda2ff8b54f14ffe4c2c382d530cdaff60459273857a96ad8d0236f979cfbdc0b8c00dea94dc6e6e2ae54ba9b2da532f413195429e3c203948bd80c7caba902c2cf03fffc80ea57633db85511334b587b1118dc2c2d6190497baac7c24c7358d5fa9bdfe64367e025b2860661fcc3af65012bd5a4ed0c79796e9cd1f9d36351bbf1e2b0a3576cff6efae6f664e2a3874898e3a518c71d1303a7a111e3bc2b430f603f8ef6d71c34f1405aac296c105f04d46ceaf88b239dc63b19abc0a176e2eda376fd215b3d5838b17bc717bb73bb0b48ed8d8d53df1ab0077bc13c862657adc72ee9747b28b9d413e8d1723d407c607a7a9c88da655a58388c063927cfe138dbaa10611cb79799552a5d2a20d7beb42ae9cdbcd5e66cfa4e05f,0x1fae9177613816665ac52ae7489832554cfd9a9849d7ae3200062a7438fe6e4966355fcb8ff42ce51dadcd31bf0ecbae219e06e635864100a23479de1e3562ca01f5a4c8bc3110b92f5513ffa37243a0fd0a69eb54aafc2f285fdbccc7fbb2224552ae0cbb23dc158609948fd814019f381347116e5e9dca2901b4fe8387106883d1172a3b8afec2d2a5772bc56ce088af03cb765020490289bcc1076155248ba657fea530bbb7c2a1fab87bdd457bd15dc768563065474311c855c62f9a0c63aebaebe42818bc0cc7e5f96c56669a07ad6d76788d80212e1dc4092fa87ad6cf70fc9e9083922805eb9854888470eaddbb9b70b1701bcd18ce6a76d205a70e8661962bd298b9ca00c3e5419558f6d1971210242a40a12bdf6fc4f5e22acb92c31fc3b388ddd6cbc56e59156f0533f9e5cac43d99977c6738cdf577d38fd1642a90a8e225c24313adb313f53bd4bbc1cbc1308487c8aea02404f866712ab20,0x25eacefe361463c72ebe7682baceb7a02b6dda646e86abfbc073120aa82ccc7da5211a7cd4a5db4052adb8ac2b9d8a389b660714b340e25f0a82f8cc9f1ef510f8234bd8af11e8daf84a6653c52daa2c201cf8f28cf6003370985beba16dfebcbeac010b714642f1a96ad44b8994541b10e3ba288e66813f5ad9ca5cb5fd4ebe21c0ef93539ec230d4a7c19d13c118e5816d44ce4a008dee7e7b02c5c4e5234a1da364585c502db780a629b98564315f3486cb20538f51bf61ae978ab1e54c9ea1bd0964e89a95a2af7a468fae6e9af53003b03a3808c71c05ea2ea8203c134b4c6b995cca5efb3502996e3a5c00197ee7b7775c11aa319b1271a00e1d8c5d5478c09445b88bda24bce61cb759126c977701d6d0bda18e618009153c1ce95daeaed71fa764c70aaff9ad5c04a74c880d6e0f64aae18ddecc63603d6de610fd934e12397a57ccb2090104b5c496622378424cb1a5619dfb447f796517ee2ee),
(0xb67e5a994f15839c036867c256bc7c06a4f7dc3c6a3ef600664895d6fde60d9c690f43f55a7f9635fd74c002014d8c5666fd165e911ca3c9bdad694f61be1cdbabc4c363d98835bb658b4a1c6f10eb1fbd5d49f6195745b1e8aac0d9a2d1ce7c337717efcbec8157986d1a4522a853c9908f201f8baf15d4de1357cabc0d4d99af54d670b356dcaa19051df82e50dd7f5416708b58d76e61dc08bd02833b412ece437a6e9e0dcb05e20c7c06c19ebe8ac6c3de33ac6e558baf7c841e943131937fd130efb80a04ac3d0050129c8a6dc83b26fe0d95da21c95e32eb668e40e7f863c380d7b00226b023b7157bceb98dbc1cbfd75b6dc7aa77d1d48d1473b8be4ed70eef3ab9039b383cbf6badb84043d8f971af6ebeff7375452a9208cfaadc4151d5ed1bb35b0005162a8e9a5799a433fd1dc8e177bf02e9b65724373952fbc4c18556bd6033c95f28b2373033b3961c3193ab646d18bc3bccc76b7555358598ab45,0x213912f75bf94693363a60948aad2c5363f239da7460a958c27e47b6efa4b3ee592c95110a841d830db20c6448b503e59921a637a64c4b9ff3188e67385d2a17c98783daa4cd51da0bae559872d3a22f8a7491e02ae1a694c2e405914f607ecec4aa803d422fb9fa3718834a7fbd183f167209d513abf4c968c437aafa84274e2a635df6a4ef26713d65c5db838694aba9d60122c574eaff2662d641fa6fad5d8f4694bd14fdef2f0ffb7b0665c7ae169a64640d5c443581860a34d9483c3f2f7567888e3ec68bca841ced84dee3b247a611dedccb3cbadb7d7450571deef8c5e97144716c4081e80f7283a9bac2430883cd04f3ab8a0ad5557200f6db5ce6c651e6aaffd4e45f2720a1b91d45fca20fe45adf9bb2bbeea8a6ebd62fa245be50e90c261ff700b263185e92b4ee1bcf7f4fbe385bcfad2472fc5f67250a71faf7cb8f51a3919949f8ccacafff57d340b732f46d0b70c2d6b23858453d7a3f85bd9a64,0x15b195ad2e977c8ea731b6af464fa4bfb313d501d5c0f1a8e5be3e8799aa84db9d0413293a6d16d42934cccc924ea28706f413007f6725995eca13af116e6ec9f5e7381f3a7287e785361228f3b94eb110ef01a10d30fb867be12f75a14636bac01fe0f0060f0bb44eb8de7d417f0c24d1d841a4cb34ba8ee9f71a4163b730ed6a21f83d34d3438393b91d51bad7866d0558b6d5daf1e21d3e43323e5cf4a7d2c7dadddd3dbf34b15f44dfeb372ff273575c31b44785867a0295f25e88e56dbdba206155ab167b73b3de163ea6590437a02dcb9f67f72ea26c951d6eb122d2aec522ca100d22d7a417796f00912c61c73477bca6c44eb3ea67398d2fe0f7451dd629dacced6db56500422fe5a2e9f254b14c3bef1cfc2a8d157368ceee5ac415c68861cfb03a9628c0780f55a9f1c3b168340428414f55c89a361b66105d1eb86c2a1afdfdf8b8039926e1f996aeac41495c9c09544234c75a696324d51e85de5feb),
(0xd56a033308dbc8c8927c3856e42eab8a452b5b2d26bf60eeb79d223a4b2ae82ac95c3a190cb4f4496346680a58460ffd8ab03808d6f2de0a0c30ab0734edb2ff63ff39fee483a9d605dfc3cb006268f63e12f85e2be26f20ed76af4682c81ad87eaf659e0d19b3c1cfe09698996798fbd76d6030e3f9e027cf33decab5aa0e9f9969d6460bb9b44d6b025bec1b29d106c6f5bddcf504eeb5b0b0b808d0376b5a1c76294d1c15614c0139598a66ad04138a33a9ac26f9fe193724d02f153ffd9aa1e3b3d5d7db8c599e9506714ac66b96d39fa84133493decf44390299ac9080d8815914b071c4cc0e0c0707d5716978e2494fc995abf9aa901256b04c6407f10f5acd444a791f005df47c4e9d37128ce7686ebdd1d0386f411b356ede65080c129d810128269f1a827b9ff18e4f8597b6da636e498a112d18f6a273c23ff9b89a17ca60db2088baaba80d4fa8e818562c3139780cb66e123f9dc8ce5f8234e5eeae56e5,0xd29f402e42742fd5855bfa52caf0b0b2bbe7afc83e3925b64705dc64a5aeb2c3b89fc04282f30cb379ec0750f47cd7371498e2b50e605e486977ed662814a8d55fb8c69809716c0694227e660cd7540d2ddd60d1240ff8a81a0f44d27bd87b4f99a42c3dda8b258217efa2d2f067f28d2261d418bd98620cb8cbc2800b04088ff359cc14dc21d1e6073a617273323a2f2bad1bc9a9cf2c0d2c1ef2d430a420ff8df6ec2d4173aa3e19f001ad13c9f5d4c890fff495ddc28f1832af9945e68d162079ec8dd8eff244c58a821d963574c41022f55bafad8456998cdac98773dc4127d4d0ea6ce90d18c3b63b37663c20b838d19f3f385a6594e2ba74377339b1c720fe03001e47df5c9fd3ac19b4f94b6919fc69746c30c1752b4cded88bfb4fbe5c41d86cd9375817c649c9311db054a5e65778e739bcf2dadae84b976a8333246daa616a8294a78af401f7c720fd931292942ee552ddbd6021a1ce6cd217cdb0642a742,0x9fe3337f16c06ba3806f4f1d607fe3ac8471eacd27f70fc187548797577828782eaa97135eb3456a2f44b92c6ea6d3a8e5470d044196062021bb637dafbd71690ead71715a0919ca7c63f30bc6d890d663130dc1670bf9f426083bb964ac205a60b06a9e7fa200f976df8e6711ee9e40a98c3499a5108128eb12bc48949ef6e9c37a36879cde0a0712502dab87158d0c2c52152e56b3111d3f03869b1f86edcea8ac53b9fd4c2ff7da031c016c5d564714caf7ee2d2f83449af4ccf9d69ee096773d35e1c7caded1e447301eaf2d6c60525b8684c5ef63d80a2336b48ed068aaaa803b7e936d953f3fcee272b180216fdfbeb5154627e92039ed68b2872e3e307a027cfe6732445cfe22f75f5a873d8bf25134cc9f59e944135ddfa9bfc0f818a496d76cd3afe245029523b0d9532a32809e7103638741bd896d7540e67a4c02126273eb43af49091bfa21d6dc4f68fcd33b7322cc771977cb6752201901fc63f80c70a),
(0x15d59d9dcbab0475cd44a77f9bce6a5ae07da48f0993da79cc571a8d78cabecac8a3e88daa15cf723621270af6f20308cf9d716b9f85cf09852946af77c145ad330a0fbdfcff1c733e8fd9b717e5117f196fcedb1a7b65a09d6b8184b5c75b07204e0fe480951e2d1735994852c9e25ddc1557b460830397f2a9ed8e3b400b0902211d0520991adb5fafb8c992f3723bb2810a51c82d663024b8c4841ed57b82b32372cfbc9c8bf957ac0f1231eb3987c3c6b4b26d4091844bcb25c4126c53d2a40f4cf867896be4439ed55f505d13740b7746b5ffdd637a5058021ec41cb0a76562f2163d40c257c2d464406b6638579fa26fbd92e12eadf9456468d0dbd91387284e711c3bcbc08ba8655cd3a27375bad5514c6a3399a690c223e89ffb2bc31bae6dbb2f8d79fc492d29df541ff569735f350c04a724e28a68f02482eac3079aba6d1b1ef5a665ebe6c056914b9e99d1e6f7fa178f881d8b8b9d370edc09eaa7edb6f30af,0x118bf99bc16b0d4777754bde8bb1cf7472141ba66a4e97d179ab45e7d5dc452f14524ace3476bd6bab2758eabee97882f257f982941cacb52edb40acae769bf8b0544b504cdf39bb54fc3cd0de0726c33098cc6ff6a4be5a830349e0fa6c7d8228a40eb5c6f512f50fc10a2868ab50dd696922677dd4afb54adc60d5fad229b5ce8d2a3d3a0c768ad2d767e8b6b7363e7035b734c64bd5b4015344c402a0848022792ebefecfcb65b67f5c666e10f667713bd3662283f71ad8ec0c6070082a022d468c02e0167944f1a80c3a1d8df0a3a829c975f63e9b1b74efb34d7681cea0d76a29c3e50a49d069f150ae38db3afe2437e70009fcfa50c5d612baf30042f7ecd1df60ba41e4c21b7d4e20a570867e635eb39c97e4a59da762f57e0a1ce5c1f1fcf0f9ccebe191184975e3e5c3868eaa765073796574e26a4f08cfe411c95e91a36c9e627decc57995becddc8ec3fbba0bf97cb798bfba63c2dbb5732cf52dac3a0964156,0x145d517417b18973958e0f771b1465a265d8b2db7ea7b83be8c296fcbf3889f4c35ee4b5d74c151375457042b315fae4af9d6b52dca41d8c694d4ec2df40473181d9173a0665093e83588d227c2f00e2a5eb7dd03a39603d8ce37d4cbd03b52f8821ecec084c112ac3136c6f526395303ada801226be9ea34f45a32aa20e3512dce9fd78826ecac2753015556edaa4e7681276535db1179bf2bb3eed0532a6c4cc492291f2e5cbb03fdb971a976e6da43ab6d711e1c82963edfa9b3a80ba667fda293cbea85171c4ca1e9e414382183f33c9e2c142c78bce35eddc5ccf4a6ee78b64087e2451844d33d9bd81371fa1b3bbb50ea713b39d7026cc6bc58f2a41de6721e329629a8bf7c69738d12b91f8bdd32ece536317fc263dd68c09a40e241b364994d78f3293bfe1ca70a376a79d0be71bd587dd216ccd9b9f760a07b0f18a3bb1831e5169ab05513389d323d55ad8b22ea593dc9d7d121eb1c85562c6f29a89425f6695e),
(0x7015d7f52c07923e9d1a88c537a3ea8124dd84ae6015588d457e46649ab6ca717ac778822de9bfa4358b6c95a54e8f3a8a68c6982693e13008ecbc374dbd1982a0e27001971260802758b94295084ebe94de0c0e3a2501893875c79d9376b3744e7047357c771211de0b946e491a7aa02054decd35bee94fde8f4296a617169cf41877b22039e92719f6567fd23b9486d05a1adf2c27b0f1db40561752fdbf0ccad16475033ecc9be688326ecc0177e81068eec36117b366649106e33a9bea92d37e039be78ca3f0b2719a82d87338b33efb9231743d473503cdf3faaa37cafdf103b0959482d819a99a51cffc2f1f49e4a9a48e7c489a26637d9769faf87a253fbabe44e61ef04e80cea8295e166587cea259e08635c63d3127826d5020882a502860e59057424ebe0dfc91e4f7e46f39be1c8d7e7bb1a656b94366fe972118ccd5c304c3c3b795cebfa43ea3664ac0f592fc396bc9562a6a19e6d54b9bf083bb953ad5ec58d7d9f,0x2f732af86826213757f9ea85a204c93bf13ef93bd4639096abb8ff45bdb339ae6028b2a05a1b3ee8bf2cb8d68d51d38ff8877dfe5c02d119d85a37870dde5fb735a9ec9170456150fd4ed64845ee2e0e607c39adcaf6c650ef8e5bb60df3af50983d212cc404b988e5edec6d36dd4c095894412af534fbc3c785c886c2ce294116a625fd31d69cf2c57d3e54ca8f81f38bc7820ffef07a0816e2a2a1866d0cab723ee8e50a90028018bc2af50188e3f4872b894950b57d914106a295e40d8ee6dcd81d988dcca862dd0e9dba80de3539a167799082c7022dba89b9de33746032c04c1ade2c052a6f1f607dcb37e5e1f4c659a47f5bc86e05333ab281017ca8556c22cbfaf3d8eeff62f1cbf16b1618c96bb4822b2726dc391851c9311fc95c388fdd5436380848feac4778d8d32c069135f530012cabc656b1855c12df2d94877d431d1122ba03fb54845d90ba5ddeb2bebbf5aa3361c32effcbfe15e5d85066a6bbf3a09e1b03769,0x2fccafffe4b89e4b69e56e93b566814d5a361b5341a4cc1d62ebaf050fe0ecc02c3084891aac726c3ed1d801146afe905d78865b3d196d808da1a695454b297c93dd6251b21695ced1ef8f4b69ff9a3edbc7e25906af8ff9585825db8a6372324a6d0be2241dc5a9c03088cde1380607c85ed72865385bbaa8e8858fd3590779eb2871b90e9d3e6850a584900b90004955e10eb6aedcc88bf6d3ff0acfa4c215657a070380c511f0835fcefe000a3753c875b6db373e65e892e6624761304c001b0bcf1973202b78f492018717ef9e0fe64a1d177578fa62011215fa8656c6a85394fbad8bb94eacd9df8646f6c1a54e91e791c7fab67efc306dc85e0af02c71b9d82193d82439b108ff8165b6772f03aec6d227b8ab453edbd6e305b4cb83123771e6a3f86d57509386166512e25baba9dff76df603c2fb65910a12a7a55188445765bb7d2ee76d18a518b3f5c08c7cc3c637044c9b5b52e3543c7010bdd291211c9b152032953cd),
(0x901c23689d64e8028a07072c0b0bde7b885e61f14308ba1ed3139c654676a0030e6341d492c4b7672a1c0011cc6b534b57260fe7105134792a96865f5b929725a7c67cd4f67df725d5f181e003fb092f344634abd9b7dc29205c3c79d4a9789c28d81d7f4ee776cb663ae231450b9bae990ea2b5f752f7ee66d20883082af7b70a47d5f17c0b67863be18fa39a51fa7ddf606bf221a7fef18169628e4cb116a0cdfed092b80a2179c7d5e98a2443da875ea30c7e807908ad8010ad36c0091001aec627132c51117b3baff57a6125693e1a3a544737b4a7c153e05c10b0dce8b27ab96972d2c31a74ee5061a6cc987928b84986457e91a6ff449a6f3a52f5543940c1ee0ebbf00af47221d6173c2ca435ca53e9da370fdf0a45c569a7ca86edd48f4670897d0ef21cd976c17d664faa08f6fefbaf1077d8a030d676dcc71661f9b6dcbd10ea92f41f584da198ef897a68582c1f4b7a03ef8e2fc68bdc35a6f08f34df5979997669e1b5ed3cc3,0x5c0d69a60c0c0881802cf8d2eb7abb7638623ec34baf703c076a7a2198325d92b6762cdc07c8b41dc1a39c31d5b4d2bfd7443cc0d218b6a6d0d679f5bfd400f0fa63f3cb070bb1093c41b86f1b9a4b8b5b93d9ac159042744cc84e6686d6d360d735b71ff95361eb5007311a2b88a67090fbd32de9404326ffbaae6b84ca075948f7fbdff5093086d92390655d4f4a582b4286c0f1b0222c900eabf1ea110acd2541ec189cbc759715567783c028a22e36b2fbdc4f5a8b27379b77ec0bf278e976528349fb0b0d0bdc60539d818937d38d92128633f36e1f240599ced95884d97790aa32d0a2f00612f1392e97455642483725fb1c967be23406d5aa186fa6e9f4e8c94eccd8b1cd2d0fb31ece76bb4541665c5c85ba8dad750d2b0a0467ffd2255c3f19472e6a2c5ab6ca01bb39262644bb3a1b33e4c1c15de8f7fe6d2b53118c9e4f1a158c9f75d0d15886ef2e6ce4f38d001685d876c38910473b76ab37255bfa6382d4d84a77380583b1,0x808fc8bef85e1c82900697dd12128c2f6b62d746dda7df1ea40e7886ddeb709237fb373909548131d4c876c32375b0d25f165a513e541351a3d99ede48a4b510bd355a1599fbc6a9ab9b9bff3ebaa146e9ae69fc00d3760c043ca93722597a6161cf0692c56af929768051636d0e2d10ee034feb85d7446c9e008aef9fb42fabf00f09db1954bd85193742e5ee8ff6f1e43d6d0c533099c4c95fb887da4173cf1b8ff5ac6a77862d16c08e1369b4f89c02eaa4310f399679f071f4554aff4eee4dd7d7b1fc7d3f7c70dafd29f5136a5ef9427f8b20765695625e35f4bbf630e920109a9355cc889ff4f59222228176b71aed54e0f0c3ae7fe001a3fe96dc3c0fe237952c8dc7290ea3061eb8bbebb3fefab8687d06a91d4c702272e0f68cc5c20b0ec8ff265efa27633517a48e8864799ed23e8cc7670042dd842dcf7d84a432d393d0e1499b48c58d3193936b96b977f7e5eda2f258c942ac5021d3ccf363ce797eb514f4963a6fcbc7abb5),
(0x74e432e08d1aa7087f412f5b437dc298275ebe6597a586279ca9ba2d4da59c4e3a9d969792843bdb57f1f2366fd555f1ee52498a26063e16000154423ce0e945751449a52567b085da87029e5a7a91351fe0aa1d1c7ad83e03d590b5b9f4ee6a7a493bfd115a53257f8de71482c7286920fa150ea4fa764689ba811378920a29a200c092fde3a81aab7637686dde5ab4353dcfcec838aa14983e2106f848ec20b2d69de1e1f387a32d8d8c8c22e661b3294d34d463e92d0834d76b0aad2cf3423c73b776b2ab2b2f4abcfbabe6bad3d91f0bcf19335fb3618a9d449b7f11ced2c69173616d06691e1d2121608073544c9d1a0382c60c4ca87dbeb80b38326b9ea35ca7eead301cf9ba664c57d09ee0dcdfdda59cd598e26647c495ace9389cf65283d1231ea55ba6d9205c78922ffc69e8b8fcbf0089368094ff4c7580aceb01b1bf983ec1f489f6635b6aa620f7155317272b04c1e1ba07ece4012e3fdf8a6c85b0a30d09dbb93c696f9a841373,0x52a156ab9fd40ed47ce23b9f0901dacf5e2836384f5db6009f2841269a0664bab7ccf78a6713ef9e8b6c8b448a581cd1f893eea6850b0f71b1873da82d7aec74cab0914309f177b4bc1ed7317bf26cf268fe9ec01c7c93c13fc1908c47f501a1fea5a6246a3cf238b855a146c8f8fdad1f5b0d9cc2d13bd01e4ba5193f595b8a94ac5a06b6b922003fae77bba15fc101cca323a264c11dc4d1f27fda81b19383157e2f800535bdc52f8f66319e3564f445a92f31cf420414f1a2f3e3a7eeb873b9c8c6103621eb9820e16dea71f5fb5b99a6d4f2652ae837396b11bc39f5c4fc0503e0d3b5ed91da853954aa73acfe02ac55dfaf0d743d27eac045a36d2e139502f353b3c7a7f3ae7af647f2134f27c7facc367c0467f575d61ecdbbd7d5d28a045958398f76fcfa7b8253551a81e28b7af701208c1a7f44359449c2d1f48507908ef90aecf22ef98cbd4055e875442e784eee75a58cd4b1d201e4a68ee18de44a3d53c41f38623e792c36909a2a,0x3f4deac98c6ebfea6364dcabe73665d563f1567022d607ef86569fb69bf42efd1bb543ca04a3cc822bc81933c098e10a5ea54abfe6b632be11b2fa631ab31f4ad3800f12cae10e460eb9f61c986201bd4536e27fb8fbe9c2ef3a18e57c4957aafc3ab91f593d061790fca8a80fe7e25f9cfbd196111c48a4237026018e95bcd2c1072fbb01e8a3b496724d77e1259810d0f1023b5fb69b236a101f04946b610c5539024de6ccb0bf10ac7814ed74366bd4509d89837d6440838525cd1bf5a7ca77fac45ed02f194277d828f4bd077d6b3b55083837f1ebd4d9db85fae3c43bfc0914def3f8d303f55592f08353efd20cefd2c8b213ffe44c618ff5625fac9a637ee1b639b93fce77e7cb2bb1cea1339fe54bb274068e9043e50c5bbe3db366c575a7e400b4c1fee18f119b82ee15a193f5eb9a94c1c6d3fb4c674c4eca4443c0514372a0eacd56874176d1b61ec3ac44bb00878f14d6b24f5f1f020b1589208679de2e353851f8e2cf950190c1c6),
(0x9855e4cde3e3dbee72d753574fd4c4b98a4ed8e125c116f55f8ab1414a50f3d373239f6148519481ba7caf48317e66216a35fd16a9cde2a96bc1bb6ed2969c0124b49079d8df416c70ea32c99ea9fb7cdbab29b2303d980fd1bf32b6d477d335839db0cdadbd569bbe5b4e461aeecc0a0199e9b135c0e863ad3dae770001527e81c03af7901fcff3c1b3eff5782ee6f519e2adf1dbaed8a716e7f7cab55208ba1d10f1818016ffa4083d984a20fb7d131cb33df94ab4c149a6350473bebf243f8b51b6157d6656ae439e88c2370e2d0bcbc33b5735838de0b7acc4326dc7d74fcc6d18491106dcb04e1da2fe346be0546091e65ba285c4b151e4a5e75c71ebe8588be5e95d81a455430387f14d3a09e22bc290773cba6c1006401dbcb1169f3dfe8a3fc8e11b09f745ed1853d52f8de9d3148829fa48ff30e53ce826fbba759f439a89c5fa966977d86012a7ab237fe96cf36d8321cbe3f3e49b57592a80da92e0b1de7a914d41dc4a2a26b33ff134f,0x51ceb1aa6048b540ec202139f8c85ba9b8a96ecb18ba2122133d74f2d48d685d1bd6983d7cc0de6711336bcd5a04a8052c10fc62a401c8da47e1b9335760c572a903ac2cd4538eef7d742c8acea9257a0c050605426ca8832a450f0736c8722d38c6fefbaee4342cfee295b3d79861fc2b3b7766a873e3a2ffce00a2746aa6de45cf25da2ac15b384edc674780d49de2d7c1adf7dbc882ca3058889da2cfdba053e268596a5a5902124acb1a2d35957404d515b3b3482b0ce3e17f88d5c69bfc19ebcd8568aa1fa0325973e1c1e0fed8cd25ab944c62674211d0221a53b19caf86ca1d1912e821a5d39ab02476c12c29c60ae2104d37114342040c9e5062831faff7affba78d9b8b72bbfa218abfe1df6217bb376ebfabe1fbef090099d42975170d733ca9d4e28950553786313e610edaa1b906d679fa04c912ad36facafd2dcebf283e7d43d4261b4ffc8b1cafbaa34d68af9acabf36e9649445967232b664a0ee9be7550c2bac351e9b7e8f9e3d3,0xb7fd51b3b2d1c42bab1c4ed018e8bce3825754ad68180e5e22468464e8200194521501d998b83af41f238a74c8321b8e809e44ee63eee5d0e3bb204c370266430a5473c9198616cb764ca8d6647bcde471cedc636dda01358cf37f84f2173e09b52d92edd4a7aef7f919e2c914f0e2872f13e880cb96bb09ed80f717f152f7335ae3d07a6168f3da54481cc866652e023705eccfba86998b03369d5fa53b7d2dd3cb4a779de90a84befc38f47677d0662ba5795d14bd59ff69aafcebc7ef6a3ae1deb772825f5932f27d8cfccc04ba44629769a68bc5a1288e3529435fbf6d42310dd5f4bf128d0014a7fa465ffb71bd4cf3fdd0206e039bb84b8c65bdd57080fd5d804f6606866f1afda2cc9690ba39d4df2e063a826ce90a32b1bbe8f5599b97ba930c5f66d722d72484895701fa06a5637f81ca5f6145f214b8c457f4dce30d1b4044a75fa92dff48e7efeeae40517beb8abee3e627eec4838d06bab5fd6165b2ee8ca5e933ecfa1865ae89919d),
(0xef85fb528f8bbb7c7ddbdaf5b74aad4378ae66a469eec460a8636b8aceeb4bb864ff388860362c590d69dafe99d3ea4754ecc4ee41254b597b2f9219260fd48d4bfd7f22838933a8f593f4c4ddd036282dbfdb1dd973f43cdadeaceba482b7a52bfcec10d6219a2e77a226c624607b55c4e31abfd444557a96779c830ff71d3f8f0d2e077734e620d7f9b067b54deb51bd3ce79414a6575c239f848d9942637ac237db51a8b433b2ce04840724145333848a2bfa013125c7e0f8102325f92d416556553eaa28cce6178ae297ff9d182b5d9312c43668265fa8cb489dee1b4ad78df31fe6c5cbf53255293223f8448d758626d625a97bfd33961350207be1c38ff3e5568b21e5fad6a4f0b4d9c70963662067c1b4dd14d4746bef6c17a455f1df469ab55950d0adc07a107d3b74e34b389c4c964603de44f3ba3f41eaa6310998fac8552a46795ac6c06958c5624543c5abccf168a948c9ea26279f3aa739de2484a02a2895ed5df11deb263a85bb7489765e604ee4ead,0x0,0x6eeae37d4851e1e0ab5a9b099a9464ac67ce4098694534924ae8093640aea6df8c57a98a0bf168c87dc376a80f6550c83bbab9ddf55f24c63b3af79ffa4d777faa200b0b580a291f0bd79819bdfcdb8333b45ca7b0d40abcbaaf89bcdd6159fd46916f5ce7642f02e6c1b357c313ae5c514c8bac35bb0c910e33ba0d915c8cccc350340eab8dfe848d01d96358525c2d46a9b54209c0a08f72a255c38bf123a02f069f59e0639ac8f0511115060efb1c6073b90771356da559c477b901b0cf26b926a43654b470d1b658de9000c14aa286cf759f177b43de115a5dcb396386ae37822c7686a2cd4b9f953b1d88eca00da8f836aaf17ae9226f5e320203d963492f28b7d580b367d2e2512c5481c2db97819a1e2749672b46151f7ea47d7bf845288fe4682451beea3782af682a988bae085ff5dd73ab47b3f4341b7af21b23cfa0d80cae534869dc2d3f2e2645acb72c554a9173854a54a1f619691633eeba948f6f3cda9858a973eda4a3a02f6a420071c6d55c4282b),
(0x213cc2b06d11e41a7e4cdd0fd17094901e7c142cb6a3d87add3d661f59d97bb585555b6b1f676f97512f426fecacaf0cf504525ab05527d6379c2468148f06781cf1d4f1b3491cd3ba2e40cc6915e3aaa8079d842d78bc8cc5058f7ff11f7e0953e2fdaf94c3f661ebef2da67231cbf689f514d552806ec4a982046ee5f0fd9ac38058210d055c801a18d6204692ed2de60c61c5357c5ae3a14dcf41c46b44c58b02aaea305d3925d37b7444b0cc2b04d16c4e93ac7508f1632e8b226222df254533a3620550f8e2da66802ffa9f028ce276fe71521a073864317d1b9454d2382a66910f8e780984d3425f1bd3854f0f1aa62705426582ebe222cb6da5d7bfe92b2f87311bab9cb747773d2743cb418caa77301f2b660d76545dfc3e58cd5e600141d42e86d6ba3af6d056bf8cc60d24c325818b787eaa4bae9fa0f24cf604088a2fc59bd4e16d3249430fd0f6a0ef85455b56cb9396be7d057cc3838625003baec4046b6d6801e76f84e73ab63d769bdf078518a96a833d191dcb,0xa33ff7d7fce388787baf8dc0cf7bb0b2f4b8caf2693ab90fbd6369ec03996a62c2b2846e7fcddb26ce24362c7b8503da1fc39afa081f2a88e1a90445c054bd68acac74447c4cada34adeeeb54515c8ab9b1cf6f2fdadde246d8b31bdb983a7e89f451614c866ff09773975b0a58905d3912da778b988cced9de457a7379d4cdc56dc9a80cfc7fc3aa17cea573d1893d8415d42bdcef19ffa2262f81e47b820bab185e541e305817ca45254b2ddbed942e7f2989f319b12109892ed7938e2f4f89c53eeebe5b9ede444e021502a0fcd2ab65a2daf72f9dde5711b65a47e409e64bfe88f1b8d9fdc729fb0ba8ad0167f2a3d6ac229d3549513aecdec08f0091436232a49031041d21b54f02727a8e3e5a5fe21405827d74cd4a74a133292b57bfc7ed7543253ee41c5630f8bfad91beaacc79db0fba318c909755f2e99077173b6ced3290a8edecb06077f56239b4883119bec82ddf0112b7a238a417d69e240a10bec2cb5b5e51150388de15585fa13c447efaa50274b2c83e2611,0xd0c110039dbd6a3b9f3f66bacbd781d4a2a3cee8a82252e8052cf73feac76f6b5ebc5a84322d3e262aa24262a18df61894096e163198f93126a9af85ef4593e091ed630f9396701bab32589779508d1b21ed0a8a57fe847b9ae452bbd5dae9515d3ae922f18ac8866e8393a58d32befbe617b5b3161688a2c33b001998b2f11e5f021a884fd54e5290c47a8306bef3f249f6ba49fa7d100e6d97e6ea667f81333628835a5556c0571f732e6ec1d954b2a7d8d863375f55ccee7b751a73ffd5cc12cdb015f51efa463a9fd59e17bb81f2348fc6ab2c278c7be9394dca420adf4da82b12c740801d38024d0695b9442360a7779df55e83a445e277e9c716d2080067d0145739a30cf90fcaf75153f5cc14fb91e7f07ca39fee9e324375021a180b9ae64675e0ce68cc79c528fdd5b6f0cf6cebfc4ef3413b316dfaecb58c4abe1f2d1a3b905a9586b4cf1358a391b6c0ca3937a4fb89e4d50e8e7e89e1d803ee30eeb5b8cfe7f666e915c4e336567f154cc0c1ac607d4098480d915),
(0xf4c899dc8fe4c928d5b657f6a4f8dd3fbd62d21ca53f812a2c2a5580581961c3036c777b579228a82a58cb8c86cc6c5aaee2c9fc01afc598f8212367bd98af26cd3b4dc3e5e12e1b97a4f01cecd4c3692fe9c5a2195ab6adc26a49abc36f6c9af61b334f00df8d237e34c4f559f6991f3a58426466cffac6c058986233d7e9d9b05bd20bb9034213373275ca4781c65e0dc3a475013e4ce77a4f29a95d6ff8c5d11baf79281c30068217ae727b0843ba45cf645a371315d2aff02193433ae57103b952e31fccb830c609040fc70dcc3db838b6aed80015790ca4768e98ee00016ef22264ef78db481d6194f92365200d16588626a8537eb8547d5bb121d8ba60784698d6c4c93b73a767ba6a63a480ca361a0f373c0df285c58dd32a02541182b0f06d0b3013e1817732b247739f5a80eb905d0b5b06781e9a9e4a599b6e04bd1d8d974bee03644050fa9a767359f88a05cb79240af82d44a3c7bcb3d130ed99e06f56dfa66fb9d1a5f99305762d2faeea014d0810133132c161187c91,0x942c5a0317656669a5ea770b7668a77d0a43d43f1692790eefc6d73f444f96ceab93de85fa29163797bc024ca5053107e2e9b43d661d3cc63d1ba514db87b9e4d99ca16b3de9961e568780e2593777440f2cae4727d7e2597701b76630470540fd9b9c07e5441945749a8babfd6324e4a3ac6bbc90c006d7fbc1ade8aa73ae750efe61e83a067e9400079052e448627ac6aba7dc5957179e4c4314cdfda211dfe0b25bac91db05842518c1e8ce7997d74d257c94143f44da853524129e7595e4acd82b6fa63b6474bc7f44dc0d1f9e3e23a957b74382f38463b863f2775735603c1f39757cd47e7a7795b2731a3dd57b0df1c250b41e80c806b16354bb024626c6e3212030e32b8d0232690e5dee96894c72abd12d6cdc15354a28eeba76573c9d12f6ccfd741ec7a911c4d72ccb01eeebbf7d091fa3498497610f3ef368470b2ea5b7f92e8eb8df1d01e30891d03af2974a1887848d766c7542d52222dd2b661bd1bc1b6cb6bd6bcec5acf5013f00f0c8fd818bdde28cfc97b0b2e4a,0x48a3757531dcef81335afde27c1b7fa7dabc90570bd347a95e6840e5d336a297a48b31314514d05f58fbd5371112973b199652e6756abe5edc5b1e2cb378ffd9fd534101399f4fc86df23b010823a68758fd895c3f6296b9df7c03082c5b881e42577851f3e5b4058e310bb5cfaf2b08759c76dea4ea0773754053955bec5a077c5b5abb38fdb0b16265bf9c72fa79afb5b9e4f6af983991a2e308cffef19bc453f3a403ed5c95ac9cd15da8167bdb9ffa5e24e39ba5927a4fed03251756ef414794a41cc99775b83af352a75ff8a5be4fe665dbf1647f673d7e53fa26ae71936cc428acd8cf34e08b79b782bbc4f046aecabe870687a9de67ea181d81e63d43a7e6754a4b19f453c0a599baffbb6eed5db145e58120790868e95572187660fb7312d2f930b5ca485154e9c8211f3317f583d2a983a02f18bc8a57fe4d193498a267f6b7cb5b1de1624c5a231a21768a490c14c2e50683f1596243141b32b4aca0855413137f2a8b7da1d329342e6970638133828b2a1c3070453a1e95),
(0x12b2aab0b705cbd59c8313ac190dfa7674696268ac275fcfc6aba3d3f3bac055b36cf3086dea6c17086c145c55f3f16ed547d6c9bde8fb29f5441802569d7fb108c13daaacb939539f8f5b4f559f288532e6ed56a7cbcbe039cfba6c9cc7acddbe3887e552e31379ec0debe375c5342640a6e9e2475276f9da854473d051c81eded6a385613bddb613c15cbb59824bb5033127b9e7fe5043d679b800ade12392ac3f0b61532e57331f43eb1542a1db9c64811d7c5c20f734bdec69b08daca9ac06aba4c896779dea6d98a05c0e9d50e8a0cdf8365d78d768a8a1becd29a98ea071c337f77c8a936fa841a675bbb0bc5b7eef203278553436a976ecace8a4d480c14c724c69575bd006bfe294906d257522cc56197dfce7141742c9fef75b59187f40675896453adc7145775d9fb08e5e3906ab553b90356270a428d23906c0a104258c93866bcfa1b4c825374598576907fee8c24e565886c646555eb3733a5ca86eb819658261b90ad986600d9342ea0ecf8a191e9c15b89f2dbff3111833,0x5884f671abe223a49ecc18f239271338754a4ae284084de4198bf19ffa85560bb300f01f0bea9079ae24fc691e3f3855b91e6015efdd20c16f299f61809a171e71e2794133fa9123f249dc54d77bfb52b16b1b784f6a77029d2a502806a64a01736b0e004a9a778b87e5428f457d72f2f864ec00ef470b1edae881c4df6cc3f3f94f4cf1bd9b2a3e160c30c468ecfd91ac0febc7547456f9ec80a603a1f159708a8061904b9c382a1002765b9efe30e49b130d611a63321cc4b943dfb9694cdbba4c98b8d8b4536b83bc76a93852a04aa78614b9a14f3481f57ea0b8346cc488e8f2f5ac981352726e882dff9d45e969b5083d326b5862bf7e959ae0507132694ec05b6b47c3f80a3f3877f9c084887b6707b73444b036387a405c84662444e98e1b89a055b6fe672bbddf2dca0789dfbf47ae8ca15e284a9d6f25ee65084ad501a93aeb6fbf47405f1494e178cad5c8ec5cb7b452babf769a67c693a785107fa33a9703ad80c9c8fb510a75c6669a413cf7b52c084462d52cbd64851ead3,0xa413f2590a8d2f85bcef6810306b87c93bf300f6f1c5b79718493931d602c0ec8923312c90e608b8660b7fb7a504d7d2f744284f5765537e65505b2c6f7ecbd95122307edaf866b3940ba6171811ac9c90e545a73c32a8ff39c0bf67abb74f5292a0d3a1c0aed581b842d0500c1010cc7ad1edb5dd3634a534f08fa6755fa8988d82e26b8bf81a189f14912ee34b4ab447cefc02064aa0b9d0cb52845e84e300786ae6dd97186d24d33f2b9df905e56488cb4f59d347c57c0851493e45e98326c2bdbc625ce841993a2a152202aa51882dd1f2bdd335a610c7ae28cfb5b189c9ccbde2ad210a5d6799e3a519903eabd8fc69623180447afe53e32704a160b7767e8735e480cae057b2840a573c973b104fdf51156a88382efd262c16df457c08c65402b95ef8921ae7ae155e566ca26d7258e83dcd750c92c089629c9565ddd94490bcf929efdeee02c97a3ed0682cd19ed77dfa93d074169016f49045c00e5ac6b449ea3ce07776cfa3bf6850634588850e9e636ff34e52533ca349940e),
(0x21130408082e83b7c112a7cb3a6d86da8a18ed6fb10cc1ed92a75a1189af85f9581aa6c118155ae49a08d5dff8963a3f91ca4c01e92a5e4f0ef54c0c1ae0267fd1c179a9a7f8bf54584cdf7f0c2f40f7e4b31530795d708887a2defde12eff5a585b14f9f826e5527939fc12e0312d27edfa7fd41f32f1ae23b61dbe702cb9620322614d8da79a44f35fd79cf1eb8714973e720a4b4b0c508f205c274b922f219128a08c4ed80784d0bcee942256386bda93977d1b22dbe6ce37704faa0abc3cf3534b2eb09b418035d0a23bbf3e514760c7c892583438a7537aff400ff737b71a945a7d701e2fa54d00a9cb0ddf507a17b685585537cd273bb05dc60cd8cd8b7ddeb39261029ac0f2cca1f97553923f6d537aa0ee15b296e310f4168142dd006fb44496a09dd84f41dbceea0c0d76af203d9e7402df98cd02f3e737e6c7bde81974f545dddd72576f4e4a1e0a2814a95327712a32b415e29c22195635bbee24d87481bc933f88a54c75bd349ff66a787571ca886103147c1b8e17601925613a67,0xeaa0068c130a580082290c5b1e77a85379bb30a1d158b71399e327de1d215e03a76d3d5db998783d9177ef285eba9882aed20a06d13ab86f3c19e3e9f96fbccda7c583f09145c91317bd665a086622639c52f1582b9f8819e6b45f32c64f4f1747fdc0968adaba2ad812972d513852c20fccb902c2d81022914cc69ac0076e28ab3f8044b744e6a3840d99a8ff5f145d1fb769114744145800321c40d09039f97f8593169ab3cae97fe399c826cec6173acc92d63fb07cc1e831cf193a9a58135667a8e4e43d12c7f837cd0833265464e0c6aace4673f1e1dff49fcb3209ce8512f9b9428d25544fe240ff2acaaaa3dae5024b9902318badb5260af32a68d7a6c9143d4db90c76e37997701b076252540bf35e3e6573d314d96d5722bd800c4ab419644fd6d3c6afe8cf3a7b4f60c04a512270061363ecd71d8646b9a3b606c65abc9a328e1ad0bca5feabac3ceefdfe4a39914f09b19dbc5bc3bd4b4d429d1de43a7ccf81225ce6e64569e2906d8dfc58438c4133f5635dadb9cfc02b4743de5,0xd0e602eb1ac3704c03e8d7de69997bd8574121b087aed119fe7b968cd0b48aa7e5f49f9135997402158122491399b0bcb7829ab212cf98bc56b3c0d7849c2677e14e538e31ce521a336669b310f43422274a04840241b0e2ca624738821c5fe6ffd14e77291738cf78239e78b567ddea9de8f9e03699d38936c561d293919cb3e8289ab19ae45db854bb21c0570fee9709d255d070c22d83947d2738051e6b8f8ccf973d895c49d1c287ab43c48de25d7140d6e5d8d76c77add2b2e602f87d6fe93684372166cc7b1a39d92f05c638ecdfc176e1ff44317b9d3318a864279cfd4cc22eb1068f4c88a977d24e8158d303894367675fd45bd4c9e81686d89d18ad4c2cdd6f6364c6f839bf56b8c51975a28b84bd6388df60f387f6d2f015937835f5b987323212a8d3e8405b573adde9f3d86e4be6ce7963fc01a6f81bc080bb1de065d00a50f940345dea60973e9e6e1811e3efbf1841cbdb89f7c12fb7ac30f32a44e3e07c13e4a7a395afc01e33c90865b5efe75e6ca2ad2d81dbfeb162f5448),
(0x3d70edd3e9d20fe84cc7dc20cc77253c0e13c654bb6b9690bbb4213bd83619a582052eb4c12d05a7f3bda4752f29def645960add087d2c1cc743d917cf9b53f3d3771fb2a56db0b86cbc50aa0781b1130c730411cc55bc1ca054c08075c97327d606f15d813b366d60e6e897622c331e6073823e0c550cfe91d03a8cc5f854cdb0b6b63c449a94017e4a11fae64ab6458cdc5210c7968569806adc951b4bc13acefd319a7ce414e3eaaa7e12ce1806d26f444cee5b0690f99d8eaf1fe1f64be716fc75e1a0b85ed8486d6e7e9672b16e45430a555574db86853be7ca1cf6615f9da1c92f03c7b2207592bd92b765bb737ee60ad3a9303bc38de43536e1ac60378e3b18e3aa7b214605c38a40de2e4e5f359e01f7bb49b9b1f4fc839db282cc16519d10776e94380eb961b1f237a6f35533e7f365fb024414bb632c649dd6a14ffe0f5e373bbe83819fb34264d532dfdbe0da96966da69b8a579105162722fd9dcb6b65bfdcb78f270f7366ff5aab5eb851a3ba925fadb1431ff77a3c4ae897ac034ff2daed36a76e35,0x357acfe568c8ac68cbef50ff44ddd6f22eeb976476773acf574c16434c398d43af88d5dabd0f343c9cb2e660898851519ebf98d4304774d371136b70481b6cef8faf2dd78ec9f4c9eb6d0bf3d06a99b45a9ebc6a5a32e0fd0173d11560be88313e19d646636f0463687208146bc48af8ecc991fdad9c453493548eb6aeeeb6ef02f8fc130f210dc7c94735a9fb2e36fb720891f6b6bac804612f160ec04a8a59fe8cac31d4c4f93dd96615c5318806cfdaa0e7face88665590fb26dec65c861ac5b647b96d98f4ce7bdd1891abcfa99de81efe275131f58e2e1ed054bac519a43fc6ff7e078736409a3d61029af0f71d7b7f4ffc38ccd20c24f15f6678830508ed9e12dd4097a484052b939385ee9409292b4c75aa1cc73144beb2fea26c24d0803d3a4c5867d306c08682474761ba7c95d735c2e6fd92c6d6231d9110a23625bf36a37b279a21b9f3e7f9d614d66806ddadd26a47c00511daf6c06d33cbfc65f3f3453b7b4935b3662d9beddf68d4c888a7c2f4dcc2094195e2843bcfe320ead8eb383f721d46d4e0,0x1d3fbbd043e0cc168bbd85c1939edde658b2c676b9f1885ca99f1c9bf692712edffa9b2acca080ae784a44160c372302be74d0a0d6589c6db77774fa7bb197c7271a2bcc6b2b37f67edec8e851639db6e04b7054dce84d16dc51a5cd572051da03001deb20b9b77c206c2977b4c73e39b5da450747c39b0297569789ad0337d87390081c32cd9610c557f4ab0c0044d7773ae5d05272d5f20d9901b2106d5bbe10676a73a1775f7b313689b96fd6fbdba39f2666ef99dbce2ecf4f5d22a1259b80f1ffbc7d005fd0342cb579ec8f5e644141ee7f11bc96d2bbbc520be5be42c7fc756e1af517ffbf94e3bb1b01ec40141307a6a31727d16572fb808a5780fd09076944eb422b372060933ad337829646a0a6422d6b0f69757a7e4d3ac49d2f2ebc0b0e6ea37d68943d46fc4e5702f022227758cb07e71e480b8fd8ebb0da2749f6a6395be387123705eb1421efa61ce4317c89aa604bb8749a6b4c7af8c7185a4fe3254e1dcb806a04288bce17e2122bf3091ecea152966f5dc6774d0da68db408a00fe8669a0223b0),
(0x48a43e52e93c64fbeb89a7bd194f74a8587770f3f689606beaf4521c460b3243caf928ddaa3b761c136490b979e2474f2548dde6d431669501750d09656ac61867f2d78c58963a5d598086e6404da11a84bc0565ab20bd0947bc51d33af2af6f06ce94773095031510435ba4a33842aca957c3ccef8e513bf2504a909e7cc0b3cbc3f92f7643822e66244791d8e149e8e66edaecf474ff89d627a58890bc4c3c98eeda7f322e0d8c5e9d2d8045ea86a82ce923d927b151e3bf08dece580da28c3662df717fd88a30addf1083201dfccdddb63857d76888d6b6efbf457fcfc0a3a315168e554a7fa13fcd375d8e13bd4af3e1bb7cf0297558bb3f3b4d1f5b0e10541615c960c27cc1b45ed3e6aa047f67f9c0e63615d3e66bf2029611f0ce4d432319fc054ae8354108b0ef18b0e918a9d3a6cd7971716781d88f065f76630d3e67b37e13050d1f84c9225e9b5bcd8e313ad2bfaf21c648e1772b51d136918ba02086dcb9d12c79d149c13c6bcc61d18550074ca4bc16b98bfae9455850f4bb2f8ffc0c997f4361a3dc76e6fbdcc07ca6d,0x404635854caa4f0014303eeb2f5ecdc906967366ca8217e508d4e24738290e196438a4d8a20d1fe737b147f1c6dd3b2458053bcd55c86ba99563713c7c1a1e3944589a06d17f07c8be13da0b75e52f3a7dde96e74d103afc2d8f2ccd6eac595d50355fcd6c84d72c97032494e10eacef3049d6e92f8008ffbed7cea64ee0fa6eee84a44f4ccdb79d575198f28ed3245b2e74c9ba4b7939ecfd6e1233847dc4176de958510d9eb3deee8497eddea097b75e77296c02d261bcf10e03dc24068a8bc12f8e1bf9740d2243b7ec8f72d8632a09e0cd1afa5c2d8485a23f27e601255d3f7a01c018e4d8c8255af09f9972ac4677fb8b136dffebbd2d74c5e4685eaa2a74d22f2559168ee02ba83584e53d2ade491cf043057eaba6eb5803d6acac7b46bf9291b6094d17af32563c94a02d2afab8c2415cb7a0f6fc8e259f48cb2fe1302b2f63abfcd2e77b38560bbcf7ed0ac36847afbaaebf278859aeae026047bc1aae27d921c7258ba66c441845acdda6dde5780196d2c36b134ddc6d5571ad15b19c728638ccf1d052890cd80c883971de3,0xa536a6f8edf4969fc5f30ae2cda8ea6cbb3b1b9c4789c595a97b25ad0423d6856035e20fee5112c26c7394c70889eecd6c3ee025ad87f96331dd0c962267b0cbdc160e3c5cae1c00a31519cb5ed12bbffb26a0337970175e0e24aa87ac05938f09802243361aab0ff3c6d5cadf84a9ef73cd710d5e9b1c81fe2164415f6a56b6324059771cabd9f5635927d4124da58a0a99e0fb2b68d3bcf5a0d41e8d12721c692e9e21be0c4e6bf2c1a96c027c92aacfca61cec07880cec9a024d3165d7e65828a2e5a979bc65c00337ce357d04052e03063fe6a08153eddc28d95f3b868698c3bdf0c24c236d405bebee5796d0aa42e2383d8179fa9aaaa4555f00a4e0ea5a6911761e1f3c8132e38e581b1f61e31818d6ed06da8b87ede1f3164459b83ef939916018f3f20d202470bd7ace572d04401f62317f36c0f14f0a9838a389f01c4644860b3f0fd4a987505be4c57f7bf5a733a6578bdf86f31a5ebf4ba067e070ff19ff5cfd24edc16e51f28d7c6ddb261e29b8335020a8c33d1fa2503afebcbf32d1d0994c41bd212cfa656f4f2058a),
(0x1a848cad4220278cea69a58115af55c0a6dbaeb731c23b389790b2d79d977dc1079cbd4aa0f8a78ad920d6cf0c7c666323baa40b9b73eeec0396b238f8c87b9dffe58349dd6ca577cf5cba27a3f19d6566c114a781f49075e4719ec39b007cd93556c232fb73a36f98a298135efda3a577e660cbec6e2a7897e8b9b7b8491f672ae61821d18e91d46677cb384edfeda3c221c5622b6bd20b613f0e7858a9e345a9f079441bcbc943d0e26fb3a61fcf0564a39af178d56d07c539cac4d694b2eaba290ef775cae87bb2442875da9d02b7a90792a0db9c300be1656576dfc5ec9d94e604f75953828a07167239aa81562f514ce6655dcf0a1f95310035a18ac1609bde9c16670bfd86aeca0b021663834977661a87f37b6ac7847010aa7f7f257e30c398a6ec797889146dadfb131854371182af376f20c23dc8ab45b7c2db4292d8839647729bcd8c0034fac1186f83d34a02e59914756691376b5eac6994c446334111b590a67cf990e0f6bb44f7d771a2769facd5434677e1c7e16ad0348f16b1d3f9488d082f8ced050dcd11e8b64e3a6f9f1e5cab1896bc6f,0x838afa2256f334fb7b79d256e5109cb0a9b48761ee24a951eb348d45a2f5de090bf1756d8b94c70b83e879c57943c08e071d0fdd1941f4876c5091e92aed49cba1db9d5074d62bba2b60c44afead72104f2d1713f3d323a46bc968b4bfc015387cbc121ba1a450ac3d654d34c105d7b8be5565f325aae803b8827e06108be3943c8ca2f930ab5e84925292a592437bef643535751ae89deb0a382b97563ca83731caa2fba98a75d8913591663c6c10ffdddcd09f34a2cec28efaf6e35b29ebe3df9071f70c1dc64d6465b7510075d33c12bf83d017749cdb5bf1d08a3469b678652e1ca6cc57dfce4a60320e7e663f7c6f8f2370f52247b84ca5658c9e0d669c4492fa4b2650877850865b40a91b1a565dd48369682f195837db33d207cb09931b92bcba51e055cddd54c4ca822f577d097934815b3e86e03810b4ceac579c183d035d6dc63dfbb28417c332212b2222c8b8d42ad6f9a6dfe2a6204a7a6ce4e45411165e0bdd5291bcbc91c20b146195024f446399ee5c5eb99a8f85685b82f79eb45f0da0e5c06dd1b2f3cbcd7eb10c88659d0e8e40dd3c0bc,0x1f0d9903340122a7ca521f9677059f0f24900192b34e8ec368f73bfa52137f341a64f87b4d313ac975c663a7a73f477cf9f623f32b26b887bb050c6d025e0d9314586fa23a4e41e9a0c4c2a7ec2a740c5bb8a1e4bfebff302b0ccd4765861d9df6a107d3d6f5de79d4b75dfd9c20c6ce2849545779163176496607288327a5feeda128674cce884fcc0d7d8d480464f0144fa9d2d4fc10744e558c674efa07a77a5f87aeaae131ead7d0dfa38a9dccc8150ae2c504ecac3a1b6facf70164c48511c8fa6b61fd3dc2cf45168228ff0a6a10e5f474f1a5db34c5105e03c08f896c74fc9df35a51fa5b0f06878978fcfb000f38803e29e4b1ebe72a8218bd5eb095e5e3cec285c2b0ef528b866e93f287754dc0dcb443393d958782125e6ad249029090fb4f4e3fce6bc3a3f65b84948ee6460b1d1b8afdaba10f0e95b37ce27421f5102502f2da7c4574a52f8dfedcf52e9ca56f314f138cdda0566356c31e1227a9d68fca48271b91fea9f9e2af16847f1802480300751ba12b4f49b3407b0cb771c28e654d309d51190db79882629415a77e2082ebb939cd232),
(0xeea8f217532163f43db6d189c32a03c5ddb92470bfd414fd541649948a536bc94482a79fa8bde3e1a2278d47705f997c418fc4687713664c204c4400bf0c588dff119d98c8d1d1364a428b64c37e88909cc9b9e39199142507fe94e0730463a2e00cd3cad710beec5db758ae56eac0d13719672b4fdf7e3d572e87757a921aa08216d9305e0320779a3624fac5df5ac1d32ff07386ca62666b37823b1df8fd72f9744364fa2a136257f5ed50d71e473089c0727d3f80d545ef0820eb8b3a4a408b7186b324222c5944656c24b0c84107cae3646a4ae68b3077174284d0756354feebde645b8472c740f1d9e436bc0e283343f81ed8b5a462fbc874430b909f02e5313779ca7f76b17328b9c9fa0368482eb8a14d56025d94fb6216b4605c56839b4db33e3db8c470325d22f9ac502c8d7904b5406c513fbd98c6c4736786a26c1bfa08ab8afc510330cd2d27a1545fb3e8ef37dce242a7ea40874941af36dd81cbde26f5df082467b4741b34c59b90e5e96a4d18bc700942b0d2fc16e53656fe8a55f281f957bbbf76fb38f93fc195a2f302f3fe10f2b82c51c3,0x67b2c26318f8599cfafbce052b4fb512059d7b89147a61a06b197c3468c22ececead9c6b0a466bfda5160b5bd82ef89451ed5951a51039e92cbf0829967de25c34557c06b344c0be8bce465b2e6d177eeaf24eb6eba52789c39be1185a753a9a8b14b01229be7a87d3f1ab6510a10905bc56a619693bdf370b8c0e5081338617fd59bfc32b852ce770c4d5e0c58f43787ededf4969e95baf62789bd95549955e60c74ead6c4cd04223a6bfad15e493725730eacf9f2af5eae50d965aa04be92dd3a1a1ff6e010ea1a5be16407b90c0bcfe88ff0d2c5253e0ad733b0f07e77983409490b270fb35cd45ad5838bdbfc7751f8db92a7063cc73e7d9df6db4f0f458c48f0068e66679855dce65bb207d567cc0de8b5ff8390ca588b5f9559d221c77842a7c5d28f89a6710910ea3d8b5a66e59da1dd5b3090af4048b3ae8bb5a2545acb7419402057aebb90c63452d74fa92dfcb460c6f6d75be92bcc5bfa59146fe9ce81d79b22060e55c85be1dd358cb6cc700c8ccf2177c96f54eecfaaf8934453b64b703510ebbda788d55bd34877389b9639c1a5a49204652a8,0x31bf7333a6e74f663f3ef9ea0c484769771dca3938c2321adcef7f73142e7c88ea4433bd52012641a3227898416727d6ba17adc449bf7195b849901c38efb2b8f48ccae413d85ac751c99bf7adaf44f76c86eb8134cf5d9ccaeb4b826667789f0eb0b474f1260f49554abd8bc7fff1060ab72345fb8586de9d620106a31919be46a8f04dd3e947072b6d4f8d15ebdcf4ac6e6b16269be2b5347379d830ad3b27e476a24bd4550c3af6a4c70b54bdaabaaacab16a08ad148a673841e613eefa08d941afcfd3ebe7177482332adfa401d17b0b4ed5652014d543985c1ba0e6c0be17ce20cc4582dcdcf1f3d212d047e4b464134e73ae02c33bd7e131202a5c2693bbcd5add116e673486f44a825d1fad141c50c6e11f535e4a13f28ba5071dae8e84f591f51b7c0bd36f1883f553ab30c3fcfdd55cf108d4024087c447b11d355cfa9e9560a260997aa25a076d30019e438f476d1a0e87618761480a6dabff3b247eeaa15a38f9c32c57da22e054bdccba5fec2f258ee75408cd27efa1a1ce97e75672ea6fbed070f05251f840901c2933c3469092549f98a61721),
(0xf01c52846a6503bda35a89f13aa4f13ad4b2f5f5f036d5a62d7a0e72f1b3db30d2277f5f37339bbe28d6bd0b4c35fa7f3be6597b7c1211402369d62de0a5a2681ba732a620fcef94f3d98189643ead8a66b173db103338755cce518b6577ddcb5b13b040b888003f35cdfd6819d4890559a84076d6493c67ebea1d20cbe4e1d26932c7763d42ab1d33d2e093b9091b1d3123ece094cf757c21cf010f88aed5527d4967cb895f4ab399d205442c15c59218cc0d30675e9263ce66e175a54164e8ee79834f5b0cba767f1dd66744b02a8bcba8f8801cf94d20cceff986fe6fea7745c9e191b2bc4755b94fc7514c4dddc80f0ec191eea8746f8b3c91baa2e007e529f9345b9ae679c81d12e728a992912abcfd4655a9155e18d6834d20731fbc767a687c88daafe0c2f6e9fb7a21e762111a9c5e49d4c45e19f39db4e95343a32aee375954f00c14ecda030eab1f92f9df8bc3a274fb2c99656ba1d5884bcf191f60ffa059f568f3348f0f94023dbcc7e42c40e50fb7424ccd51a70f60d708901c08ab0f76113c96013e81f8a8db396ba16a3487dfd6565bbb7accffe7ef,0x91600870112b4837c3b899afffaf7508b9dfd70730eace5d255b8da3cbd60898fcc75dfe8b9ef06475e57c95807bf775bff6577af51734d76164513f8d262f9f2310e82c7b0f2b9a54da213f430fd5da98957216c1572b683ee79790d25eec15299050b89ec3b2d3deca853b2ff64477bb6b808e5e8598736d943e79e7f106f9d85396e7ac0204a59dece4c1c4c35baf6cac575fe9671e72d7737f1dbbb5e8d1374d663db603602e3f1541bcff119de16bc162ddd31d0958325506cd94ddbf17be09d23e2067ad4b9d3d0f012ca766cc01e25a3ba02d603b0bfa0bb056c201d92d6f8d3c953583d479c53c7e3f306e161ed22717ff9dd9ed49f7b32fa773f30340771b4ed10d0ceec27cda85fe16281d09647e0e19305d713e624b8e54c0953e108516baca8fc7324489be8bfe7d1caa56548dddb3e361f641cef206ee286b95245360f879b57b465945ee24dba3434ad838d484a1a5ccc8c8a83697f9f585752dfc6762f62b7b4d79553630b593c9fe9b588720d23ba9c07f30af53c7751c645a7db7f596fcced66f9848d707fd658d0279ad4990c0622fdab4bfc4f8,0x54418fc41e9ef395dcf3778741132c4e8fe602083bba029c46685be7838b4f0295f23731521c019f7adb11e8471a1e8cc9ee2a29daa56cfb9d4298bbf3d610b7e0aa03533d8b987fe0d3cd32f030830370171a5341e837382c03c2838fa4658d6a94e082e601cb9e94bb6c45d4a5169b4f0d2d2c4ec2db8892b00ce27797f9b287d3c65eca76967dd6117fa825a2ecbfa88e3fdde196c08e2705a290eceae6a6a5a7621c6bc1a654da3e238c13f50da4a0df2e88b5948ff6ae29ea18052030b0714b3ee3a9a366c30347423653dcc95b7db8011239aa75ea82a938a9d1c9af981fec454eb7ae8233c94d6318c2478254d03b02a2fea2495092af2b74b42d4c7fa96b400f886823f8da54df6146b1281890cf3a6acb5755692d34d8584c98b43717f4a4f625a3cdaaac8cf44cae729f7d63612dac82442c7cd8386cf65ed396a3e2227462dfdb24b10dad5a48c360ec4fe5783efba8a8df69d4c99d3a3146b1b0a0b10b683f38fc0f8d48872e6a84d027450edf8fbb530f4d52671f9dc67d80d73a7f636b9e85a954e0807b883e0a7a9c09038628acaa80595f708815cb),
(0x3c0714a11a9940ef68d6a27c4ea93c4eb52cbd7d7c0db5698b5e839cbc6cf6cc3489dfd7cdcce6ef8a35af42d30d7e9fcef9965edf04845008da758b7829689a06e9cca9883f3be53cf66062590fab6299ac5cf6c40cce1d57339462d95df772d6c4ec102e22000fcd737f5a06752241566a101db5924f19fafa874832f938749a4cb1dd8f50aac74cf4b824ee4246c74c48fb382533dd5f0873c043e22bb5549f5259f2e257d2ace67481510b0571648633034c19d7a498f399b85d6950593a3b9e60d3d6c32e9d9fc77599d12c09c8da95ccfb78f1931a851ef5ef3e2c0cb8bf111f4890f381e7e47dfd6f9ddaee5bcee1cede523e7a286a983fc11719aaa3af89ee770d78d471c056675c7163d605de398b44b1d397623dbb6d0bd7ee1585ac79eb0e18d6d6ef48b88bb16b64ba0f51fb9b510fcdee34c40aa5f2e85f935d469ab6b684758644e27116fd7579e78cbebd0dbf481e5e7d36a766951558bfc13fcb4d4b6c3975fb16f8580dadd7ceaa21660af854a4631989da4592baddf63b94b11d4ade52fdb9ea30400af2758dd3ce0db5d49e6f430832e7ef7952b,0x36626f3934be4148e687a90a9d2305d4bf7c22de19018f307ae2d5e2dc9c90c30edbd79a1b5adc68f0b532115ed9b777b57ccf6a6c6a3cff13faf43e632093464a2bedf044ab207ab309ce9cba9b86e6aac6c32a96cb84950df6b6899f8c459b905bcc93f81c6297c1ab0c7b1f3aa1b73d7ab1cc643e289ce302f4a3f52424c1ef5f92dadc9975173a659aa282b2e9373e91ed0f985ec8699bdae9dc70505edc3e47b35608c83d3c124f6f34a876048872004a66b15af57c2dca0d0e2ec589360bea3a5e1c58c97ad4cddb6ff167024bf2e01c91112dd11390a207d8fe3b1caf3cf8fd3ef3e1ab06161a7ce239060fa2551468ffc0ae9a42bd92e5ac270d1b1b4c4cbf311f443c9e859d1d0bf8e7ce1a29e23a92e5a509eddc96f5bb4634374d77f7a24aab105fda42970340a6a60e8f72603c611be720ee7ac9a96a12562b7c7c684db6202120b8d39b05306c718c88c77b924d00e30d0ce78b3ffca1174563cfd6a7ac80463d2e1d73c4ff266424738e307eac19f7655405599ec66be7a2beab16dd6b3208d0a6794d4c6ed716c6d5b721cb5190ea531820aa3807b80,0x26ad5d9005cb321d3b468322d87016b50301b3825b9863c439c90aa1c42fb28ce4774936058ba79e16cb1118abc9340af359a4effd2b92736cbd5a5f8f396c4284ec265f2452ff3f72496117798847552db6b3b806df5f01d45680b4e77fe1bfe3f37813546453c85ecfb1bf78a0eed9be644d93a6e9ff940b12fae3c7cafd3d3a1ec7b9ae2ca4261d01f3ba0a868923fba90ce6ee5449dbdc560bb02c0ad6ecfd8de80cd61ade552b2a8501d2bced0f39603d560baa0a67bd056ccbc7cc25938aebe8d144652244ac73c2eefac5700292c1ab02a54f5732b3f4735d6f9bc2b74cda0f9c11950c2655d46c7ebbd3d9f58f0cb46036b71da0021c888e7d9ca73346dcbd193bd18431eb344f8edb169f1d48739e284d6316eb35099db50b9195d8a3882b474353f7b6d5518c4f7d1f0e1946bcb3b8561c5a7f29a04eec0eeddad052c6b16a5279ed915bae8ec2a8cef3eee3989a67b61f94752cc0a297111d9eaa504a00c024ed810e8e037182b3b70cdbe315709a7346285083f765329484a24f576a8281ac6326221bdde97468320bf1601a3bdea0f119d68fbda80de63),
(0x3076107459e88ca5913ce22aef3ac81e2d6babac3c6fb6f40f77feb0cc2f222a6c71e693aa4e2c89fac6d405f216b0e475caa0f4e14e491058c66bd96eafb47082ad2cd47b41cd38d3321464cfcf3479f54ef3e535187f21851ce5664231526bed05c6dbd9c12d704a8e9728a5bb330d76f3ee4e26d4105048368a0485f414f33850a289bc010a70234ef4d3100f38626f1aa55f9060fdeaa79c0a565b3223e91900394b29e4e507ed09c8b2b8f27aef4525bb01d431a359916ce888771c93ed858ff3085957afb87abaf3698d98788bc9fff3079240076423cb44115ea884ee58ad8aef3032717fd317f4d968618d43b309b450113bcd844cc24d651922bd9195c87fc4e157da84f2cab958220da14ce3edc098d4b9e2ab24a0dcd85cbfa625f8b281298ed08d21d9bdf05eb9fe613b04be109d96b1c3a12acd78f225f3651aa2baf84bbf30368e073449662f9dfea3b7a1fdb48f4d801f987faba84d410f9e79105fa066d4fa07f6a28bc0068aca2ffe7043c5693868c5934a593b039e9f51cdabaf832df133838282bb8bbd76f43a5f5fd251ca813b8a23a3c6d1e94bdf57037e89,0x184ce3eb796a87938358573c8cf994b295d094ff795a289f38b0debc1e51ba7871146032fb90586dc921b0b3a05b3ae7e4cc465aa103b0b29dc51abaa1ede641c8e26fe71923f31369c776b4ad3a4f71f663e93fa5ca176c32c9e63050e922445210986e8f04acec923331cea35525f5d5c1a21229d6aff2874b5f48b5a822975dbe0753386d38a5d041e90b5dd7c9ad6e93f3b036eb5682d9f503d57676ea5cc5e843cee76d64b930c6e8865e5a126e17810d8166de97f12248db57ad65d2b16e7d1a1a77eec51e7d102f79a7f6adb37963b199c3c47364dc8190e3aee3cf8dbef9bab239e8b0142778ce45dc2967426d8ad635866a9d19effc99df70573db379b4c825707a787c5812475033f8fea92416399f98d0dd462440d6461c45f030e2e96ab66d080744a271c430bf258612da1c73b978b46eb31b2e42f829ad9bd0d68aba46273ee600a205414c8e20c93610130c2a3ad2ab96f2d9315537128b1352a448bb4883cdcb4c1da734cda748a4412437cc886be8b64b363ab65b959a6f14493b7daca90d9a7772863c343f201f26db5ab7e9ee90a39169a0e7c64f46db2559f9,0x62ad24fac5dfe7584217cb2d9b61f6acf01bad0df82374ecc9a97ca31dfaab939b9e1bd0ba95986ec876e5a9f2c30fba09e530aadfaeed7bba097fbd4f90cfa9f795b008d48b292f3d9e4e845309b7bd8891c3aa076013130aecda3672512d72d1ded034cd5be0862a8b17cb6f06cf03f87ab7c911ef8d034432d86a7823ee1766c3c5228670158273ce320092886d7c210a9105e148f274f757c2291643e391487316e0272708a3bf07f23052b5bbb45bb89ee8d6927cf5cecbe0f6151e9790f7ca552701131d4bfa6c6da52243bf9a771889449eb8c566aa33205f1291b790aafba301a04434198f6477fba5e0c72c050d4c970852792af8f67aa82f02699c12cf10309faa4f1fed55b3d29d7971f74157f3d01751b70ceb3ed734969bf7a884c4bd1bc4ce778286cc0b5934b1c69544e3a115c0382e41a7c43a610fb05edff54abe4a376d8e0f6d7f91f8c0d804327db4d1300cf19d6951ce5002aa8e91f841d709ffded23a375cb83ed95e614c90dc35dfc8ce6a3e4349608ec51774fa87c6b5a819d369a1fafecc17fef519eb85c46ff9093e562771c1e2c569814f815db0b05),
(0x584ce4c8756378242fe5514136e58e0d1b7d3feb3cd2e5ad7aa0a153415eee83ce2e26146b61e5457b63a6d5dfb6d006ffcb5bca436f0d063c35150c8f431b540a08d1df66d01afaf8d60233df327ba5423061b1acc2d5fd73a7d727d7ecf82f6770a39f704d749053f136b3d7298c86fb511412d7c762c8bec7d29618d0fe4919d8bc7143b6f73b7527969cd09957a9949e739a71f3db5db4cd1c93c1a88ef78c94007565efab62599c881c98d566f80cbbd925370fc64c9deab54de38a771b678299517cb1cb3cd089dbfb635208824de2dbe4276bd0200917a65d536e6d67a4094d90bbebdc7aab0910adda9270b3cdeec7f1871bb842a11463c062a6e6b643544331b88e6fbdcea821ec0b8ec8d8bc4e7315f927033e000812fe0458c0949c27e56f14a2de3aea1f85d9d900862079cbba984b3f68d6a645986dd0bee5e39a21d2ed82255a8e88d0353d76e605b547cd46b1aa57df61731373b0cba5d6d8b2755e44c96e37d09171654664dc26f71c67b2fa5020bb3047d35c86176337819bd7fb1fb8e48be726cc1e70000009652ef97b2063c18a35206970c25641c734a69a1741694fb5f,0xf538868be0ecf209db568bc47a0ab8099b7fa213f06e220cb57d3627c6dad1d319159fa2900dec6e96e5e6b4b647752817a01b6879a922cd335762afa3aa082b4247f07dda02b26e29139341676cc41af61c679b5a47f683f56ee57de7129fac24c398915a122e511787d348e7a2fb28f6baf75ffbd683c3728ac79193eee6f789b13688870025ce8d6451c25d665f48219e2858bc69cd51b580696ee028b39384b5f1c486360d9ae439bbddbee594606d065f4772144c819b7e00cc223cd4969d8fcae97c5e39dbcc5995b4a32d2e027cd6b27f42fca6e5456aeaa7a3f06df207fc4eac3fee322f019ca4da8bd37f0d2e7d493c0ca2f0a2d6bc8c96f2a2650b482519800b1a2e2c271360381ea2929ba838150304ff83c0c90baa40b26e40649c077a63d852e84d7ea0b2d467befae6e15e039b15f9803fc2cb48da1d14a4cccd30b1f32408bf35ae1e235bf0c64ebb267197fc4613515ae607233db09675612de04651740083644b395d231c9430ab798fecde76df6f4de66c4d3f58be03839fb8a600ebe5a5be25401a305c4011297cf10f38ae9372c5f959ce60c77da2c06d604e08a2f27,0x557fddd9f502c40587506a55fdf37e74f0c4d647631edc139ae97b37e8c9c88f94b69e9ef26f6d5f7c74f427649f2df7e5c67ca3cf4db59146f5595e85064a709c460db9550f87b26d8d82b5d0acf771e1f67b1760a797ff94ee17713c858474553824fda0e58b77100320b7353f610e1f6319e4bad9a282c8b8250b9168857ba27c2eae74c007edc7d51999e064a099eb8c938098944776b7675360d4bee52fd1870f04f555557c0c5fda4f4b33ce1335e1b7134fc4eebbd92ed017aef5f140e8706be000cb3687172e87cd32a4c4ed0c8c7a38fbe4e55cb1d0669f6b3efe509e982758c0ab72aec4e0fa79f7a4188036cb37e6375b34c89a3a9127996482c1652891be92ee0e65917580e8104a07c03e4d049a6b2333549787ac04d3d8f40f170803a3ea3e048f3958cc5b728189599e584363870664528e5ef7da559a30eef3fe71419122f2fc9d400270e59df593971b70072169c367b230d875fc6fe79c6f1c0053d673e0505db054a36c8c73c0bee0db8efd6e2fdc7aedd1bff46824c28facac262aa7ffc44e63ce632208c7f2c53f6e0259e9c64f2c17a7ebdc2f534b22c16d1d6bef551),
(0x4bcca679f5df4fec5488289b62f17ae525cf0ef76c410a337f477b57689b561dbf13d88c481661123edc5e6519df5c05513f60852169cd21144bb6d5366355418a269dfc1eed682131a31dda87bc0359b4a883480c76d5ea8b9d7cf87b995e1ce35f6a68417411a25676cf169fae7e3897a293103a0f93e685128085697ff15bcb5a4504ee467db94d7d1bcd387a8150f09ccea6a21ca99b01250c26eda80df5582048c2dc599a326d94ff8f78ade5e24f4cfcbea0a40b7fe888654b7daefdfed7a405f525d38e82d6c2b9c4979406a38f1f353107252819c2af5537d01f062834334f660d3a35451bb17157aa522a9dff5a161043f133833ba82f863d2b9851f5e904e18b0174cf2aededb694b421852f6fe0938e57ced3c1fef089c8d81249342adc43cfc30c8a51dc3ae9b81c23037329bb63844a0b9e04ebed4b3c744caf7049cb76c4b8c6cd8e39953eebaff169ac4fa7de2868c39138f6a8fe71faf13826e215ea99d889bd812a79a5d9483d6ae1c27c7e4ae6af6cb68bb3cec458b524006fed3850053e93ba166a71edf89814cf84c2cfb51b03e4450150a368e61ddcf94ea520f119a6a5b91625b9cc206ce3fef6b7139043f7,0x30a9c74017bb54db9d88e9b2511c6b0f0b677b228e1460db3372ed52282676b1b5edfe8063409f06c1a63993566eb3a35022d206ba354259b3e0cabef3cb965efc03996642f7de837e209f3dbe2da807649b7ccc6a2911707745e01d205b7e115b2c70d3452bbab6c8d242121b480d08bcb1e90e8f103ad276386ae99bbfd26115c745de08f669e9c6982b679f471da12355e6690fddc0859b13e78b7168cf482325410107b394b379eadc0eadaf163a38f16289264090e926d6adf42f3e13b853da875ff4b96ab1a4b65219697da042c0e916327a8e37dadf2bc74b1175474f4fbc9b3cfef8709800d9aab718f78fd4d56f57ee8a691074b6f114a259a3aa46f053a3fcf319d1e2976a9e8a43efcf17368d0e970cf64102dcefd0982bedc8027c2096fe54bef5ce839a6f6c737a37c2a2fc98faed432734e9e97b790feba8b0c22222bb36600b2bb1cfcb70e368e66d2fca28901162d3714913d1436e7d53ec74e7802ef81aa9749fe4e3364150986861b20c42642a843ea0d4a38290b861be560dfa56060008e0c2a0c997449f17a69a812738d6b7f362aebcd9377e5914cf0173832298cae11f9ad68caff58a2c2c9e72247c9503de,0x3130d462b94be3885e4d581b3e510ab9c8ce940bd4e2afb2c005b6f664e06b9357ef73cc1e5d5b2c1f7ff6816d1ca0bfba0b7323a88a2480bbe3a6b47803e85c5ecc1d76c19b3ed79eafdb51a49ed0b7ce667ca0d1b5c1ee43559f438f790d93ed63b9f7ff7f2dd4b710ebc4df92247fa608cce39cf636494681c18d1f5173d94e35e94f4f169e126cc8f62b4a3ee0ee01c8dbc55b1d6603ad41af8f8f99e17ea3f317c5946faa8682f65c1634a95650a30ebd1008224957c096cd0129bb573dc7678436a6dedc4143c7c0b5b05ef3f30f9d38c10879d98c868eb9a613b9897ba65e7e29467f4bd7e726887948178700320e0a6f8907a980a756246651c01e41e7f11395ef52d4c86c375dbeba2341aa2553f3d6a21ffea16bd818a1cc9aaa75a7f4adf1d6ddc70f738366087605849189a68a9657eb50c005aed62bcc35be5510b55c4b10a632d35d3d902e113b1d7e05b922f6db365522ab18262b69b12609c72e9991d45af681a1d4c74621583cc33d618a2eca8e90cd4c1d885874a18db08d14f9537fd3facfba7d3031165f7bb8a59bdbe37254ac9b1e1d8ddc509ad1d412ccb932e811f651cb648e1e0716f5244049844c3e9b8e),
(0x257c59dd1d4930c3c0c87d15df9d2ad42ff3038568f66b724bdfd5b3005d83c54bdce6cc437b2c97dd18684c220d848dd2492f0a32c0dd571ebce74965024379d59e7ffeae5fd843f11f82f5708b2fad57c9bece87ba271f0e7775d9fd84f9c825a3844a8f32cd05476d6fbea8beb8a73c5868772ba291770546a6d1de5b8ef947ddb4acfa0b640b0dd9eaf4cf9087600b3f589159cfd633b82253cc927dad1d9fea3b6ea2dfa796a5f632cb7bf8514a8663e4b9e8c6afaf67cabe2bdd2b985f46190e73e6bd071528cd760ce90d0336e73749aa9e2dd4fc896ecc6fbac2e73d606bbaac3ef155f42debb3ef40f28c7159cb854ba6d16fe60aec8d7d6b37ec10656d5d234db91b8ac57b3d0f34e6f5c4d2a3d9f8c25d6feb3e905158e884230d5f11b2e637cad312ff557ac77580f6e10431f0f9845799df66421508f9055c4ae685999b209057b3dcf26ea00ee08bf82e4edaca1f46c1e7a6f476745e28a93336e6988da3d293eb94758fbeec71b622d6012f15c564b093f649ee4be7ff6b6830db503abd82533767dec34ff03b5e182911c4dd38263e20408a297a59bb9441a263fe1e44be632d13d263acb55562d63d265120975947be93a8caf,0xa83161de8df76c6d0ca68a29e3bea7ea30ba22ae97c3766328cc3b8a749f574d218284ab3a82e6356320bb56dd84a11d61431d6a474933c9decee787026bfbcafa69ef49e49d559c779c5bea57a477f9882f27319c232bc62c5bda41df96cf837c396fb49d3c1cb8117ba88a71c8a271483005fc111f5b3646f811d059f424d00a2e5cd2e76b477eef4d4834982a03048ba3bdce1428c1fc7d965f91be8b5c0c77027692c2d3981385d75b9b18dcb76e0aafd3c785642665e1e77bcc85ad6fdb94f6c21cfc849e3458425d98d901e77e35dd283f527ac2123b81245baaa71119f8d32b1ad6efecdfa42189fb1479e217faae1adb8368ea39cb91c0f36bee698f97e0f07442772981ddd8de15ed48a6066e752a792ccd6ebcd74afb079da2ea2d30e579deae3f10f1a39669a45da055ad24a6489278496496f5b4d944bf3e05b5e298334e71da74c7181132e0f1755ceedc86d0b745a85186d0bdc98babd732a8d98a0834ada62bafb4d1f1ee380ef7586be9fbdd3d07a16bdc02970f5c22a959b83d2fc8e36c65b77a9752a2e5f82400e507f75da17ef54c5721191c5f0338bca7c4be5b8c956315d1fae9cde8bc816c191c405d03546491ec7b1a,0x1f046c3984ba58ba17e9801c8baadc043703167d64a2f69cdf0877ac475f59b06c49ef7212e7b97abe8946a64a61430ebb8e97441ecd3a74fd690dd63ddec4118d2cd2428bf0c9132e842a299a503349de7df9d041e00c6fea38bbfba4812c872eb89fc48717e8a721d853b23a1a5f7e10c1bf208eb5c0eaac9f89e62146aeb6e35ddc57081e3bc67006b016c8692a050cfd7b70103dffb444ac684dae6ed09eb78731b3ff48759bcad470421fac98a718e64be0e8d7d8851d0fc1197525d313e537c294b9fa58bb2f3e07c1860987ee505c1564138b9c03712c78926a82ba30feb6659f6a089a8623221c267de23bff0a7fba55eba93eeb5ddc523dd771d44c0d17e9159c187c02fee0e9fe8271ed927c703c088db7b1e28b3b54ea9add57a04d189335e0767f4a083fd2fb721995e54abb76667d252411a79c82862e3bd96c3f554664fde8b76d6581f887c6dbe9f776a94770c87dbed515322c16e7dccb2d0f31e4f4c9da4a0fc2af46706124d520153a63706ee6ff83797641294407f3634c6207130055d647611e7d13b5cf0d1958e57fbaae2e65e8b018fa3d717aab7ddd92464e86ca5b1623c88771b6ba4f61a6183a6708c34e5e51a2fef),
(0xc6a26e80bbde60c381afb344e9084d6d8ce6fa3b3ce3f56b46f71a7e167e75ee81065b4a33c823178e39aa30a7644a174451ba93417dcc9686511b1fddc975c783a42a855361a4b7597cb9e9e98317565bfb1c728dbee047d85027dff376cfb6b024bf34a958c157aeab11dd0e138c4532f03d0af2cd77bbfae494deaaab714d192b66890b6e2c5a5def93b2f8183791a4e5e78ea015f1a1c528c12920992bb105f4de72cdc238e454db520ef4c1eefc653dec28774130fbc5ca887420722e4ed52ffe0c4f6204276494942dc20106a5c71d38698af282fad28a9e217a615acf6a4e562f5b7f9b708f97e9c0a7485050758f33783a1f252bf15b6eddbf347e70cbe5cdefd70e6ccb76ad4635c1c2299e9db3d4864c88b026874092a3fdef4c358c295ea96c0a0a2a9241315d96cc31e20624b0373dbbec40f1e2184d0b5097d86adf4bc52edd1821e080f12853ebb1833614c838c65c4277a2a457bdc428767d2b62e11d26dae2b9a994909187beccf825f27df5687e99638e64b1bcbc1ef6d1cf7e8368841a4e6490cf720fde07ca884165307ff45f4a5fc93f8302c8771f73b86245f87fb6af1096268513d9d694601d5e905daa8fa0b12ed7b28569906d47,0x751ca93c1312e776cf55f0f8643a16b502dbdf18bf090168f2958936fa1b6dbea430dc8623a7bc30b40fadda48c8a9a6f1fde4a4d2cf7983dbad13f62db414e3ab0167a4390a62ffbc74d81612fb37e946c6c039cc0f3e08de81e29eb626a5b5601622bc3d9fadc729184bc7cec8366f67fa81dbdcc0b22d75523bdc8a56a628a0923299ee661c672c6833e91f53bf701dba902c99bab1b679212cc626f3177d99a03bf888b3222ddddfd45a1f0119d69af051212e45141ce79b798f5a4c47ef4486e51c74a1b714a493e1a0f248a630fda0f054220ef955f59e82dd28ce3c62718d22368852ba724381e7e90bbb632b67d5ac96a0f7fe0956eb26b537b520cbbb8fc7a2b4fc266f12fc9032f801eead1a366e58b99abbbba8a4375d255ce5a89f0d230f32dd12ced99af182c13c1bdb4993c259e572382a3949f8eb81dff711e8c70ce61eded31e17d6d3f91fcd4246c4fa6a1b0f1ab70c1859d0299a23b59c1197b6d11378f7f83c5fc2bd6dd2d126fb88555bf6e68e9bafdfa91a2ecb2a5a258256345dadc5af1f9bee21dd7060289b2eb3e459dd08b6b566180f2a80dc1152557198fed0b4d60789dd3dd2dcb40416b3485b077252539c1c051ddc0cfcc0,0x2a536d57beb975fc2d7720facab3b8cb30cba166129211738dadcf154b91ff52e42ed430c8082971b748531b3f70f64ab164b4419f3ac76318919b920ecdd568bf3f8ec274c590e45bbc6c1f95681119bdfa14fabb9ff0688caee5511d06c94917931f14f6928c985d68997a029e0c0402aa16cbd2b8c3532ccc0eaa370d2cd5191c45e07037a59326100e3cc43fb6596dd93a465482d1e20d6b30f32de95d85775a366c643dbb15817d51d853129a3cccef71b0cb8ff290d30d0c177f9619985fd7affd18a8bf895e78536c5c41e175ee3158a95e661c729e7675ea6a96a01120ca1163f92b345b8c2255e8eb57a1ae2332ac21f9c4b72081254a5af2f77e6a02139414d97977773c60a61b3391997ced50fa2d4af39024bf7948df8db125cced1dc3225919e6d445fcea58667749b0b006b40efe77f1f72d36b16d38d3500ae76a63916a6b3a9ee58125d60bae0ece91e1ffbd15778100af210303b3b231a7942ef3e0111a98a7e32110bf32db5db7a847c12700a07badc6f0966d90a840d0650ad0365c2e640f7e79e90e0c885271ec250413a33ef180fb8f102d69095761c6b48a802a1f9ca25e0f5e63d5a96ccf57d65b307ec18e1c52e29a12db6578b),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077411bc5,0x2979337aec9d6778a142633fba16999598c0cdf932620c0bada682a7d6bd0f8dc7e42d5aedc3ef63e068d6a2af53bfaa82e9721c3c5bc8589037c4d5f4d93d9f4c916e9b17a0f69781a872a00ec34ce0c99d267ee15c00c09a55ed3e5e63fce583023fc59676ebe97b9af6075c437dbcd3d9992c7324b3beb099dba08011a444ccea105263e060eee710c48d64c063c2c87fd43181829b23645607a6ef8963c16a59e5509ddb5c52839dacb6d7f93176b7f5c6b5e22384eb4281fe1fd45cbd34e3d0508c6e44293dba5dc0233ad4573bb15f3a977518f6b02615b640ff5661f6cbd31f9c79c02f64be539fea98e0fc73b3a80f39c62cae3d2bee3ef3e1496f81faeacd40b3764ecd6b4e400bce6ca560e5c70404d253692437a16cbd35c69d9199a8c33703723ea7a2abdf58cad0ff62f42b2d7e2dba58438ec37b7e111ba719bd7401e402f2aca41223710821110209cca59dea79e5be4bc6b7e104c67fc05d2d2356b7dc5dd5ccdc553011aad69230087a4fdee04011db418b882e19dc6c23e44e8944d787846bb553488dcd22dfb5a80c5ee41fdaa0bb68eb4d5e66bb5428888c72add64ada43efaadca3d0d15f101eb42e304d7479845eed9998ac13db920ae03,0x331e47d9df74269eeca1e842e30dfcca9673181ee718a6873cfab3ffeb5d125e3e21ac977d880b35b56a550d62e6e445da4f9f3e2996980be9542773aca98aae0fd14b75a5a61d25f16cb096e1a07ef9edbb60cacc093e99484e98171e52a8b3abf8050965a65977cfc34576284da1ca822398f4da80b3ec23283552981c9ef93793d5972bdd12018370f7ca28bc45906ce65d1374899214d6f7db4b38a51fe38fc88eb1d3d05b1d66ad1f99e0cf41695f642715c868ab7b8f99f2772fc43095a370bcd5114867a9fb623eee88389b3d8f3f868a2bfa28fe364322aadf4ff2ef621c449b78c405abbe0d8dafde377b701c71f17c27d7f07cbd68c3e25abcc76b7898179044deef1235c1ea157c433d733dbbf1063616944ebf9e15f58356039bc3b219110315c954081869489d4ea97875a31b733be8cf39a3f907860766f907d9cc360aa2030121234abf929ea462b5540036c36770f571fe6193bf8ee886c958fde756a7bbb1f50a5a47167b785b4798815061e206d7c3475812ef3aa7c294623ecbb41316e78d9c78a93341c905ce09edc2514d4523fe6472e41f9e2d4dc369e4512828ebe707e2ce6ba2a261a99fe46a3aa8f1ff10bf028eb08f52c9e290ef275),
(0x4489dce27d9b290ef5e22e321a2a9d21d53924d4ed84b54853,0x0,0x0),
(0x3e6fff7395baaf073fbb4a583d643834e1681b547bba7475c65a046d,0x2b6499b8b86a768f712da0aea1c994224b3bd4786f01f323b45a0fc7,0x282990a99b7cb16945daab30be64370b0bc26b23e75d31fe9d9284eb),
(0x40000000000000000000000000000000000000000000000000000000086928fc3,0x0,0x2d99a11954cf05599955dcb36633487d82e3bb1820458679645815f4fee7cd683),
(0x71507311c422ebb63658f61abb4074608e48ba92896d,0x0,0x0),
(0x168827111a08e53f6dbb8619851eebe263bda3422cc4c56e49e9,0x5da3bdb4dd3f042e3d2fd088dab0140c6934490827535794790,0x40ea626530c085d07f449d0f95fbfca47fe9c523be4d3221963),
(0xad861175a0d72f4fe762307a65aa72a51fc3a8fd7fe189660c45a5db5d,0x0,0x4633df3f42e96d07de972539b5508252bdbf811e0d183abdfcb5862c98),
(0x35c689e406e061bb34600c8fa566cd8ffe09fb141368f379dd11c5e1ea8d073,0x0,0x28df86c95a73ea9ba3f9604007ab8c72043a9876efc1b1139c407c13a36d09e),
(0x43541c82ac100cbcc7ba459a15616f5cc5c32289f3af132d9cc622aa46809c0bef3,0x1d6606648b1ba34415240404ebf17d97887db6a6d6a9b5d78e7919481f55de68e5c,0x33e77c1b1d9695f5aeb5d284b4323e7c551fffbbbbe47ff455332f2ffa6a53077cf),
(0xda99d05ee362a0bc6fa6a1609ef4091f88e640bc5a13ddc3d73de5a5215a2e230816c7f8ca45b,0x5d40e6f04645e3673f668a93dec19b4e6b2ccffaf43e5fc0053529d1d1401ba339f99c4e9f1c6,0xbd3df94f01e01ed9a22589f9da15beb2ec6ad3d7409b39a9df2f6b52d05c7888dbf194206ecde),
(0xc6608f44d92e46ac17e5b5efd8cebe54086eb1b0a821033b2a5f39f30d69d147829dd871dd0062f628c45f3,0x51063b34ac8733c00463332263019924e84bd6ed3ba2c907571ca34c926c365840680bc59823a4673b9dae3,0x5176e8d74bdce733f0ed84e5c3124c84641481bec032ec5f42e8492ac7ce325d4c6cd46a50ec49945a5f6e9),
(0xdf2ca12d74540f819ae26cadd3e8961e897c87e6bd2608aa30473f2f813c7a7c5567434c9eeb822c8d0d0e75,0x6a694cf6aedf6916f903ef356c87d129c8671688aebaa805a933a8e7d954db314420d64414ccd1b099e727f0,0xaffe3a73c8612275911b081ae7e83bbf0e9605c95725f11e70eadbbac06b5d78a9e2d03040f78617f9949691),
(0x363c09d7b2761b753f56329bdd8bf642adbcad1337b826a1d2241871d3d06a1dce92c8712a2e5254481ecf6b34e027b9,0x1bfca8ca577e5ec6dd51580b1cf009691db36747b8461e8e96045379ff9c7a9da33b520b29322edfd09bd5fb0a6ffa59,0x3219b6ca073da6a84455014c6af03c02e709a7a796074066708bd1830494295ecb5af2f51218534f9cf0d741511bfd61),
(0x2b439b0c737c8e41235c0ca8b43024ffa08c589c1228d815183b3baaf098ce4101ecb5dfd3e5f83693f6a5c30f38f00f6092e787,0x28bdce16c46d241c75debd47933768e3b6c83558e79ef6b437a397677134ac47fed07f3bd96f61a1d263ff0fe39459c8aae7cb30,0x1e5b769a78c0353c0867aed65500887229f7b4bc560e5a33e9b3571c09778560cf630ea10139a761579fc1b869b9eb7c7aaf72cb),
(0x14ee728da7deb03705bd1e83c4331a699dbf709e95de2c917e5df24c51fba81082df12d6e4bcf1e9fdaa8037289668e97d067f67a2df659,0x0,0x1fe3ef5549504033b47b60faf4c0353f59eec07d08043289814ee30c837b7aead07453c35820038702d990fe359b408f2dcd979713c581),
(0x850cada6ed4e4199bf3a603710e1d5a3d7f7209c0a207ccbd27eaa67b66a73b025c06c9207676fe39078f5312e402875266a49ec3d9541fdef,0x6963cc0806ab5346490cbb248b785efb518ba6d9c3dc307f5b0a4419586c04cb2321134235bb513a25dcc7185f2d33ba36ef49ce56fe686557,0x166c6554ea93a34f282a5a6d6f165b744246f0e86ed825b62f3428a0908313f21be16026d75ca26e80622414cc6cb7b7a57080fc648547d89b),
(0x13a4db33815169d77f27d26ca15217d6ecc6d0a489cec3ece7d80b90c7faf74cc938806b0cb5b59d3540211372397e5b29bd8bf396eae59ab455fd,0x1144913c8a73362456de35d1617493df50370309957f8f9c35441e2843bb835d5fbbcbb89a574daf43f7ad41e8d0e543c46aa88a53350cb9412ed9,0xb7b3582a9759052b9e0fa10827c51b4ce81e2b3529687c57eed85bec2bb2f8610b19527ba34c35f95bf00eabf8b17ffed4e25af1d27a3e6277915),
(0x2c8180a0b0fc73cc3c1638be1d7dfe02f07270b4c83873e4bd457a34051416b828fa88cdb1b8fc3c1a8f949451432893bd47d309777ccb3821816fbd,0x1e1cddf862b9ff669debf4baa57e6b6b0e1fb360049ce44694c3f5df86f4575541e90597ed21a8fd23b7257483ece6ec5c8da0aaf5f52c36d012cf6,0x1ca288aff29b43a585c6a86a33de4bfd317702846f866fe48364100976a82f94dd87e3a3903fd00503e7e954e34c5e7f869b0906264d4c659f1b9ee3),
(0x858481e212f55b64b442aa3a5879fa08d157521e58a95bae37d06e9c0f3db5e973beedf2146c79faff770639be8a051b2a5aa44783a9821c3938aa13,0x0,0x2ecf10c304b48a158fcec3f0676baf7c8fb48893b8f7caee4f6dae336c5ab4a3865a5ec8c53067eb73510945549b400cd65e6963ede72c43200a5e9f),
(0x2e7a2a5f5fae4106e6deeba70267949d7616a87d33f87ea7c55aa68a0830b962212f775d3e57fbdd0895db5b598ba178cd63128a423a1d0331fb3516210af6140b,0x9ab1b2a168f5aff34ef111d83af1d2d616e8c3a63b97541a48340547f916f1618084d3a956970e24c53b02111c967e71b233b5765e9f41263d6edea723e15b5d4,0x28d6194903df79734180a4dacdc43c318ac3a2065de280f99dcb70dd97eb56b463ea2d636a90d3b21557be15c4645ad67526f4655dc313657b9355faa4a8af3de9),
(0x94fa5cd427fcd8b5f4866a921be82e51dde64ee11b5735531bcc3b351092d62a38516bf4309c7ad3524db736273bb425cd91d51a146eb986aa9b45d92154d97c17bc0b,0x213c254b370f25f043d57d83495a67a341e49bccd185e57121407ef90fe34298522dc7bb572f639c962486b0846e2ba53af4f5e981059c7ce780bf0049d34156c65349,0x2ffdc7cce347f95c606e5769c0d4f39e6dd2b066addf45955ba79f5b2fdd79a120102c273476bbd58bde87881d7f6cbf3bc7af8d3b76a2d2de50a511fdd1c35e61cb09),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000858050a9,0x0,0x2970c991a516922b614da4840e613230a9c8d3aa1ecad8f267886967786e9984a6c3e54120e9c12cfd08d37be7a566d7a5696bf687b969a0f6b77b8761bed80c88053b00aadad1de),
(0x870125f8091da7dd04cf7048ae30dea43e844f4ae5a767,0x0,0x0),
(0x1b62434f870f8758add106161f15508bb54913b90b3d2e5b6a7efd,0x1199663149499731d0c800d9bd234327d7747cf8a0dbf83c7bad05,0x11620cdceb22278b1da13bef1379ca28d350302f33e521e7bcec38),
(0x9dab9fa9bb948982f8994fc9d11a7ffca095732bb9273ce8af0b14d894a7,0x1898432f631c62ced2c614f45e5048ea19ebb8012afb04272c319c875ff8,0x6768383c8089e8039b05b284530c7d4627effdee98b91c46ff7bc8bd28d3),
(0x7218714992fd3c820664f0fcca906d1866e482b7db9aa2b4ae5c8b245a3bb63,0x0,0x57b35656160e114efbc8ed399b063035d18e5e7a220a624e613e830c914c765),
(0x5cb3dc0bc76dc129a53203cd649558a507a3f17c6a83fbfdcb1482148973dc09,0x0,0x2714256f9037af2ca4ef753bafbbd8bdc2cabf98e3b5cf55a62fb8e26873a044),
(0xd2077e8aafd4a9a25a45509d57e25cd5e8f14cbf7f4e62edc577a7240e21f654d01,0x113634200e38f960f062ee9b7eb6a432919a4cb4ceaab3565f05c0a3e674831cd9a,0x3a1ffc4e0b015d89380e2bb2465d044d4adcab7378fa73341f9da0d170608851e9),
(0x5be141ac340532d1d95f26c3fcbf34fea31623596b7c6a4f98890b5932c34ae8ff7ab100b,0x129125e6e77d92d71b674386761219725e1e62a411399799f1c3e1030fb47bfdbc7d60444,0x5a3a9cc99bed60ac319cebd81f5d5f0af3d3fe80a3c94828ef71a934d807e85676bcaa72f),
(0x16f8506b0d014cb47657c9b0ff2fcd3fa8c588fdb4f0a488255a2de9bcbb9b3968dd3b5955,0xaf70964949e2d92873a6a90bf82333e19356cbe2b6f20bc29b75b5fa9f8bbe071fe8a26d,0xf24a2ebbee4aa5f0f16c51e042088421256ebbf1802bdbca15a10d263933162f57998122b),
(0x20000000000000000000000000000000000000000000000000000000000000000000000000088c7c793,0x1f6fea3eca04db6f20dafda6406accee726f276926c4273cbb07ae9cab48afaa2bd2517a7f08a90b758,0x1abab7c16dca0f49d3451c60b2d881cbd42aea3f21a47ec919126a431923935e51ad7f06613706ed2c4),
(0x270e59821edf61cbf8ae5a19e9848cd612a4eb7f74cdd,0x0,0x0),
(0xdd6e9f5d63546a1737139a3e85dfa01093469c8fa5c2a290f4c9,0x0,0x5c433c93f48c90ef1f6dd1b213e85cf0eeb766f86172aaee7d0),
(0x12bef390744a6fdcf46fc3fb875a36d08e4caf13eb4492e579019d4111fa5b,0x5934841bb433f6b9a84b0272e7ba351a20b22b2d9d608a31c3ed4266a335e,0x204a8cc3ea075d13dcb009e11cd3cef7888ad971890161921091e21cf774b),
(0x2a495516d34db431c39f51d4f8b568293d4e358a184192a0c0ff4d68b8529481df30c5,0x277de035bd27d2d3d7329a549c521e8215d943b42731a7c6d453b861e0123064f6cb47,0x187e1181bfeae20d0c19ff7c48fd80d833e9f48327cde90360744238c86b574fb3f708),
(0x5f24ff735b6ed56ff826781f2f982a5cc9eb182951a7345a5702cda3f1e76c510b9925f,0x1064780812410068edad3ee42da292d1253aed3cb9742e23b11a7d55d1806436d692113,0xc0f7b2fa64301f25100daaae8142e95d3e0c3fb7d047357bbcaec71126f38fdc6c4fb0),
(0x475bbf9684932013fa1cda1763b21fc597711d86436cbcb2494c950e1e6f602673c0d7c3,0x0,0x3b4b931e29c998330ed7038e4376b321bbd9fcdd617be930aaed7419f7f54d1df254cec),
(0xfa6622b9dc15848019975e0a3305fb1d0afa22d24b340d013f136a1f51ca1bc30c2415e440f,0xe635ea434dd2e16d068469f31e371071b3ef0968a130cc1bca41e624d643c2bdcde01030f5d,0xcce655a157e7f50ce6e32c004621bc4b9d29207f984cfd9618f9a45dc34b6a7b351a174e5be),
(0xcd67c87c7689a6b114fe2b245ddae7fdd3013045bd3af5f1b8fb888e726d65d9662317f5cd1b5,0x722bf18901e1be78f71e78da47494b067543223d8afece7945ae701d25f9cb4b9371942057ae5,0xa53fba6eb9a773186f98709d0d20f60f04a441384237fb96c570a2684155509a00ed435bfc2c6),
(0x8060dd4dca16082ead1edaf6baa8d0fea3e0be1694770b1d4890c899d2bdaf7ace5f639b5323c7,0x5f21806188620d25ebb72e32b026b147677bf4e8c74142f612340f3efe7b7fdf09a89043c320d6,0x3883bbdaa1c9ca1869aba529397b3a90760c2c92f62245711ae7af40955c26c51923ebbac575f),
(0x295fad40a57eb50295fad40a57eb50295fad40a57eb50c782b2ddefd086eea39f3cd822a8da201221d16fc3,0x0,0x1e1aa2419143673d51633dd0508dd29895d5246d188ab264bace8faf0a657c6eae4c34f14ea1dec30c0288c),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000008a54d131,0x1b7c754ab911d88fac4c706bae54005ca2ad1302b519ede56095aa4c4bd53bf088e443d43ac08117c16213081,0x8b2585224fc6695faaaa3d4734f2e5de083bcc36f8ecd209a683be3f8552b0ecbb1eb7975a52138ed9d5ecfa)
]

/-- Each row gives the integer to prove prime, a coefficient and one
coordinate. Zero marks the start of a new chain. The parser must then
supply an independent proof of primality for that integer. -/
private def val : Nat → Nat
  | 0 => 0
  | i+1 => table[i]!.1

private def certAt (j : Nat) : Bool :=
  if table[j]!.2.2 = 0 then true else
    calculated (val (j+1)) (table[j]!.2.1) (table[j]!.2.2) (val j)

private def validTo (j : Nat) : Prop := ∀ i, i < j → certAt i = true

private def beginTable : PLift (validTo 0) := ⟨fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

private def more {j : Nat} (a : PLift (validTo j)) (k : Nat)
    (b : PLift ((List.range' j k).all certAt=true)) : PLift (validTo (j+k)) := by
  refine ⟨fun i hi => ?_⟩
  by_cases h : i < j
  · exact a.down i h
  · apply List.all_eq_true.mp b.down i
    exact List.mem_range'.mpr ⟨i-j, by omega, by simp; omega⟩

private def chain (j k : Nat) : Bool :=
  decide (j+k≤table.size) && (List.range' j k).all (fun i => table[i]!.2.2 != 0)

private lemma chain_sound (checked : validTo table.size) {j k : Nat}
    (h : chain j k = true) (hp : (val j).Prime) : (val (j+k)).Prime := by
  obtain ⟨sz,all⟩ := Bool.and_eq_true_iff.mp h
  have bound := of_decide_eq_true sz
  suffices ∀ m ≤ k, (val (j+m)).Prime from this k le_rfl
  intro m
  induction m with
  | zero => intro _; exact hp
  | succ m ih =>
    intro hm
    have ne := List.all_eq_true.mp all (j+m) (List.mem_range'.mpr ⟨m, by omega, by simp⟩)
    have hne : ¬table[j+m]!.2.2=0 := by simpa using ne
    have step := checked (j+m) (by omega)
    simp only [certAt, hne, ↓reduceIte] at step
    exact calculated_sound (ih (by omega)) step

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e0 : PLift (validTo 15) := more beginTable 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e1 : PLift (validTo 24) := more e0 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e2 : PLift (validTo 30) := more e1 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e3 : PLift (validTo 35) := more e2 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e4 : PLift (validTo 39) := more e3 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e5 : PLift (validTo 43) := more e4 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e6 : PLift (validTo 46) := more e5 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e7 : PLift (validTo 57) := more e6 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e8 : PLift (validTo 74) := more e7 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e9 : PLift (validTo 93) := more e8 19 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e10 : PLift (validTo 104) := more e9 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e11 : PLift (validTo 112) := more e10 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e12 : PLift (validTo 127) := more e11 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e13 : PLift (validTo 142) := more e12 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e14 : PLift (validTo 153) := more e13 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e15 : PLift (validTo 160) := more e14 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e16 : PLift (validTo 166) := more e15 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e17 : PLift (validTo 171) := more e16 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e18 : PLift (validTo 175) := more e17 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e19 : PLift (validTo 179) := more e18 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e20 : PLift (validTo 182) := more e19 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e21 : PLift (validTo 185) := more e20 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e22 : PLift (validTo 188) := more e21 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e23 : PLift (validTo 191) := more e22 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e24 : PLift (validTo 194) := more e23 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e25 : PLift (validTo 196) := more e24 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e26 : PLift (validTo 203) := more e25 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e27 : PLift (validTo 215) := more e26 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e28 : PLift (validTo 221) := more e27 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e29 : PLift (validTo 226) := more e28 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e30 : PLift (validTo 230) := more e29 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e31 : PLift (validTo 234) := more e30 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e32 : PLift (validTo 237) := more e31 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e33 : PLift (validTo 240) := more e32 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e34 : PLift (validTo 243) := more e33 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e35 : PLift (validTo 246) := more e34 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e36 : PLift (validTo 249) := more e35 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e37 : PLift (validTo 251) := more e36 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e38 : PLift (validTo 253) := more e37 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e39 : PLift (validTo 255) := more e38 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e40 : PLift (validTo 257) := more e39 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e41 : PLift (validTo 259) := more e40 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e42 : PLift (validTo 261) := more e41 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e43 : PLift (validTo 263) := more e42 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e44 : PLift (validTo 265) := more e43 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e45 : PLift (validTo 267) := more e44 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e46 : PLift (validTo 269) := more e45 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e47 : PLift (validTo 271) := more e46 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e48 : PLift (validTo 273) := more e47 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e49 : PLift (validTo 274) := more e48 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e50 : PLift (validTo 275) := more e49 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e51 : PLift (validTo 276) := more e50 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e52 : PLift (validTo 277) := more e51 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e53 : PLift (validTo 278) := more e52 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e54 : PLift (validTo 279) := more e53 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e55 : PLift (validTo 280) := more e54 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e56 : PLift (validTo 281) := more e55 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e57 : PLift (validTo 282) := more e56 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e58 : PLift (validTo 283) := more e57 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e59 : PLift (validTo 284) := more e58 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e60 : PLift (validTo 285) := more e59 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e61 : PLift (validTo 286) := more e60 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e62 : PLift (validTo 287) := more e61 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e63 : PLift (validTo 288) := more e62 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e64 : PLift (validTo 289) := more e63 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e65 : PLift (validTo 290) := more e64 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e66 : PLift (validTo 291) := more e65 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e67 : PLift (validTo 292) := more e66 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e68 : PLift (validTo 293) := more e67 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e69 : PLift (validTo 294) := more e68 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e70 : PLift (validTo 295) := more e69 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e71 : PLift (validTo 296) := more e70 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e72 : PLift (validTo 297) := more e71 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e73 : PLift (validTo 298) := more e72 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e74 : PLift (validTo 299) := more e73 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e75 : PLift (validTo 300) := more e74 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e76 : PLift (validTo 301) := more e75 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e77 : PLift (validTo 302) := more e76 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e78 : PLift (validTo 303) := more e77 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e79 : PLift (validTo 304) := more e78 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e80 : PLift (validTo 305) := more e79 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e81 : PLift (validTo 306) := more e80 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e82 : PLift (validTo 307) := more e81 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e83 : PLift (validTo 308) := more e82 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e84 : PLift (validTo 309) := more e83 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e85 : PLift (validTo 310) := more e84 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e86 : PLift (validTo 311) := more e85 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e87 : PLift (validTo 312) := more e86 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e88 : PLift (validTo 313) := more e87 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e89 : PLift (validTo 314) := more e88 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e90 : PLift (validTo 315) := more e89 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e91 : PLift (validTo 316) := more e90 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e92 : PLift (validTo 317) := more e91 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e93 : PLift (validTo 318) := more e92 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e94 : PLift (validTo 319) := more e93 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e95 : PLift (validTo 320) := more e94 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e96 : PLift (validTo 321) := more e95 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e97 : PLift (validTo 322) := more e96 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e98 : PLift (validTo 323) := more e97 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e99 : PLift (validTo 324) := more e98 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e100 : PLift (validTo 325) := more e99 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e101 : PLift (validTo 326) := more e100 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e102 : PLift (validTo 327) := more e101 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e103 : PLift (validTo 328) := more e102 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e104 : PLift (validTo 329) := more e103 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e105 : PLift (validTo 330) := more e104 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e106 : PLift (validTo 331) := more e105 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e107 : PLift (validTo 332) := more e106 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e108 : PLift (validTo 333) := more e107 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e109 : PLift (validTo 334) := more e108 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e110 : PLift (validTo 335) := more e109 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e111 : PLift (validTo 336) := more e110 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e112 : PLift (validTo 337) := more e111 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e113 : PLift (validTo 338) := more e112 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e114 : PLift (validTo 339) := more e113 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e115 : PLift (validTo 340) := more e114 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e116 : PLift (validTo 341) := more e115 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e117 : PLift (validTo 342) := more e116 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e118 : PLift (validTo 343) := more e117 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e119 : PLift (validTo 356) := more e118 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e120 : PLift (validTo 363) := more e119 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e121 : PLift (validTo 377) := more e120 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e122 : PLift (validTo 384) := more e121 7 ⟨by decide +kernel⟩
private def result (p r : Nat) (b : Bool) : Option (Nat × Nat) :=
  if b then some (p,r) else none

private lemma result_sound {p r b v s} (h : result p r b = some (v,s)) :
    p=v ∧ b=true := by
  cases b <;> simp_all [result]

private def parse : Nat → Nat → Option (Nat × Nat)
  | 0,_ => none
  | k+1,w =>
    let w' := w >>> 2
    if w%4=0 then
      let (p,r) := getNat w'
      result p r (smallOK p)
    else if w%4=1 then do
      let (L,r) ← pairs (parse k) (w'%16) (w' >>> 4)
      let (g,t) := (r%64,r >>> 6)
      let p := 1+(L.map (fun z => z.1^z.2)).prod
      result p t (decide (1<p) && Pratt.chk p g L)
    else do
      let j := w'%1024
      let l := (w' >>> 10)%256
      let (q,s) ← parse k (w' >>> 18)
      result (val (j+l)) s (chain j l && (val j == q))


private theorem parse_sound (checked : validTo table.size) {k w p r : Nat} (h : parse k w = some (p,r)) : p.Prime := by
  induction k generalizing w p r with
  | zero => simp [parse] at h
  | succ k ih =>
    rw [parse] at h
    dsimp only at h
    split at h
    · obtain ⟨eq,hb⟩ := result_sound h
      exact eq ▸ smallOK_sound hb
    · split at h
      · cases hp : pairs (parse k) ((w >>> 2)%16) ((w >>> 2) >>> 4) with
        | none => simp [hp] at h
        | some v =>
          obtain ⟨ls,t⟩ := v
          simp [hp] at h
          obtain ⟨eq,hb⟩ := result_sound h
          simp only [Bool.and_eq_true] at hb
          obtain ⟨hnum,hchk⟩ := hb
          exact eq ▸ Pratt.pratt _ _ ls hchk (of_decide_eq_true hnum) (pairs_sound (fun e => ih e) hp)

      · cases hq : parse k ((w >>> 2) >>> 18) with
        | none => simp [hq] at h
        | some z =>
          obtain ⟨q,s⟩ := z
          simp [hq] at h
          obtain ⟨eq,hb⟩ := result_sound h
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          exact eq ▸ chain_sound checked hb.1 (hb.2.symm ▸ ih hq)
private def takePrime (p rest : Nat) : Option Nat :=
  if p < 2^34 then (if smallOK p then some rest else none)
  else do
    let (q,s) ← parse 40 rest
    if q=p then some s else none

private lemma takePrime_sound (checked : validTo table.size) {p rest s : Nat} (h : takePrime p rest = some s) : p.Prime := by
  unfold takePrime at h
  split at h
  · split at h
    · exact smallOK_sound (by assumption)
    · contradiction
  · cases hh : parse 40 rest with
    | none => simp [hh] at h
    | some z =>
      obtain ⟨q,t⟩ := z
      simp [hh] at h
      exact h.1 ▸ parse_sound checked hh

private def value (n x : Nat) : Nat := 2^x+(n-x)*(n-x+1)/2

private def getX (bits : Nat) : Nat × Nat :=
  if bits%64=63 then ((bits >>> 6)%4096,bits >>> 18) else (bits%64,bits >>> 6)

private def scan : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,n,bits =>
    let x := (getX bits).1
    if 0<x ∧ x<n then
      match takePrime (value n x) (getX bits).2 with
      | some rest => scan k (n+1) rest
      | none => false
    else false

private theorem scan_sound (checked : validTo table.size) {k lo bits n : Nat} (h : scan k lo bits = true)
    (hl : lo ≤ n) (hh : n < lo+k) : 0 < OeisA231577.a n := by
  induction k generalizing lo bits with
  | zero => omega
  | succ k ih =>
    rw [scan] at h
    split at h
    · rename_i hx
      cases hc : takePrime (value lo ((getX bits).1)) (getX bits).2 with
      | none => simp [hc] at h
      | some rest =>
        rw [hc] at h
        by_cases e : n=lo
        · subst n
          exact OMA.R_OeisA231577_conjecture_R1.pos_of _ _ hx.1 hx.2 (takePrime_sound checked hc)
        · exact ih h (by omega) (by omega)
    · contradiction

private def Valid (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi → 0 < OeisA231577.a n

private theorem join {lo mid hi : Nat} (u : Valid lo mid) (v : Valid mid hi) : Valid lo hi := by
  intro n hl hh
  by_cases h : n < mid
  · exact u n hl h
  · exact v n (by omega) hh


set_option maxRecDepth 24000 in
private def extend {lo j : Nat} (u : PLift (Valid lo j)) (k bits : Nat)
    (v : PLift (scan k j bits = true)) : PLift (Valid lo (j+k)) :=
  ⟨join u.down (fun _ hl hh => scan_sound e122.down v.down hl hh)⟩

private def init60001 : PLift (Valid 60001 60001) := ⟨fun _ h h' => by omega⟩

set_option maxRecDepth 24000 in
private def w0 : PLift (Valid 60001 60229) := extend init60001 228
  0x324c2163482c304085a77668a4e58ac61431841304329f7304a4980b0422b5a5894610422d7ca09820d05bfd96187c53040d92585c910c0ce04828d4082d21501da0431dc1ecb3b42e28e18821189620204096a32aa08a53070c6108215160825041339c69860e11a63410b0aff39f666c23b8f16a8ceca1c31042a14285633ddfd8c03862083579b34688386208550412bc414048b93c75250ce38821d70491840b04221018431bf98184d1840611a406a3782760699013041b1a4a86f848c5edd2d8ac61842084622100d10c89ab2ed704662a02c41840b042aa1d4e14c71042208df882062ab1c821dc19c3ee8db1d8c20847d04f1c12081d20470c27bf8c6b0ddf27887920b840b042b914fd04e19b940bc307c205821590c1830e09594b1c640a461a203e102c10ca23284a30b8a3081e0865e8c30841088217e83838a0983830a84cd404492c611c70c410aa24962860f0422c2d19b5a1c679c30836085418bf48110e3492c70904cf1816c204c4a516bde21763e565df107246102c10a8d04b6c60aa250da541041a87e2788638b8a20855707e7d6bc423f668c2104324007c7a7f8415adb7757169cb184710422089bf4c1966f88610820d160825842084414bf2441820aac87594ce21e7c1eab421cad01de40c20582190ad0f4d2b8da38d63888a0b840b04321d141d3544692c611c4108b08d62a8c205821906022135fc50ca68411205c1c718130a0852f372889aa5888a3081e0855687a802c106ea2be4b3445c15dc253164a144635f3c591c410c82afe18c48901418353d91756c5dfca00bc3184208541a2faec9685ae53c4a304c108bc201d94e011764f1aecb1a640b1050c160894180185b7f15b26455456ff3c4a30c2058215b0f3c518b4a0db5a16f244c51620a183c10cbe28820dd490c204920314430634140b3584db7841cb04110709470f08127c146a77856302c106835bb6d6b08e38b102e0845189cf058211059fc240f14a822a963b1816084657cf34930a0825ff971e3b10bf508aa31d53845b67088a0ba20c2058221060fc719e20f0855504c24077866042ce31b18931309540368d05d629025481a20b1070c16863082e088641c6807 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w1 : PLift (Valid 60001 60457) := extend w0 228
  0xe3022146a080e4aa83cd2880613080c0949d34e1c640d105880f840f043321011c6182a5a60e1b63e648e1882119ca8030861070ca6073da20408124504c109f4b2291844510422820990658d10f1410b04b68a09b234e66a625187450582154d9670d81305d52c4e9028620875e2d38ac0b431842085548c20834227f30b0c1b8cbea6238e35182608453a405c106de49080e902dac1305a6090c3c4884062b040e498e0e302196e828044aec065a23e5285190328e248e25185883081e0897c21b54c3c21505110aa57be2f7c22748148c3082e0855c31840b0423d34288d3a8401b55ee9a7785883860f042339c090b928261a48063820619ed1d85db14309c20582117d70a903c1068270458551042cf11c7128c208552be608211410483bfe082e048f6df6170531982c4104235841030ad69b521ca40f46131444505c20b821d6df62b5c71d98308410aa127a8888a0b43058215070fc558562553b1098a22282f0c6103c10ce81af2e2f32e01842083620d19eb7bf5f1a202e10821198748b858b02f1c5d4126a60f120711c50c410e8247e6240a86161b0c4c7368448f3c5f250d320260857d30829a11b0de41f6553b832f0d799a30826084701410204be4a046d8c520688308410aaa253816083505942c41431042a082a46294853ab3c542502e107c10abd181608356c1a9905f1709344a903b1817081e08840439835bf4904c758c3c26a02c12eee70adf8866a50a4614318420865d14168620844103f2822472d3d284cfdc43441041b3142107b4686b8482832460e19a0a0306091ab3bd1bc27a48a182c108835f32690a46128c3862860f0432c238a4607821505dfc440f1811cb531e70f2ca1f141f082e0856604d1077ac0290c4ca18417042310228e3aa08879a61810306a6434ab8b8a2c407c21042ace388e383c108bfe3d0148c2e282e108219052fc92530c934c3c120306a4cfacb234bfca63084108a03e555847b754c473754c2608541aff299258 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w2 : PLift (Valid 60001 60685) := extend w1 228
  0xf74d30308d3d704c1c20853db3413df2444070c1343cb344be2fc268b23882117c51a20c21042bf2078cec260ec98c0e882616906a16d1504d75a0386308410ad05848c37e98d638f8a262882158ce60b3c63040850810206e69bc76041650c210422a7205e30f8a34405c21043adfc4e7e38055a9830816085412fbb1d90b8862eda0208351ee11025f1840b042a0e1dc2bbf869022883b468e50aa118716017d1870c260846a343098691531d14b1204b148c0b042b782ec038c08612ae0288ed885630d1070c1686208673358302485425b2fad02e8830816084642cf0901c609954d4b1b00b8cce1c31042388812468d1adc1620e18c21042b20430a094c723e8bc27728610821104c635ed5706ee50c20582116a308211059fe019514728757985d2d0b8a0b842084621031d524206a68dfb5704199830841088b0413586d0a19e08431393cf149940b11450c61082196ad894c5c510423e8830240818a6181020409f94c2ac0ac93406108211610820d4c44ea837f4c162082154b16abb5d128c2c4058215077fdd24b0de0e9445d4917141708410ac40aa98429081e898e042af68b1bb62fe48b1070c6103c10cdc48e31468670609ae4cf10fcb12e4088a2c41043294605c21042390880468b03e1081846828240a240cf1819608222612a471cae338e3d1816084655073cd4c5b361b7c1f081e083662032855d2bdfb02ce48fb204108d282038c40e1ac60e19a21e39c4081302df1e1785503f5b00b041bbba6301a8fd0006e8c7de783c106dc135a9e675c1319344106d2496f2ac16184c4bb75b226dca88c487405954d1042a08df9821428609733b5314640b1050c1708410cbaa6689a49a2fc81d14610821d04cfd418220c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w3 : PLift (Valid 60001 60913) := extend w2 228
  0x91118181152854e35e3ad0e3204106a863081e0845c305c21042380659a20c1c12da9c0e63082c104abbd59297870c50c410aa86308160844133f1891042d910848d2441c23480d226028116009cb73462f9825dcc1a20c21043353462658a08692c4407a4c1858204b4d80ed5e1d240820d45c1511274e80d4605821514d0a22d5a05e18c20582114049128c2c410432105f8a41898a8bc0944af8ae922b184108da60898408613b2076d8148c3e28e182c10ace108da648861e49a41e10206c48be989aca158c1704223f0c17081608441273e348442cd125246880b042ad32044505821506dfc1095e836685c43084106c810206be194bb22a39a884c1068d5429822d284dc911146103c10ca860b84208554bd44ac0b8a0b840b042a0f5f824187ab01ed840949cb1b124431c6883862860b043a820994930608810724c2033442122901071846cb6492c6455c60ccad84686e6cf6c6ee50c74a1314170826087416bf081b9dd3861f2c60250a7204c50982190acb99405fb670e18c20b821551902860b042a0c9f9698443619a6061048076329de1541b4ac308160847624818230309b5af1545ec91c305821188540808660718914c6c62577cd50256be3ab0fc43406108211a027856fc8b4d9158c3860f042321013300b48632ca03440582119c2693c2909c922f1861082158940d48d54475f4d1f1470c1608567198a54f11240832070c610821988d1d6947ef644490388e308260856c4c22d1257d31088280820d88d11275c3c777ac74c6a8d3c5e30e188215ac97100853032d1096e3785b40bc31431842085645ca3915ca0d4e070e2b009ec30b6051e8da83b096218e0f04320bdf90d8c8981be126e68c5aa332668879238630816086705d20904c34430409f493d315124745058211588286308160855409422284c108fa80c08493f885b2341bd011144108da3ac1bcf2885810124431c1e0846940708e60c38d420 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w4 : PLift (Valid 60001 61141) := extend w3 228
  0x4c25071852440c5a6a1c6bfbe3081e08351abc9ac0f041bdaa62e924086122218bb221872a088b0cad0e7aa22fcc18420846224449240b1c1120c90787505e30e8a3860b431840b043a874e5f604a5cd158c2228e183e102c110b0816083546e87d710c13441088437e302784a5baa49f8062dc326d0820de81103780114c41c91a20e18c21043320432a21e102469e8b16c51edb8591c4710422dcd18a5a111470c160854177f1436d63602892474c51070c604b1c210739e15309134b68d1170d504c0c56083813207861083cd1c7027336ea8365e68a18c21042ad1050c4108a11828888a28620854113f2c204970f6810cb04410715b0b8b9ae0999220836540b0c250c1da67b1ac0e1a35216208211b851081c1604093b3e5205f1ecc6d541f08160847a4853de14c0cb0a00d2c94f1ee33474509821190f6813020842c704206b3922a2489b9222285c10aa69285ec9178c2918160864107f20244c0810377f7fa820426888a0f0422b9e58b104108a18e3d184108821fef1a6835c8502b0af4a05d101708410aab8a68820de03098226083f3041650b5204c518420876e2913e955711c71f1470c410aca22618a21e1accb35ae2de488c106ce68259c49820671020c318604ca039ea9a814708a0e0b880449082c090784f36ee988ddf404106c64b8394484a8853317061391a80b041b88e50408382060c1bdffea63d185c516202c10aa78e38628613042a5c104af2cc18471f14410aa0825c305c205821104ae4ac27704a903d18610821506f63a78b8a22284d0c1e085584208542abf30308954c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w5 : PLift (Valid 60001 61369) := extend w4 228
  0x3d520f08d80418930f7826e9d6c5e30f8a308410ad013a60890a0901a1c0261d7836082637955028480c6b9105158198594450c6108215610820dc1e64d60b2484030908adeeb421e48d101708160856a1080ca84b782503e61b025c81840b04231103867a39356a8bfd2a225481620c21043391818489a184e47aa23c809e286208463191602419634c6b1c531c7450582159821413c42ca6275f3870c4108a0826510a141295c979b625186102c108a19052a88638d10410a8217f00652aa26312638f2d01898220e70c604096165531175280a18821144505820dad73846d35603030a1dc26ed0b74745143078211610820d4490286130423b8c2b0194c8e8d6cbaa23c49e344104233ac9185941a756e4dd601114178613042368878c282b941247300d816ccb13b940b042368812f46f782e8b238820d9132857cb5ed0690acca11c710423104b511b723804b5c9b5c57a50e09220854127f0442ca20704a7e678950278da38e18a182e10821d50c4106e0112086d82086714c2018c81e1314293d81a8c3e28d10410ace50822c09858ed20216888184912594110184e2dc08d705d8a74c62d3a0208440fff7886d73512cf5810c338c40628c4030409424d78b4348bc8d813f75d316b29c20855206f2a0c2e4e12a4b1c314305821d1e082421ff2581db0440cb5a01c20c3a7459e3e0268d461a20a1882192e0826d40360fd232d09b0036da1f141708410af833249e39413897e396e8f46131416084695c254c2033425e1894c6da509238f8a2e288219b431da24c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w6 : PLift (Valid 60001 61597) := extend w5 228
  0xd3c09e28606093d99c3f8e238e2c405c210432c46583c106a3547a622b1d01192443491620e18a18822506f06cbfcde1cada80a1258d1050c260865c309c2078215011220defc110b49e3080d0a22341f00f640938ba0f041a07ff8c808bba4965924a098c20631a41098c48e9aa20878c60838c28e39222019a61638421098aeef4742b805500511d8c38620857a14f282048eca13d2444505b1070c1e863081608845c21041b7027a40983a64983866884040c040e1ab7f088ae8e8a344098211a413d22842c2348346a67962692816863085608558548d31b9942e28a188219048fcf098b563aee0b8a0b041b1187841056313101d611c31041ae183e102c108dc08651a4907a462010a090fcf347b84689ba909839a388e20855758d44531c5880f841704320d5f9a18c52059e304a79ab96061d6a00b041b4885060813df4d0143e6088a0b8420854582097827a0257e68d461842086412bf248191284f1d9942fc818420856258880a44d41b29820628830a0900cb04130e24920624d7066550d70d19c8154560983084108c4628784e06331ec748486d690e8a28617042b78a23038462010a084292247f546704d1128c34405e18a18c20582216880b041a07ff86152a5be571c76608d258821170c1e083730483c73551071580c378910e55060318c5064902c7142876ea9a90a94a1a20e18a1882194104b860b840b0423708c3611820408882610206358ae6fac38ad9486103c108a6de1a62bb45017e40b8a2860b043a82097b6ddbdf7c5cfbf8bef0a5ac521f766092922c4143184208a41043847bf557 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w7 : PLift (Valid 60001 61825) := extend w6 228
  0x2185783e5bc2f088658820da4819934c7ca7020486e94d61252470c160845041318609bce553194ea80d101e860b042a9c923084108f410240c1acd268a8b9a2cc814e4098a1704338b218e31858611a1842982043317ddad81c640a6382e108215a8960e08530f0c1bf159e21f39e218e2e283e108219667c5a83d185e30ac60f8219059fc150a04440e5410c30543cb4982ca49830a0a10c5850a0811f4965088a3861f841f042a2d91c50c6102c10abed96291850c610821946d983863081e08556ec4f17144108ab43d6ae344104223c104847fe114c2038c8b8704618fc220879c616b113078e50ae920b841f042b4068921bc0908244b22049803d2128cfa43e28c21042b50c1024603d694c030a48820d5883860b04238ae5024261a408618c105490f202dd178c2e282e103c10ab5f37541c3058211045fc82c10d453053181e4f1df24494915a40ac616202d0c2e0894133f105489b7375d158c386308260856a0810373ba70b3ca18471430782155da0a90c2058211611c160834107f74c28540f081081857a0594c776ed11ab01445fc917146103c10ea5481842084556a4f1f1470c1f08410c8367e40e3081b6122ecfd5845eda0388a685e108215e8d1025dd33c603982b1861082158861081c220c2c12724f1d0be3863084108a8620836768c5d608c102426434c569029186882c410433394e10b1c418302a2e98c286106b803fd61b471a8c0f04232825b41021aedf14cda14aa353125660b10410a824b5a4551cbc9c208345820d41048317e42e7b44220936d06a09e5a78aee58d64a1042ad4614305c20d8215048fc304750c2a90ca29a2c41842085642070481de6940d749560b3502070c1b9af0de4be3d181e08352a406c106ea68613f3b923dbe3441430582119ca21b2d614714734296a623d4c1c31431042a98a0f8420846e0886c31db4660bf204a9030836085620444c150b ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w8 : PLift (Valid 60001 61943) := extend w7 118
  0x140a0843c7185140818549ea75217c7c505c21042294d3056c91430f821568830816084511427084108b860b840f04220c1f98542c1030263699ce0e18a2907826aef1a1a2cfea6c8ac614305c21042b2107920861a40b038242612268eb8ad9a5536ba25acc1041b4a058eb2a814d2218cb084044aa42c718604cd5ec4b70462ed118471840b042bb3a6b69a50b854228858a41039c290184086534a0899a48e10a0861825e53511e25cf1bf4b162082154cc907820de8e0432c9102729a7094605d10588386286208764 ⟨by decide +kernel⟩
private def init61944 : PLift (Valid 61944 61944) := ⟨fun _ h h' => by omega⟩

set_option maxRecDepth 24000 in
private def w9 : PLift (Valid 61944 62172) := extend init61944 228
  0xa08e70421e38c4b098a204f7773da58068fcfa8291870c1708410c8207e33241e90240819268813a80632c20e3a42261826069ac2b83a4608126653871903e28e8a2e28c21043b31ac1e9b24901054ed3ae7b7c4452c5c51840f042af2821425e1329434405e188219063fc2049b3f06b8ef922860b04222cc51041b6887a450221618262cda03094c1620a182c10a8f0413318224aa2d9ed101bc0a898ca8681caf8f6620982099440991041c93171924072825b59476d09ee06982c4510423a9078d0b060e13bc71987785c51840b042331a78629a58408a18123e432a8a2a58e18a18c210432c5207a30e18c20582196d8ba026055011d942b6489461043a0e3f96b1c13d13f8c86011144106ca186eaa21669080ea8a19e31840e330414aa25899e58e69222283f0c1e860b043b986d7dfd7604d1da9081cfa2203962f1870c610822104efc54f4c6cab834648820d95879a31828d31c1d120348e2182c150c0da80c09eb66083258a638d461042b186bdbd208f80610820d889506188399049c304813a40d1070c410cc81222b7c32015c125d1f544106e2c246906146b0b9eb3a20692ca1a640bf206a30b1050c1e0876774110a19510609724b12c0eda58c20582119811c31812c263e0446d0dc4a1842084662444da48d3cf1883d748520e ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w10 : PLift (Valid 61944 62400) := extend w9 228
  0x4c8e78209813d0ab046e88634a20b041b7ac218314a1e5b4090f92c0ef8c41e18261071280874220ed7bcce9ba20bfc5413a402d88208540fff6ca5041c260eff836c6124d18e40bf206102c10cf46161041856dfdd662f06e105c106bbc963860f0423ea03aa6b384dc912a4098a2085620814020a82a6d534c22918745184208545c205820dc85049e27a2b8ceb3056c91d240ce382c10caf1858820844117f081020e093b0801d74494deeb0ca54d210422c20b820d160825bf89c22c8158c22288219561a511b72417860b042a11bf8a1d35942cc813a409e38b1070c50c4110a628e188211c0754d2031a0c2821ac6d7a22ccf3850c1e084504128209400ea024acc1d1461082195f902863082e08551b54e2b784688308410a83f7e090586db258be4a10640f8a3a28e183c10ed61223870a018469a40a94b595059c914c710423182e8e18c63e11a4903042963a2408dba690312e0e50a086106457fd11a65680c210422be8785605820de9d60c39a31418944f1dfe5153647234d05c21042351461011c21870a08131df7ea88e38bc607e182c10ab672dd36846c91431042a8209051fc504cdf68502f8f12041068ba20820dc0738354c4c6b09461f1461082158950c754430f0818306ca98df1ba34b2688a18c21042a2e10820d4566e95c610821172900b041a0b3f8299e72a83e11840671822411a1a62a04ed01a15cf13acb1714588208671517586205743926b0c14a1840f042320609841458d68073baef0a18c209821170c6104c108dc408192cb0114810904d2e5aaa27f4c14c71840b042b52021ea8a79671862e688c04296068304d3da191246a30f8a0bc314307821d52313f5c5e302f0c6103c10cb081e083418bf04f2866054492b55104943e2882118c62541db3810376285659111416861304229bd4e171416084533660d461840b042a09df8820c12821632020ab534b30af8a201915707f1c170816085411bf ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w11 : PLift (Valid 61944 62628) := extend w10 228
  0x1413248aed8121fa80ae9234c81042a8209e481ca142169429eaa224817146103c10ab0816083681062494d30d00a69f645cf2c5880f042349861630880409586e80946171416c40582154104c69402041ac8254851902e28e182c10ac421e31a49e13644fcb5c11784a4278e38620857754c1075420ad64096cba22d28591c4108af3a14844900b0422091f887ba606b1c4ae136e66981785bd53c404e70b8a0b842086410bf0c1b8522358698cbd51aecb1620a183c10cb9e66888ca14b2474903441620c21044a0ddf8ae1cf0880e1082262d8773bd7158ccf1f32450c1708410caf184c51a208215043fca1073c504ff9a750737670820d5ec918420846e0487ca1530c53433c605818a2103c304a7aea22a5668e6920b0422d345ebda153712d714717a42edcc140940f043a103f821bc51240c08a206702d8c1101bcd2840ea881b4caa78408839e1034c090530a4574491c588386208550a7d815b14310422b4d8122d898a28613042ad32fa2388e2e288215089fc421b3552c708c20e1413020496c2040c1ac606a63cf96358e3441430782192e0825f32453900b0422b3920b041a09ff84945c7c0ae21c31041b2c023c30221612f8243f1e018420836264b1c6145453e70de258bc61f146104c10cd018c4102830a19da2708b4256199ec8fe38a1882154104825d97a90a5165205e18a182c10abd1285630b1070c61082217cae70bb9ce1042213ffba6a09a4a8e30b0063877480215910c705c20582114f9ba03084108ec102447e42cef092920b041a98a2c4058211c5440219110f24c11b49841334510e2411071a448af6177586990386308410aa33284f1c4108a08253a40c210423f022203944181b46061846a1a482e51c4a30e8a3081e0866408521ce8505785fdc957b827ded4ae22a48c207821950c410682ffe58260810a09830420651a406c93e78baa58ec60982118ca ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w12 : PLift (Valid 61944 62856) := extend w11 228
  0x220b8504e18984ad7736b8c6d307552c69902e28e18821df507c218420f28441a1950d0eb0f591841e082634d170438a54438d1070c511408604c0990ccaa08a53050c16084633544da0880c2082826952655155b7f547dc91947184705821961f3cfeab10ab5307552c4490218e0b840f0442b653d50502334c5e302c10a85d7e3a44c4ea978471c7c51c31431842087702ca04510e14410318c20b260207081286304cdc17589c3e2882115230e182c108f20982a18268a1258d638d1017081608666086837768c156c42619551947128c2c418420875ac9438630826085458209055fcc6c20602c1b90cbbd812ac7444c516204c10aa832850c6103c10a8227e1a22861034fefa02b3285f903441430982197f1c651c160847a04c30709594e5544b250a46058211942041410f67957d5c43a502f0c17081e0854582095bc91041a86920b6202c108824b59f6d7710d721406102c1089378e9bf2af0e8a2e28e18c20f82194c507e1882190bdfc71c534708a24b4c24080c702589eae76c6112c588286208557e286a0862f405230e18c205821d4be2c19fc020e48ec61842086422bf58c50a0810306f60cc284c22860b041ae8a2c40782114c5184208458420837a20c1817583c504c09b107cb4df14305820d8d924b5c22100c540f09125bf4b43292872900ba208215ccd0c5a4646d414770d3162082111e0826d2c22552125414c305530264c2c65940c364961f3442072481c13bd57a62d089e286308160855eef344b903441c310432087fbc12517f4ccb08e182c106ca6169144181942889042945680ac0f46111470c6103c10cb4b40d4171441088217e08858422014218206b4d571dec234407820d48b83f5c5c7ba03394c148c0b8420874629eae88ca38d101f86308410caf5d9e28d9629648b8a3084110808950687ea14b1041c098224120604098b527547ca5087923081608558dd680b8a30816085410bf4503c7648803081027274e34e7108d92308e20845808cf129acf1842085504e60820d05dfd010228d0d2045613 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w13 : PLift (Valid 61944 63084) := extend w12 228
  0x8a8186b20416b1fc6c75e1a52470c4108d431258ed060810274fe30f6c45900b041ab06a63b23a685485e302e102c10cb860b041a142a2fdd018240d1070c1708260865b47e80c20782115e302f0c1708410c808a50687e2360841911d3cd647c51620a18c210432c21041b420b8c6081c26901340c038e381abd3f45b62bae684c1068d4dc3386d0a638f8a2862085571450c6103c10ca38e3082608441abf4131d510309d4bd7547c5171470c410ac4d08804c118cfda167244106c6b0a4061394d039dc1e24098a20846974f2cd048081824418aab0f9258b8a0b0422a18c210422854b750ec229185880b4305821905bfd55135910433c520f1c36b8196b0999223041b3085acc4d486aa9820248e183d0c410ce0b350409041410504f114b715e1c31430582114b902083595713dbdf15336455b05c21042aaa25898a308160855955cf15b2446491042a13bf98796308125619e20d268e2382c108c618a22812cff0a629c39e386286208567049992abde04bc434414307c2098215c12089102040d86f63a5b1cdd2803c106a08252269a4326963441042a09ffba40810a610384218d8a141024d7e966d0bda7a22083528c3e288211048132e98b8d306f903e2888a308160874131b3c3ae2f92844505821178903e28b1017084110a628e18c20582150213e0e1fc44021412d2248207482449bdd514c8cf17141608469103140813bd95b584ee503d0c4108a628820d471c50c6102c10ab49ec136870c16084415ff04820245c9ea83c48288f94a104237922989b1ba32768494905c20b8211a860471810c12c82caa8aa15407630c21042aaaedcaa2581381e0844147f0c70810218813ac37706090351861082154c96d276c71486d51c30582156789822282c10887596decdaf0e6db3505e30e8a2228e18821d4f1c160844084c838bf70c68a0494acaf1de05e18c210422c207820da900c61882d238920624150f158c7ad8db135734446508211c4c1065108db96c67f2c531c6108215ba13103c57298944e3102e10820d99c10352cb2e6d084e58c21042330449692a81812261e30a486c74d8c0ba25b6feae3e282e108215f022495de09fea83ac29462b5863900b0423a881863b92cc1fc71ac71d146106c10ccc6205ba8ad307c5171470c1f0836086624443c211008124c28d30c39e20f0997660e4e58b2a58ac61840b043350a09038210b4a7e71bbe105c20d820d5c511141608474502 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w14 : PLift (Valid 61944 63312) := extend w13 228
  0x6048391048196410b6c089206102c108c488546c04d5101247a30c20782156b92c6103c108ec4a67842181831aa193a225dcc1f640c20982157ea503e10821148ce70f5920f04220a5f82a901048495075a1d8c22282c108ca60898441850a208b921ba8b5eb0e005c21041b216184090d1a954634905b10160845bb246102c108e4088d8410b0ac89572b8d30fd21e8c208441a13dea622c4d005c210422a84a1840f042abd181a2d88cf4a22cc8124705821909dfc251b654c7512c745104231a649840489ae0609060609ee19df17459d4d1c307c205821526082772506030c0d9a5f7c2e0fef3402608354394338e2c41c31431842088585a75ac24be68a184c10a839fea8a41609a40a1962b9a431a48ad922862085594942c8e2084770c39d7495a6f6c4949178c2b185882863081e08851afdcd714640a18c20782194b903e284c108836fe60ef8a618186aaf9a35c963a282e88308410ccc6a01022963840b6124206912c0e98c6b01036fe4290ed5304af98251861082194dc91041bd1a62072462070c68e2825e40956bf10e7656982e1082115bf2c4451c31042a097f868e45ff6041ce1d51c3078211c490c62901c28413120880cb1418204195198ea0d8ece1a20b1017081608654403f993008439a0b0422a5258820d4c51c30782117acf2d2af0a531d21c31840b043214df861535e0f54513aa908afe78c214e1e72444505c2104428ca4e1e8c2228a184c10c8387e806484141025ce2d155d10d24745104228638b101786308410cb844723685481b4c1708410aac947486e3670b92589b9225181608742c568703f0c218d2cb0600d0ed95003004c104c6d920881a248851c40e38a1bf61211684c51c30782119103d640b4ca50b4d22181854030954083c214c095fc0531f46f44610821199d04c08910b1d96c3f54459020c81d1450c410cd610a186f64465aef885130260836e148082ab30785ef08d104106b58d387c505c21042be049c722458e21a3244106d60a1783040d8f6144754cd158c286308410cb40d3484106825586ca821e48fb206102c10aaedd1aa8f8a344184208753d55ce15f1431840f042a022a41d9f9ea86e8d88566f8c825a98a182e108215e072922430ecd0bcb9ba3dfccd5850c4108a3333850c6108215048fcb08c5021452021900da78c1ca ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w15 : PLift (Valid 61944 63540) := extend w14 228
  0x1534c185304442be895015594291868820855f5a609e38d106103c10cfc0a060690a41e28859611040491a19e12878ed3972ad5e1a20c207821199671858249cf5c2dd1f144106c462878240a92026f970588386308410ac89b24087a2c8e30e1d10321b644432c46c905e188215591c6105c108fc606104d36ee6da128c22282c108ca2288820409077d4444e7a02c405c20582155c511141608456b7bd7646882c41042a5903adaa0bb7307552c60250e18c215821d611c70c17081e08640470833ff1c10304d129b6bba251868838620855abf2eb4bc2120688b3201e08557619c38b28168620855be8353124dcf1840f042a1a314475f901a12735b1e01f141e083673d255b2822080d62a3eac2de482e10821188206f9054aa27a49e233538610821506b9635295e14ea603e10821176884e7b829e01d4131470c410e84cfe29858a2189c22401940d483cd54547cd16203e1082155b6314c6a302f0c17081e086413bf05048274a435513b705313146108215b8c3ce78c30374d0c61dcad8f5440673c471c4108d421e582610db480e1060af4d429889ef4049491c3078215687075af7c6102c108a1c7386108211062fdd6432865046c53083d2103282207142850a1daef14464a98386286208550412a59235186103c10abe59b3ae388e2084504120adf845c1afb3db4b621e48e185c108a9186107c108bd8a7b586e53e5511fc5aa0cb5304a9038620884237f05339104d51d8eed897b278c56582c108b1dcc07c209821104afc90d724511b14c154521447a25a035184108ce1b20863278ce1ae22c668c205821198109debd9547a99823bcc10423698542e0e78263612a62e90408e30240813302032a210d0af6327884fa78a9f30609020857140b1c210c18a30c5d90425a1a3f85d12471430582119d205d5c60c3a83650173660ec61c31842086535943084108e42905a24963024201920b62ae1d31cae8bc61041b19a1ba87d53dc11c707820d943143afee96ec8b792368e38628620865041378cab4c8085806a30b1070c6108219ba11c7 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w16 : PLift (Valid 61944 63768) := extend w15 228
  0x5811c20c1af5c94858bbd11c640b1070c1708410ea2a60dae601842084415bf21c18915b0664571f19afac34648f46178c0b6202e105c1108287e20ea8a2160b820e50a14ba1b32f585449128c2862085504128209a0c0c910c0c25a9d3c724912e40c20582158a03c218911e09040b7840df35830f08c10248130b6855ce2453c36413c30ce00f88e2f8b9ba789e382e108215770231b6c601440591a204c10a839fe6c0386ab022c0905be49022c3221940a0a3409098e18341f775516a8aa422282e1082151affeed2b8bf922862084500ef6f0bc20e67d52e8f76589238b8a30841128517ec10904156edda5715d24588208458420836620c38630409006feac213963e282c108cc3203335f1b884c0c4edef0ce1da0b23d187c505c21043a0cdf903ac2925a43168c8db06d8a18c20d82119041850a19b4c3d31dd5f446880b840b042a9a5ba2208352471041a08bf90184c101298964a07e183e108215a8d703081be2e0fae2f1870c4708410a8b04137c281670a2b678a61070228898c0a8302490382230386a37eae3de1c305820d89d1c35984a032248f8a17842085660413ca098a292a0a7204f1c6882085662040d10cabb5e886f880838eaba252a99584a30e18c205821d51d5519ef0af9b298f5e4e1042a135f84741ba4b5010d24491c4608450c71041ae18820dc433826846039761106f833ddf15da60e18821504efc27443ed51212ea43e6482c108e2226d12fbe4b26066a01860c102161de5ba34d746104c106b26963081e084509334160835c31840b0422e182c1068f041209df9428879260858c090914220f1208651c81612069288ec6158c2628c21043310249692ac0610304e5f67960491c5883081608558420835ebfdc76e0e5edd9607cf2c6d92c70c1608741dbf084102491212 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w17 : PLift (Valid 61944 63996) := extend w16 228
  0x24d1c20411170942c344c70f04c0c20481c271f415d6c482982083670854c7160d9525f2ee098a0fc3184208558a6cf1ac710422d2922083412ff3445020d2d7bbec0c833045900f04236a26144ba19631a2146a820c93040a0c1826264a03ce963b18160845d3242608345d1050c610821518dd0f6d616471c31430b82154106831fed101064d7d625dd1c307820d4104c639220810c29e10c216912e0e2ac4962cb785e30e182e108215a92048182343157ddfc95300c21041b13448850a0a6302c86b42e0898461e18261fca2c5d14b13444f2c6102c10aa60e68839220c80b8215057fc16145817481d25043d204f0d3249d3112b4f162940b8420856e29030224c0c204085a4c6dd419c9cf17069c2c41431043288a0b041aa848521430582114104829fed1828b0a09c61cf17ba6089201608453144106ac4184208456203e108211e132a02c32d13b4a424105011c705d1017082e0867604378556ae0a826f9e882ca30b8a262888a0b043bec0816f1218306cff0b5059c91f144c51842086548c262888a286308410eac407a182c108823fed849b4e1b2d8ec605820d89911a0818316c00afc7ba0f840f041abfb4c12d8c210422c866d212466098a308410c854ab935514e316a0820d4a2ba902c108850fe6202b38f9e2f3e68bf205390298e3e28b10160887b0d6dcc5545ae9817041b2a2c0ef1812803254146cb171470c16085670ca04b1c65171c930708d24b28e40b18a04828551068941f7820ea22629606ae36a82c410422b10160837510328534f5811070c620c1824031cd3080c53676368ebe20b287c5111470c6103c10eb68e13041a087f94c0678c0861348040c183424cd11d26097ca13a404c10a8263098241284f1c6a30b8a3081608751c67cac22b4c07821504bc24a224a29e2e28c20582151f084108aa75346c8e18c2058215071ca138fcf ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w18 : PLift (Valid 61944 64224) := extend w17 228
  0xc826184f1f652167940f840b042312878e5183a47202b34245fa82c41c305a18c20782195882083674823035bced95c6ff9b4c4451842085705866040d25aab6a98470c2608367142a8ca0460601ef943a28d10410ab37672a8af4a104220a5fa07b4912616d1061ef1a9866881a6088404d18a1e13243e0aa59e90262e29843413c0329584546702c106ca13ecf0a62a52a88a0bea2345a68c2058219044fcb6c50446cd8584c970c68a4035dd10f19b216a857450c26083633451c2b3b4d486880bc307c20982156a306e108211d0655130b44820b2502022441c341db1b5c490a70da385c108de3824223290d6383d88208453146105c108dc618584a90522806d1441898cfebd68da18fdbfec0d8017eb8a949a340cc05b10610822106afdd7ca1414cb35c20e08182698d68f2f0ac6148c0b0422b4916cd7070c50c1708410c8254ff5d2d0bf204e902c4058215048f82550491c1e860b0422f029a23dacc05a18c2058221081ea17afc85de1481c20410d23442d308d0ca1448130892c61953d9b0cbc339e9484d4982c405c210432085f9079e13278ef0a2042af1776ec8929226288c108da09e31440633c60e92a288107707714c4aa982e2882116349ecb0386208440fff04430b34431f1413939dd41124b1ac71431042a8209a4d09f58e09644d053c7372c651c7c51c314305c2058225048fc20413d608c1c628c0c244206b902db6059e503c106a082652da298107 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w19 : PLift (Valid 61944 64452) := extend w18 228
  0x4090d0409658d0081ba28e1ba08818d4cb43ddaa22282f0c50c17081e08659c709c20982116809830841088237e12ac221d71b2516453e4a034a53870c410abfa48e183e104c10a8277eaa822e93020c692584a82a060b823e1103862d39e4f1064b1d1416863082608658420836a48d09dc534591c471c1786286308410ec81acc060db71bcfab8463903084108930413786ae69a371cc14640c21042b102290b0a09e582638bb3018d2a4185b460628304effce1a3246882c405a183e10821d17e28e182e1082156d1c17081e084411bf64510608130604ade4917707da02902c106b084106e429262474041e298194b0e141056788f4c7e82703e102c108b4414310422f9258820d6104c1068207e78e13038428818610821c528e0e123d9a99ef082c104c501e782208392604d935a232b6688a922c4058215ac26549a029187c517146883860b043b39221eba20861322b8986d14d15604afcd10b4b0f8211d4c1c314c3065892062443c266b1a90a34a148c0bc31042b3820ae31a21098429a6dea42bd5d0158c34405b1070c6104c11087461982e7285e30a461841b0432098bd536c0a04a13144108a2b2aea8ef20160864297f04418d0c132ccc11524671c5e302c10a8f041328658206ad1a78a3204451620a186c10ca071d01c1247d90298e3081608758417041a0adf8222050c09033d0869c2c0ed9c6081040d3898ef7df11c12f5641e08341875bfd4551c6402d0c1708410aa8728611c1e0845604b104220fbf9019409838e110404318a0e0923a6d08796298c0e690b86bb1ca23e729e20a268b101e08572 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w20 : PLift (Valid 61944 64680) := extend w19 228
  0x143646fea8230668d4614305c210433606302418126141cd815a40d1017860b042b52a604b14c06b88a922c405821190708c20a4414172896161811d604c30b24420e0d5a3e5544cda0a8308e344078215d4830a0818274ff3a8329f38454918a402e108219610820d7e013c160834127f20408624808220c48135878d5473c94046c570b0821419e3b97ac24193870c50c410aaf528431c5883860b840f043a0d195366c09dc3404244d1714688170432820d086fd509ef41e6d7452a50a461431042b78c51a18a198ef72a083e94050c4108a082670905f54450e509461840b042b1107a651081cd0b0048a07bea90614f91e5211240f46158c308260866a38c8976d280ac61a20b1050c6104c10ec891a20639619b789cac20e59e3dd962c41c31431043a081077e1ec6d6c4451840b0422e84a1840b0422a18820d0affe8e2b8a894e09c20b82117f5ce99dd1431841f043a0e41c28bf925a4318f8c520c161027863fa8328e2628d1070c6102c10ebe2d25416b5346d1c745104320adf903b428a784121f963bc811c71e8c3e282c10cca69899a210d046081a50065922961142a0b02616384906ced61f8943a282c108cca3e18206bcba350418a709238a182c10aa08257e1345e30f8a386170432097f9268eb8260613d03b88d58840202aef7c431c4108823fe3103948b040acb9b10b234c805e1882119cd40839a1073c91103c510878e3070dd2f6d6c0b8a0bc30b82119d221f0860430c5b27d11eb60fc31041abc4baaa25f28651c5880f043209ff9a428faa22012c81ed14808b1c406092d3c01647c505a18c2058215610820da0b08d10b285602 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w21 : PLift (Valid 61944 64908) := extend w20 228
  0x5024dcfa028e4c1af943081608550c5b71646e87aa80b840f042a0b5fa28146c021609099e318206292424521004710a0c0c012565e4ac8ac61c31840b042b20ea9823e1371da88fd4e78b8a2628b10160866e20c3c210343ea12617c2e082634ce30c2837ccee6fef08349a0f041b698406b573065b2c7f1c5c51430782199c246513fd6c748035505820dc4206ac2e66838050c1e0835d1470c6102c10ae0594d1222648240668840e1061d09ee8097207c51841b042a95204c51a203c10aea3868823a42981a6490204bf8474eaf8c205820d885048b069dda116940f8420845874755470c6108215042fc40d96deaa0f5ea78e18c21042b4040d05bf8571f640952050c1708410cb4418420847238450e64541208c3d74811020d0c4a6bb43e287c106ca2207ba22618209efac28e3920881b9bde87f708e32050c260846f3901170a11c61410d249e2f5744c49835b2870c1e0857708e64f1820a081bb930985c1f0d345630c21042a2f0c1608353eb34611c4451042a19e83caac27cdd0162082115c6509992218e3e282c10e84cfe42010c804085a9765fdae01607344451c314310432e566fb17070c4108b862860b840b042a0c1f8651b02c30ac0410841c6a062c18304802b1db22228d106108215407983860f0422e183c106f263038a18131bb75584c5a5a82e77b4858828630816087504260cc922a2488638e183e102c110acda3d7b62e5962c41042a133fa840409842e10839ca8262e282e06829d8561eecb10c71f14260856f04c11324430364c0d70457c285d0c61490c25501026810c674150719110f ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w22 : PLift (Valid 61944 65136) := extend w21 228
  0x4883942a0e2e0a86825a9eb75c4edb92b092bce104228209ec30c1bf8ad485e3094611146108219610820d9842036d1d8a82fe48f8a3440582159c280f4c12041c262f8546dd1a4a4f1f146882085750533cd10c28d1041d51476d224c5952040c24042d134828145819e35379130438a2143c6213082a6f95eae23affa62279da626e482e103c10c8b0412097f8441838a1d9fe63a278450c4106a082656042820440d355bd312b260d1070c1e085670480cb3904c3098a7aa424bcc13c710c71c3104336a260c2b83d2a6385a68952588e388215c490d319c21d666ccaad0e8d6788638e18c2078219d8a1080c3a8ffa6d81b31680b1050c26085557b4f101247451c3078219052fce1958bcf10494278e3441842086641d6e9d67f747732c6103c108d839a88e10c20659a4067024189ba090127803a2c882dbf760414982b184a308219046fde1031c13104ce11c2d18959ec083258820d8813480a174c68206830358efc2384962d4814309821543c9131441088237e2981824363824a8d0440618a41e9aa1a3219e2984c1314688308410cc820418216d8b4f26d8bf206103c1088b84208350adc378bc24baabae2716689d20431c2e08741f7f604181820ec051b3970471c50c4108b92482e102c108aa389e0f041a1d9873e4aac42863081e0845f142e08441dff19030b0444ca141025881c0577c45d2c160835444b07a182c108820a191e2265db1620e18a18c20582196a30e1882116102c106ac8e0b840f042a0fdf9a18c12082c103040dc559500b008146782f0c61082151f084106af229e20c817142708410cafe482e10821106afd05c34413035840ce4885c725d302556e6d6d8b0092ca1a20c2098215c815c20a09b9eac83bc395cc128c3860b042ad105880bc318420865cbcb8db7c4339e68b101608541dff0452d3 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w23 : PLift (Valid 61944 65364) := extend w22 228
  0x1269e504e063bc23e10cc103041345cd6f685230f8a20846530e1560b521645295a00b840f042371080eb10784f1a58eb7ede98935306883081e0856618d4a7a708109a0b4305c20782159074ca21d5070579b838628630816085640860431c12101d515b2c154c48d8086dd7040c1057c26dd51d8c2e28c2058215439cd11a4b0582114c51842084410bf3890d32541c78475a54e92d086faa22b184108e0f9e6a060412cddd22ff08b8a20836650c0dd1430c371522909299a2628e185e108219b8d11304910624c0cf75c0c70541c325c20204110e0541c34503c30d507f447234d17144c5078215a4d6df247405aaeb0db922228e18a188219a0828204309f5bf8eb434409c205821198a30f1e12421a15d692dfb421b99d76868838620855f0a9eaee0a6388211629030841088347e1844181283d3a6209cc148c3441840b043353c08839c10351eb690d474e146404e1082154ac6290fff9a20844137f4c74414ca0d992cd545cf2c70c1e0846505b1d53071c3ac169f7687a30d1050c6102c10caaf8c2ab708fe1d406103c10a82f7e89819e1257d5484490358e3e2882159491063504ca1500927d282ad8478b74551d5d34160844113f2d61084c1242650c9fed0a4605a184e102c10ad8f2a40e322696324c19aae33f2c6a88460a23b18170816086411bf3813048eca1781686308160845821280c2078211e8440779040e74d2c26441d25510c2040de201a4338f9482e08357bf3459c91431042a0dc9a9bf64531c1e0835bb8cf11640bc609c21043a10df8eb6918aa3c4a68c20782119883c6598102 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w24 : PLift (Valid 61944 65592) := extend w23 228
  0x3083b69081a66aa60618704e5cf516d8b8ca1af246f903a282e10821d0a0c1241b5015449c3860b431842086555943084108b4405c20582114834d18413042aca3c698b8a2228d105882860f04420245c195f9a1ac2b7984604f886e75d11559420847d6202c144c4c21045ce34818a3026fa7d1d9148c22283e108215a021881025a4d3c51bcd14640e182c10acec821a0eee3ec18863902861304237a6f184044903bc118616512a248a019c1027e332a825acc1c30582114104ca09899288853a6361337576a889af3aa25184108def0260e692c3eab83ac3406264ba20e9028042aa59c5386141826514d18e660a97304108a7f963860b8420857604f2cd1101d2082836a67d113e09c37c807821148b2c6104c1088206b7fca223f96314814e4088a2c418420885840b041a8b8137fba20d99d5870c410c852fe98e18d73a3d8e6f02e102c106b860b8420846a2030c134408d081272da54129e60f461f1468820865ff014450c6108215044fc80ca60869a3031c12131d1407098549c2dd2850650bc61042b38c498304da7d067704cb9b4c7790218e20857d41c0867133c3446fe90f94a16640b101e0856965448a50c0d240c2c53481952100c20440d640879920b48a3072c12480827ac2986b83d1e1cae2c8e218e308410c8217e2181c2898da22069822161122a3266d581f441c3104232365061dcf9adf8b84452da0286308410abe282e108211f8830b355102 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w25 : PLift (Valid 61944 65820) := extend w24 228
  0x4f344e195942fe482c108c42861b461e3b461630410b49b66a8317d9e3084108b0816083683ca3420ab1c9a25be68a3204451620e18c207822116082710c70542c24875fe04259190e4f184705c2078215d103c22501d62040860441961c18206f18f196052650b106108215610820d5ce5094607c21042a15c526821747451840f0422a188211068fcf18b6e62b7f6c41f980b84170423712f9e70a81e6a058e312c2629a206d021a41040d4463853b0083f301e08345e18820dd130c258c720a97c7c51842084661997211ac0d6a7a2308160846c1031412cb24820f54c1071694475db1c22862083586294474510423d0423838228216d364e09707c5143104229238e8a308410abd9668e4c9a3081e0854143f50284d3c67834319f2eaf0f8a0f041b2861030103ae7cd3ae2cc81fc71042332c410d0e1571cbcb25f1a3942083562f4f1a20c21042bf0220410c720fd4c162282d0c61082156c94d05820dc4470f2514da143be5ad9581e8c3862862085504132927940a880c5083846a05a46b062c29061430218e10a38485481aa284cc05e182c108ce29a1340290bb62e28b1050c160856728d3031812483d68183ca05b59a081835c742716c174407820d64346f5c17860b842085576b0d31114410882efe21ea8838cd1833f606851a03084108d42820ae8284aa3f539e38620845314270816084413392688824a14b244108a0e8e6a8c6f9a208541e7f2184c114b38a14c3923035ca60c09e7030ce30b1d2308086103182489100ebe11c4705820da47492507cb82c41c318420856430204e8a9404e6e70fff9a22d285c505e18c205822116082410ff1a05cf ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w26 : PLift (Valid 61944 66048) := extend w25 228
  0x24131b0ddee6bac29187c51c30582159500d94e3d544c507a182e10821591e0483064435812da82b4811c70782119080d16b6c0bbc278e3084108cc68260c6904264a0214532dac1850a097b315545a9b1a80b041a08322c668da38a461a20b1050c6108221610820d70c4108bf8e386208457b5dc617444a5888dd180dcf10640c21043a0646c1dbf8a9987e66d8e2382d882084692c31411ce2837d5da02bccc184707821194b0d3d7a4ec0db920f041b19c616d3c6101048799a374cc11c2602c108ca606384c1832a2a6b0d09e584f8164f6049cb3ab0a4ca16471042bf0a38450aa241101a60aa41508261408818ef3a39e31900c502596918386ec12826cbca0259287f1c5c505821550c1708260847008526081279f45a318858973c160835c314305821117082e08356a408638a461042a0abf9220e72a98491d56221c23e28e8a20846b24c20a742528da90cb3307f1c4108ca23413af8e88279e1205f4a62cf963f8e0b620c2058219b8c3170444cf0c1025e4f690e3c9405690308410ab0816083532943441620c210432085fa83aeb30804d2063ca86be6937ed894d678946078211c44141025886e90aaca1a20a182c10aa08badd805820d0af4df2d611640b238c207821546d82a8386208541eff34d6cb18c20f2840c64816c208910f24c1c20c39673374316f0ac614305c21042ad9b4e1c305c21042a0c1287f54d818ee602c106b08e3860b84208557d99c29182e0854227f70b18a1101860430c21572b9c36248fe38d638821594318d3074c630c68534809914244083834b102c104c6f0a40e18609fb6ed311b244e90208458420836615a6a0fadb1640789b437c810423e982853a924541c4c22bae68e792238e208547a843d01744cf1d8c3a28b1050c6108221428cd148c20855f2942083422ff48910a ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w27 : PLift (Valid 61944 66276) := extend w26 228
  0x14140a14102774a3b16c7c32c4b90308160855431041a8209d445156ef4d551e8943441840b042b30480878409257e9b2b00d7ca05820d44650f8a20847a40718109f204f1174b1a8c2518410aca1b689d8fb78491c56302f0c260857318931f782482ad0b1e10582098a00c304f2c852168e9c344058211569e70c72070c1608540fff74420249d20708c30204970a5513032446cb62a8d55106408638f8a2861b043378ce10386c1239ab8a6e3baa2b648c21042bb2838ea9099e308616929a9eb8e182e106c108c44a06041c1a8c2833dbe13041298f5d21041ab9ed66b8e792856058211063fdd3020e8913b087806103c106a862083670d630c18304fce9a2a1284dc91840b042a904a18420846e7081d52d589331b4274814310423220194125df465b62beae2a8832058838620867d2161980cd750b00c21041b118586e90db4302194318804b380ed11c22e28820d983060c123bcc1594b19e9435186882c41c31840b044ae238b1061082156882861f0422158d2452c91e8c3860b84270432b39220e48b8a308410e8457ea0e5024ec13c54491012450c160855c305c21042350a096384153b11d317e40f8a3a282e1082195c6982e2888a20857d2046c60470d75d80bc5f16205c106ce182063d88e253111470c17083608554307820d515618a7b109c923ec805821553bf72f6c1e08341e7f4085c110c457f5344252c7c518417042b112886d9a43630222810409830209a0962554454a50b8a34418420865431041b40e4903862b21b68ae136e1f784ca50b101f081e0857241048230738316890d0d95e15d3680c20982115a39741ef0f5ca133241708410c8337e69812ea03ea8fd6740471c50c160856f75cab96f37002e103c106cc4209ac60e994e98db24863822a038749b25322f0a18c209821164bdd4c4b53690821104afd110f3ce30c19209154583b3c43d187c5104236907b4086b84c1e5246169bc806304ff7f4060f53c5630821194c102190103 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w28 : PLift (Valid 61944 66504) := extend w27 228
  0x49841629a59c1057bf1a333f10820942182d505820de451c70c1241a68bf5305f9025185880b04323c104da6403b44856adc1ca6cf1c305a188215cd28143a1242797c3eb0b42e78c2058211a062851c54319d11c0e4f11240f461a20e18c2058221d8530f0a150b3c24d43cc8b8248e3e28c2058215a84107048e7b350671982860b0422aad48b1ef89c4a2d0de11a911547f1c410c83dfe1288b5aa5c131461082118951021a8bd8baa3fd250131417081608556f244b90344058215043fd92101c510828210f48b04083abef6cae245963082e0845a202c106a8e82882c106a3248c20b821104efd01ca1900c62c32e2390bb621d8895850c1708160855ebee519768492983e28a183e103c10c93049614e96044900bc310422820979a3d8d5d17c272a0e18c2078221352464dafc80c365aad11e4e4f1842084622824a0169bdb109399a3084108e020413783440dc1817cfac0bc3058211e480981120ac0c4ca1bb244108d632c61e10c8be394686182a0818e04189b035688cf4a07a18c2058215531c16860b8420855c305820d50c6104c108a652826083413bf09d2c254fe4fad0c25304106cc13260429823ea921a1fdb22c8973ce1bb245230b8a130433e1e50262c5827f969e59180940b041a98a0b840b0423702206df8c1d605fa794c416270c21042bd0228ae4173db7047d4bfd6c4106ee106cf5d95da13c0d44260836e3532857c923ab09a4a17144c51042b4a082e3183a43a69c85415aba80eeb4e1c318420867605f382081034e0fa90d9794016f181f08410aa260625805820d0ac6f9a25c81164083207c5104322c10683afe6169ec9a3f44c13a40c21042b11a63e392ca072269890428e3a4c88102768d4f62f0e8a0b041af46143058211bd130c18a2140c5041d30868e07842686208355aee3545bf2c5512c5880b043284e678952052308215075fcc0c20501133502db38c60329810e69010218109e9622d8df139cc1ac2e2898a0b042a07ff960aa8050a0824a88604f9b2b56d894605820d88504b1cd8070c960308604468a0c2aec41a620c807e1882112e08268602 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w29 : PLift (Valid 61944 66732) := extend w28 228
  0x9d3c604c10a60598305287630b8a308410cc469883e50818c308622013b7ee01012450c6108215b0708c1c62416176490cb6481cf1825b205a820b91485882084691d63503c64881c20c1854f8e7a82e7286f9020845d8c2f185c509821568ccf5cd61620e18a18c20782195cb2c1e08441abf5026ebc9e2f7c49fa34c160837328a08136bdcc2c8fc4a09c210422a18c2058211c0338154448251038d342140949e6808a53071903e2898a0b840b043ad1932561e639c265a68832070c6102c1108b04120e1fac4aa40409d0c3d57148c22282c108b441041b3aa40610262010c29038469818c620502840186892740737670b238c21042b3040947cfce6e0c238e182e108215431c16083712120812c263ad1b4af082ae586ba2e28e188215042fc280c3c51080cd30b4c6313091068fdcf0bba2129622481d8c251870c61082212e09450ceac2d5db487c51114160855841f041a839ce11240c2098219092fe02033485026eedd3b02a389e38620846a38430a0812e61da8ebe0b431041ad53620b2245963bc8058215051fd81c248d21e09fc2db5b4393202a88b8f9aa2c1e68c2104320a5f8a226890186284c1fdd8da1091680e8a2860b84208674402787df9f4c03727d015669c328e2e28d1016087413bf2485071c28262dfa9096e9a20ba202c108afe48d3204190208541a9ba06ec8833304a304e108215069626789c922e287c108a0b28651c6103c10e8318f0957e80a098e8db6c0946131450c160855842083682da1047cd8041418706fbd278f43305c518420855840b041ad1016083433856501a35cf05c210422820d04ffc63100d545d9d713f9344d2503c108de1a59dca63d64c171416628e183c10ce269038c608f86a5ce2ab223f962c4078211a5810f08d2c21904c61c2a3ed1b93be2f1817081e08457146102c108e46063afb80de5c113f9c34405e188215cdd10b09c84a65f5c43a1cc13c6602c108f631840e486183a5656a634c80bc207821150c1e0835c307820dc035d11d333344738982b648f8a2860b842087700d30444036813d23447071410258b270b0c9a218e3e28a182c10ca0825da0f531709344cc91620c207821d05afc8103 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w30 : PLift (Valid 61944 66960) := extend w29 228
  0x1229e782204c77f4074a27092923862860b840b043b80e708804e4e53561af943084108c4b181869558605a1f1426083620c32d31ceae3a2888a308160855be36d305c210423d1040c1834d3b3ab02f399e2e282d0c4e0854b8209f5811328120216020e8444078410c364d2027169b437610588a0b041b582e9098a2b0904e1e392e1699229858242011c60872208870c21838260872208838d5251ed23c02860b842084543943862084730482cb08808182586aaa838469e22288211482505c106ac405820dec784c11b0c285068b428225e17de42ac2d04d0098211040d66c16964404909820d4104a30ed017f24410ab4407c20b821104a07ce139f34688386308410cae28e185c10ac499d7097e69639150f7c3591af244106a0826329d1030409986353161245c5184208545c205820d610820da823080cd04c1cb4c344fc5d19ad9c2ca96308260857a2506cd520682b09d205c510423108c2e0a8c04a8883410ad9ee9a7966884041277738704cd1a8c34416202c10cd208e1ab705d584f216909887402e0847b68920606120e081020adbff5aa2628b106105c10aa4f5f4863902f181f08160864582096a30b106108215056fd121e15970204420f185068811038ba23549e134318420855dc9420834107f1d20484131834a30615ef098a3084108c83bc29a634e9220e69021e49020eb5157aa34c81f144108c43021a448a5948add3c0ba298e3441c3058215ad220561b8a007b10e18c2058211a020812b881f5b6224805820d5880b041b4a06161083b69189840923c9c3e648fb2076302c10aa082672983030419487a22c0e8a2628a185c10aa2a48e8a0b620a1882191e082410bf285302 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w31 : PLift (Valid 61944 67188) := extend w30 228
  0x60ac8d2b5062de2902e883081e08545ab87a29f601c31840b04228b7e8aa248cc1840b04320f5f9a60468ae8e02158e214c71f1470c410ae220c50a586865b296d89615eeb8d101e0847714c3c35952cb48364497213c0204557e978270841088227ec0e3187ae088604504085b43b6ef6849491be40b10410ab4648c8922228e18c205821d160824133f20338c4cb1d8e894ac26053854f9822c81840f0433d20216d20414b0a606082a5575e23786290208341261fca6366962228821152a50e8a20854282470e34c6a30d101f08160855df244106b0841088437e08861633a9841c38658c35e3b7c796a709461a20e18a18821d74275d512ec4a43be48c205821973417816c7d9cd1064088a386208751640f460588a208542eff5440d77482c635c5c248c2034418663af1b76c58828630816085543184208450647a42b2268bf205883081e087415bf10848a21728206b5061e996212524610821178903860b0423c9062e0885a60a8586718c2e08902633724550dc1c31840b0423106b4956a3ba3df281e86308410ae080c1301961be4be88d0a58a460982119413c2560103750103141025674fab0ce38bc605c21042a9ae419da1041aeb9304106826fe6048058ac6af888a2083634ce10206b775bacba2b18688130422a91b404f4905a182c10a8247e9926a091aa86994aa81020689b9b41706852c610821150c17081608459c7158c0b0423f240a831d096312a3078a0818a04155a8cdf35f1c31041aa18c20582116882c41840f042aa5921b041aa182c106a48f9e2548104220bbfb06241081be32a2061083ba1d104fa4200c288820d4104c609260e31063412ac941057088c9221a48a6382c10af2206b3269830220e13487ecae3ea268a1882119cb771dc0db83ee489238ec617144c51a20c2078225042fc86d604921a78c20709bda73ac3bf2689520531c6882086750500c25041824d2f94c6affa902c106cca8e3aa206d946ae11a4840983c265db1d6c2d6c08ecf406090248e251870c50c4112b28e30841088327e1385384fdc1a5d2808692386308160867a ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w32 : PLift (Valid 61944 67416) := extend w31 228
  0x1520ca5a792438bc3441840f04233220881274a0e581e20544466670bd9222288219043fc360113a821f5384590251826085711583c70c91fce10be60b8a2863081608658d93d31115346107c10a8257eec058249038261812ac06d0490f241d706a62ca822282c108ea61639a80a943b9d607dd4d1012470c410ae09bac0e1040833ae8b4871ba70e18c2058215160825a8c0b8420847230f4c231318931c3d10431c210719606f41db00885a06b898a0bc31842086410bf2813cf1492c20a8975a035e16204e103c108bc1cc19c71d1416862086411ff08c1073882030615022cda658a94a1a20b101686308410eb71287c51a208215d81081b3ebaa6298e25182608456574f17794224818420864113f1cf38531729830a65031b24d30318132115ea8ae9239481431840b0432a38ed21c3078211042fc80c204c5070813ca1d876b179b845e3098a308160856e24c78241309530f0824042c16081c66042cd10f6927070c10263828d8b83d1816083512982bcdf1ad7344e4914c705821970e982fc817141e08541ebf0dfb6a6a0e5bad205c2104235022b04e28884e58c2389238e183e10821dc034a14026444df24c4031531e6a645f07c207820d9906025b5da5d9166bd44160836b5900d138ea7db161245c514318420866c18221b2ce6045c140c08610c78316292b7c97645880f842b0422e183e106c108aa2f3851e9825dcc0b8215061fc83d32454c30e0810b040c729a44926e82d0c610821117084106be9da5418420845c24b148c20845e7e73f64634910422a177cbb2208350412a062521f7f9c27480982150b7fd270709f8cc8f2e0bcd9a2c4058211b822580816020409cf8be788c43081608351df8a42860b0422a183e102c1088227efad0061849f0278ef205690298e2085650434c62473c531f0de1040c685780011ed09d205e30d10610821950c4106a24962e7281e084411ff64c4c7 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w33 : PLift (Valid 61944 67644) := extend w32 228
  0x24125c9a2c2601c305820d9180956915d6e0fc72a360611c4108f618a44624eb0c759a2c405c20782156373f2b6c1e0834127f80c1c124c0d514f19e10b7862070c24b6f32b0333054844795110640f8a2086411bf34c18a0de22982c0d638e18c21042b218b2a8983a0647484272c7451a202d883860b43104439848ca20315c224105019d9420847a30428d0d69d45465f05b106108211a0848984b185305047c3b33268fb2044509c2078215651c70c1e860b84170432a18820d410481ffe11a096904804ba893aa31481e8c28630816086683852040945b8d310e7f446102c108cc1830e8c9ce1de40c5205c5143104325c104b394c1c30b8211f4c3020979bcebb4298e2228821194c4023577850bee0b29eb7b23a28b8a3081e086410bf289af156a65c19471841304222f0c6105c108e81b488818474020c11ac06cf37950471c4c50b82118d21044c61106950500860434c3049480e209804e902f1816e28a18c21043a93735218c7d4470c2708410c8337e80812eecab568522795511144108e691a404120784c14b4b46f8c205820d8830e096be3a43597501430582116b5eb4c4192c651c431c523088a0f620a18c20b822d53903860f04220f3f86094fb3e5714b2445491840b042aa56155605c210422089f9810a61830a490b130a03848861a32fe90a1884a900b430d8211cc27d5214c4abed4c70c160846a8033820a5c102422b34c65dc2902c106a228c20582116bbf3c45902228a183e10821d04fa0aa22af4c16f2450c17081608651c7158c208550cd13f5b1d1450c1708160864455b88fbf2501d6343154b53171bc3860b041b13a08858228e33c20e50a41eb9a1bc5c207f70888a0f041b40899428613704a9ec8fe38a1882118ce4030d950bf45b1d529c298cc11141e0857b0843020c10571527f5c7a933c5c5111417081e086516f341708160845c67c4d38c42d4938531c5880b0432103fc060669020c1020ae06aed61516ba4260962d48184208641b2c25018e660bf922e283c10ab995384c505821504d65555056651a8273a689c2582c10ab4648c21042a04ac4205f928261034ae3ca17146880b6202d0c6103c10ebd5a68e8a1304228209e4c70308272e509d20471c5883862860b842088643070d4b73a7abc2ce48bc618420856e5500c21072c130242ec6b591eba9c2083675821444de607083568caf2af0eb4a19c7078211c4c10b04940e ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w34 : PLift (Valid 61944 67872) := extend w33 228
  0x2a2981846887348a6fac236d0a09011c416922a065a26905942161036c2c03d91a77caa08be0a98e9206090218e0b8420885745f85711d1b8ac0b042210dfa4c3018423670302670635f5fa95710d24471c4108b8617041b720624283556d72ede11c3184208454e40e188211c5820b68c40254110e04830a2484c708122dd75414b7b4461082116dd3a9aaf0a9e75219d19c2084c15994308411083d7e60e1824a851c62e306ed602eb8b999a3084108cc2865a268631c28eb144085041d8c9b355bc38630841088b04132b058c488386d1099e2a17d384a1980b78c0bc31042b51a3b9c3452c88e1e78820da0b4827545c88d710e18a188211a041c260c0c26084c96074824030c5408142b025eed8be2589625186880f042a8121bbda13c71f14410a82d7e33041ca903b6d385ae130122be288a97304c51431042b19c28a9ae088b8a81e930d8e21e7b9c2e0d385c51042a085f824203a5020184c183aae0810c81e72c086992a0e31221058209010cb1ed0561a8c3860b842085621543d221c0d4b849017470c1e083623492066441cf2411031880ce5952c2 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w35 : PLift (Valid 61944 68100) := extend w34 228
  0x4206102618504298384c861ae46e72c8ca4f698e185c108e629a42469240c5860414125d2917b62a389e3084108b0867c2b6208351146102c1088204e6687505d473c16083521802a0820d548f72f6c67f8a0308410ca8620834216d8527f307286808081373b7d2c8c238923882116d1c7c51a208215dd650778904318e20c5857242c5515a53a435184108da40e3861d677428bb008e38c20f82110acc68bd6106cb07c210422d8a58d638e182c10c8357e18750893f486114318420845f1470c26084711c308c3071d672b90d9845c51041b312c0c73018608222668859e18b0afc258ef92394817146102c10cb6e48e18c2078215360827a0530c13b810a5684f1c70c41088f04133a208639a80ea4aa301286103c108c42882a138db585d491840f042310a6a65342061b1e5970ee8871305fc91a203c10aee4886261055aff115c66491c310422e6005561d6943441840b0432095f90616092216930594b02606082d8e32058ca8a40c9182042a59a2541499430826084627470de3033ce04318920458a0485c71635db660c520671c2708260855620820d4104d4a86d022c018c090b968d47d21e8c2e28c20b82158842c228d0adafca228de50158c308410ab224898a0f43098215040fcc0c50429a52445491e8c2228b1070c1708260884582094096f4c68820844107f6433ca3100995481ce10308554c09514c3820a0812b5405d5c13146102c108a8620835c640b8a20845aab344ff2c160844137f44c6c504f5c18070913480c186626cd11b244b90298e2e28e18a183e1082255fdd5d5ef081f9a28d9623f960b84208751457af6470c26084424ff18c2c709756d0d4d2f0ebace148c28620857430219020204082a29d1b5863eb3c610821150c6108211647a8353e11124082117626a908b201608441bff08440764911e ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w36 : PLift (Valid 61944 68328) := extend w35 228
  0x883030c53a64b485652c5883081608550d246108211b813c724430f15caf86989c40b842083661440812e4dd5a8be3ce482c106be28c2058211c860442c215a5fc73647132c5882084681c24500ca0492df68c4c355c40e2883ca35010314d20b0c1057ea4d03d7c6103c106a86208357146108211b8160238410573f8e86d098a2228e186c10ad691a384320a34a84350e9a5319359c3d7287a30c207821970c16083791cf6988030444062454db082b1757406f08907305e30c20982155230d104108820feaa106b0cdc1deadd7b423648a18c2078219044fcc281244082a0c628b68434911144108b8620836a18430354831a0d29854b85f1c309820d95c19b52b231bc3a64888a2c405a182e102c10ef05061d0878856e0fdd9a22592850c6104c10c8306a9b0e360471c16860b0422a18c2104220d297c16ee0904a184208458d73aac09e38e183c10e858fe620d148a65ae547eac8b5204b903518410adc0aa10659ed3c5065087922b181686308160875d41e4bb42f9962084414ff4c130248d78d5c4272c70c4108c83bc084f129a30ce68cc923860b042b3bc12af23e168414894c44516202c10aeac165042a012208ed8d01699428e19683d8b6b8f46128c2084622032820c8aa2f75a1efe55571548d44431c5e30a18c210442fe85b5041068337e8060d5f768bb43ff7c2ac8b101708410abc4d6888c106829fe112418f8a0a01bebf9487049171468813042b384e0839a4862c1024c7aa03fc2688b205c51042a8ef740656502e102c10ab1139dadbe3ea31484108ab0c7487024d1392426085428ff0ce1d0733465a982884c1042321e30ad4baa223a268f8a0b8420856604309930b1c21a941ce11d9427a482e102c10ab9af384f1c160847a04c0c3060a2d74c8a2b429648820d67650b104108ac414307c21042ae18c210422b3205c5098211052fd210b5c12040d234308e2031893070c98030d67044d214b3c510818a042160977b54479650b8a3441431840b043ac209820d70c1608373095f6d1d713a2a8098a20846b195506 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w37 : PLift (Valid 61944 68501) := extend w36 173
  0x6df68b6b88996ed6110e67541e084410ff3451c35411cb390181346ab292e882ca184208451146102c108e0994e101847c1296654d5c16ca608aa58821106d33435070b6a0291816860b8420865e2cb1431042a092763b5e9844d1e702c106a5c816202e102c10c852ed0b17e68e302486112c28f8aec6678f7658a3204108c4e3e704698f328201930207a24a03c2ab01842818206e26993604a8914c6108211735e702c1068f0412d1017084108b247d005820d059fcc11714c107050502438ad11e9f9c0b8420846244c4d5e4a02c6c43849625185c51042bb8633058c12a60ed081a42b220c092e06d2a22689dca16640ac61c31840f043b50a7a40821846a038649ae0cc826261282bce321aebe2f52868838620857019e14709904c18e20374d4eeb0fe2a78e238a182c10ae09a40981ac20630228e3a208e33a23838cac0f0441e1239933d81eb940b041b1869b38b2b889f3017860f04235181845827d60690c0d5a239d4c10422c20b820dd892120d4916443df101ce49db1c471c3078215045fd87037443cb64c507 ⟨by decide +kernel⟩

end TriangularPrimeCheck

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn hu he
  by_cases h : n < 61943
  · exact TriangularPrimeCheck.w8.down n (by omega) h
  · exact TriangularPrimeCheck.w37.down n (by omega) (by omega)

/- License for the Hex ECPP portions adapted above.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ’License’ shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ’Licensor’ shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ’Legal Entity’ shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ’control’ means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ’You’ (or ’Your’) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ’Source’ form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ’Object’ form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ’Work’ shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ’Derivative Works’ shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ’Contribution’ shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ’submitted’
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ’Not a Contribution.’

      ’Contributor’ shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a ’NOTICE’ text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an ’AS IS’ BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may accept and charge a
      fee for acceptance of support, warranty, indemnity, or other liability
      obligations and/or rights consistent with this License. However, in
      accepting such obligations, You may act only on Your own behalf
      and on Your sole responsibility, not on behalf of any other Contributor,
      and only if You agree to indemnify, defend, and hold each Contributor
      harmless for any liability incurred by, or claims asserted against,
      such Contributor by reason of your accepting any such warranty or
      additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets ’[]’
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same ’printed page’ as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the ’License’);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ’AS IS’ BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing permissions and
   limitations under the License.

-/
