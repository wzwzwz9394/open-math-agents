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
(0xa5e78829a2aa458da6b0624a1761809752ccc2825f317a7,0x0,0x0),
(0x199ae2a3b983f68fad73324e6a5804cd8e36ddc58c9104534fbd,0x0,0x126d0fdd3195963312a237ba26e5127b2d38e8075823547cf6ff),
(0x271f8e033f0eba692891d0240a264d0203b72faa8a6ede2640091511f92cf7e98fb,0x0,0xae888e36406f8ccedfd6cf77a5079136a6d2ba35950cd107b476d9a7ddbccba766),
(0x4f18bb8c702c36bf3a154b5ddcc50f1062aaca00bb55ca49d6e901c74a1a15b2b3734f,0x0,0x3d372b62910436db7fa35df882a8481369ebdadf8fc4f423a39411d80f9eb005c1374d),
(0x11e8f2b68330d52fb659c166f0a274968dc3764073c0c6684d133f814269033957c23808b297dbd5,0x0,0x5b138c09ada411fa95a1a51dabeaa272ab0c73c7bb3608c8f359ece825e945a23b6a6f64080fecb),
(0x1310901a238bd7837c0f207f1928e703c97efb289540f32ea910e0a7711d45657abcef96fb0d0982cb23b,0x0,0xce31c58a0e8a562f7076fbb4a8743bf246e6c227e5d4f0291f8aee1e9a483e03a62ea0dea71b7a4e54d6),
(0x14927e2338ade91ae97939b6ae07f74241e8a5e85388539a08a3606fb188a2226a448bea90411548f774187d4d,0x0,0x555e0122b64e0ef2d50d0c2e59c90d0561cff042080f47e10ba70ea8475efcf6fbbdcf1ce3e78f66fb1d59f0a),
(0x51adc01f07413bc98187f64c74e6508b687e18f571e6fb3d8c24db3ca59a2ee43f3c4e94d289446ce31ed55a01b49d,0x439650d70e9d9c95072f54e11c6440302d9566c7af8eac40ea7a636d3bace0faa7378cd3dbb4fcf26f2094c9d3cc91,0x4c1d56a1dbd700577975e1765ac6d84c67163d74d24e3b1bb3bf32624a96efebb07832f9efde0496a8f93346270efb),
(0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a6ecfaf,0x17afe1f665954b931adf5ba8d2b889ec74c19b0fe4eec2d83f79b118c36c0e16620db257ec911b326289841b748f22119dd,0x9fa7a6fc4efe806f5dcee15abcb5751e567b8a2670829454a62e4cc82bfbf54d5bace4dc92944c83329437d27c311080c5),
(0x43e5eae11420587cbc48f8ec52bb464eda17c08fbf789,0x0,0x0),
(0x6351f14ba6fcf46b170447d41e5fb11f226e655b8ea34a46983c9f189,0x48ba1a8aff92f7bc905204c3c6f7912df948749cd212a92a19b0a1440,0x111615bdd786f941119688b7c8c2bb157e82ef56f640e831dfb967334),
(0x3967ab9aa59e90e5ca821908a826164fe32e511a76a3b2a2982fff1675f468fa9,0x0,0x140f350a523fe98f2cdc41a32168b8cc0da4de50f1a6c06472589d70efaa2858d),
(0xc2919661a1f92bf97b4593a0b59356332b3663596b17cb62c41855664e463f36aa54b77,0x32dffa8e975d801098619621c978fc183de2ac78cbf6a2c122f1d0fbee3f495d3c8af9b,0x540a3d0bad593cd8ae4d2c88d967e19757e1cdc806c306aa9e00b3856d45a7dc3b9385a),
(0x67d70829c78448cf46394b65410d55bd2c5d7f2e4489324ddc7c4d48f2d2f37271daab291fe61,0x0,0x2681657a892d5f906d25a19231062b74177ad3f9157010441b3f0848c470bc3ec747634112c31),
(0x19f5c20a71e11233d18e52d95043556f4b175fc74a9e4bb7b2e6d3585468ac7a4a473859fc9521,0x14b28bd064675e415be241c08e6be99d0dd6809050c4b7f758b59dc7713175092ae98ac3e5d098,0x19369b503f9131ae569d8af09890fce70120af7ad53dffe4309da1de30227882ec1d4671a4b892),
(0x40000000000000000000000000000000000000000000000000000000000000000000000008be0f4f3,0x21351bba1b7945c5caf56fff5302b475d4bc421f165e59f6b01247c6642434f64723d1f5ba73a2425,0x1e708ee0b35ed5a8b45f4a60e53a643e6def94acbd4812bc0c359bab85560cae236a8d155f53080ec),
(0x38e38e38e38e38e38e38e38e39a7b7ecf1d45d90b971bfa4f11,0x0,0x0),
(0x400000000000000000000000000000000000000000008f699e95,0x19c6e9a28a24c09f20456fb955e9f07aa12bf1ccfefd053800cf,0x24e535b65ea1a2e67e1e39be2c5b03e0d955af411b533c5f8a93),
(0x1e3c9821782cdbf1430cb64024fba8b3077aa3ef02e6e87153,0x0,0x0),
(0x83c385c21b686b92a03378603fd2b6f8709417c5f5b38031e815503,0x6d1255a44fd67183143ecacf00435fadee7f6bf81c93486d3351257,0x6b784f01d3b68dd016bd2f1cdeb83f1820cb80864f57460e9e1ac1c),
(0x8000000000000000000000000000000000000000000000000090709869,0x1c1d255edd25df7a4ba3c24ad252794bfa8a0bf562a1807083e70ab6ba,0xc64d94eb71a1a5a360f69cf035aa7eac747f45cad43210b933358a1a7),
(0x3a531f66c8a4027ded277432810f2ee23a21c3ee5b8b883,0x0,0x0),
(0x4000000000000000000000000000000000000000000090f57fd9,0x398130c8df14750ba5ba6ba4138c5592e1a961b60333b9501c27,0x339d3c771abb334ee9f774c1cd0c3df358bffa174f867e797ebd),
(0x3d74860976dd85d6d7a676218cb1142c6f8d244429eed6f71,0x0,0x0),
(0x90c177b84afbca410df518410501ab91c3f5c6a78fabc7673dd1,0x0,0x79a5fb62ffc531b0257cc74827c1d971243b59dae1c587356c82),
(0x10000000000000000000000000000000000000000000000000000000910576c3,0x77d64c9acca451270eb2e2c584555feb1ea97684996304cb136ab84572576f,0x64eb685e87e81b493070b10a9640f8408f7bea43bde066494560984d2af1fff),
(0x179c81a5f4998b63f9f7c25e5d7f81940c5fbbc531,0x0,0x0),
(0x366b366dc8780bf6a05434f0bc1e50a07ccdbe99473b6cf1da2b65c86d1,0x0,0x5bff9af15561e149ac38df81bae2d26a1c508d2e6042d5f929339518ce),
(0x132665cc7b60fe138ad2a954360237f44e277305c514cbea979b331fad24e3d692d,0x0,0xeecaa292fcc840e339dccb823e9d31ba72f6042568338f108cc5125871759594e6),
(0x53610efb70b12e3fd64f788247a768e014d7cdee3447149a5574eda5f9ab0c784ce509,0x399b8eac97541243b03708388ae93f5daef497f898eb0c6453981243d636700d9fd426,0x140b93fdbd50461201d32c44334e5b8a75591a837ec7cec10c3de88529b340ed45034f),
(0x2000000000000000000000000000000000000000000000000000000000000000093e677b9,0x48a37b9248d927bc59d9d03c728f55c175d0afc5bac143752bb04b6df73cc618799f4c7b,0x13e353686a298fab4642bbd4c157499c667db64d115c1c6a570b1bb59dab98b20f5fe5902),
(0x600ab6844d1f3036358b31b967b632d190d86340c92de393,0x0,0x0),
(0x249a152ecba432cfa8c7dc233947ee64e75facfb1d4ae4337d25,0x0,0x187e0dfbdc360c8b81bee107a48a3dff319e8b1a179f10b6b056),
(0x6a3d2a239bd1a5bc3968411e703ec0faa86f8609f954fbad2b76e4e356d,0x0,0x45832626bd74ba7e46b1b854d2925880f97b63164e8d14a853db45b308),
(0x28332d81057df92d8d86f810928e24f1518add98bed112df4f970ccc9afc57b661,0x0,0xf2fa91116d44498894b0abd39cddff29e00290573e1d16193f6e98b23b20ae091),
(0x51a8065ba810c6a2cdf8c9d9ed35851a3c9948f92ce68668bcf9453fce858c9c40df258baf9,0x0,0x4894d0a4c9dc5593e579191d855823557cabb8ab77300d9cab21c7fd4be968cf7a50810f566),
(0x1619f3980bfc49e671d21ef0bbc6dad294dfc056b9fc24196850cdacbc361ee278fc541494950879,0x14a47206fe4492691944d777104d0146b0a774b5aabc8fcbb12193592896a043505404ac99f8c8c,0x6e052583a7cc60d8db62c03062b5ea05ca81727643244e3aef2cfca093f9fdc530a328821c69edc),
(0x2b09fcdfd23504d3c09d7ecee81692ef0bb7419f9325342460e2326f5dbdff3f20fec00a407415bce861d,0x1be5175e0022ac235a4847d088f0c22f855bedfaaffb71cf28a96c1535d8e94c2f5375bec6676976b2ccc,0x1815038d9ca82efc742e044f8c7ec769801ffa15a0839469efb16824b5d277441f58bb17dcbbcd730e430),
(0x386d840765ce2da06d16ad5fdf270aac0345077c6a904f45cbf91d476dad5b7cff804bd7dd5469fd2c88611307,0x0,0x2cff8f0ace20e87236404b3f9a132899298d7d31bf5c74d129a63f6617d593bc3007caeab3971bd831769e07f),
(0x18b7d929cd9484f49a49430a531c7628c19ea8fb7c1e1ef2723c3ceb92ea399840e6e3284e39812a89f0aa68cc7cd7,0xf0b9e771cbe4bde9a0d81ec469b2cbc6cadd674f0d59f91f122b26f3b074e8084ce64804ff52ce4c0115eeff40aa9,0x118cf321d8774736bd0aa0f2b3360a01c24d39a4da8588377e530f5a88e9cb5c077e8bbbf7bdc9c114d5a65870a3b7),
(0xd917ca2bdba9b1a393d11419a4ec1090710d25184bc23eec9e4827937d667ae13e52d246a171df97f2642c7e98e04588cb3,0x0,0x575970a3df316b4619aa500b440cd9abf19f5caa72a414b17790d3494733405ea7b84d02e743909a2a216b029c8c36bac15),
(0x94520ad712942b1967e770bf11d9fd2255d73d7b7198e85918b3e412c8f04822c285121de7ce50ed4ae06161c1eed3cacb16abcef244d,0x120b3f24d03ca433490758504184dd5e2f88e413c0fe81c62075999dd61017eee8563d6aa05299cbee90f9d865ce062faa9573dc92ad3,0x491a544a390cba22e92c4be048db3776fcf9e7078b4ca8ca20e3c0326c40a241596648b66e78aadb7701855ef354c5df48282581eb591),
(0xf105519d7e30c60948d817367d023b57cb7dc3e898987990c82452971f8bf42abf6b4a2460c19689bde48df17f6b6e5e7c31ef5570bcf09,0x8699a388929a9832116d5bbb2a0191c2a2e8b147a920805af63ff4cd7d9e6e66fa1c6f43a01139a4e0de059ffac97021caf6b55738e2f22,0xe87730da1a2f205f9b1422599e2396b1aafd09243e2df7a6ab136ad13d25008349b30563cb7614c1cb6ef3fdd0edab8f8d28eb63ee53ae2),
(0xaaa50408c198083612d2fe6f5401d483e8d2caf46e09f411c1b3b77991ded699ac8fd5b12bb7c2150224a15db0b0f72f1cdd39716b1fc56213,0xa5f2c2118481334028e0a8fc01a3e76f44df8da2c304e913f21435813d410c7bec0e8842a4aa3843700a7eaa16df918d627900b4c474208fc7,0xa0ac184f2c63bfce317f647b9d2f0ab034f774702b61fc6d09cd973528b19ec347c7fa74c61fc9609273bf20dd5db6bcc4ebbeb0b1c9841fb),
(0x61c76dbfc46dcd347be9462a6a72cc75557848aaeecd5409ecadaa3178e8df083fc423d604f6adf6574b9427347431736a7c2f98886a26119f7a5,0x0,0x5ef35db55e646e105c1d2d247a083217609117e9d954272479bf4326155fb3332ddc901b61a4eb8efaea41408562644d4a4dcd0981dd65f3872b5),
(0x4228946f237126cc0a6f5b26bdf222d26b6b3defb6924dbe82f84d9ad7e6bebf6d3d814d8937b00761963a15ccad935979249f39633dcfb42999eeb0b7784d,0x244b31765491039008aa539694a5bf7d8bfb7f221c11a45fc62c176810e9bd4378eee697c5edf85b2b4d143d0621b10f0d0d4ae494e8f84b04d179773b390,0x2b6ade3fe61268f133fc20c1aea6e65739c0a43a2d410673e6b1cf09b0f4d68bdaf1754834f72efdef0530cb6e54af53082ce4e38b42dc5d39a12e473b717b),
(0x32b396f926a733d752acdf5ac6a367636756c5c8518cedf828eb3ecea531b44afc1af72011ca2c4443142c5f1087da7d12ff4ed8370a4bc6b5f276d46b8c7d177297,0x1680284d3031cfee52121875467f376c480280005e35ebe1cf04e54266eaa9e02e5888540b23d34dc41ba1b1c3b21a3f70c79db5ee8c885d7982da4d942150a17eb7,0x22eee1195db5772015d0acabf55482dc79c6a25b40f3f1b5f93b99d7cdcea7483e813ee5e54742de9efb08596f14a24e0d951f1e0f94005f10e5a7ce32a6e57285e9),
(0x1205d6aa90bd6f6d8a637365449c15c055bbd84e34fd1897368b9f5374b8ab16a795189617557d3d2a30c2cc3d0caee0aa73c396741e962a0b134a06c74a674e5dd351,0x5a896d5c72f6c14075d073066cb766f218dca2b8a7006796ee01306710b9ca02abb985a56a0a50f1ebae9ef0c11f2a55a0fd4e04e9ba234d8824b9fd0bfa220bea39e,0x1174f9dd1c3cd7f0e6de6c26202c6edaf7115922d90a999357c86eda666a37f68c976fa313e02202bc0fc20b266f2ddf92dcf43f8ceb24ee4cff9e11ab2aac80d55ab9),
(0x502ffa18e1fad6c45eb87a6b904274c6bd72c363f5c21468c7af35e05051a135cb9bc03053a69ce6df7d4960b7755674697e454cebef0746263f176ab3462ca568fe10b7,0x23e51468daa34c2efd80d2cdc93bfd359c8061e6c0cf40ac8332fd18181dc7db3bd6d0b62ec04a97f9a7bac1e8068c3e8d1ec90152a001c3d3e7fddc33441756a2bea90b,0x2de97c918ff2ab0e52609ac8e511c1429cc6fd3add63d0023f1a65a1a86ca4e123022187472817688a1dc954524199b69730ba6eed090fc63bb4a9b495a17a020e31feef),
(0x3cbde0a6555d53cb94c9653d1ec1241fcbc188db96192758611b23db524d5e920d43234f40ba4d93e1d2f1e4f0f3c89594c8883588a4f3b5afeee4c78f81b132fc416ab10b019,0x1bd2936a0d274b847a0fe3293a409fa9fd48b8241cb9e55e69b5f0cc70fb97a5aad3d00c4779c9009f120d205dcbddd060d59e5ab687585bf6937e5e3a02f10e11023803cdb62,0x1b71a251a8bcdf980d3ecb4ee70a54a55d4197ae236b0828d597cfdeecc60a53c139cbf538ef41eeb5e03f7f4fb7e26f41f0ed17f2c2476cb6f3c811a6eac805e75f0a3fcbe2d),
(0x9314cadf4e83c258477d0e8d6e124a764481ab8c5a308196d6465685cc53daa742526c7f388c1a2afb70ae3b7b8bc457583ee34936de4ed8a43d59bc720d64eed3e70833539ed9bf870d,0x424eb7f1b59e2568fa4cd2f6ebbfe766bb18e41c42402425a65683e64d4a19c6d4bab7c9b9152cb1d2f23316fb97e3a7bd83321fd397d2fb4122cdc2e73c1eee1d1f01dc4bed0ecbba7b,0x91c53bead615b8b62450232dd5add6512cb97a9f4930615f101b8078e3dc9603777eccb4810900845cb01fe5a37c7a988e48249b2d640696928dae7c2f30ed72b1897f5c723016ae528),
(0x1a335394474968ccb0f5a4cda050f111ba33bc2c6de9ee41c3efef8132789a851aba92ef51eb628437ea4efae651f62fa777548fd9b38bb6d941ed74f8e6206436f467d7a0f4b3b471ef577b96b,0x113df3a96068d51a6d2964ff3943998eabefc9bcb7979cf0ba7920c890ab58a2590bbaeb2c92b0d43bde4e1773b276c71a435590f5a87ac4ea0778e7ff8835abcdbbc2bf8a8a02ceb9e55120061,0xa47bcdc037b64e70dfc84704c8d66a62452e8d52c3eff3991b54c0b5811646ab4deb6f99598466386e43d719127eb894a16b8fb5ca455aee22ce020be5a9bf560480cadf6590588e4efd8f8007),
(0xe6471c953a8b33170b4efa77430766c5ce8ab3de7e0a080e041acf058597fe15dcebcf6b65fed021373eba186e2bc9a23116d4956c740005f46df23ac04516ea9f9ba74544366fcf3b8d367c50915,0x9f7dd8d772e87c6a910f375a798b5ec7fa436a9b3a4774c5271145ca84e6b26109fccc7ff9c77dc438801bfaa7af252570a785739a2d53fd3a0e87170243c60d7a9647841ee9a66c23a832ebd9a70,0x7a3cab91719fb087c5c7e2adc5986df22f5c52d092d5cad9c3496512832b4e46d9a2e5de9affa65c566b20e77f5ff1039247f7156640407bf3500192846a35b22accfd3bc132c0552d14d98dbe221),
(0x628cb1fbaa6b2f25aa884213621569cbfca0e1594820ee70a93a058a6d7c21044833ae74e8dcf7094d42c1f68c18a214af97ce7921f1afa8d67a1105304aa738683a11b88332fe3e79a03a8900753c431f393,0x51dcb133fc697ca1aadb5bb6abd18ce59b5e42ea9f29105643f8c0956f1d0cfde5ea52f9ce12dc57dbd78cf42a2e0a791b2297c7f7bbd88b239e71fddf484cd691acf818fe3f1293957ec22bd0f91381ee229,0x27a1e47443c94132132aa820639f3312befd2794bc238bf3dd1b4e5e4ef4de7287ca6ffa0285203abf9fe6bad48e9757dde09b4bed7b8668d0eca86f45b2bb4036e0d93bd76e3da46b6ca3afeb6b3224dd45c),
(0xf77b1174dd95ea05b69eecee6cef860e220881e71501b2c72af794a9ffb11769a0d0c8b9d645e4dd7be4a8b4152723c8dca140ccd4d1fe6f13a3c9a8463da7fbf4c254d88cb8acf10d074caf8881887cd5874f43,0xb9d9719ca03913ae20b13939b901d540a643689b94662e67467e97463d480129c94c08b23b1bf92454a71d7de953d0647cfacd7bb3028d417239bf0df6a5858f9742cf5a90bfc2a425096e0a98a48b6efe041be2,0x66843553657582fad5aa6a7d1fc6ee792b218ee2f364684664390aafc3b67de75c26fc3839e685948f6f31508b2de47c08957e4f3e89db48e6f4dfaadb021dcd48cd9f7d8bda96c4c44aaa6582880cf334824c1e),
(0x4189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef2e9510de75da85205a311468e15a7357cd2944870f23fe70b1d809ea965c3dfe2b53afb8a12e2c99d45e171,0x1455e55a527dde1b91fc04fc8328407fc02ef54e9273c73ae50a31917a28c50aff49b9b7fcc41f17ce054f3d4e0403ad0cd0bc3930803399913e4714cae4a880137c2a4ec543b070256732fb65af7757cd90f23b023b996c,0x242499601e1bf0c244c35d7f28f368a8f29e95d69582b910308a21b83430a795f1caac01253dea880ee9018d13e447e84f5d01a8b4db50f91aabe84294bac25a5eab2f81fc2468ff0ef9c1d446d999051643bc001c80e41a),
(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092a8f515,0xdf88666e8638d4b5c63c215ab0827efce27e16ef6bd4601ec3cf2151dc6d7df376a1980b53476b9efab0a725ab86ee1129f9785f05845670953f2473f0ed4384e3258c9195715da2693bb9da0268e8c1cf6f1242c6981753e3,0x6bac0c2a98bcf08e21a36a52b1df0a655997918420d75a6af222ab3ae380f08439d1900699ae88a6a63111ec9710a4f2b4b2b369dd115095ec7423516c48825f22eac116108947817f640b9cb2219e5bd2434dbf397844f5c5),
(0x137514b047f779dd1dd8d82e09d8fac734ec8f09c07,0x0,0x0),
(0xbb33c6b88719aded160268eda21348ed9f0faefc68c526d1b919,0x2cac4f0f0dc5d6df1416cf286c51ea93be50911c3317bed834b0,0xb210565b9c2bd94be4e205fbf28c3d0dee7641af20973aa6f1ae),
(0x160a11116994933b79a73061673b90cb4edd9764d5beedabdb56ed01407,0x0,0x1451347e41137443acbae26560495b28a243f28909de45e4c19d1d8ed10),
(0x4f1b087a7a806d0c84265b9068de39f6d19c9232093c3162ab37f41917317471,0x0,0x31764114376794d2c9b1377d562b60b8bb2cb32765095446a3e74e601510cb6a),
(0x16eaad38a8534aa7595c133461ab49e385590323b13c1690e42a86b8b6ce56f13a4d69,0x15a54e26ed9af4beee05f4dbf997a40b32698bd2c8f33a65d757d0530d705cc6a8fb3e,0xfc256899841c1fe2e73b48d9f9a6665ca289749d4b6f6664282a1fbc554f3745a1a72),
(0x2128149a0beaefce3ac7ed5d425f0679564f6d0a8345cebd853fdc565a713187fb48084c3a4f9,0x960c467466a6601cdbd63f5afc220c4f2871aab664a3b3c1504571f77ae6d255147b993fa9dd,0x1a02435f6e0349b48f619b033ddfc1b623b6e09eedbad935034a565bdc83bbecee397b0be613),
(0x3eafc6f33e882d61e721fcc4517ba83d672e2a23ef89b35e3d37f7e9782347ca9cd0239cf72bf6b,0x9288285fdb8057dce89772cb5d340a0eebadc89311a3c8c062328467e45f7b37abd9a4d2f132e1,0x36fff89389310ca7cb49d882ecf94c793d9b12e9130b78d19f5948d7cef848a588c2b2b2a6845e1),
(0x49374d5e1a090d0158f4b2394b2b6d7fb782eb37dccd04dbb7a194ef2bdb4bde9536a36d3e271c5c5,0x43f89dc1dd7c9403a14836f21df95bd170de3433fbbdade466ba5c59c8c02a4cd148fb9b58e9be242,0x414968f798d0370df5176563279e06eb0ae603dfd3082be10f5ca05675d9b0e3e6c42f4d8695f7b6b),
(0x7b30d5ed57123e8929ea0bc7007d6ae640e8cad37b57a175a5ce0ca80955bbe24c6c62760e638f1013ed1c32b,0x544c78d1e4dd5f4e17ae2cc94c82abf6a09c4a1af7607316c94e3dbb7b28ce2b45ad11427017a4f236ad365f2,0xb99a4341256ec6851450e0390af5c76d33add0aefcaf520d42c0ffdd921fe6194b5b295891b6cfea6c95189),
(0x141148b7fe91ef47e8294d0182706205704fa1e71eca8bebc147815888f64234bf9dfff38bd49f081cf0173b99eb160b,0x12704632d208d58fa9b058435cc5a099a3bcd48ac5a7ba3aef170072a947dcabce8b1b63d65204cfcf4613a88d6fcb5f,0x4a7ae8583a754538f062278e575f2cef588cbf8d5efe3ddd35587bc200423a14de992ba186f0e092da9b13c9b6eca83),
(0x16e8bb440c5e1969d6c92628f928cbe6b576e89418e6ba3be45fa36db387aec6370fd2ef25031c45bd0cb0919faf34d96e7,0x3e4f14a8f29498d4ec38b0ad906da9810ea4ada8601ea4aee30b23f321f9fc4b98583cac94af39483be56661c291fab554,0x91c1c7f6aca875edec096ca07d872eba94692e08a9e95af6eca1ca50389e9e62a97e2a3d780a983701a32565345fbc2d3),
(0x5f31ee1aee1c09e3aff2d4ed22fbebd9217c4cd1ee43cccd19a8f49b1351973d1409d7b4e675dc76effa9dfa6f2dbe3f36cbd9587bf,0x23232214a7def975840dd02a394e7ba68040b5747b13c57c554749f564e6e4042ef2f09eac15440cde67fb5ed0a9c7f238558b1820d,0x124365006a655d7b81482279607cbf251e93dfc7e828e7a355be6831e05c1eef0fcfe3e5dcf55cf2df16114961f8a0ce0e0eb338f57),
(0xc01690875454a1c3936d510795555254efbe9135e1ebf8f90b3a58072937bcd69d164ae8f3d4afa85110b192f30abd5c03fefe4d2227d1e19ad6f25,0xae17f37e4a4c81bc82234d8c8b28feafa8f22710f03576d691b9604d4826110772539641724ea816b7c08b7fe2ae3b86301f2127b946c695ace941a,0x535d7851fe261d3a1fc0b97b124957d831002d4ca30ce185358e333b142b45bf67ee77e07ca6cd6de6ca816b779d7e95f4592e7ee0e8d29a5764d26),
(0x19c161381c4020e7702af8d06deb64b5ba4b88b7906de7ae4dbe82b1d493f38b1491d90aea745b895be74e945d020a6a53f4c671c5ce7bd4fad6c0bd6d4f8a1f,0x0,0x150503db36f61fe69b48d5bb897b602ffb483532a2d9f6b33e50bcd057e4d97dc99e2cb6e3a60a0be8c6e960b6e20d0535dd145b66827e9bdcab6224362c74dd),
(0xb79b961101652a91e6a257c5df9b18f3851479a49c9f80a1983b21b5bc72bb3265000cba547faddb0f6bf23277155afa4e30260a819fc3785132cc1dae13094e71,0x86429ce67d71f25ae7ffb5c156ede7c9d383ac195dcd9fe44a4991cc7fa7ab4b7fd592b8e0f368e6732743071dff56633e27be8d089c6d0a73459ea900a4964c75,0xad3c1667e723d49b87516a46872e4ef0f3f06cdb2a70146fa38be364a530930d01207de6e5f73d9eba5b22fd2cdb46ef62428c142503cea8f0cf5939744cd8bc56),
(0x1cdda4bfcc78abd637c1546a20ce3a5c4ce35d98e52a8bc6ed2f2855ef25ed7fb1efeb19cbaa5e5a35bdf2cc43987ecdd5efa6fe443a686c8f47a17ed804cfcde20f2d43,0x1bab68e9163cfa24cbe6d73f319e2d2a053bc83d9a7bded4522e578ef64f0c654b6ddaa73c008bc0abcb1fd89511ef091c96c4e1591c98843028a7cb10c60e2666cd4d82,0x17428b70b31abaca213a0d93e2ef1fbe7f7ada1b7f6268a806f863b6a34307a27535b14303354bb7e03ce03c5e2fcee72cca53cb04c5c3a368421b32d2c8e7b8f08cb089),
(0x8f38f8de6454fb18f0c38d0652a53c30d6be5cf60d8c096711f46af1e082ff5404ad96cafcfac3c8f57949594f1012e10ecc95b756b01d3411dd7800190d47dd3be51c96f9e9,0x242dd5b8e69577ea559b27646d35539e495a66948f8a27510a883039d74d43427107076086ade9b86908ace759e9fcd5192001d2ad4b7d53f6f283cb9f25fdd085d32b64a1b7,0x822d77b98e189c3f462e6ec2049ffe70ce51e894ec307ae24dbc35c85907ae8811a42b3285b5ed4f81f9503b464ecda71a81bddf5a1bf3aeefa85520832702659a9916b47089),
(0x3590ffdc3528649598f4333b9062fa9e0820dc86aa9b12f84390190b8cc71e7cad6be877ec0d225e1bde7be7ccf8d498dc5fd2125abd678aa1dd385c67d6790c0208ab6c980ce205,0x2aa03a79929155e51e4fdf76b5627759d98007788a65b0129068db6c8bbb055af7185af3f0adb7e66477c4ca89488c9c860d49778afb739535f7d7affdd89ebcf370338192975eba,0x30f331b4ed71d84fc4ccd2a72c0fe8e3ab55b65abc1a850ea33edcbdca059823d7e90f7f56ed0160ac9f1c8f1ad2597288bf69f11d2092c28b39493f0090daf8ac4a681526555cf8),
(0x570b9fc5d661a373188cd340caa0d740cd35665ad53bfed36dca28b2c4c3918a99cf59c2f2ce295c17fe7f94421b1ce9436e8b4313f90f69324206ae37076f73010ac73ee0a7f735d,0x42b7d6e45163ebb0d3a95e5f853e05e6f05886013b9873c94b4c8eac5835df608df0e02f90229248ab25579079a6efd8d6433c757d4b85345f5c6d80d09cac3ae0e67e186c17ff2bc,0x537e7e6df169cd1e9e28ae49b5f4403a71764dae63923b9bd34e5aa6accac296af2f596c7ec88d6dda82714f26eaa2156f9274d64ac3e8575ba3420d302e731a0e347b8c99284248b),
(0x5849342ec22dcbad6e78650b89041e1223a2172e44a1f7b7252cb84340fd730f997c8444701598e5cf6b88e4bc80f780afa5c2a52496a96bf4b7023a8ad2e4b71f5dad618c73d9ac9a86d9,0x23c0a1311439eda4a6efe503eef3a6ee2c536e664e1d02a9357b040c8787395d5e806ac07848f0b9498c0bba5c5b559e556ca2a7ae8363d566ae8d326e02490738045a0dda434a0a67358b,0x1cb37dc5a2f45ff2b30ad71facf173a17f3e5a3dd04dca765784cd3ad840e93acdc11884fa2308bfba930bbe29da936268726706290fde683293ee6b5f3d6ddf2e732c7c3dd177b418defb),
(0x387daabcb3185350f6904714ff53825a6d3a15256accdb982196f40051cd3a170e53ffbfb666d104d74fbc5962eafea76ce30c2dde8a23b90f9471aa7df8ffa062178560056d216e35b98cba84618465,0x15622233d38f4901d1d0530a56a6ebdbd41e6d5de5506d572b2e49b101034258a0469736d9857b7c81452340278bb01f9f78fb72a3ab3a5e2c94901035ae74cd33ae46557e1c28fd93c3ad598c93302e,0x2a3c743c01d7667adc024896cbeccf8a5a4b11158e7946b97ac175f1bb9a3b161d9f80241b61d550133d8479f7d4afc4997825be3fcfc1677b72a5adddfdd663700be04f346093a43471ef3d5ad0b07b),
(0xe1f6aaf2cc614d43da411c53fd4e0969b4e85495ab336e60865bd0014734e85c394ffefed99b441465ef736b06934a7eb8f1dd337f266789a3fef4b99338e3c20f23e7cac5b867a85664ca8a05484161,0xdbf15fb8a94822817a392929aac54a0c9118f78c43fda5c4e0e2cf0c0d3ae4da35091faa67d46607c734fb6b8f3c93c83208512c1e599ef87a5daf17638ee4c8959384924c80a91dc9844f18d780393d,0xc9eecc0e0e70e7a04ad1c770b2da138a58853e4792c42fd3810f78d955c4190da39d9bc0bde2b674e4b446110c744ee58980e1b7c206606a146eff35082ff8b5cb2fafbe4bdd354fd036e56ca86655f3),
(0x2512780bd587f6ad21ceaea5c78ecd8b57ae1de08e16701bd60b102035aeae1f21671fd5cfb3792b59c0295383056eea4253972fe3317b9406816bb8d8d94ba31fb742a750173b0bcf4c2803fdf945cd1f5,0x22ff9290ff4c97edfd271dbcf823608787f87a1b67daa97a1f4169981f3ab49c22aa2fb30448cce73afde27d3135842fa6cc25a42a449bcba8c1ed1e4fecebd73f247050717f72f58f4960348bd2831d160,0x95b81eb9fe2de0ff66f5c0a41cd43ed6e3c5dc2c8fbb0bd1aa5cd352997a59292f322e9d6e131d4af9d9262d244435485c5b056cf29e8e5ec8677477c8572e04ffb06aaf3eec4f88a5c602e78cabc24393),
(0xdf90f05f8a8e0acd1e3e4925f777ec752bf0ff8c3c16157ad8216b807ea35e65a4a2d35300820a283b1aa84f6214c354ca451d9260ed56bcb4ca3d65e2653bb408f9e44f31c74f4f0fb2b001ac54a9a5ec9d8af593bf7f,0x398b6b93ec25e1a40c89ffa08ec3301fd530d5313cb564c74ab3f6e87161a60ff96d05d85184ed081129647fb1cae7964d8ba3f187495036c6580dfeb1d08b62fc146d3a28f32a2f7fd0fb6d71b85fd1a4e354cef18621,0x99854c45891fe3124a19a33cf9845d1552d75d43a1b1f39c858e0148f46bdab602f4151e0907a49144397418c3cf416772bab0e17f5e2f93c31ef8f616133af0700c32c0d81beb8065df47d5133abe90ccca4aaf170818),
(0x1ac21601f769576da2c91a605172f7462e845f5eb59e23b063c99698c25bb1a73ee7598d990513f42ec44a223cb4c90e97e983429f17198003a71569b1cc0d05ec9e1e21f7f87e95fb3346bc11141d13b0a32bca9e99dda0e9ac75d,0x1a3ac5aefa0dba031e9819706044bdc4278db97b092979e99cc0e799a33441ed19c0cf2943caddf8a6f53b9880a6c369de5fb11d7f18f3d90b9a6fc22f6a78f2b1abddb0b88600666c154e7ae1d5a92cbd92d28d0badbe3102e150f,0xad24f81403687cb35aa64cd092d2816c7813a0b44ee8ecd3aba57764c1dbdfcfd67913047260d36cf3528dcac8274aac70aa6199d95e664f3c1c7674ab995c4527e1db8f37bb31235f0459e582b9480de9df2432779afb9b184a18),
(0x3d1d27a39dc267de36baae6ddc0643221a5df4919f6d9e22ece87a240466cc4faa7b0358966cc902c28ff0111206367b554b89d3b4d02e5ec2091d2f3e5b231929cc3a63945ce32d852cb7adc02febdc41cb33bb22d5be3a7551ee6c57,0x359373ac6493b56ad4cf7084f85828f6317f9d2bebd944730f08d08cce798fbf9bdda7a08cbefda7b6edb9f5aa61f92fbe07bb209598329c7787cf6f84be349365962f5b75c940944c2385c9d602f6c513b19f5426ed32a024fd03f655,0x1d4a643d06835c3f6dfc299ae117ef9a6c0b3a9b3a403e252159e65d9634eb28f1a0e0648020c16e603fdda7f24a3d097fe8269c8808ece2e42b8324e4b57260a29673063e9db12f6846ee828e33fba230bb32f0f586f09285d7ebc239),
(0x15151ebca15c2074d841464c45f6e908b3b8896e7c4f809d6c59f2a28cc4b65b3b7f8f977f646717c3be4780e387c4b48f8884a572add57b025538fe1ad054f1d0bfca3ae6ab563ef58d5794eb0c978fac18d33f625ba47e5c626a53f9b03,0x1501a7a479c56bade6702401f687871d76885c3aae5164b2c73f772d5ad2e11283dd032932546d0ca8b2ab7abc5e1f67b242467f40304e56fcd0f678fae9dcf8c096ebe005fa4bbc397fd35aefc9d91fdad5855d1f634c91a0a33fabc1ccc,0x681731961d125f469c393889a66c5fca0b9be123c63de6c78cec9baa408e4956c0f4d1a17d74f6fd565f3a7ecdb2c37c86ab4b37b493cf8f016fc6f442bba245717a3b8cd890d39ae02cf065b61c2838aaaa8303b7db64cd0e7a247e2ea0),
(0x352b73744f7f705fc63b411b10ac07edc106cc63ab54ddf8a4d869cea83d83f95eb201221e59360a9c5a93e32373f21bb95940e859abead7869c88d5c53146578be8d7b3cbbb4f60d3cf02338456b8c786b540d360581e39ea882d5bba4f51ac2d,0x1b7a8f019766aa51a247fd5dbc95aa65841eec28b2e539f1ff197752d50364aa4027538a823b30a6541096f4c11f2d47bfd85ddda3ff19500e3b1f6ea52b82a6ca93e8c86594eafd4ac90ad0494fc2520f957af989c06fe9ec38bbe9a9aab32b96,0x139e73f213cfa9efe530ceb11cc2faf0106070de1b3dbb5f881ad3b9c77e6073b167100ca9eccf913b45f55177cea25d7c04bfe5fbab10fa3e1e913d2e28374f29aebeee64499ce4ac7ccb84218f099ac686c3db412b3ecb5c2d12c46253a733ec),
(0x3943b47be34489e327d2156da1de772f8a1d6f05dd0dc383645d911a9c3355d477633c148a1afde81708257de978f68fa0836ccfaedd625e3fb3707f80d16b3bba702dbffbed41f0e539a57a51c64d23ad9d0fc1b24b7bbc72b23b01839dbcff0e47bccf9,0x10f0d95a65014771cca324d1b3ee0273ebae969e812454de8961661640cc7763bde826d0783e563c0c8f1259bca677938eec9b4bfa7f981e78014d1d2f993512a65863a95acf322ac3b9efe56ac890711d4153dd23869baa99ea90816b5e657a19deb82de,0xff2dbf5f593ee031a72caabfe34cc92cd0f419fa3328614ec132626d6022204a3bcd44a334aae091c4927f635e14baacd7f0c88ae98676ef9bbb9fe84b02330c6dbc4a43f73463a931f4c2d94475dd0ad70eddd8468e69969d9d0c02e2d5bf907dcf64cf),
(0x7fa1ac792d0155fbcdf438cfcc61d678002ac1ff535fadac669399a11d46fbdefaeb5823d68f40bb9f28e179682c01380e18b9e38fab5994dc31687c9074165277a86e35d8fdaa7844fc30afe9b6a7a0d07d6871b577393a76a05c21165899cc98a7eca06880ef,0xa647313b5dc64b44b542a4cda34965f0a60fc4a26b02a0b9d5b4b5782fe9c2cdd7759099d9d7b7ffeaf5008c42b984e76f32839158e19997d96cf24243524bb83ffe9f88681b18d4d7573514952f822f581599c573fc58fa234537bb37c88b7a8ca07405342ab,0x6c9d1b2446ffd7dd9c310dcdd35e79042a13c98a789bb85d3a02f9850dc97bbe1c9c670441af2c8feb16025e5a78813d183d9fc715e45fadab6619f9b064f9d782d7eeca404f903d67043dfbd02c9e9e78939f8d4abfd9ce5b71a4cbb669810d75b0b21dfa5f13),
(0x24a777f42f59fdf608925f6d0a20dc4afa17d1fe0726436f5e1bbfcb288feca8d69f90e89bc3e566e22d154f707a32fac79df5ab2cf84e1cb1e7b6ede2484256b7fa79873bc3c7d60483baab1981a6ba18957ee95758a03747d0f21543610c721ec5e981301634fe60f2ae160b,0x0,0x1c4c62dc9b1d6a3648d9ab75af8a284d2d2de25627008b739aae54be5e100ae6a63d9110f764c19be2a78564539be92c74ab7e897ea74e12b29ba0f1657f1cd90c825648cbeb52ec32e099e4097767a0adcbc7e243b8d2322e4f3d06a80ce3ae825dbf7d56a8da46324a4c8cc1),
(0x1009447ad4b75f1ba3c009bfb46e6060cd6a6bdf2320bd80b92c23e8e1bef789dde5cf65c425b45d02f3b952c135764db7551b7ae3aca425e56b25208b508bcaee5c2e8ff12bb4f522397a6b7cabd3fd2b31986a0e2dd12236f6856792188692070bda0a02ab41d90fceba402fb,0xe0b128d287cc4305f62ea718e748ea5b13fc95e99339c63e81cbfc0c3fbfa31004995a22099764581368c3d13e7cc1a6c807dfb28dd05d3ed724e67bca6d0ca50b8a4dfe03a87f719781190d9fb13ff1fe539c0c597d21c700e37823254269cbba468627310945498d0dd6e67a,0x11cb7c1ff27985b803cb3cb286bad2d4af57706bb8fdeb125230b8b05e8521388a754aabc65cba5c37e77339d68286a2516b3811d2ac0ac7c55bd728df3e7af390f54536d13f76db8ef39d5893aa64f0956641951c8bc6db0b631e0f20825fd3a676e912f0fd0d21065c57b73c),
(0x36cfad0fd50ec21378b161523db5436ade1abeb3ad10e7b6f8e9debcfb97b81439707be0d56cdf79e9170a6dda61bb5ba19fe4ed082f14ec76b8a59684835f26ae3ee5c2b1b974550fadb58cea80c152f9c1e8b6c375e974b27e622f5e1d8843087ab678118bc5817e9eeb7c1e4b7,0x118c753fbd6e47898241467af67759e8ccd331d61f0fe079a797886543f5f148810d5c11f8edd9bd8b8daac030e9dac87cc3304b04aca97e89b72dc4ccd6124b2085c76188236453fcaf2556d6857b13b06629d3311dbc03d208faafb198d818bcb3a31539438e23102ad0aae466d,0xcbab34c10abfc1de4fdfd9bf37b1fe0ee29f64cdc0f03848e20afff898777c239213334c94d518cda317ec956c933850202e89d3f685366b8ac6fa2568735ac2d03fbfb73fa4942fad511117b8104e8e20368cdaa23afd74a9d6c7ee156f0205d2a5538fbf385cbfa283cac6198),
(0x10b6ea8550f7a51cd2110f6e8543539409c4e5e168a9a4b922fdc9655f34ef2962d81636baf55851fc1d7fb529d547935c54735e6c3be38089be6847c5443bb689c202a5ac97d73f9c5325f8215f7eb886e8656c78304d819e500b60468fd4f5e61e22641aa9ad8e86edf9d0a119046f5,0xd435125ab89b0f63cb83376bd4bbbeab8386f72a9a96ea9f3ba7239f04ab0e5663b3ec9b2d919239cd0491f5d3ac0ec96de02820213ed3c0dddef837c232bf8e234daf77291ffec6366c0dcfe988eb9100db9c4117b544287fa4a18fb40ad11e584b7173b65123c8870ebc3fb1381886,0xa3476124f80a20a45c17c16745b2b0d994ad89ef2a859dbea9644b60d72770dc0426d12b0af09ad23edfe74bb591a117b0c41bac3dd40bef0da6c0ce4ab8462c752dd0b5fa68f2cefdd82de488c658e66d78f8e0e62e9cae3bb972f6ecc0998f03086cb1a9f7526cb72b8f4d2a1e9565),
(0x471a1ba11d6d755f999a92a524e36688bd8e95e3de39a5b78dd995b83a002d5f0d79367ed14dacb4c1797c41a6f44579dbc33ec4aa6ac2c5cbf3ff10e8e53ea94dcc09a5cff88ba6b683277399ab97b58e16b287d0be1b2ae39f5c5e21305a8e81325787a64795ffb34818df7db05f232d5,0x391f0a758f4105399534c8ef623b0b429290b642f8969cf4ed90769a43b49f00a6b23989e4a2c7b3f9cf94d14d906fdba6eb112536ccefa0996b398174fe2f586e4f6781ab17b1ce51e32b8373faed4d513d0b396cb6e069faf126eef2233bf417d3d55526bbdcd39232541de506ba0e3c4,0x1386a4904c714fea3c52d61a1931be757c05a2189b6191691d79f904d7ac41728b41f265e5805136ec17e61c0b9724d841b46a07a08e47454c697202116b85d2b0c3482e19b141dd35fbf8781bb00e9f0e45541f556d4592f8c444b8ace3206efdfca49d929720dd9029f7aa380c102ba71),
(0x4cb1090d27ddb039bd8dd96c6069c6f83d756b6c6811edde9be0509d558f70f026685de78981e7e8772f2926503439701029f813e0506755989763c78c84e51851f5069006922f62ca0a216e20e9f192ff9d2736dc692ba002b4ea567eb30be14999421cb8b7ee76235ca1a019035342696755,0x32144db39da9b8d299a1fcab9c34ff8204b793447f7372a7e18119ec082e89529e0860a6299864c3b6ad385b3b6d0825b4ea84f5eee50d0e2174823b682c587d6d5a1647e4847f487f34e6665c2450d887863d0ccea42e5bec4a94472897b37a30f0ff2351b83a5022704d07c1d0e0ba6422a1,0x32f5b3ed51fa1b54ef7b897db3a136e03398df2a0972bd504f7d2c1e294799abea1537449ab21be70633706ec8316bdaea1d830a4ac77690e978b3a5c576eee8ab83ff0fe12c0504f3a829c0aa7f6a1413285dff130db280751f2c820b10032e07c6ab5bdc98d672cdab00a474296a4f60deb),
(0x3f829b7ee50395efd0f9780dbfd798c592e53cf5c62ed8fc5915c2c24adac986dfce6dc3bddf940c82b30e13ba6b3f90cd62c17075c29592e25c60658d4afb342d24d1782e98be90204dc394fcbc91268c8bbf811274218b8b725252e1faa9fa2e53155ed526916a6342426333ac6dc8685d0fdf,0x1d952707f53d6b2be427b07cd7000fc4712cd36839a97d9019d396e25094907f4286aaf64da7a7af510f7990942ffda517c7feb36ba47ad483cf2492f4951f6773017cde0af03add3acac070cf29fd00adbaa5f9fad5317cdd12bc04cdf82600e1837ca3ba25199a2426d6c358ac0a8a7c9cbe63,0x1f0aa100b8bf1036fb9aa97061fcbd0ec536e5f19a419df5e6dfa59ae08ccf8529f4baed08f139a3bb38f74f3c8826fad7724e10958e42e1b858d2dd4be92d48975cc4229e9bdad615a78812fc99e432cf63f8d4661b14c7b79429bdbd4156c13ae65c28bb322fe6816224125535d7e84b6c946b),
(0x60666bab9cf6f04e916f1934c6a7ec582c16ca06817fcdc50fec22ad4f04951223a761e5b32ce3c4f9466e26fbde97ecf76f9ce3860e896e826bfce46821426eacbf90ad050ac1a53e35bddd41927ab4a66f67a034562250619f3e10bdde83d66a066904d3e94711eca75a689901f6de1fabf69f2535,0x24c88c72593ed32bc7549316bdf113eb59d53d47f62cfb9f9a7703de105caba3501e295dd27dc391fb849a0f4ecb65bfcadb8446122dd8573eb14e7c011e9dbbc891987ff454c1ec16d0304675799bc4219820cd9125b8bf69dbb5caf59e3e75395ca79978ea63ce717b7774359c25ca1c4bc353a6ec,0x34f0c91462891ca5ec5865bd1ba534ec501738c2710173035381f6d297eed1bf254e836ed9cb0c639c554a2bad5958ffeed46242d0c341685818ebdac20436107ed0e5a3f602405e64262efb2b8e19dec7dcfe800f9070a9900867d8f9fd944f64a86fa849a911e5dce169156783297f60d8cc128ee0),
(0xa8b33c6c52b024897e826c1c5ba5dd9a4d27e18b629fa818dbdd3caf4a4804dfbe64eb51f98e8e98b43b40c438c589deb103528e2a997081643cfae7290fed721cfdd72fbf45382a1fc4abe9d297e506cdf4681ee6834067c0a687fde12c443498e5fa2418729e478d16fc9e7bf4f018a28432bc2a803,0x6b292b104804d00693463fd4ce4bedc50ba109cc1d52e9fe2c02faf52abe35e5db99b3a634c87c4a39c03570743b5fb59d26c97b247b9ce216889042ef6b20b14772e9e6ced95ae33cbc1ef678a644d57a855f041802c8f7dbb9ff9054c161b47c6005e2ee1be282e201892b42f8906eaf4d177dd2e94,0x7a81f2e85a4d77b389ae4ecd438816b0d17bd7d7b87b32246fc64d6ea3303a61ff6b1018255a45f960ae5cbc63f61c2b8de2defa898c36fd5f09e84733197db91f67a0b974fea3f353454fd5a1397e0a80bb5bc224d5599ee4845d3472b88273a5e3113aa1ebf2431d4dc24af5bcc222e91e75f073396),
(0x3a91399a1b34e6af3bcb87485851354ef189386d43dd2d7ba1546e715ae9c0b12d39493215835dc14392121c1f35943d2fb407491b0a04eeebacab9ab22d36e2e6a8f51f77821459117bd67dcefa47feb1cb496652e368a6a72a191f2c6e54626521de9d3b0f85f8210e51601400dbc1e62d4b1e2e47a823,0x27d871b8ea0bf51cb97d76a8e98029f48293f272202e1e4bf803d1f2a59662a3b220a84e1186b3c2eebcc1132a442c045d18b06328599bf57b8a0d711536330a6cc179990df7f80297203977082e16d000a8044041bebb9679eaa6d69ca8a3a1018c446eb43b97f9f4d53aec40f2d1c32a9264fff99161c5,0x15af20cfe61e98d2448d68f05f3c155c83c5bebac95293921105edfad2ed1ef134add707a36dec0cc1e034ef21d79fed2c69c81e45b62635dfda96ad39d84a7b1eb99949f6165721a35fcc467a837a7fcb4fdc3ed238d2d8c3fa315fed5dc60bfe0061b6ed202765b117257cf314d58ec5fbdf36a0eb58c4),
(0xcf09015600f58789529d81226c33fba477761f7207f471758299168d79a5354a8da63bbc2212a5e5154e30c0cd4ee34d1264cbda648b61380ba7aecba0a443bb24f6e3499638698f40826b7f1a7a8256a2efec48b5ad6a4f60801fafdc2d56acb87f16bfd3916e3450470d15a4f391e9c04261253b6fb3b3a6633,0x8cac6addddec801f3ed4704e97892ed9ecb006fbeef1aff77826bc45d46350f13eddecf4216bbd5f6f02c0ba0ba13aeda21d753ae1c557fb0ca1e655cf57757215f85eb60265a803ebbc9728a37dbb058ababd50cd4de70bfc11f90cce8a1b7c9f9569380f949003f373ec514c72bea7e8ff4ccd05bb6aa562b51,0x9022c607ee3fad6c2b012c9e4f240751365040c3e3f5381e30e5f217c1cfdb3f8f42f6010dfb74479ca22ea505919f67a42434985307690ea82a766937e8136560e0a31bfd78c455f95fd1a91d7e738f234e62097ff66170448d7ea806c3ec572c368280bda04ac9237475c0029d43aac8d231700f8f48e79f133),
(0x805e334c29ac3b6b55ce35ac3b94b2c7a74765d248b723603c4dfb3e35a1b74aaad28c30fbc3d807a2d86275699c7b06fc0d310744acd38069d3894a0d3d2e98d831e99a31da19630ad2c38d363399f9114df7e5df706899a33f552488df8ff835b343b9329d4760b9b3c4ae42828b9f6d198f1fa7e01e625bddafda34ae55fb,0x14676c23afdbbd82c05181bbb9c448bb4873455e21c7b2e55da5b990d0c54f2b5ba84be7c1f6552d183e501a6e0c5a6c3a1aa93720d3a3bdbcbf60aff76f2d1913cf34ec47a11a5d8417f26e07b65e2085f5fd9265fbb7deb163c3ce1abcb1235db84052c0c055e3b04aca153e1b5c96f81d8d94e63ed8e2b6642100ec8ae328,0x61363945dec59c6fdb466a07785a60389a37be1b2fa3b0c2dc95c495f205045dfc8ad2e93ccf0b94703083c4061be3ec61c3931b2cc6280e2d170bb26266c51de5dc2ef5a1171a44896c1d420121fdb3fcaad76f970dba277d64c5571df5a6d97296be8adbfd738be122d5bf18abd290b248b68cc772f21071f868f8020ab932),
(0x141ec3ca50081ed032d2f2299ed6ae858b1810d595a5b46b7573b9012027f8da940640392d76123c32662a6ea72da6c87841914f43a396a6809647e4bb5336edb2fa8c0cd295b06321d8851c5e825b4f8ae65328ae527646f8da794eff5991c6c78aeb08b21381dea49d25edab47367b6504637ae8548e3301db8ccbe285b3b0023,0x110cc31a96b734d8663ed9a3d305d69f5b63088b82844dc529abcb31feb9d497be356a615dc9caee3f6ffd2e65ca00c85ab77719d7127d2e85f45c1801e134ab4217f83bfc7cfe72f2ee0d8f46b00663e9f9d674f8cececb078eddc4f39ea5fdbe3cffc8699af4537e4911875ca4905f7d653e7bd7e98b6c8a96c745ab36499e0a0,0x10ebec2557fbde545826b186584b9bc0464707326970be33349362f5b908c03a009df0aff1a0931fd8ee6dba23f2998b1f6d28c98569d231acbe0a52c83e0c2a5f4ad36af8cbee7f05b47c97af8ee6d6556e78bc3292ed5bc6fe66355cf52becb416d004a6874e4383b4b23f0b3f25353aa427e36b628376125b2369ab8b54c39b0),
(0xa0f61e528040f6819697914cf6b5742c58c086acad2da35bab9dc809013fc6d4a03201c96bb091e193315375396d3643c20c8a7a1d1cb53404b23f25da99b76d9484968d298eaa5d2a0d2300292b9bdcf546a5d42c6d0ed4968e089067f1a6f8fec620a198e0d1c5c43356af034dd751d5ea4b277d4f843d531251cddac0bc36b5b,0x496ac1a111c8417e7496b40fd60e8e0441c0f6c8dac231496739de6a06c3e5d152d197a05d64189bbbc4a507b17c1099f19b142c4cd5d52448d6c324acbddce0375dfee40f7625f0f95b5150da0d1da7b1d2dbd01ca3df25e34b707aa16a1d9859b775718d781b64414c5901cf3240eecb2192fc2a1e26e1a45c17d54913a2f2474,0x4778df82bcea698ccb5143f32a7a4b82cf7cb2f70dba308576fb11229bfe8c9c97b683ebe8724ac290d41f2a31e0b0ae779bb7cbbca8312cd393e4149f72fe03d475899703ed5f91ddbead7c6880fcbda015684e7ee6da48e36d37297553566aa2a636ecb01f3c297ce063c2d63975d3a9af91e06c263567f32080a4af9701b892a),
(0x17dcd9ee41c21cb18aa06bf7cfdb666ad4b764062a4cc2caac474489b661b2c8a44152adee379a784f061b5218a55957c679349377d5218722b1d29efcfe0cd986045710a7674ec8dc1c22516b9e81b9bbada1fe8ade2ef989dc40700e9d5d46fd23b4eb8bd5a7530e3b65bc2d16d327abd95a4ea6023d56dcd202fb5822c4e8d0cfecf18c8b,0x11c52a766af6cbc3f1c0a209ae30a79bfbe95506751acf57f4b6fbcbb6e1d1b5fb32fe7f6bde57b7455cb0162bba70b8d8ef05c40888e56afa67c927458b136cc5d99f71bfbf3a41cf856a1fd914b550fabb7fad05af9bd46e0cdc5200d60f530d74faefd599df8940de2be468c89e543dabd95f8ed4b480659dc975b15ad1062c61e6b5272d,0x1783178fbbf906be2f40510dfc31f8dcf6def36644a60d33c15974ae0421b36136805649f712fecdf3d9130116063ff990a38b017ab3fb2ff3f730e637e8ca425dc6d6b3ee84ebae8737e893be0a0a2cd8fa69c020d57ba5d973db25096a81ef3531cc74f8e1950c0de12ecb7cf2c74bf9931a5c813eb6936493062fa3fceef21365dc738516),
(0x62dc5e62c8d0b11e3ab7386b0422e5be182930c9217d9d2af5d35d92782d8156286bb3298d1a7ea17c31d67ef9f462cb72a4d774efdee4580598d41b3d92fc81cbedc228acb352b4ecaf780afa2086b50c18403913fb9a29c6908392e0c695fafc53c1864cc387ad4eeb1f0421382866c19d9e679a45978f4ade4d9d61c78360c773b5ea360933123,0x443cad1dc00b59e6bbcce6c770f95c7e5c2e87f7196a5720f071bd3610f010a67133f5f748f24f35fac5d071f1992ee6aa7c820ab8b11dde6057d510d2465ea77893ce0df47057133b2f5888f917336ab81b1cc620b8ef98d05ebd53b9e729b787bacfcef914ca127bd470c30df94e33e2dbf236446faa599c1c8850ecd2c2016c915707cecd7320e,0xcce089e1db82ebc9ae88b5d94c8e89de372ddf812b7556fc7e0af16cf21f7a3576bf802ddcab0d015120b8b942b21e888eca334595c91ae382a546972bb2075e7b574c7fea1c1e0903b6f9f5205a9002e2d5727deb2721633a77beb6446ee0e7dffb6e90de2f1d33aa2fb7fda8e833dae1b2effc9733253c1f11dc805c116557976a01889fa36030),
(0x1160bc975d4caf22505234eacfba22626a3f3d935ae314a08d362772bf1fffbc251aee7e4dcda84262d4c2b451eff55dc326f9df8e2a2e2378fbdd48c9d2d662d0d8cb2127326d1ead79a00bd204c7e525d62fd00354a8486b980b8cc428d8da1182172e0025898bc577227ee9a20dc6bf987c74627ac137bea4fa41c9d62ae9ade82698e0873307779,0x516743b0b0df784f8dfd113b0e5a607c443a7a29c9292365a228bcaac54271125a9a1b97d42440275779a8833eb3187b5fdc0352c168841ab5fc0cc05caa9f6bd412b0ed4bbeb0024bdda76b4dd8e13388eccac499970b3b99cb51b3767b3b5b3b4c2d34f11f95acea321b90b3072cd28fe18e6c1946e8c598f172dac7b23cc151f73a871159e72611,0xe0de0f6bb6f13b142680a13ed645acf9203a2e0d609b94eb5d31626ed7ad0c7a2cb8b791019d50007709f3400d727ea241916cf33d2819f2a10209433945afc5745d49f19e31b0c8840565bd46cd22d90035665f9fd45347a9f8950a37456a8ccedb10be4c2d563b1f17974534e1363965b3bbf35debfa6cd2f7bfd4ff9de2857f746bf94f751021e6),
(0x79a528238d18c9f0323f726bae16f0b0e7baaf077c359063dc7b142339dffe2503bc8574209f99d0b3d152ee3d8fb5905610d51ce32742f84ee30cfd84c3dcb3b5ed8de80d92c248e5f924f8913272a38e731306ca549484e90d915dc31f746c256d3df55932d89dd5fb8bd92151dcb2af9005e8ecb71fcd2970ff1524edb08ab280388c385c2f0a69d,0x0,0x36661d2e3c180ead60a62f0993c6aed2c95d099c81825f47859e74d92d3cc9c18e8be20cca5c4d4b13b2337c52210931b159bf4b2652723bf8691192427ce17b8b5110faa2c40a85fce18685b919275adb93f2df1c991be288df61f369701ef8c4f940add7d59071a6fc2681945265dca109b6aaebea293dcfaae4e436242b33901a9e0c12900e74224),
(0xe4b4fa12cf69640320192a59b469c4587c246d714feb9524f0d02ca8175757655599a0b5ef6a9646c930fed86dd19bb70eb9f7e6d8898ed7c7dd5d1f6328f0025e01ed815d342ca57883531334bbe899ed585f917dfa57d9498f5ee80c407ff9944357f2195d503136cfd71370827cc55db102f8cf6443ef576e630eb4656d0a45048c3283514ab0c8d16352fe37,0x8c2c6d2ca92951010688487b9f8a394a8bcda4363975cbf62143402ab5376e9d045cd4b1b2d9432eda9d15ec2fa84308b1da5fd4ff40ae02e5b45c0f96256ef310a564fd1c6b97f10195de3ebbae3073d545fe4555aaf3b3d68977f6efa4e697de8c79b72aaad0e76f7931babfcbb5fbff78ec3e1a66302a11c7eef555c5ded26bed7681a541c44c2fb3b86bb56a,0xb45de746934e24da11c79c2296ef24a3dc1df96a8ff8fdecd5c04531d6d7725e4a2c3ff69f5abee9ef788d2833d257833ca172f1fcee40e65de973c306e92140374c199e1a97d02a6fb30142b7928e61ebd849e84958c895df5f3c4e65763b528d632a928308646343b081fca4b73c6e9f8f07a5c7fd46949b89b44d0ec85a4c9f0433b6a944125b03bb08f7a113),
(0x4b0b620e2c0e94d1068841e56f32b46d08bbf3e92e394cf01f044ea727a8a8ad401668bbb28ef94f3a04139f0408c71810d50557bf0d22decd94a28e4c896ec0c6d8a1ee72951e9550094089148112da8622ae3428289d08d80eeb8f11a3687dd2a5ecd2cdb5ecdec11793cf9d4117b0569dc4953756836ff21b363781b0e6555d0d14f4fb0d7841e96fe92789b70d,0x0,0x11898e4334019c6d8bab3f55abd3b08d91d0384aeee15dbd9427acd7dc9e3e0899fad6f9ddab672a62f91742bcacc74f97724d98400add45c84d35ec48aff5cf240938e4dd82650d0a0c0b1c31d0954b9396cadbf2c2b9d427cff5ad8db2994657c68b1e78231ac78240f28049dbb4b752d2b32b1216c0f5780676c2ecd627b31cceaae11211a3139ca183b715e1e5),
(0x129dd34ac08a60d5cf61a1c72be4195d990a4734194525f727a7a29b95fbfd7b742825f0eb95c944692fe3ef6c17260a7f01c9a3f04938f680f049c1ff44317f172c409300a270bdd115c377553d9585f32bae35ba3ac2e5b33cda94ad92a2c08fc2e97d402437e4e12c68564ccb035285004ab06a75abe92aa2efbba504961993409a06f935bf6c64af52425d59dc030eb77,0x0,0xe623865056640d0a509a83027878683a348d4f13200ef5ec2edaa55fa519925279da63d50ffc1f9119212519109eef45d5e12e7214ff4d259bfbb025e53f3d4dd6f903f87e23a7e8a801123b15ddbed7330ce4830afddaf6145d181ffe4ed65e9a6b4c139f54a547fa2d0cbceccdb8c7e43d86d54b7c518b75e6fb25be65a4768b40a0762148531cf9467530ab93ce9f267f),
(0x16f1948473954ae1e1eaa242985ec926f379c3cafc58d18f3f56408e61f3a4e1a322eeea9048052198e6ee9975a5f3791591330354462dfd04dea3d6dfda8a44528e20c16bdb32945fec49a23cf3265b833d21a7b43c8cb923376093475fc0327fa4492962d6d5bc36d33d460df2cd91f1ecc315ba490e4e96f62269b5ad8883cbcc2bc36ada3487b38584058903bc76800309789,0x0,0x1035155ef43905d84ad33dbf2a4f62a0fe68886b0e27cac724f544e6351145352d736b6812c8bffcf3a5cf984b75b99f12c92b67e8e269b14c62bb3224ade95dcd8668d8493b35d9f1a2fd2cab07dc3e0932cce9824ec98bcaec7471238c2b8a4e7db5bc82376979cdbfbb73f9d2d4c247372954a743b742743be2d4d1f315abddff5804193790f4a40c72faf9900bc6094aad8c8),
(0x1865c4a36392f8e80f75989ece1cee5076b28ef32b98f618c656e90a62318f0624daea3728160a8f34cc89a829ab2156a2b030cc88d260278114266c276eca586687017e294f032e3045bdbc522de148723d0d9b53cc37c53d7d5c3ac326cb0e516b719a93529e84974429062ad27e30206ccdc2c0d87ec3e1e1b52b499c8a55a93a5845d2495c50110083d7652b90ab47f6efde597c8459fc721,0x1719602384f18792c0358d68750e133827a19164c701cf8ec42f48e75031d59a2c5fa21f2bae50094c7f4cefa5eba61798954c49728664648936be7cc0bb8ed8d21a4e50796e6aa65ff6aee4e629ced1f221ba6579fcb7c4ea88a161b377e77f9ffb0b4fec1a80c8747728f880fe145a0d3fae0d6ce35abba6122a033df97fb6eac6274f868864b89811eeca5a5cf1f50d6c1a08d7db99e87e85c,0x4a1cfcb88614822c1b4626b402638c6d19c80a657c01934d2d661cd3fa4d0271a51ceb743c4be905db12393bad7cec64e5116934de46e5c1208d29c37fd56536741de7de067cd8c9b8b504a4774b2ffa0c0880f27cf5972cc76aaae3b4b5727e2b16e6d487c195c670a3510f5a324d2762620f0da295deacefad6b47f7ddcefed42f0364112df8f2218238b9c2e4459051adbf06d7bc05875a45),
(0x288d26559200c8b5b5b1f52bf395161abd49c8992cf6bd0a2da97456c2355f38b641dc4aad20a28d0641f6cd0141efe97f67d91bf569aad1a90afddcc38aa551ee6964fb31a8d3c9453beadc8297e73b9c166255012c3c0ed5b3c8479187cf300c4e27586fdba5d8ae6af4ded07be61b0b4011a4a729b076dabf3165e7e27218a71278276a0fac31884e836a77bee95da57d929389a6b44b7e739e45,0xee17891cc93618926369ab26c1bd0a4ccb606d7c2343b1b4e7de903427ee03fd1ada7148ff7754e381ee0f4e3dcf4eee5c5e420fa00112cf4190fc26956ef00fb03376f70d018ea558bb40f94092277ba4eb372c14a7a2a7274850c0abacf6c53d37c7fbb69083a5000afb18eb6a63dc6943eab1cc789826f90a20ce6845ae80daa5eafdbc20ff3a14734474f0b5232200d5317016db879178192e5,0xab21b4294f2e154b6ce308641a4f2e24f93d685a12f79f5f54535c068a50d979e070f17c306442aa8171cfceedd9b74c6a5f7719361f5abad0fffe8a2fc34b802a66ca3a413d0eeeb8f752e0f34f989263fe68e51ed20a3f7d23f552bf6a571e570446e2e687d686db433bdc8e402732dfc862eb2327b89c25c84a1bc3af792d6b1d633ceb84b2a772dbd3c4bf4790cda1dbe194f8bd5fbe8573dc9),
(0x73171a1c3c3059a4377ce1648d81d08c43d9b8633bad06e533383f3f7b909a1064c54bc7b0fbef575f12970434e1b37722a82c1f69b3b5deab54421edeb92ed35834ffa92c20b793eb8eddc17664401a14e509fff30ff9a33574e4df0491cf54a7dfd54ba90c07fb90cbac548b608f96110ecb327e2aa2aa357800f0160f36758030d37dfef5af65e6708493d522e0c0e195a035da8d75ef38527b5e1cf5,0x562a399786ea9bbf5140ffb6ec13e1de24a9146bf060347add03199d587643852b599083971191ca2d73a6aeca09c31a83ec050544a780b1c583855caa427b7a9c03b7e778383f58bc33ed3453f55fad29a735bfb00a84aac880845c0f8125ff22006de549be4af6181820808bfdeda24df3513516540a7dba7906d84bca8414717b75f301812c93eb2501559430e3749e40bac6e844325b713d4816004f,0x57f3d55d7b9e52bc0b4927924a7a125917e46ca6766aa1bcbe49ad5989eda3efafd915b682b6daecb07b7ca6d6c3de05c1ae37d59316d1f2e2e4471564b4a9273275c9546bd744fff679fdfc078816f8118c3a45fc2a6ba7e7bcd15f1b8b3212c2edee87cee37a3588312662683b263c6d98ff3f762c2d23889ae27c7a9360c0a23ba9837c771c31e34b048e9ef9c4e17280012ea3074ea4b1d76a0e409d),
(0xb5f5c7d984e1f689645ccc91e1f5fb56004816219a1239187cf8fc27a6a6e4a5ee65a89160e0ed83e26dcc61436d09792868419184bb5e639f6c39685a51f8ebdb971c8570c4de18b8714c57fa3663dc6b5d5772d9f94eaf3355ce3de3d37a1083ebe6099c1b3fe2d7c3b60bdfe76b29cb28601699406b64daa534eaeaff9917a1fdf398ebb42b9f4b6b3df2a7e236051a58228d47c073bf0bfd6d2afd850bb60ed,0xa70068fd130054d6718bee99301773d48b9cfbb6a5bf5ae36e24f84498e20f6dbd97b48a83c75da1daa98629970567d497e1b0a22170e8f20608962940c1d20274d5a8ff9f8a44bf36f849f2686e0d652a3dd7bdc2e12d4daa70d1c9f098afce616cfc988fb3bc9aba3b0d8e396df448d3eb20fb577472cf918e07ad063a0a757374e2013d77e7c1281618ed73ffcc7fdd5ca37ed6f050d22ab12f03fbd8ea7faaa,0x90258a68b72a032b977a8837ea39614f87a3348b4177af3bb7f33cd2949d2b8587247d5e74595e02288b623f2f731ce371f6ca89ceabb4ae3ab337624c7a4545c5ae83ca5113cd21db6a8d0018515b55071622f1f9a289f68737015873bd2f72864fe089eb8745e140af42ac946681d917e3578fdc4e89468ef85da6484b1a5f5cc538e15a11d8f383d42292d53c35172d09bfd302a368c7ede09c73729489ebcdb),
(0x1b53831d4896b7382e1477b0c08122d8b056d362d7d550970f749c4e2c64fc427347404aa51e876b5857213b735235f633f37828cc80eb72d2070eb70de06373dba03786822970a29262f3c90e517f0b3018056e05505e772e5663ed5516ffdb1c02706be6431d711821202e5e429667ea3eb0828a2940ca15a21bad98624fb8766aff61d07c5a24c5dab9798cf4ea7ca5a08089e136381662112a40a78184ebc4a2c4a1,0xc04b7aca4e74a3f4f5fd7f4d227d86f40a2c5250b0d12fad131dfa87e92b0212d1be6ffa04cfe105a9b2bc292a84fe5e5937d3ed318e5c6c434b1e369a80f70587ab76c4cff1f6ae459bc61be7ad66210d481fce771aaf9764f683748209ceeb7f19822f9b351ecb27076aa938e2bd3559087e8cf45b4f01c8a6df2bb4c4fe614d01b0aa4ad8d878b80a01b74f140fe1c99793f900f2494b0aa06e621b324426507dd03,0x124bea78dff77f822b0299db02b63a8020f8efe15496608048011d60c8c125a118067f31d3bef5fb837d9fbae832a22cfd51097e9ac04870538b90270ca854dd75213db7911328b1c9c0b1586be260165c903ee2f629c245cb46dddcfd7e5ef5e4d9ce52e8e5ca11d54bc8819b2e2022a798ab933803c025e6ced077ff2d1089f8cdb528a7bb912880edc8675c5d8366346bc8e1865e88e92208ca58185ff583666bb4bf),
(0x34157cb7a08ac3d7a45422e173ea225ae29a7d873541244aec0552ab3fbdba8ee7989e1a4617e03c29b091e7401d81b9f3a4ddd64348f8c42930539c0702df8ea36bafd4efb6dc1edce37a8806ba751562fac8e07e142c76d4de38a127848a06d4f7e814c7183c229c1ea28f6d98a93c1e72fbb28a07004c904e0b3eb91f0abdbafaef112b67905dc595681b7113697d3c65795dd0e762cc0dc34203222198545c50a8d10ef,0x0,0x475a14235b5a5619f40027acd6830fc9ab71f0af153a5f3e365bc0ed924491f478db9a0046efb6d4234beb88f94cb44f68cc60158784736d808c6336eb9f1cb749a7051569172610b66e66b58b6939b712a67791fece21f2fe72bb233e26dbbb021b8721a8fc904900053ba72602ebbaca0e323b37d1ecb0d10b4e04ad36c137ca56a7f90af435ecf826caf47805582d3bba6e783497731d287a9b4d52ee52159d339badfd),
(0x9fe3763c33f5fbf39b95c893d9b66036c0620219709b59497f4ad727744c8f137135a258e7ec8b7cb07ae9e5c5f2949cb6d1bc801fcda2ab2df13aaa9a05f207ffec3465cd6178fb3e56d1c653a7a42d07399d66369cc511b4aaadaad90e6ed5a7c2a16d0efcde40b8451463d4c1fd6a4576543aba8e129fe61e8f55d6fd5e3e147ba996a9c581a5c78228f9cd8ec26f53671d7c412071abeedbd30940b3f5ac34e9379cd4bbc3,0x6a7e54f04079a6cf77c9597dcb610e6bb8ccaa2a8d76a34e372f0bdb8799ee029c6f2332c14c22336d52f436eb7ac1ad5b5428f815958e75a5a05c8a5ec4eb53d593918883c2c257c6fc7a4a5e800018894ceea207d8526e78f256a75dfa0cba5c0198080b268e946bc89d5914a0bf4da661f394e7d35e91aadaa9c8d1394a39192f0e89661059c37764dd4e171d12e80abb4334954767c58a7f7118508805b262579dc481573b,0x50f2e8e22495400dff92bff9f4802562c6af4d0104357661fabbb6d8c50b946d9188e9bbf3bcc99f93ac22b21674292a34c49b42dc94ed3f67a696e79acbee79e79885b2bc260d156bcaa82ac2a886ef5fd87e2b077a6298c34aef04024910eb87c101e76984c153ca16b313a3caea1971b9f3a2460b519f5c5475c143fe7e30fec925a6356cb4db5927e65bfcc076fc6e58b7e5175d18c7bdc859173433011c58368ba06e2dce),
(0xab9d1e79e22d77eb9af0a687615f96090441b20cda335db7b9168e2aa2fde4597834f73eb8fe8e3f57540d68d594bcaeace1e1f8ed22b1270791b95df8cd7da5c21ac0c57c8f2ce07b0b23ac84ee21612c8f41073ce1c729885e11f30991b22b1fcfbb346c293f5ddb0fe932af75b39b7bfebf3f6dae4bd6424a38d0ea9005a8070544ec06253560f05bc4f46775f0db0260c9273c2300ae596a78ef0d9336be50daa4255536850fc3,0xb29846189fd9018dba71ff8852c9fbafa5dcafcffff8b5c4d25a3a09466e117aded1bed034f0445fcb8bbfb75d04700817e752fc2e5d636590c0a28b7e23c0d16ae28ae5329dc9bed354519b84ea88ebe36398739ec48c547bc6917110758df4abd6d4a0d8720b87457cc9e0da4dea57a0697fa09d00b3dac99bac41ba08ce57e8275fe70bb7b958b82681a2a52855b59345941119fb52cedfb91d78e4cca5503e38f265c69bb6cfd,0x471bdd12d833f2dabe13232e3e2e43c528e1998ec09cfecef4057bfa71061fbebbf26bcb6a5c91e4173d260355e1ba8a7cd78172e42159bb64b8485f626dac328803c2fae5cb34f6f6ca9d5990098f5ed1eb050569b8e278c770088b6f3a388aa9cb639e4ad3814ca94e57a2c0ee75ced593627438b09e630e3df1978e0673949a1adb910e347c716084ef72b85bdecf92e780f5386601d031800386a2a9865c3410bbe67fc5f1ae4a),
(0xd68466185ab8d5e681acd02939b77b8b45521e9010c03525a75c31b54bbd5d6fd642350e673e31cf2d2910c30af9ebda581a5a77286b5d70c97627b57700dd0f32a170f6dbb2f81899cdec97a629a9b977b3114912530fcba6683207fa80a79767fd10892ca0cf7064c9d0a6b062c2301ba75878cd49c8f4f1ad0d87a8d0333b05977da69c351e4322ef82ad580cdaffd267b0a1a7c0361ce75ab42316254c21a16c3c6e4e2a6f3ffbb,0x9b3ade6f0b4cf35231a433be6dbe7f84d29070fc9e924334970a875ae7ec453b00123c324c0af58eeafce6f974489ce8c023ec5710ea71a1716a02a7638b13d1c9319919651eca89c0d13169cd415eea68f507d5c27df9bf23bfbb708405fc6e94eebcfac7d7b584abd572387a5a670e5e6f7633dfd9bccf18338dba40e1145e3d223e03eae4f9a70e633de87ba66d1387cb3041b67acb2391d6d8334d5bdb109c48e7a1108bf2a1f9b,0x35fd733af6f9dfdd919850fbc14b5e2f8a6b3c68db5b35261f8a0dc6d3407109216c731a3cd7cdd7a3e4851ab22cd0d9745f998e33ba1882948dca78bf6a6c110bad3fdcf81e530443bedcf6b74bc472b04cb79a350482799c19b328a8046b7951802d8056698f6567e7ac89bec88278e9ec19078715ee70441777078480a2a934ce3a2c56cb52e5c5b12c89e95fc85a674d2d0169f081a5528ae1d2ecd6c8e7f743d83004b00b70937),
(0xe96c7157e037c040a27a9b41dbddb75ebb9e2b61a33a25d4c8ec41d6d63a3dfc01946adb7c379d12ff93ff4d3ba192b3c67e2d1048eb53dd0a37a195654de08ad987cb7b9d6fee1644dc22c1c3beb5bee04fc97f13144f49f5d68c7828359f0097a5f01dc2dd9c4666e805393423bc076e738a50e951893d99bf8d8531ef3df35d4fd9478864274a4b1d0042a1e69a5f648f620852fff11258634ff74ffb7cc81955d91f83070842cb5747,0x807c4d91af1ac3e71ab8ac95d7ec9f826eb208e2a606db8a672d1f7715a9425e707720d421e6da403a297e9fae09ece3ffebcd07776462c6f05b1f8adcd1626ffecfee34db4e6a9452ae78ecee8479b9b56dd06e8f5ac7675c42fd82776d253f2ecea758502fe9012f24d05d33d541e6ed285e47b45df63d8e754af3164189e8469d2f3d35b7abcf353d4e6320112cb0112016c693a38dedf16a69769d1d5bafda5520e6b42d86e2b4249b,0x327b91a21ce32f8f7cd8eb732c6c81a33934289dd176ef3b61cae1bc23268a195e0abceffc57fdb7f6ddbbdc12861760ad3d27cc2bf55375e4a4c4e6a90136b294e090570b0497ef5a509d8c5704c76b9a91b577417551b9e1dc986840d9c00e6967b9570cf866818068671b79760f13c942b1cd6cc596f6405c1734f8d232bfde141d81baa4b94169c396deae8928e8a241a14ced1cbc7237379b1f63c878bee01c2704f40721ab1aa808),
(0x53e1477c70e25a26799a91b2511d9cdfd7f011f783c2ec5d775726d716a3e088e55ba241da9b5c004a25626cf952da138f7f9737fdad01088edd099fe0c6efe38c1b1de0c38d7ea22238d3e38805de7d211bb8be18023ce07dcb14e027b5bbbf1dfb8dc9a07d0dd1c6397b7a275ce4193e57434093a6fe4a829bdd546a8f087700be7ae3c848606f9605b9e03497941980453a500181bcc5c299b0d4ce6551c73c872b794aef308a3eb5460e75a44f145,0x42db6e5719a77394dcef8f9911e095605b87a2efac02baaeb1e9e5e9dac97c861539a11a26e0c164ed750e0e67533bdeeb7fe0bcf261c6daa663153aa82d1db180776d7ed13dcaf6f2e33722f61fa6c8fdcd4c58aaee533e1d1603bd4e898ba219c31dd3b022899c77c352f71c1fa51eeab0314a7894db2e6f87074159960bb19e6ce566543fd8e4f79428dc573a6d7b0bbf434a23b0423a288306a596e7d3a0f88ae88375cf94ffb32533eb8dd039980,0x103a86dcf7aa95923f3d305a45a414d290958480a58d59e50d20051bc6f60dc325296d838f4a4b705c204191e8644b9f939574bcee6e1c6c231568d555bdf7f5fb0a0c67accd8d245783f8a0c9201818ad22f972c21a4f02c13fb54849a2c5569e1081077fa6cfb6332d6df95b84640831b15656e47dab7033cdc1bfabaf975c3e9d4fe5003f1f34a981f49b73559db62d9ee29329cb1417d7e87862f53a342701205c277b5b8563de2b3f369e4ac1d0b),
(0xb94bc573d03ba853755d553fc77215e007073ec6cd7a1f227a51cd42cf2b5169dd7cedcf298c57928f4b5e730dcb13462a2978e2d7a84be3110dc5933230e98d5c2879105cdeee9362c7de9148ab9d3078bb670b2cbf04ed7cf9979edd5238962bcf94fd1faab59b6f3a8288e2c3a4344b37e8a81f88a42414e325c847637fe6fbc637b9e457aa9b7c6e66bd495dd90efac0299a771e2cc757f72ed0c2409e5f1c4246df3dbe336db884170c10f81b9a077aac261,0x3f0b248ff97321b97925a6ced14070d74db13e7aa51a3de279de6211e96c35502976d0dd4f500d4a34c356f4aac23543167202065b737b0573bd4ae6d123eddb4a5c052b7487d7c6e77d491ea362cbdd50cd3c5550b1b5b13edcb8150a65ffe978ee64aba07734a721193ee295c15993065ea8beba227a14d07350f71eb5566a3519b40c537608c1415be5ac5cc03d82bbf88c45b0980a4007d5004cef43d6f7e2bb4f353b5038fdfff9f3031eeb0a492f8ccb86b,0xb680247602fc6d3f66c11d6c97532810c2f98550646d9ebdf49a77139edacddeb7122472d50260f06d4ce7d78744e99d69325ec19b3d101dd7ecbc1a6de1e32e1331a7986bd43b86c34d958f07aabdfffaff3707b30d70854ed98afbfc3b960be77fd3f7ef41c6fe4b6ae86990aea7bcfd8bb3bddb3557074236260173dcda68b09d5e450a58822268d75148b00e5051dcc88d3651868bf25dce9785810c6ba3440834b7b19a8ad5709211de047cfacca3867eab4),
(0x41ddef302b0534d5aab82d4dabe58dc6a27f9350ab0a6911417b13f6bfa465f0a1bb6888a3c4e32118efca92e5e72fd9f0fcbdf8a2a8d2f9b70fe53b52d763053fc26308d1033ece641d0c1da4d500e03aea9da0f8e7e6c06b6cba294e9d268e7561a600bd45d55192bbe2243ecc4d1a0fdfd1ccb6a4db8d8b4d697b79da60d82f30d6ca59c9d9036261937b31c0232a46872470acbb17b5a64bef4aa5af056f51597a007817352031a53e463f2f804a727884219ab,0x210570e23cdc779d7cc74f48ed1dc8cd11be31a2ccd3175d76ef6307135e1b612f95c81169afb8a38769e1412406ed25e8c90dcd2aef1709da00a009e3f581dc99d2f9f7d3ac1022e320416943e7bfa02b0ce43d3702a0776ac1f1d4b84beaf39819bcb4a268ec8e7ba8b36726e70b4f4b2d80bfcb3c9e67fc4652e5e1d2bec78cc160f92fdd3885f94e997dc917194cf2d77a2f71401bc64cb99feb15670e0d7522a7b2d3433bc8a1f22473d0b096e2f552cc875f5,0x109beac889d3c2e01cd6ddc4fba638cd33c24438bc3cfe897abcaf9134698fb61326f03db5ebf5c214ef98d2a16221c04e0b8ea6ae85bd064626929a47aac2fe08925fd8b5ad6219c2604446df68b1e563fb52777d5383ae5f5e7c663f105db02ef5c9b1f586d96c656557e55b9b9379b54454cf3cdcbea6180bb1efb4e800d260ee2b5ffdf5d0471b406ad83796093b583deb0b4216612c4ebb1101d3a991a163fabc5a89c0965abda89f6429effd177b5c7371c8e),
(0xa97c1aa3242e8351ac6b2e386c48aa4565a8ff76b1c08756e20afba06ae2bbbb4414bb8c99d092046dcba232e9b916898ddf432d8a41a2f083ba93731c1b4edfe56e05f6d35b9707b02c9b29361f036339b1ab6e50802cea4edb32ed4401938cbb1e16b224eb17561e3cafd097c2968bac296b36f750ded975286096c65e14bf17788c9f4f3e68c8d0496fd41b0e94475c02ec463d16192165aba1bbc9060959ee111e2359976d2e89a553bbdb882e0b4b3d94e9df7aee05,0x569212db32013896a17393acdbe9a081458cb2081583b7b092c32737768f004f032e237d45491f979dfa83d24c63a258b66f5d61b74fd98f5930cb3cb45767cea6011982e61e31abe88f2cc38efbab58c4e0618449ddced914374ac86401a94288ba1a24c2cd414e31aaf37fe2e32f05cc8c57be8223c31d9d4e423b4818b1f05fbbe238abfaa5d7a88280753bb2207fd5dfe55e4e5383c748e6bff733c99b9629a211d27594c209b0df17a093d153b3915e3840c85f2aa4,0x88ab54feacfa1fc00115b8dae0cfd6deddc0ddb17b65906a92def66e36765c022a7a760afc0467c8e8fc38321938fcbf9a549abfb42254cf06bf19bf901b4492aea23a4c1fce7ee48bb45f09025ba05ff9690b4b2962fff43e432bc71ed9c6221af36e7da4c27fccca5a6e5f3b668b92ee6ac2b5a834e68ce61c429f3126cf145f29ae79856db1cdde51473602b82676ecc0f350487d9ddeb0f589594f2adb7f184b762ca3509cf24197ee4bdac3a8edd6d86cbd615c8900),
(0xee5685756ae168aada76b8ff58462f7196f5a73ee9f6be522ddf71d9964ed7ff57bd27bdb84d4d563a665c1798ac47b16f81f6780a6c4d22393e5f59df8666eadaa2b8631938cc62cfbeba31f41b9cc38921d91321343f297ee43f9d8a06b97ec69ede036f49a4f55cbd1c232c13383deec9a16a25d42efceb04ae2444d224920298b0caf8a547a33c0934c836a0a1ecca7b2f0a299ae728e94ab90d9470ae7d33c6efeceb5706a8b4f76b4662e05ac6b1443b5544ea05922d,0x35d51fc86175aba7f41aca28732ea000caebea291fe7c7dc8cc16393f1ecdf4516d2a515a6d76926ba8a763698b10501392a996da621304498c4ee593c4e2fa6dea5e96d87e192ef34de70ae72b52a86f1910813a6ee19f4fc9df4fa303cb87d9259d309c117faec951c19c5c60e41170ffaeb770cfe1cf6d70da4176b8c75a68607acae3cb434fe947f6f2b621bce72191e3af86c2b5a3e54d4e357bc195cbcffaa4cf114ee3d5ad57c11f130a648610f26510bf20dc26d5f,0x2c5d4f15e1a93948ca83ca8e39350986bd7e6b05e75871c153e3ea29308f0d9cd3257c4c537302f20e227a20e76c9fd822fac2a435e312788f635633a8d3abcf24e61b6434406145e5595f293f3f3e6ba4d8c8871e065c9658b7885a3dae056cfb3f00e8e84f05fcfd1924e343bba44887d6c9cdbc96204c514da62cdb627fe46427e13e3fd91d63c750c18b919156976a0357595660db9162fe76cc981023f99ea695a9e0faed11967088261f99034c11a8748d1ecf3fc230),
(0x3b95a15d5ab85a2ab69dae3fd6118bdc65bd69cfba7daf948b77dc766593b5ffd5ef49ef6e1353558e999705e62b11ec5be07d9e029b13488e4f97d677e199bab6a8ae18c64e3318b3efae8c7d06e730e2487644c84d0fca5fb90fe75f044affc7c91ddcecaff3bbb97d14211cae1699237151abc055c996d37bde20746024b96e90b8c60995f3f48bc41c13d99ded3e5f75276d0b904b3a2a34ed2d90ae8b7bf5bba535787301b49d50e4531eb8338af16911e9e83c15c153f,0x3989352f6a877c4d185b73028ed035da2f88191ee341f600f4a5d10e015e3ded7f59747b8d7cfcbeb3a4b6e139d5bc5915e961b6dab55485b3c43066076c9ed673e6db53dbe3882f43e11d4a12204be8438c21b32ac4330aa44220b5660c9df88629e15006ad6a25e626220e2a75286516f422f28d1fb62a5553720730c845677007a7fbda5851201a53426465f73456c1cae55c802e177034aaa43dc073c1bac24a56006765830ff792d19172ae36b6e812780e4b6ad1ab581,0x143ce4a47ea87e14d2e4187ec8cd8dbc0f396f1f89c1de957054cfed55ff59f98332fa32f7cf6492b2022e49ec38d27914584d64aeb7fd656726f1a7266df2d052d166c09939f62835bd61fc5cf4233ecadb6cb4779f38af4a81c3f53d412885f094c4bd3d03d18a385aa6c55469193dd8e708962c5b94dd131cf9dd839d1075df6fc2f5e981ffeb88eaf53fa4795dd56fd2742f4e038b2c6a9d90d588ff699844f471b0670d903544c062a6f5b4492f4c81810ae7a512f1e8c),
(0x17019735192df2c618fef7e29ffcea5db719497a6176280169119040728bdfe682755efe9495727350cd6e5afe11f7e5c5d9195bf33a23a0c74063f55d94f9543a2137aad6d5d47f724551a7ecb0be3fc579178f56a93eea174a99515707063d6836f29b5bb611dabc78f0eb171b475e63b8b7ba6ba01fa941e1d3a5d67d54e14cf70311e7e1e5ebc80960f4f81c0e360f1c2581b61be5b88f8d8220333906c0cb8b3187d9d7e3517efbaba598e4404f3427aae5158da580f165b8c81ca011d88fb,0xfab27d616189c923eba7b043e9a9840322b88c299ab99b89e30ef52c45ef345f2fdfdcac1ef15510dd1e5e9b008845c0089b1c739cb850c8bde69754deb3d9b426a1286167c352603fa61b9f26b63cf586e83057113c36d409793eba91bbd9999fd24fe023df16e4db04e1ad3288e1b48e4405e0f692e8336c41f74d1a478b71869659386a58008761c9b52c333331203e470100db3b7e9749126ea9e17a8b26b3ad66c5571f7330499bbdfccd9cd49e9a43cee6c5efb3ef9b44e61c4466b3dc3f,0xac5ab8e3afaaf8cfb66b59fb6dc557ac4adbb0e12fcaf7afa210c443721ebfe4a49f8c9792506ad71d853516db4bbc0a09e1048464f69e13f72c0a87c3652ce8c1aa9696445aa20f10db4c9e757dadc1c6674a651af8e4ea8cf1a77867d0012d20f0e7998706321018319e0ea1441fc333fb3b854ee0a03dd916507f2a2203d2e9d7f4cb9d3db8a9a4e25537f3594d927099fd5d7ce5c4fe469360c32484794c9ad18c1ffa8a18528c5d553365743791ebfe4bd7a5999d32e007dc3230429119f6),
(0x49107f6c271f0a56738d37ed819539e938c70ba696a9ae517738e1682d908c4cf3a9bfa7bd501112c8403c6a147b1713c6f52bdd7bde87fc25953eefc597d02889d76f6358cc3f773ea652fb810f64c91473cde9e4b4286ee194af9d12d4c3b63caf187ea0271a738000a9d751116742627d45e140dff85f05640ed25127a6d91f036c5151b99d665c1c4071fbb5b987775a24cddf168dc2dd4d3b525003a117e9a9eaba8cb4dab8683c8f61ff251f384d49ee3faed6f7442ae87b5057f6082faf6c60bb1b7a0a647b,0x266afc5f2b340471d2ea15643f765f162448183d9282ae4d6e89af99b586cf140aa0fafbbc73b8464e24ff2d89cbb7ee168600b49bdee6a64d30fcb4c92071562883ff650c87807b9af3f69e60bda67499227eed86e2ab730abc51a9743d55a7b79d42e01f1a5044be71ae8186ec8ec8618ae94f9f1258c39a184e4ae4fc96c6fb1a9ed7b8daa67328df69caf08e20a3b3dc189fbbdca5f5a5607751eb870c7643e36b1b77983669c326a75658b3b5c00f07c96ae07703b593c1a2a99b9aa5d0905544a188c4fc3bd4,0x1daa480698c183160c3795d2dbf60b01d9310d82ecd2dc72ecd22a7843296f1b3d796ee23bdf9e691cec580a0076b75570137fe8ae5e5a5181044777c8a8ab1426920e8df00454d8da05f65267b15798a123ee24f9fa44b1d39835a16a495281da11b144e7e2b9e520986dae476b44e82d87df87a0813b701dc7cd7cd6b25fe7e581cf5005d647e637f77f7093d8b29f2ceb3c51463c3803f54fc34c4313d1a950ed3cf14119d40b5dbc9d7922dc4fa1addd0f99f35dbadcf7ee57140d6e854b365708ef78e1353897),
(0xd335574e22bdd45b97dcae9a10584b90095f805dd4f4e015c7c407c06c9aed553c8c28958ebc7f4bcdb069e680f1e945beb5309389ff702b1bdd1b7f1582e396097d6bf4578387831881188ddd7478785c92cf9e7f24cadb7623b188cb1254be7c671e1baabfde107c2f95babb68e755a92066cbf72e3e442d6d7815b42ac1ee8bf938cd8d756879b3ff51a21cd4e683d0527a8adc67a881cf7bbf90d842ff47baafeb9327593989a1d8bda6178cf52699d16dd65472398e06d7cac51a05fae6fb687bf269b7a202501e5cbb,0xc99220ca5f90bd8b1ff193ba241937ceba30f9bd6aad2972ff43ec3a76f65861d6bed34f301d6f9a2676d44399d45533c83d5492099a4b2253a1c29ec5a777a8ed661a63ec56829b788f1303ffeedcb5186d4c3c99ae3f5f95a5cf69cfd12e584f2d4b75ec9de368598275f61ecbcb5f122a611827b73c3a6477c74808459e10961dacd59dab63ab0b51333389dacd4c5e324c86b09f2418b7c3c9fff358244233ac249dde644c5c6fe5ae57f49308397d55efaf81ffa4ad16c9922a17287a1a4f10f2a748e19d44d5cac052,0xabffc9092a44fbeb47cc7cc0e62967ac5f2133de18b99c6f5cf3859227187927d6121010cf27f396560538c8bffe9abcd863f0c055b48a837ee49cf4abf108301747090287db4829c50b89799234d5b9d43b5c661a88d007975f1e6353f368f572682c0239a5684699508c6913f39198aad8aecf34b8e47a67f92c06b26aac07ab52763309f9a3f0d3dee276678c04ceaab61dcd63d703076429848187a98233f66e0aa506465364527c875941987e763b54244bd5604ed8c3eee3e2b19d37ee44eec6d199341231751bb43f),
(0x6cb38dc94c8d40c2911fe870d0a491882e69218ee88e36e75c4030776eef095a3c13272a5314b8d3ac9006864a05a61a2c93995ee1d85608bb4fdd266a414ab7342bb5dbe349c021edaacba7d6d34c48291d80c0c132a0654a0e7bbac736ed4b7d88019f537636590ee5043ae07d80c56ab420dfd0f029fc04b92950b57136c56ffd37b60ea9f905a584f6db95a6ae6d0f25bc4f827c8a3e9e86c87d370471a821f3c8ca7bd061cf9d2512f670b00d1f48262a692d87ae0d19b65fea7824bb542e35cf30407f0d71efe31717ad50c0c23c0503,0x344ffc001d91b37db65996ab6286e96405a206afadbcab596d7b325ad814e4c5fc9fb2a0f975c9d7513ef4f5bf0c8081d692d1a70740b0262a202fb664cb06c9058c6c512a9c9b68104a62dc1cc5a06fec824fe548f5ac355ad8e7e32e7ad617aa53d57818ddee7536e50906a7cf24d3c40e843def47b44f42daf0553fe71945918b4686e8a9fe5fb8d2763d13ecdd6d3a04e1de351df690b24242d1a09a953a1c8db2b1231ce4eb4d04e5857a7f306ab0c84d32339233e8282790741f94966f1867e4468da0d584c3b9dab803104bf5bf7d20,0x783311ca06f901195738b1dc133163c63f98b32bfddf79a1c5578fa0f77189aca742c2187938e6039ed61a9bc0ada486c537393ceb37c104fa00954302bf796acf9420c892e06a17dd4251e7a1324709bd99db4fd6c3f6a7ff2d64d229f15758d363c1fdc60dfe5e3468f08f95c746a4fdabfbd24803fd2c8f82b07a41add14406b724075b539ab30e2edef60034e2b2fd764cbb260b1ec8e7b48af266314cf493d375fc1baf498e8e97f21fd9203e0555429853eebc7dcd4ac9d4f28b74368e2b639a8c05dffa3c4712f0ae2ab416b97ff69),
(0x142d4573dd0a70493e65aa6ee836879f066a8d6286ee49b93a8cf9be4c5a1f021791ce24503c83a6fbe89434062c2853cabc004a18277603e90b5a39a51c688dd0cfaa1d792ea1ee7033cc7ad23785a6eb9aa4bcf0ad87678358a72f42dc887416457af85ab9c0053ee35edf65c88bb45c1473e6c212c32bf9536cb2912dc2798b2f2442259f820e700c75ce92faf77d1b08200e1c7894e02c17c153927a91e9ec97b1847a22cf576816c8d0d83b1a43a5fb0543a88cb5b128bf591fd2d21f45b0e6e7c79bf7116be707ab2c89576ad6f1b0b2ad65f44a1655,0x13206e9b423d2f15f462569f864fbe464477bb1f3818ffbb06f9aec6664871aae39fb9f50cf66832853d9e465b32d9637a023b8f4741facab699278d067b90f128def7fbb791ebbf77cec533779f8f2fe49e945eeec332b9496af793fd558710e2f5045394d2220de3af9491ea9044ffa449160f9e1681bb5b93fb74aacc904901b9d5a7d0f99c34183a80c3c86d3f46e946f5c96717d0fb3bc37b905d5d07c686adb0c27e3986eef4124d4c2d57a97900be66bdeab57bc51c33fa948977a98268b9fea8b253a882a468e9e453baca7ddfcacf8533b85e2ef5,0x7b11152c0a11373d755d0ec8111534a2e5ed4f542ddeff0b01d82dc75b6610433615f1474c3573c0579b5ee6ed343c433b9e7a813119a3709c75ec6ee7f49cd536127a69d8c97dc03c06dff7c59213531c75b7271a47dcab6a7d0bcb984bb96200160014bac3e815fce6d6ad7123adc3aef7bf27d3081ed42d3112351bcca6e00bc5966f53d9d8d41b2c3b017bb95d8ebea4202f14527e2e62ea2952c391069a05d8cbac7e27801c2135724c329756a57baccc09f7a60cd44daea45e168721c97036510dfb9c0a94b351b1d94bebc82ef3400ea4a15fe12ec),
(0xca7f59491225036b1579d4bd9405449cbf24df7514aefd663adf59751bc777b3bf0c121df24354479faff1631ef2abbaf26b4de79eea092abe9d2f4308535c5147e8260c4c7342aa3f93dbefa643ba197c0dc5d53a798f2f9ef57be311c7cc771084d0650488b664a5676be78c5352ec898e92ebb464c088f74965392bc89a97af369892f4648752a80b814543755e4117ef094500cba57e6d363623f1b13f6ed5e68900a18dec2e101d6c2475d3920702523dd3831506f6d8461bcd45e7e9bcecc24f186c714712ca2a7b8fbe6c54af962a52574765cea413013d,0x9a514382142c97a590e0ec4c46a3a0929f2d1178f8e4472edb193b7d5880b0bc9c68ab36ff7461e841c426f13647864f98fdce1d76130e20e0a293212e7394d8966db96e9a20f2d84cd112534db01e67cb478b14c127879e4f35f3f8e5d90af2626ab757f89c4f1985462e901cdb35c6ca7a3afd70e5ad92ad33e160c8024418321998159409d0a05165ccd101e0a22d22833c2e3f48e2cd90750846c574c43d374e06b5a647ad7577e6b793982880944dc070dac97b0b7562bd8f0c440ea094335aafb8d9ec42aca5f92541857943df997efb4b4da5d289d3722e,0x8ae162d0d7f472514002b9b24307a318730f04b7d68905d660eb238b94043ecdcfabfd1fe893ddcbb4dbba8f0f5e98357600d308a7ded5f4ba64d788dd40612341ac23113e748f90214660242b6600e50c96d5c1d3a6e0dcd514a7f4983ad249efca22223b71be3fd883bce4d4b4dde09f0a873458c4f9736803c73d4e56082ca291386fbfc8adcd96734584afa620c3cbeb55135ce5bd3aed93390f3d80d3bfe598be2cde9b23b68ef71f3f89a81d4e74c2cde28040c5401dc0aa284532ea68c0ae4bbfb51df7a7eb17d673f2a0c46af6ce4006e69bc906d48a2),
(0x3a27fa38e65136c9e69a1a52728bf03fd72589b238af77cadcf7a1448c8b1e816d1509a74a398c30e7b52aaeae15c3889d9400b76ec88bb2061ab90e9c219a7bed1c92a3cc29425a2e8f68accc690263d0b52568e5143c0d888551c1d598b8f2a203a9f8f47cc1878ac127bf022e06b0c0a5d73b64e061ef8de81318312600b4ee2884deea8dc77837c44b2dfebf74aed783d5ada9b999bf76ea11d7ab341ab39b3cd57ee2dd726711521a4bb3dc0f2f3de08365c706b1c327c482aee7896ff3333d1515f0981b492896cfad5178d4b821bb28c07fd8423508c85944d7f651,0x2ec8542c5263522e8200b875d3356adc872ccead596da2430628a9d4a4920fc88996b1c8094b8c91828eae3266ebb9ab05a69d662a4ae719aeab1ef08d6974807b7b3160754e4176c1aca737b74e84890a08f5bd92b453b6c08d5f42e15fffb1403dd0b926997791697641d17a42fa0f86ac1e435b913b35f4f66f837b85d26a4e4e12ccdf5b996a4a06d99d92a5757d4a6c3a5d387883f3892d9372f68b67b26080a65740c707d4e2e649c24ce9b088697258fe61bd0153e559b3930b486bb6ee85c0837ae4785b94b1c3d4773277a4180abf2009e559b0467d5d01b34cc1,0x351666564e37e361fcaf95192aa48e0a31d47e67fb4415f2ff14dbb5071ab320713de0aef0b837f2309fad9d2d4511268e0426844db8efccb45b4dff7d36256ff574026b04e7c6b2430a453e76528f12d94e7a4a86d85259d28fb548021047bcdc8acc3574c1071fb02c8709745715611e1465ade8c0ffe62cb18bac44a9ff15ecfbc5b3ed5df9a1f85c941355a158904c6d5b0c73d0d700d1fb2ab8cd85469ec171b70a42d164d3fc6bd44bae70aeb390e940cff0569ecafb5278c00a3b7b4f5b7d4a527b90805f0bd8920961dfce6b7aacf721eb7ed9b42fb7e6e125c8e9),
(0x1101876b856a8f6c3f65a82fdf632b963e0b9fc92710ae9d7104fd7ed8b38fbe9190416b555ee2ece6e4199d1389a2b76b7f9f6f30e2bf9bc789d0be31fc7996aa0c89f70f92d937bc6724e0e4780039eadefe297014244552c1d98aa6db588d0329555cf7931a064234e71c846baf1ddfaad9339ed0d7bcd5b280692efc1fbd5c79f597e8f368bd6c55332f0a7089554f140f8445cd6b1122a0f65e50b98cb360babbfa830067db49f70a937e949bed2e7b8490d4daee29e6fb71616c669568af885f8d6827bad9338bbc7819362da959218772187bc59f9268b570b69244a1b35e73892d,0xa4db7bdfaa9a70073f13683f59b46d282f90111bbeca61fc9d055e839f818af3f30b51f984d81bb45c01f3419c7dbaaf529b106489248c6f3f470a440af579a30490276b204cd378e3394df5334eb112b3c3e803681505239016e6c34dceab2854561279b7419696c39c60b1cfd882b2283226526e979602dd16712a72920666a081a37047208884c1224cc874a8b50a941a414b9f0a7cf301e6b2a6728ad2ede1f7831f1a35ea6cb5771102fade0372e152ffe8d0965b93d1152b605dc5df425c28ec93ae197cd17b6536c74c2660a0bc31bdf807b73042ed6f40e9e5fb1165b2df2af29,0x2c16dfb2889404c41fae1ed6179617577126bcadb08c778491b4ed49590610164fcd447b7dd5f41b819c839193fc8677574e8bef95da3a3552fac14889a06e849acbe04af9744ff6f3de28a329a22c9c437ce760336766b1b9140b9b23b6b16a2c1a12318612a0f6a7722a6be15e84843284385cdd853b7b72090bebe00dd4b6fd6dae4f5130cc713f641910de6209e9c68570a480235d062e0867fd7b07ea15015836004ff49392c78255db641c121b8e032799f410de1e9b4a6fb67827223813e54a44780221e83ce1c966b4706d1cde96a8486f6e5f3f77a40d573e8c1dc51cd8392ca),
(0x12eb5c3d086d4f180afb5e7ee2b176d2279ddc15b4eafdea833218ff58352359187e95ad780de457e642ec10dec8db1dc09e6f15a9ce11b2e0f5150c2ea17e8e33517530815e6d4ce8b1f2637b78017f67b79737287cf1d835ce16c61a11ed5a9a0cd0d4dbb13ba60469fa14603bb16b03390f462f6a57d1e3102b09e7db86245504985ffe63c79f178071204071425215c1168c1aa08f43c57fd2caf50e7afd9cd0f6fc0455bca5ec9c5519f8b836507f4dd8ad78d37438aae4c8e5d73fd8198952ecacff6e2f770c3ab3d00540ec1d87844195cf7e60e73e41123179400396aabf13ca4685eccc35571,0xa82b719d816d41b2cba6c6b88bcae92df506adea7b134510d5d9613344e31b06db47195895f0543f0bbe948580dd4f5f4af1ff904f8d2103a6456821451eebc39977f355660af536ad6888516d7a4900f0aa2958fe80f9edb5e112faca53c2855b61e59ab68214ebc578ddf1d9036f2fd79d4c69aaef59f8c2630ec640397ec5fba69c020bd0ebcb2c71270eaaf2c0002041719979997b1c2cd1f42b900e40c10fa506cc35fcdd693aa756e0505a08617532222ff18973502ec0611d4dc5aa3da81535d00678db532c27d81df616daa83ab59491fa3643e40b894f28f57d84431ca5449da1c5cb9b2b3b,0xc876ee0006050a82427a5a418809f49c1b4065f87a423676374d4f82a73ae6d8252cc9ba62e1a56eae5b3892e0a14d40e4cb716fc3e15883812f8d3faa448e538784dbd2bcbf27ef45050896d6ac82eac2297e16d6964bf004147f1ef92568de326a144b3ea9889a912692375deb72f52ecba39474f2497944db1da61b9a4cb00dfbc59175858948cdf165c80cbf0a66e61c777bf339ffa6ef87833ecc42977bcc9f2d746e663c7ec6bf3b64fc65f35b4df4876d6471c495b0997a345c2a20d0d303ffff3dbdae4d7228692cb1f1d7ff2bd970327ed52b133d4fecc28011a915f30edf5baad8559dc672),
(0x67ff22b23ff6eaa6c50e42b7432fea8e68a0d9319a43cf62bcd08435b4c9a7d0dbbc26a9035e228dc44ca388f99c5f3cf434661d36530602eec8eef74a835b2d608a0755eb2762c19446cba10f7b525759f351e7dab45983c4e8ebe1a9a3755cd4b1e367785c4c20ca8e732de54bb2a63ea69077b58eb460145462e4a3156ed4a3c872e197442bf5533d9f0cdfcaa61a1d01bcc124fe2cf82527fcf11d9e21e06b80abb13187787f91c0d788c006fa231865e9b548f69ddf8b5aa293ac055f711485a3ba1ccf4ee84fb568436c7ef174d5cfb7286b6f26a877c3c407621b9569550aff8bb87e8c859d0232595c1a29f,0x96712f757a3fd543f566b8e2e07e2fbb0dbe6d4419753c31fb99f4261e7729f6bc21be8b42b7687d9b832285cd9267d9d406ac59bfdfd033f461e0211c99beb10792c455fa70ab1548a69f8c823b8ce84b8ca0a61f59f3b5314403b2a5d883fa842499c616a4f750c907d42c5bbd3781082738ae8f7fc34b0e1681c3be38977b1fcea5918fea6577226eb8ecb8e8f7e0435ac4c332358e1b34c49b6f5dbd60ac4ed750afd9420ac7d61fc8e81b052fcecadc9bf77d219364a183b2a9b435c2a505e7911e80ac2dd1e5c27de157cd647d5a0bc8c77c385deb9f06eab6f8b4798315ab53517f439cc35cbb435d3bed2e,0xb8956883da9b2d61a85ecd4a4ff8e5835d35708e630b93f5de192e821d312c4f2221ad5dc101a9ea28e205b618a7ac22b29cae52a991a97c22ee55b528feed16be6550ade0a05a3c5bba036809f4a2482c7b40882b96e0920f9d0076d60603383bbc54b68dde3b7b1141fe0555be72a176d77508b84fffd804cb2470f0fb1b20ae6e92733586d8e94c7a1c92c9e234bfc9f03c8e49fe553cad0752f1d38f9fb6f33515403d88153de571a3dbb8f7ef215b82c3f437638d0ba008fba3adf459a99282e077051313a1c365264280958603b15ca296a488d6278ab8179e8079501a9e30393f6c3d41237bfe7405fcdc86),
(0x1191da9c9d4e7724accaa8c57619d8608f2d2cb1a14ff4c96e663a5612cb119a091f89880dd1a7567369f2a0e42bab170c41da406f6d86c3fed7725f4756b1276a8f51bd43fa676f344cf5e6f5dd95a941f25b966bb2f81f830459d9dfe8dd93eeef0dab3b1597dc8a3890f580fd09ee9615a3e8396c5bf93d528a8ec0b6b7ee7591910c7e06de4bf7a256091007094b6e7c6982e80ee284967d9437fa1d165534127ce024a3e361e9c87f0f683f9aeed2925373dc465bb07902aecafac54398fa49d0363929effc53bf4891985c95542b55367413ffd75df7f3334e4e401f46e46db872b744ed4d12cf1190cf41224a1c1,0x1088f1ba2fd7801713479490b9a88b7dd69399d75c700de024e6549827d879990106df3ec94accf6679215ca2e8994cc22c9a15c3ea713b89541944b60f6ec439f8d4fcd5a8bfb5d80c1c928648cb4a0ca7cd0d9cf6be2abc9dd2d1e8646e07548c66e0a6cf64acb308c2b5ff2ad8defb13d975971810338fa16cd56de4b5e1a4b761298a357af875095eb9da41ed575446455b44133d9d8f89d2fc63b6340ee1b855292a358718c442ab89e4304de651e002f31c358dad98828675f01a75adeeae4a79957ade6414e10282c2b04c4e7e76c737dacf4320c3237b3ff0a68e05ff47defba94a7acdf3d16513f182195b2f4a,0x9d9d893d2e153912dadda5cce6d2d60012e090f175f505486407e7b3cb35d274c3adefecff3039a9ec79556e1d64ba91c10231e91e0ee9cf33c0d3c3f7cf7bf88e3d2c33a026d193907e7ec24dff906663b05ff729c5b9e98b46c61db8aceddb69efee631fd1b6d39b853f8eb70f854025829e2a423e8c5b56d22c00cec2bfab4e6fa9ba248d299c68e4b887d18ce06f9aa4d10f99701343b1d7b891148087a48f628e6bde2a118c6acb9ad2b85f3d6a2878d1ae97a569afd32b7f1bc5e3a56d48bc8d60c0183b89456604a0423c67f27ed46050ecfd6f531389f45c3ff91c11334961a826fb24b25d891561143a492b0d),
(0x69ae7f72af60717b24178b1e0f566f16d77462ecbb4a8cd267b7a5985ed9a8565ed3fa52f34e0841098a008d10a999e7a34b94d229a0c68585a56c4cc309777990ddad42b1817e9d0fe3efd244fca4eeb1df2d13e8100021a2f9f068ef439c47139058cd83151fbcb104a092d2103f61640b570eed23675757dd80128ebf482441339aa7ba76855477978eae337a08e53fc32e7a155950fa73c31930c3f2225eacd02c663331d0384936528474ccb944bd159ec25a4d6e7abe79d320d37a7ddb2f692c2ed1adec0b31994e416797e105a2874e270277f3073217e00adf6dae6facf7cd08464d108c2767339c3b6ba3a8ba4f2d0e49,0x5be255829175e72f3e7ba1981b9278bf814c91f420c09f263f57dc5914174c5c60402d02054d92de15dea57ec959c9ba86f1060f1bc9c9eb3f74e7b7d67f7c74276fad5648737614e39daa0bd527b25125faf7d50d8559467766636ab2ea64ac526201133ec2166cce50569910d03c5afda64dc9276f4b787d165433ef2c139bddb22fa0116edcb12e90bcd5685b5f38a29b117c7fe31f313c1ac1f398d5342d3c478ec20a2d7b476e90ff26f82660f435d2a8bf637d1af7cb4c25ec9403aa974a390638707d76680e8638d9317dc8d967ecb2c7ef026632d0a69acbe0b51921fcd775d96bb7d656ce805b02b1eb6e176b816e77b7,0x4cb47f61f39fee9d25c53dfa07cd179fb21c2b7223ecdf790590b054172376396707d500dd4e233b1650cb0572de8fd0fbac7d5fdc14f54b00e989105ceeea42aba10f4297cd69ecbe71acb548d33c97052b13c75ecf20b9932175989b87f996788b185cde2c1b4764a8f0723d978b9b94a4b89114113ed0411f9b897fd82a430807496e79fc0d17cadc233e7269b1e8c89e53a732adf9294f10e700c28ab540f90b0f4a09b2ecae4b4c5dc535677faa78ccadb8c87c54d4470ba05b3c169d4d62edaf6c462d506bab2141b3546cbc216d3997978e83cf5f91bce72da16620d9574fc61d95c18d8f1aa880edeea5ec45060bdcc797),
(0x10cb0cf57569ba19d2ecbdcaad9ca46d9f0a20ff7f590e306fd02d5a4645cfde1b1c20d1eb047db73ccaeed7526c6580401f76c3b9126dbe35ec14bd82cda5c52a31cde5f01d96626f633ca8ed775df1c3fda94756dc0d839850259e7669b633ee4613d8ae73eafabe7066df930d41f884e51e5e43ad144603cac6f34752f0bc1e3728f6ba2f4d09021de4ce6e046690a2d0a6c182da969b81e1182b518bb78a31d899bc2f7d5865775f8e757b4eec59b909955fd00d4d88171091af50b02f07c6516c9422aa1c24d284123657f9487bafcc3b652262f03d60d30c0ee53c74b6eeaca5ad65a229039e02dbe026e9937ba7874429aa07da01,0x49e3aed0d65513da7dace98ef5a4fcb420cc8af690b626ac9b85adbe0272fcdb664f50eac09e7174cbe0ccd20e2063c3b029cda660bfbfc779e8e5d2388dc357dd9484e38a1e73d9cbe5d148be9991b59847652f05c5bf2dbe8cb5ebd05019c3fd9d4fe71eb11be5ef6fcbe21400fad0f04735eb48a96034c901503d8d1ab2b9844bf62e1d6d84c666ff2519808a4bde6803d1a590e26ff3eb80d6b8ab7760010bcfc302b4cab7fd73d51c0b28fa58e67657581fffb135d38f5d2ecf46e3d2e2d908bf1054b196843d6a7c62de6f23a59342a6dcb7a6e9746e2250bc10c4838c3589b1a9ce62dcbc5c58ca4fe879d38f33bcf3b6fae7c9e,0xc3a647ce080d544b461c77829e7165b529f2c22c0f3ad02b03a9991622eb9122daa34c96531b2f59ff29081cc75e3ad9bdae35e17317235a9a9357b3e13a01f6addcbe7157e15ec0af5e0de0898dfd8fd8f95c8e64304dacdb86d3404b99f220eb917ea10a0c05c562f2addcf408e67133203d168e3d9a1f1b20f72b10a11e822eb7ae17e461cfcd1b141b199831bba7317ff23c97336d027c5539ca7510d01ffaaf3b11bfd37fce251b2651fcf4fa58ab85d0c1288de39898850cb046c20397f4d5c096f4496c32eff95d8d053698aa7e3c975a1da23ab84ca56085df683695c0b5ce346498dbce93251c850a511f305765a093422770),
(0x2792d77e32fb9f19de093f2465b9b8d59bc73825440ea171969c50f504f313cb09ffd6a656962fe4e59ad35cd9f301659537f5451389c3c076ea26e400bf84a6e507f5afad5a995797bd76892552541fda77b4c1865d0afd32d3db36f946bab8f147f5ac4ed909df8f255e9d9248798f82c57b1fbe6479c632cff4722d2cf1db0fb33920139feb8128db41a8938d34fbb2bc5d6d78c743d72a4b14909fdb1801978c28d30af58b91ee46d1324394b44914d351e4c0a3d856b5fc32005810f0eba4540f91e05870cf94edb3e8ed768fa80a6e128cc55fddf294da62b5856c6896d962c1de59a790540eebcda8954988c69022b1292a26f49fad58fbe77b,0x16f9f0daead0c6a5dbc8378a877460f022db246044b33a3286230eb2211e40c539f0e75b897b2b87fede176fe755685e70919239153d71e473f53ea3f9bc62613df31249a88c02b6fefed5137ad3e097c3565eb7489870edae51ca04e6446302cdd072710da9ce39ccb410f4a7e18f642f8950aa6f35ab359ae36a2b282c64e8bcd5db330d1b44319365b59a3df6a1100b953c26023d4b31b9cdb045e1bdf2b284b47f332f6c6a2e32dfe5765a7350569ac15947cced125fb6bb2afecbe77f36bb007f38e85d94179d5e7c7394ebc090a2eeeebd13feaa5468ef1546c2c7e7226c949906aa0b1f4ea2ed5ef5c91bb21d5c05b45b9fda9037ed5627f043,0x19970062fb031e2d89370d2116d92945c0ab8bb95afe38debe4dd78b624eb4d342fa2fc9ac3ab8683eafd56be6b8a96b3bfc237cb76525b8010062220ad76bda8beaff021849033060680a5e8379f765f30fbafdaad0ec2c049c365c1bc3f46ea4ebcf6fba755bfc7787dc79c9c02fa0725b3d48dc9ca7e4a37c31cf4e592c4510242c87777fa0fbb913a513da17bc11470365ce508aba0b5e5ebe33b0652f095756d112e9c8c2ba492cd998095feb9a4c646a353c4d1d5c47e2c9064e85d1d8be1344ebb920c66c954c526a324f8d65427545c3d8813093bf40d804a6ff5c6dd116072ee697528d27aa510d7db6b00de34cb08074f51a5218c28420dd),
(0x3eac6134fccb79abb36d4961cfb1f8faf46349709c423b3f742ee646682cbb13b01ead752b5d731acbeaf3403b46ae79e33812be943455a03f590be234d1f5defe78176b93872065cce3f1ffa69ddc35fb18b92d216a17bd1f6d3ecb9cfa290ac18ba3792c7c16015a2f033f4508f6a12b3f346e0ae1313768026dbb9b915f72b1347c35414d127ca29d2a4f8f335792d73902b22a8f031f344e2a7e852077f5b618283d03d1931a1ad4dbd87010ea4389916421d2fc89d5e9ae6ab2e40725c5acbd59bf1c2515944e4b8d85d83c7c9fd9e9d8af21b38bcd761de8d14b3197937e7b2f8458794718de02af46c785a29c97a9fd73848540b7ac68097176de46e8a0f,0x7f45aa09fd2d4f2a6fca2e47d4e9b23ba078aaa3132479f994c8b77f5d0107bdd09df02e72a0b943fede303edc069462c06a2c2915270a1b3483b675b40e35b48d5853e5b6dd044c2f2ed959672e39f45370f7c1b78bfd981e2f19ffa71fbb689c527dca7c9890494e52dd9b4edaa2b76462cb8d801d95696f62d7973c0ee2cbf5b65786d98d44bb63fc9389d201f6c8c97af7dcb55a1d30ceab19cff56a2ffa1b20dff14b8531e1b82b92a470ecc32496f7f0f0ee7e78d89f1b799a7dc76a85cd8c06b5cc93a380e4855d823f4d49024bc81798407d818006d1bebc9aec9de3bbbf2f354d9a6fa92897ee20f1674805b98d87f5c18c0eda629a1f3538ffab6f1e,0x11238e69d54b2ccf3c82b546c54d3040a50cd2f33f9873041ae6834753d598a6f7c33f76f66ea43fb2484b5d1154ac8822eec4c7fb35d117dae443eaeb7ce6dfda375199afffbcde88bed3fc026e7c324c3219381d6343fcc60b71418b7f939aaf850dc7420ac3bef3db27820b1cdaf665b17f96d57ceb65c573aa94f4ec90ec414b0c4dbf559146f097893434c68996dd56c1c56eff45c613bec358860e85c633fd64c6ecb6ae138ba925784b8338134a262c54459fcec3e5b399e4f5ff8e3ccffc3dfe17d1d892a2ff63eb1fb597c2eea31bc85ee282f17814ad7437a6676f1fd965e9c2538f99c9bae192a128018b454b39040f0cde10bd919d4b97b0e36df60),
(0x11334b058cc8cfba5154243daa0235f6cf8627adb9c26546a020c70e9ea316af9d3bcb56c210bb9100aad11646c49bee4f8de994f1a884e7e4a2ae34eac3075c5d12715d7412fbb2304526f04b781ee988937f0214c59fd7d559f955dd6adfb785b214b3476766020b021b0223303fbfa7606ea19b586183d6b97aa196e7db93f805c5f38c7322d4eeb1df591dda0def4cf0c9147644fa9981851c5fce73ed784a8821632b29f0d0050f083611bacee697e02baabd428601c72a6e370cdde973262c80350f1d905ccade05692d453c78148d870f33790aae5848ddf4c4b75eaecdb2d93a83240afe38b1985f72dde1b973756f499a44f50e637c847b2040721b34af059,0x2f1a0a9ceba0c6b2d22ba446b79d32a29a67ebd9336e9248cbec1218074d1b8e1af61f215a2e54888212bd6bdb30c33d195e87cac9496083cd98a83a2d985a23b73c6aa49688148653f861ba5403bb5be4a906a657e89180f21c0b349cf15b87700947eaf8a87d2c7b5d60df2a304dee212e4b88f86d09d6748be12dc1b921c1ac42bf59f96cce26b3e4d61cb2064138fe04984266c4ff01560eb1680bf82999bc1f4abc5d19de2c47ef57fbfd52a76ae38ca9649705f1ad2a7a835a08f6d4c8eac0cd990d6bfa997062a105d0b53a8d6bd6e73f78b51ecbd2dbf474602365d278af62fdaff7c2ab71a4a86ba214fa8c5693ae3838324680ae84b34a0f629d72448a4e,0x1504eb8e0b1755730c3c7b909ed26488f9a068419ba923d3f5b471fcb46890aea776ae9aefb6d64da0ea1f96a6bbe64d24057cba8b03b598020466cbeee5f7e597e8047f19170a9c216699b6529d284c4dc018cd9f624ae43e657d2ec7cb440d7f6fa416dc9649b6d83c7fa884886b0dd5a630f939633904a3a4952b001b3d9cc9c09043fdd80ec80930dd1e967eb049091eb71531cc98e02f79927cd6c25dbda9c7470d066cb318ec7ea66fbaee44fbc8da00035c40e9739fe3ba18094f4b5bcd51200e189198453cc5a0aaaee54c6268f0da0393089d5e09397bc635fc8fa42d8d5ee54db2ac469ffa98d78d858ed498aa3c6c1c6efaebe86eef5ff24684d5ee6ef5),
(0x18112c2783394cf3f0d9e5bb99f30e5e7765dfe165a18e1e459445e83eaff39f1ba3b9d653141e1c67a813d20565fb35a20921488d4fd2857021e5cbfc45fe11e7cf143b0a963fb1465bef819060657aeb751962d359ec7c58ab6548b4eaf4de0fa48399348df433027f151979dd89278584a7710e8caa48026ede4c416943b615417b7599002ae608d51597fb377374aac04dafef5480ade7b2bece31d8f4fe0c36a5ba15bba7a663468ab491e72b199d9e2f7b97984163cdf40c6943fb2a2da975c547bad2bc2fc2db1d38677ae55a6426e58f07f3c66c6ca2b6e95634ac258725f4c9a85d8bd946804dcb9372b2af8d5a805c156cb1ab7fbca1f130eb6e069375e7775250470b9,0x1049b16832418cfc3ce68385fa7302baa30cbd707d483796351d8ed21a818552779face72976ee56ac73dc349afb35f3f71e606e00f474d62498f576030c2cff98c5b806f062a761def83ea790e22060b1a1178ce54d376dde7c20bf7ce1904fccfd6b9a04481992c89b6f6bf4aac7ef8ffea61db8a266843e66678dcae6bf65b6234f5a6dad265e30eb88edb249067729254848738bf16fa7b09c1223b2d7a29d5c0843dbb34f5c0d62cc176cd55cf86da5a373fdcacbf10446ab285bdde1986fa210627149e8b27592d757a47ce1f47c739ed1a56a81adcb840eb1bacecb25e31db82482711e9d5ae3e795ef7709fc55752aa25b4362d1fa6603880eb898eb2f041ca341931229,0x150e047b07e9e82075c111ca0f8683ab4178edf57d2e1c639c57e3de7bc1f4c02ab2f5fab9daa08c2720a40b766a67298a9af0976ed23c7b2aacb6fd007cdf0b4cf0d966f8800a83b2bb31dffe01a3f3c071bb6443781a4930227fb9f54cfa7b42b7dcdbb221df5cb7d1afe48fbdf8ffec4c352b7a2031bc3386924971adcc95a62ec5bf3fe24030f8b8f7a2b8cb05f9bb445fb7bd12fe48da354e6d1f52305ccb49e69c00913f9502f1d33cae5945b218755d2e38c86dc5ea7fd0b93096fed3cfff77ed48c02c7900c5d42c32049b3bb8247be3f6f94ff648c57e97ed44c29d3a2c4e3454269ac2b4b77076462fe5926ab9125f674e8cba380d6fb8f198729c61463350b33bb0e8),
(0xc089613c19ca679f86cf2ddccf9872f3bb2eff0b2d0c70f22ca22f41f57f9cf8dd1dceb298a0f0e33d409e902b2fd9ad10490a446a7e942b810f2e5fe22ff08f3e78a1d854b1fd8a32df7c0c83032bd75ba8cb169acf63e2c55b2a45a757a6f07d241cc9a46fa19813f8a8cbceec493c2c253b88746552401376f2620b4a1db0aa0bdbad2f1d3b3285348aef06bb2bdc672ed24af4bfd0cdc7d4ff3b67ec6bed34231f42f48fcbad8ca18faf2fd44aacbe7676b7057df971beea2801ca2b7e024358f12f8a2c714e6f25cd8667ac171657206f7c113baf7c51c73028499afbd31c5310eea8975f47d608a0c7ab90e2a7e7ea2b4b2fcb2eed5dda0831c9aca02a1c7ba7436f730cee9,0x4ad944bf7d2b778d4be05e07b41f1011c84e8870f48972a343afca4da0749f83d922deff626ec79b830dc13fd25ad03c4eaf22b8484988ab32a4e1247c9d496c1a451ed3699e6ce91c91ab216e20726eb4fb0666f2a1b5b7caadf225f1e0a17c2772cb9ed267efc7277d87e3d25c01c0bfbf10a43eb0669f223ec7a7dca00d7e0cfb5510badacff2da878fcbd69bc9fb18d452c531cdf40d0054571321f5b016fa301fe1230b77d7e1dc47bc7259c5beed60cbb7305676efbd2387046715897dfa141a7888541cb704f1b566b0c68061b5d3828c541e13d3b5bf853d4293a41dacdc3aa91944d63d6cdec60744d3d19c19fb73bd8c25f41f8995a2a1089abbc389817ac994620a336,0x35db43a1631ab8c174679fce4dbf30d55178b40c6896b00285bdb81e88ee8fe22d43cf206049d2a94669ca12d75fc75dfea16537e209bf4a24f3d992792a049f74776edcae3865d26d8ce070cba501b3a6f41e4bb477a321ab9b24405cc259049721cf70ffea265c1a79c649a671e09b0780da4ca64043660928b8b3566939a221e5c13118fc71b5211593998100bcc4f440a79766a6d14621a88955f25118937fa607b7ddf2f3fb50dd7d272a469dbf08a963bcbb655aa9a987ce6786b9b02cde68c50d0032bf7787d632060eae3d833ff7cffe15a3c887bf3656f4b5dd8528748bd4b78fd23c4544354161cfefe468b7f97876f0884e7e05f4083a7743c6524f692bbc20bc72538),
(0x56bf9a215b3a62f9e01d6083ebdc3157c1a108cef2346d08f7d8e3ea0bdb8203c7d97513ccdbf9f78bd3a716168e1a3c7ce38c8f84910b29291e10024a110d46ac614a55d6b72ebf2fd3be06cf15893950b353ee49633bbc160c4c28313afc83abef181883da507fee66f7717795106fb6b1782b1c0392f82ea6681c4ce216df25ee80d624fd7a1fcfceebbf32be4aa83a9de1f46f4b3c2d40ce96540612abc218496a66df5277c7907a0bc83a05a4b295cda88256dccba12dad61f78f71335f89a819229b7e776fc10b1a27368a520d9bac81c5d37a08da4fa953bf882109ccb39001526c5743cbefd5d74d48d9f84f95bf0d4bb168a2584ae93ba0cd329315d42037f4b6342c012afa857b,0x5313772280083617907ff9456ddf6a997fe1f8b5a02007b3fa2081e4993dcd4913d7392d027fa10c495295885cf2bd21af908d71fda28f9d4ec60ca46e36e211c463dd1bc2e377b3b62c63a17a2d84ec1780c86ee08caaa3615b6e0d075a05309b8f870c7b74dd7832d0f69346c42683a9c26bc956dec4f6d0dcff5b2baf8c8f1c7a7dddada946454abe345c3e6c2ef07cdf7b0f4c21f1c338e8494933eddd5b357fbda82392da132e638cec3626b108f898a745075525898b5caee7097812b86586315ccc6a4b92033c99a8c43939ddb6906059ea28b7f4bf2295860d9d6e3958a6041ef523ba10ae98e8f7c360a972bf9589749a0ba907e25ab7f30b4aa8395f1509990a0ec96e195e885a,0x12619c8320380364a51eb244790cebad9befb7b94bd1481abb89c16e5edc54e7c45b8861621e0dc9e9e4432522b712f9df83534577c8f3c78612577c8380b565a15ad054044f9f8fa37ab833293b6576a41083b46210b5dc5e874a1fd95f78b3b2bc6f985fa4dce8a6fa930226843521cb93bd8ee6aa2a9f2ef4965230d3ef67d691f348d7e04bbccfed1eec3088d1267cd11fb6b6d507ff34ec3b6b5db33f3bbc71e3ef61e2d45aaa4cdf36b600d1de52fd198189c0fdf83a3ce1988a50b519164bebee011562f20f32535af48718ac035d1ae35af54c881e7e59fedc5c5f4d284b355e37327f17a082a8dbc2098971a9e2ef773e2d596cd5fecef18134b1d8b491de9309478efd2828a85a),
(0x1387f5947d7357519a8f1737559bf0693e3d98cce158b1124056c850e5654eefc8485fffba2c2121859e922efd6a248cd13d86991e409cb17774976a56f362b362deabd1af66984dae2572193612ed182c310f001ecc803e84de0aebbed50403287765d6a17c28a6aca1b55b1f449afe49e3c9026337b74081f749e1caa89976a3d118a86ebe24797b4f3fe072ab69928ab30e84627446b479d12263d8bd42365328bb1bca91ef1250365787017a823471f940f546578e83ed2af6ac822cf74f2a99a87ceee7dd05b92e67da873074c31117593666f91bd64aef49db121bc2887e5c97cc66825fb89676c363cd7115f67a4093616a13c44ba54f447fc68c2fe5b9969d542561dde2cd7f932cd511b,0x806754ddc322d53e55a7507dac704405a1a56a2b5b9f1125be657475051dc6cba4c4e15c80eb9fa629ca4ac7e26692fa519a52f94855c999d8e63fd4cd8af8f1c6862103ae7cf5020b9391fa234cfd19386743dcd9ecdfc515a29d933a5cf74407c3dc6176907aec2d0d5d4aa0aa407265631f753c3c878ff257b83a365c3f3404c37ad3659dd306edabcded348f8812620e4e54ee4a3af965b4b65ed116492e1ae70cb45712dd1c161e0a264db2439a85c05cd896c4b551d7ba317125e7cbd1b68c63b022fadab9767594514cbda6f4a2b09c83d0d5bf411e2e9fc91c9bc05b107403336732f3ee6574cb880eba1e47f3d7180a71de68cb64b93a4152dea710cbc7ca94b0798cbe832a99e7a305,0x78605ebb5b8dbdb627606623b072d3df5afa9b9c7dc5ff42111737321520dbc022ff26f6ac379f1e3e69f4c34f412578cc872d1ea8b1309721ac559da404c976f51685329db6d30fd431d95cab0f95b0214598cffc3dde5167ae627d8c15ef06b6bb5f5dc9b7ff6929ae264729defe8987dfd1a17a4523b3c551820d08dbd1f19471c5665aeafe6d0652cf09faf999fb5ccaab2585fa220d23a51b628f6c32a6b810938deba8a624e2665f023451c0435c9c574e32292340ef378bdeaaa110aa3b8b5ccd09df4b161e662c13cdb6678991f3d89c4e21b5919ba63e413633681f724e4d98269808c204a50e7f82dfbc54e49788825590c14c61989a81ddbea759dcba6c72aad5d2a94cd58dedcfc6),
(0x11d047e70faf3bcae884b3ffb2efbaf42d0974261523c178127866b17049374fc85eaab6a05011b3affb917a2597581803332a8c154c942a086071bdb80ff9ac7693f11bbe0705b7116e1d21a886a108c5063a9b6f172a938574f85be5cc0ea9d55f6dfd12c6da9f8c8179057cf3b5911f6a662c527827fe30c987fd94b367ffea074c8a5709220a7fff7cc22adb2fee595ccbe7d959c260125c1c6187c466706f289960b9dd2e9e11d7ba9278d4c8e582051899c858da2100d52b4db65fdd9ba06762901600fe69dc7be866359f92b35602ea0892226b866fc675d8ad74cc7fe6f61fcba3fb04d2d5f6e3c52f16c290a9d56c992ee2bf7aa28ddd6336cffb3d5c4d957e2d643c1b6db3b53ad34fbdc7f,0x0,0x3b37dd6556e622ea3c12b83210aea9f6b3487d882b5d626df802ccaa6cc4e11404b10057b0415c3e94ea7e13fcfe90b4cffbff7631ed33d652de91dd0517ea472b039f38f37299bfd9b6c4e9e29ff64c850c0aea28055d6e15f87e59bf4cd68b0fd54782b4581d69ad75b5dd91c151a81e2e7b3caf8247d6a64ab0313091e66ffb2e43b25de58703d43347161aa2fdc9c09b21b48707b0b629f9961aa94beea4c357645051b275689aed04cf485ae7be23ff490e9a1654e490900fa9380605ca779b3d1ad2c42371c234da4030ecc215e4033db93cb9be66eea562685d2c657c1edf4b472e8c5908999bfa7be4729e59937540ca4a9a8ab6c16947f50869345bc3f78478fe822adca897a3cd8d10ad51),
(0x193a1ff37ebc3f03282cfe109add73980f4fa556766bf4da14d8361e446e0faea257e06e4523a431a1b6995325004627717813bf05a1c4cb4e80e4d3968bcfaa76a51eb133aa5dddf3551a8d4c7338493555043b62e0a4b18e3d583fd47c6cbc0f45f6f926f9505776b0d2ecffa5fa1f16a763d5c0825d53000346efe2f7d9c5f0e27a2ae1a5d50f32cd6426cc9caa80cfb6edbe2e866562056066c26daf645163898df7d966bfe7c68311c38da5e81a989374621f904a0db2baaaa18eb8a0f3979e5c506d7727643dd77898621debc3962388405b371503b68523dbfbacf3bbcfc14a2fb2bced53ceffbfbf061f8f20b8dcddca34f192ace9a1025e53ec7f5bc1737a52f2536ca29ad821670d40780515843,0xb7c298325ff694dacf053335ce6217548fd1efa9a90b5e0caf9f207e7333f4784d24d60e965823420f110e905554f302e9d2de3cba67969b2afc33d828f0c6561d9cdb63bfa02ec3b122a7a6405131d5fd88bba1c8ea3b4e17137f3641eb43368674a8701c520012cb98e1e2fb0d0091b9339f8540ee1928071427081a710a1f70331ff9e1cb8f5e5f6b8f8055835a7bfd28d1c9542829bed1d484b516cd7f6894148e2117efd5137071a76be0ee47722f9db618d01ef3e9cf3b9f569e87aa588930c909c2c0bf7552575283c3fc4c3a0443092da0057aa15a62c491f42d9eedbc028756eee5dfcf4840f3e84e3a36b2ba5267eb6f7e50defec45c657492282a873664c6f779a138ec1e2ef50fb3bcfd8fa6,0xe99c8f23c18dcf3726785aee8077349e34005fb8c83d16b2b7ca052d461b2620871cbaa1d69edf22a8c57ced7514c7b4676a8ff9bdde96281c04c26114d9b11eeb52e6aa0fe028866614429386c6263bf730be7b675bf68885ef404fd94258c966139da0695e97e25f5e4198ca6a61f32e2d7bdcb67568a074e8966e7f70cc6f9450b5c2674ff089eb66962842b608b611e98e0a7b0e3536eed8c0a2a84e37b607e6e59421e59748a64a0a5ffea2079eea4d2af4273c96ac3800bb9037fd1eb55e8936175909fd0b8d32cf617d6b6e90224224607e6daf47d93d824890df2688b3f75ecb426241c467051cb7c2267e9a76afed3bad1465886d3869c4eadeb1387c49746552e947f63401bbf7d3fb77747cc0),
(0x43b4e57ef779d186f3939f067c86dc995b9e8c42e45141df2f26f56a6df8f39010a5b1f6294d4b019765a2ee3895ec66ada2eb6e498be0f71c9e767ac5993efc870abe7061d1201e37346bd82b2857d7b361bf601cffeea5648b6cc6f4553c62a10c5191a2b9160da69e264041a6f1077dbf1663139c46b223625dacb1c4a8e0ab1fa0cbfa5e2366f7e5e37e76e9fbff0762b21f5818ec2156e30afdd4eb2fde87197cf0754b913cdcd60cba739ccdcefa3a0e845a4d64c49654e2f7219921f25d6f13e5e7c7853533f8486d2b53e5f074997569c88a58f730858d337a67a3d8a5954ee11d6a1351dc5ebca0e85b23d53722f95208bc0de915d990049da6212b41fdd530d7ef45bb8521b2e7e2b9dbc908460768444231ed,0xb61acaa023bcf80ded77a69663e2ceea8c47bd8e5d6afac1b34296e1c56bba54b523f9407541e6edcb8b12893a4a10e201ca08894632d460e520e85cdd09dd43a1cf308898269ce332c95e80392f00f73839cddeca8664b0b95797adb11c085a9441a514df1992085f761a336f688f13fbcb636e90147dd439fa4a089c85cc1eb39ac8845794be65902d689dd9c77272e64b70a47e90ee1833720f5e10df54feafccaa51e264c68fecf20353d54291d0e9182114b3726fc1e3d604aa374e6442460181c47c9f996eaeb1ed9339eb1f36a1624c64bd16de72907757b5e8517eb4a01d7fcc43cd1badfd901a7cb18732f04b6655a0ecf26c2bb20417e67201b4beb585871011075a6e5525f26dc324e72f81ea08f7d4865b8,0x3411566aedcca0590b6eefcb52ba6ae43d7faad4d83592038c30a96ef19573aae7b5efa7d534fcf63114af3becada6cec201647f2cbdca8f5e0a6f6ddcbe8249bb10ed129d1c8d7f195f0abb4e9c993a21950e2974874218e2938a216bedd1661863e4894620e068c81054c70ce854cda4486d306b03767c8122d18ca429b9cfbdf5abd3de10cb2acab9a1fa1b357acfa65cb1596e739dd506d0dec5b5573e03b8249211d35ac4e8328f55d7ccd04865731f3a579903c09e55c68b66717c37eb1896726ec3eb5ab44d9e240a100ddf2500e7656fd2685a2a7b289cbd082bfe4dbf5f8d49dad3f1481442aa20a323c87cef2de2f8bdeb22e85e12417043f5d9d12c1a6c1b4634f35457a136930e32d6d9fe96f750c2cbe29b),
(0x12c72ba636a2c91c6d8df11acc89672e8868f8e68d528944e613ce1084800b8cf49df45b45746fcd70fd303011b194907a282f4b9665cb6488eff2dc0ccd80780973fad12b20ffe8614f89e8f3f8305cd2c01c13a80afb2fdee2ab2b2dc3a3bf5aaa6a9f6421551dc935dc9bd2354cd913dfff357a70579b67d047fae54d8ad64f75c59892701bd18ec0c2181156d3a1481ce9362d6de8a4d42cdee56f5337abcb567000b75960eb4bbed544f3bac85cccd355102b6456c8f61f90f76ccdaaa327722ddf5be7cc8c0a715d699e5be2a70ce9a0b7b948348fc8fc43fbb4a17a8092e68bebc17ca95671b1890ffa00a6cd2f0d4acb5de719fe8b50d87ace2f430726550e2d06d2d17dd3c46a1755b440b320d573ea663c365c80d,0x10e7f3d8d67d6a7edcaa71bb2e421263d7a5043c1800c7b05ac7b6f254b15576c814e5b702eeeb120797e2fad6d6650ba8781ce089d5fce423d0ee9e71e9a4cba8538f0647e1c4b660ddfc3526e73590c2744d1c4980285c4378a2625d0b0fc77cc7e48dbda220d8c8951d5ca9fac6e1bfff4d9e94a5ba80445a40f646342bf269df9f59bcc3f5626e2b039323f74d165e49ebacd6d4ffa027e4aa1ea1f9ad9795b6f8393293fac05999aa26d9f6483b14d1298f3137e3a475fbd57fa909d4bf39e0877ff2b42c1159d67780f2654b98d2ab3c9152be1b96ac28de9701fc7ec4e540b0c3c4b9bab84e871a08a54ed9645fdf94191496f65a0693da6aeb0f847ec6720dfa1facca47b5ffba7f8744bcbe4eacfcb70e4c9efae00,0x2bce994ae4c3891234f70f73aeb6efd8c390fdf875685a6de0622165d39f3484b447f6c0d0a149910455681a274642f5bfd91cf28246fb8a09c578f6cacc03cd7d0aaad459e3796057e7a58fb8cbd0a1b5c595d82b38709189ff163c69c486a80146fcd56287bfadf55a96a10a5e0b118e4ec1d63cf32f14389efceaf0d7fa34376fde470809593dfc10796b3c2c26579a273f2f3a558a4c087c468658213d46f1446fda97399e1654b6628855efa34468a5d33e61f089f412e038f5897a6c97030f7fc96321f6e1ec3e99cdb1f2d68945ab417cd8b0a5d6c9fc346f86a93b7b18a08742fe6f0156b5787ed29a845db97c7d94a7ecd47ca62da855f231d500159aa4a29f463bc10a52bea47b9d4f0e85ddb547ff42a869f8ef),
(0x28c71d46aca88c7e2d048d6f81051908e5909faaa9e735809cb241f06c1209721d8479e342f45a80d47795e014a582b52de064d253ddc757fe5a968ef530ad59f1d42ab503c479a588ee95db8adefa17f9b6d5d0d279da27891152757a134290c2f70855d213595ca7a73d7cc7093ac6bd4978afbda879845ad358901e37f1d5c3a24f10f24b55889caf75b680d15c751cc0c484cc8a51fc3fd3735d91f50a913f93490364ef7f579b692babca9cb7acdfa09f058f8124aa4b31d276ea061f6f67bfab7b02c8dee7b57aba31153d4d0459354b4fdd574b26495f74d91aee24b6c1c3a73e3fcdb121ea6bbeed443fe68fdb4828c4fef95ec3a1bbdb34099483a95776aad57a2fe3aa16d514bf09b76f50fb39e5168da68ee7f898486bcd,0x1f68b1ca8978cd8ca36ecd6be2735b821f66d47899bd2cc5a414e12ec5686968dfac5c88e38025e47296f19030ca3ea9a957e00cfb9cc541bfdaa444666d25d7fce7514286c2b9ac40587a61df94efdb1cbcc0d867176c023f13cc41594e81da18cf117bbde14dd1a2ae114ba54a9fe0de9cadd920af73c1a116edda34734e1237c1eda3ad3dddf229f4a94f1f8ad9400c220dc46188bc38ccd288ed9ddbb8e3607c535869403c016376cb27da2ce03953a687dd9981dd2448f6732525cf7f41c1258fff115d688cde0660618bdcf51a336f06d681d79f914d767094b6d70e5942bfde837904faae7e4e676472fdf926c76e71a8137e65dbe4b1a8a5824fc84bd1d2cbdc8467d6d2ba5dd6c6ef567409416d09c645e97c2c4529bfa43f,0x1b63cf16ea96b16fe7c0c3d7588f78e43e67da277165194e04e86ab3011e1e7127141e3a8c627a1eb22310b42f3c64be3d812451bdd0d71d05fe7f6319488193504d8b56e53df5b68e9731835c1d5a754c6c52a4576f2c9e52eca3895ceac7bb04d9ce31dc9c87c7af78059356c5d4700563fe11aa539832a41a13d995697a678bdd494235d1e7de6eecae0a2f7b8d59df2e236c93b6c72080f223017de43d97cf01ebef2fe45feab3a3235a2d388753128234a37190ef8ddebc8148ebccacbd49d02b654126e90a449c81948483e82743dbc1d085e83efc8dcfe3ec1d1087899a8f43cfe99bcdb83993b5c0e0a330f2e2ae9b0360693187b78e14b287db4556018af718ff7467a086f0aa05d3c4d62fbdb9cdcbf0fec68aae3404fce5),
(0x7c01cfdf9685ec1a24e06a5e885dcec8c9683d789d85c01636eed6bb7bd66db47ccddec6308c32e75f06a44400ff272525bda86d89451de76e68513a6ed20e1929b49d9e7435f1e33de4944129ec4d20761e9acb61fc7220792aca2d2ab2844860d5eda4a9171e851704e23a18d58c81d02b81e91939aab3db2fcf57c18ffb3d8c0f195193e9ac2cf3e781280b71a45eea3c89eeebd79721218b85ed39c5dc4a506452379dc0163f53317ccd0f666e5dbae464a1f5abf9cc5fa163296481bb892829ee0dc0cdfa4d1f11762e6980705837e0e86e6db67044cf518d4897c4bc1010597740f0f4607c13c5ed04f77efc7e0d0f2ecee1c42b65b68bb4824d7f34f1591d799c90a5a7d0a6c4e60acfe2426f9f7bba4c45a1e907c99c1ff891b130963,0x37f406c4a1d0c72ec31e25196433eff7cceb98de886c678f568af70c9e3efee51f190bcf0699146c649df4decbd77bdeb6d9e609691b0e234d83144211ab75a9a27ed8241de4b969c695c96ded8492c37190f8e3f3764335f9fde85bdb5b12918b7d0524970ad571a5a4afc0ee9b61fb386634297b60531608509fcbfbef3f2a2d5ebc101359ed84c6020299170191b1a5c18c07f362f3fb6e6240bc2c3ddb90c7f47e57b66a6e9c74dd30d1b3feeafc2923509769b02855937b5c002db4b6a54daacfeab19fa99bcd5637c93231ac97619845553f76b86d491921e5a22fa909c4e3c09f6aefc176df96e38febc3aac07e99d61c29ed098b617b21cc77d834ebf6289d0ba6b15d5ed3f6edd1a101b0a61cb266132a89e5c96285be8122d234521,0x69e6cd17395e8029d837864e146fbbe9d082f92e294f74fa740be04a8064ebed3110e03e5a232fd4983f0f15a20ffe0533caf7f1464f54f1f9404eaf825406d886d4fc47c3346e9c601dbafae8599df7af22d05eabdeea7d9abc9096a21989a507aac82105d817d669dfcd5862472e98ca052bb082396f1c89530f01a032ca59eab413c42c0aebdb2f74c37913a41688c6b4157bfb6a99be32bbea22319146a7928d9fa4659ada55b72bf3839a21e20ff17b3f8d5032c94f9b301448711ce109f61b4dcddf3751ed1769921582dad5abccfb6001eb9ae4bec8e7f7192c5e72c81d8f3f2746165502852eb711c926fa125400ef75dc270dd7c931a769e4dfe5a71cb1c9b4175ff9c0a818e5126c3d333360b4c56deebc9880566263a2808143493),
(0x32a28de909f26c3f4f5b7dd2dc52bccbb2a43f2ca062f1665a1b6f4063117700ccdf60452129f917832842620fffaf53fe2c747644e74fb544101a9dd9e8e777748c62c587afd86613a155eca91e1fa09f9720610881303a4435b1b868118f3d5d414e166676a38b643d939f2cacaf6caff809de45d7b0d48b41623bd3565a5c7a30d8ccb4434f98857200f7f1c73db7acfb3e38dfb9336bec9cd7a2d8ba51d613f19a1e32849a0fd8444db188f1700467565a2c5abf9e9855b85618bbe3321d8669cfa444376bba6f227dc79e7dd6fac140e098c3ebd45d1b4e7e0663dd4aaf85ac5a1e4a27bf9fbc322e4d15858925dab4de32ccdefdf85ba7e899ed8b2709e2fb525ff210e14a09622993c9558acbdc11a879a7e4490ffc105cce894dde0553d25b,0x1d2b0052d7c3f881ecadddcedbf0a4a7e87df6dfe2e75f5bda1889cdbd5e24c3b6b3316a18eb38252d0f7a7e9dcdf15ec17c6d3d742da4d4c8e5fc8c2cbe09d559d7db4ce13a081855aedce3a189add61c802e800289ebb531d9d1af1ab2cde0784b83be20aca76a3170df7a8a8d84e072b3faf400ed2cea1369536706d6bbbb9ba73e480827f6f3929d458e990ab9625d92e48e0b1fa8ee0c5134386cecfd8d0d4a38eb6f396c2377b5a7304f2a1d3e1191113c3b28c1d5d3633e1a612dceee24b962a2074e16ce58f51f4cd5f13e549cbf6f65a15755ed6d07e2d51a13038bcbe93893ed87b3a733fe642d4dede10e2141ea72d0d117603a01460d7d176863eecbbcf5333e7bd3923b8aef2f3762eadb401bae8378c04c79ae9cfa134f0551bf63aa,0x2bac3c8982fc18269494114f1b183666f7797e373c956da532d94e6598013f83071c8ba8bbd6f116bfd423cfcd20733eee0dd30f84c07001b6b3df306c9b28b343cf1692ef25f9549f26d40037c66d96b803f7dd2b9ce386dff8d4b972428d6682bba18d1958061b1f8606da3ab9d59cd6ed16f34d1252e2c588cda5f4e54d58eeed63e0beb403ba9dd76ad7d6c8d40806faf9496241dbd25ddee106ee0c6643d776b75b837002b74606dc30bb24ca5b13b2316e7499a9cfe8b98cf95aba6e0c65bad47c0a10b672e345a0b2d9e8636ad3d86bc7545e58cb088dc72bcd386ab5556f92c985450208119e5f98a6c231ae743e24dc4efec315993e8fa039adcbf558662297e6402e94e2650567649fa91dcac16f6bde35d7b74171b35345364a9357987e),
(0x142cc48ad9f69721399e742203c8f739292d712bc7e76c2ec7e6ee53a778f56a51a1005b8b36b93f5e420a73125fdfdb7745b6671f7429c2391e6a9ae4d2cc39986fef5ab4101038abd2483c4b620099ff9636e6a9637937372d64cf7976ff127328051cecd3452989f088d16bcccde54e1cd3ee8fd3f074af7c0d23d6346800d8af76618fd2d1b6c52b6c62ca5562972eeca790ae35cb9760ae0bfb62d28b48c2dd9b86e2057bc3117376b689607a79cf2316cf03191823bb994b3c966f270847cf8d5f358f934273ff8ae1268af25148ce4b6384c7f29a8e4943edc9566a4fb5aa46b3cc9a6d08a41228a776251f5cde4d844058217c78d0d7fb7e1db024bb2ad9fc819f373a138fa49621063e87e384c3f6d0ddab8bcaa76703cf7f02634f6f21babf,0x1c83b62095a919446778db717b91322e2d068000f8325b4bfa3f301d4edb7b6640501d75686e1965d78fa7c66f735525cf5fe3374bc07cf8581920a8025cdaa009b83247daf9424ec7ef64f7f1a01f9ba2359471b42727470acbf9b932ddbdfacd63c2099075505c9753c72a4e45cdedd5f3432add1e30dfb3132ae9939278574375964634c1ff368bcae305c1e693293a209fbddbef5060ea03131ad022f626694c244fccd46811dd2db0e5398e48c72ce473dac403924d7dcd20197a39382c7f8b710129d56a27f6dd8ef38ebb7a6d454c5220d3d868d2585ed5192817fa82c5b415fd3263c0d3e14bece69acd10f155a810f85b53e294e8eb478693b83b36e8cd81ced01a73a222498655da54b24d95bab0c50df07d1925c6ba63db04f55bcfb000f,0x105a06b56d0048e3ea002ac687f6418210944a4f3ec9cf3a6cb0ba0f5a69f455ed6026abc51cc83aa7d3ed6983ea2876ae286d3205678f99bd93b14749f5d2a7dfc64886e7ad5968a9fc5d30bca3717421128a0c3614ce2cf2d3f429b2326570945e959511133481d887318866046bf0dcd5f125d43fe4d28770ecf016caa86d712d4350b455167e0876c711509bfbc4e863cf70b4cfb1084b53c46d8d226f2fdd9670b0e8348f43887b208c09749faf63751e2b6a15b0402f9c1ce4770f6b6666786856f16ba39fe95ec3454f05259be594691a93c8c39980fea96f68c2303c5cb182aa95f4d1b4fbbf4e9eb32bee2c9625e836b77a635fb7d43a177874aa1df31aac73b28ab85e17ca78775ec515248517b8c3b4125f224ba89fd69d91aa801d1f5f96),
(0x3a3e6be089c2a026e271e6edd9ce8acb5564f337463dde9813f1bb4119b0d43ba1e0841e6044b603e92d1adefbc3a08da426cdcfe8f0d74d012e5be03b9e7157fd9074cc5a8b6ca60cd767f3ffe9f98bc5e30a3f27a3b39fd1e172d8153e13ae5c6b00e68cd2773bc51c54fb1b492978343a4accc8099a07cbf452a6d9ae3161734f495404fe2638a88b09e89a079993348f13f2ec02ad5d4f9fdf19a63ae3dfa36438e118d765faa808806c9860d6d3744da1149fc6567aa342c5042c9c6762fbf884d65b1aac7d9e5808e5601ffba855d9802e92535d79dab36f7cf64fb3227a71d0f71461bc49520eb15f34691130745b5f0a938274f2c6cddb94ee31beb9861e1c5abecf5cd4b846c113778bb1cf533cce914a18599de070e7e45ca05ef49dbf98596475dd,0x356a79ab1b198250e3c62173c8e3d03f04962b902b99e5b0d2a0599c41c70047c4f3a16b53ecd8412a70e5bbf208aff754ddddf22e9d2450257069fca9846ea660bb13dae7509b7fe6ea0bc1cf37f45e5ab3a82b4ff98fdebd24da9e7201909fac706a154d1d829e29a99c271f0b881a1c52ffce67cade43d0197e74cc99db1fcafceac12f3646c3887845e07645f18fffe11a28e24b94c0875f9f4a546216a6cf7d79086463244646530f34960582e15eafd6dc2d037dca343f2fa29c381303690748845d6bdb688909e8d8362b0b8f9df46dbd3052d46cb28239c649ceca61190cb610c413a9fff7d35c11d7e89a50de2fda25b1bb56a18adf19fc18cd28ff4019db87b5e015c0faab7b6c00cf1379251fa702de19e4c0d7f7b318ac9b75f5e2e28c0e2c6f05,0x1601f90dccd5a17507e3def6396428e62a05ff041a07a5db307db458203e513d00b29279d33207096affec90a6d3d66aece8cb436fd80adf7bd780da0f484c94388bdbd3f9ce9d346090befcbf7567540c68d6bae68aceb74d472307061cbe0ccb05c5dfdc2b0379ef9e7a5997086d66feb9cb62644cbb872c3c811caf3c0dc1e81ef42a4b817382490a1afb9480994f1e549fcebbcb4a1873f92fa59a394512b23505965cbe6e1cdee3c653e253e452173fc3b33ab5a5495995f716c0509e9b72a0f7bb9fe9c9926b7d56a50913ab1f6ddd94bd9f3600f290341bad17a4ab82c3478f939548d6fcabda004319f89acf4073806267d3451b7fa95f8a64d4cd4037c01c4fa6c0a03dbf1b5b9b00d147dbc3600ab96a8fa3bed0fc10707130e0cd10750003b7da4d),
(0x62bdd2e2a98bf381ebe5197f3b40274cb6c52453b514e35dd1cfcf745d8dc7cd186e9ffb7f347c92a14e778e06d1a6302049c8ea78e84d008c0097c225129c272bdee60271805e3181c52e3ba7daa90ef57ae75f11338684f1d034b254033d5d98ad6786dabcce23542a0811b442084dc88ad2cf2b20472137c4341edd094fb7357c6a507076dccc0dbbb6cc5520e25b8f1a8fd0f0035990590d481e678f32a18a13129dbc82ddad465e870efe10901ef6371d1818c16b0f893c2701627ce1b655cdd4caf2844a8eea4c7b6dced76585c54065c02070e44968bd8e220b52ff44daf44b7eb46ef786a464c46371e4c9083b5595e826f1808869548d9216de7d568a33d725dea1e612834c65751edd1f8a539064394eaab275223db8ffb9bb7067271f701b1c7ea16b,0x4f4a215c0af7e6f38d96b04258caa0d9ad77f093e52fc4e5fc46d32a7c912395af9896835c9e095da0287013e4f5b9d8b892d13a7ded22f07ff962c11f6f4ba5133b452434d7a8fc147c3358c085d3426dbc9c10dc7d361ae64a754d85d87f8371e0d0b6adda5394c36613e157482df4541b6cfb52bb495e243f7c2631fe7dfd3354b734d07ab21f67dd90924864e60dae2bd1e3950cc99e9ce4834e85c6ee07945abec445be68e8d8b6c22bcee37939c2fba2860d29edb815088f0306751716dc522d360c9ea67ca14087c98b8984b3bc0f7cdb1d5b87df046faa417b8c9629da18f7969c551b5e3455c2f14e3b444ed79827f95484a1670458f65ebcac09da6b9c4198f0b16eba424719192e89b0c675a545b5e5c5ed0e23bd24237742bdc200477a612adfbf3,0x31041cc3dc67e3dcddc5672c27a24f013437a32adaa44c242e450408154306195993fb86a15f78c7c7c112c4cff857b444e9f616c1eb716e17b2a2a71cd36c2cc266008db8ffbe617534621cad18716b7a7868ec9df99b70b77e3e77140d810997ee23ec38caac5672e43d49e0a31c574a04e760b8f1536f8b9be50e3996e48bc13d032fe0a437b284ad3f7f205862bf275ce5347ab8ef98aac0ed5e635b6127782bbbb166e85de03960ad1aadc90ca55c1324f86971b3254acca980d5683a75e965e7e934c738caf6e446bc47a24050db66cc69de54d115fcd676f96ed7846cbde0704add6c41929903b1f207a02111c131ba4aab856dc8c4744872e25c6466f0d818b1e838e598cdcbe124f7649ca5c8a471d26afcaea6d3569856145a5dde44d47e5dce5e7059),
(0x5b08ac1b2951c2b46970c9c777b3c34808e84080acad8acdd0e27860775ba1fa159c70bc009cb360fe4f6814c9745a24cad9d9e0d1c18d120245ad9ef4ec152df9679486be07cfa7e95b3439b98f3a21c38960a15b66a9176e16fb3f04afae7ddc82827c62284ae8beca4e6b7693e72b08ca979b043a5e3c713e79acb552c132a8531915cec7f624d30f3bc620609e24cd4328e2cda5a1503d792e1bc6903cf106da2616e48ad7e9a8fc82e65cad8d754c23bcf523aa7b6dd085b78de2e384ab091e3143ed3c6e28e3c25783e36f9e8cffb4995f6e6e239adb40f06877f69e1dace90d8c83b890999fe57c2584cf85fcb3e1542589c288213064d0e88d13e3a6b8ccf1d7aad6a986f81064c7314f74bec359f8d74fd8029c65b4370fdacea4abbf5ed53a7408aaac76ed76068cace114b33619d907,0x385b7a1f61a12e8fae2e3304dba7235f253a5bf84bde1f992600c80bd740fc250fde76dd9ce25d407d052074ba055d1f62315ad80a4257822241a1f2d7131233bf23a48e9d7ac78e0be025226fbf08b8ac978bc1f134c5937eaf5b41228714a0497e5dbd1e1d4d506e4b0d3749567c2f1cd6bba872d5d44289986a97211f8e10f9bd1adf31bee04a66b444d4c8701d3d6204f877549e2655ab58353ab3c688d8afcab6104377efdd7a31d11d7fbb024db1c7d97341956cfa6a168881a3d31222d9f95a708a5356ecd2c5a4409c269c64ab47085e7bbb25b7eec83a4c2668e4cda614d1f5a8be5c83dbb204e04e3263af67c1bdf32b33fd2425c4a72dbc8877df47f9aa3917521b486b7cc69dc49f8c6c4f5bd684bc6e5fe3ff5e489653c575bc10016adc542f0496941f9508112eade4617e6dc96d,0x324e9ea3b15e7238f79fbd7a1b9b094df86c72a57d647f8b801c20b7e90095191d5e98d5fff2143d581a58719e3642145eb0b56603295556328deda1b12016b4add1d75afec556601be5ab1cc57e36b7935624d07c7cf8df683ac2fe95020a251e265819850df121fab3995f5376c9deda211b696dba52c86d4140267ba5b7125abb1a24ccb403fa9ef3e140166de2ee514d8c14648e7e8dcd6848e2c87448034ca56b6be2663c5a0b7e818e18427fd578e83d6a4ed5ed512fdae7f949f5ec5bfb76694f73efe74ab70a65fa461f948e04e50a17f95d53df1820c316b69a533f9b5ed9d0a32763d20db76bd177ecfe9b258a4a0a64087beabc96fe4cb47cc935e12748c550106d26d09a4d7d00c7e9eca3df2a82a4effed2c4eeafac293358581acdf161e3db23eb6a6e7baa8f0c126f9917b3a7f6),
(0x82dc77670b6587e35792220ebc1268b78ccddcb8f8397787dc458d0aab93b8d77f10e20e40e141db6d92259de1974194e39929332d863ac9e344299480135e721684e581b12b3a815f731b12fabde39089157ae7f3639311ae41092a96bc8ad4ecfb9b92cd19ebae9242d0ba7a749c4ddca339eed613e776e2c9cee844a6f5b8d1f7740f593f71d4ef65e5ecce8ae354e7108ac6079e17e3585e37112e72320fa982d0753d7a1615fa21bb111755c72930fd8d4a7e61fbad0f3ee040cc15024166bdd9ba5cb016b9eb079745b1c9e80cf7cf8d0cefc858e34009c4f763c41bc61e609d2bb66dda93a43fc5ad861421a4cfb96d5242a3376975f02d78b73ef442ef13993adb78c1b05c3c1290d0d35b0b3c9cdd0895d2a7f63bd8f671ab8f54a7b5b889854028a6a88b15db7076de57f6c636cf5cd51,0x47f2f5692648415c5c78e86a2e206d3714dd593e24d3a41280aaa8801fde8b6e895130f3a59351b4b07a83cab19af784cd777c7632322503b1ae59372a09551e4a76cd552522e6f6134259cb708deff9eaae680c033058e2be287094e07f77d39fe0ce20354eb2e3f42f0203a49540775ac53ebdfd8e5a7127df13fc8ea9f22f08d68c9d33242bd9fa97da848067a5ed662903bb63321be50517ebf4d17655a732f7bedab2469a711e96ff65e9ce9eaf0550e41a34cdb3f89593c9f9a09c75890e80a21ccb061fb37fe6f3ab4b73ab80d4fdf11817dc12978fdcfc72234e2be4120ef15b0d0ab13ec07bd45fbd98fb1765a89249a3bdee10552fa3ad8e25ad1db3efbf4d2f646d4a58d3a36723dba65d99b262bb4a9117a5498e9289b74e086a63eb1742aa1922fb5cf43d7e3f5e7e525c9eb4c60d,0x157329bf26e1480e249022aa62ea6a722f52e3f63788997fef6f34f72cd5a08ef97e841246a9610ddcdd973b01102f4a6e9862b13200e8b78af1c977b1e320cb55d286043aed9d2a7b2a1ae0fac8b7038f7efc595f83bc0a2c6fff1e4d3e2be28843b52c03be9772729cb6d97e3ae628a52739d4440844454fbf2254f5fb6a828d45014032e9c3d78e88861c4cb126d441b2e1549d9c78cc0c9199bde435033f3a7bec36a0b0ecf71adc960de192fd0867c1e9ca97cdc3df427765e501a05fc41dff25f7aa742370c58f1477befbe67f6acb04c99e1911c34f9e774980e7aef073a027f44c2d6b954494dacda02638b270f57a4ca1593228e6ba3dac0987d909b032529012b0f66d93ebec74d619bdc080220aeda50e7143f2a2dfe20be1fc50dc90cc1980076abbf1a9eab808f8ff92b0e4131c9b),
(0x1bd1e4095944a2687bcc5d6080d907d6fec1281f373fa3ba9cbd90d63e904d3f136c295f7467e1c0ae143c8c99460e857255ac8ac2250450cf7c1e573c3424f799d412eb40b8938941a1922a5fecb391e2afbc6f0d4717cd5ab1e1dbbe5aafe03499d0a0c25ecac6be0bdbb003ed05fbeecca640004fb426f3d0374cdaa6d1c1abf8428ee07d21721aab452fb313fb3badfe83ffbfc85b930712bd2f5f3eac41d91c3c950adde95b217cb32608db7a17c1400b267c443cf7e8bda0ea324b0e838718e705a522aa36225336ddc61607121013f979171bff24a97560f2498d2636734a19755b73ac4490c31caec039108cd06c46f05da837dbd40979bbd6621ad1025a4070b4631c0d15ebc1ec30a4a31553ce2deda999ef1a5362ee3a2ea4c962aac1a07cfb6b889bbc046ccc88fe0dca10219735ab7bb771ea09,0x573235157915eb7e0d5076fc8ebec4f609368540fa4819f61f6d937cdd8fc06a912b04cbd09c69245a98bb08a1aa614c8c90007fbd77cc1f473381cf950477c2a5462930b313fe107593b9bf676ed749ccac3ffdfaa818c97c7be3394248374ac9173a8904aad4682451206adb8436a77bb4da7b586bde20e0d4611e7f8feed2bb9aac052afd750644059c8313acd437686f1e81b2ade1b75912094825e20a8b9c33e7856ebfcd1d9cc552535f7a19323200f85636c9c4bc888294c3fbbd393313364fa845ab85e6a0f5bddbb3bcc0e2c2dd95594458979acccb60e072cf4fd6e871feefaf2b12655ce4aa54b6f60d14d3e5d8aa7f6fdf48d768ad58140d02dbdfaef6ce379fff667846fc7e739bf4110ebda750cc76050e4e282c886d5f3b949964480ddcff8e74f58940ba5280524522bd59acdbde462b21f,0xf03399ab028a423e2f0a1f0b581187724ac8c70cf4c7a050ca9ca8a13131d861536848c8036553be5f2ad2f10619b9b1467fadb21498230d1276a67f189c02903a790b3e3c2097df30a8c1c07bef6c51ff2828bf07eeb57d004fd1d7241113ef5ae2d286e146a359687122c443a87aa2acc75ce0004679f254429742148e56260e83e97efcb1e624897e659c8a060d5655496d123db7ae0de32ef9f68e3831fe85798ae139aeb3ec48ad8386632d53239d6effe919ffcbb223d2814a18547bd224f85b2249aaa93ba88cc3f4bb5f1b1dc5f72e61218aea58c606376ea1072b34a341b63876e3d7f7962ad65c433ae956e0669df43cc0c9438704debcc3a0f13aca38fec57cb278052b1931f12de4f7d69e433aed712368fde66a306e0d01a5f0112e1a7b007c1fdcb210b6f03a4d119f3dafaf142220afcc05b),
(0x89a18b80b3bcc3d0e3ab381fb0e961a138c70ee54f228c6d598136020cc5b6287b96ffd5e3c6e3ae4bf97c322e989ea9b8a6c9ec12f16da1d2f66217bc4aae4796b7ffae786c25244cfdd60277a7c5ddb16b6190dadc4fa8b89fb1c05ba93cc2993e91d97202554343f30af9252eb1ce5428325e80b5cfc902d391c36a7b87ba0826f888191772aefe28da3becb2eb66273ab0f168c58239339b98ca280513cf10546be3dae8b415f5175bfdbd42a472c868bfa7048eb0a36099d389803d874fee8e07be053193625a5141b7ff9d85a04ae9afc804602dca28a1c078dd27773e1015944b712390e35f1c40c6a819e6f361a43a9b42e983155c3d617c27519f77fda0f9c0c3daf8ac76fe6b5e28f578c5da69b7e6dd5b55399d309c54be3b972a5122a1a7d01fbe0eb0caefd2ef1d41f488015ef349b8d76011d6b37f1d,0x2330bf8d6dcac17b7169115a5a48fc4a1f08eb44331b14b3d0389037655c7856905730aae0ae055a64942bdc07dc3efed9f9110fee933d870a742cee72378ebd1e9962720fea853b4a1d8ecbfa05363ad276b3828322a0edcfe3f902c8b241400a9ab41dadf78e3f575ad4edc339c0bb021db14e9545a964f9593d8bb60947bbe4e322931b913d55e08cf7973924b03efb1cd5e33f698ae8f2571c79e1442c729733be34c231b04694d16acf80426438610fce6762c6c4bbaf2ec1016d19d73b34d7d5fbdbbe625a465aa76029ce3c33c998c3a401706f341529c7f63913902df5ed9bac8ec2181a6bd25834dfdff6b500ea5411fb15c859331f9e9a2aa9bc3460b567c33af8e5acb6f8acbe7781ea181d724e509e2f4caf490ffad7371377f302532712ecfd7c1ee872ec607da4762b5bf9eb724394efb2903818e71d,0x87b65e382378dc7e318e0983b5512bbe293ed87f5d5c70c30ba9aa83d3256e787bc32fc2b0fe1e602234d1420c8b1f5953c03565df42953558bab3ca676bf7c93a22b08fe05809fe8563187c0a42667a4a871b14ffa1dda7a0ae745d3ad066a28d5bd85832e75ef9a563491a7f9b613b766cd16cc9c0803c008106ac0f337bd73cf73eb07ca6f1fb236043dd756ad14f944fdb1e40fd207d03832ae024332a332a972f3536acbdf036a962ca87227c2e284b8d2dd63ff6b272a8cdc6e92a44270b4e37e0d08e1643789d49cf38ec0d0277454871b52465d640337e957393d4971614363f330269ae70c72b148f16fbb9df7c95b41d2090b3312aaef3d48f69fadc63d82d9c1908264b6dea4da61020a5e42e965c7cbd7734471a927b5e5720c94fe94a3c9541ff5ef2e168a188ec9720003baa06389ec38edaada1be0a),
(0x2047bdaa312abc36ee1f5b076c37fa96194addf6c7d5c867f404426f92f1517b3a7b6b12fa90c0331964bfdc17a04457cb28b0d312529e1dbfcb91e3ef7a9f902981bd859ef9aa064b30f01aac9fadd89202bde355f8b4352dc5121d366374c215b379e1e2ff1ef3bf9bfb0e52b06c7d30a9c91def7d002e71bd223359fb2b248cb45d30eca129b53a2f5c2021ad69d967cc6658c25c6395e1a1282a4327b526f998761fe3616c0b74c7f5937924b6309a970526c3f33a3207068887215f2d982477618af8266b05a754b092d92c1d8d7a2813abb3331a58c44b34b4f31a6e28569f77896a69c440ad33d368eaf25180d0771eac9af6b1f97e968ca51852eb35398ed30040cbedeb86bbc0efdb52b59d96eca6d91923ea7022e395c6e41d3d16fa8987fe8fb5160e387fd5a35e59156f49804e5516facca280e3fb36967700f0ab343,0x10339ad3014ed8dcaffb5ec4451a227bcc5d67fc822d9205e6cbb787a0ff93df0c448c901e178086f19963af81efd8df943e49853c545a6d2c921f016342de5bdac9fbe4a272df60607d218adc531a963b4495368c6c0e6367e62c94dca87cad87d691e324a62098ff10b9d532fc040e3b6d6d4f0d577f1dc7d7a8e280512d380a15ab91e6b90e3943066cfe8212eb9d4b00177f370a847c1e9f21759a742e4bef0c7969c8439b59b858c17d872c4606e860513b17d5968423fd606e3555cb5aaeb9d08a74fd7984705cbbf3131bfc8325d765905c0880a668174b48df2619d3bfc8d5b097ac0462aa1a8bc3f2b1d8fcbb71ab9094b1991fe9dd7735b66aaea0b4838cc84f70074f67abb36f6fd8379d9e1615b5bf96c88c2c2ef78aaca7c552ed86d93a56009cf27cde5e0591685dffab4ed94183490145ed1a9ce318c14b87a58d2,0x15639476a173c91adf6ec4d6ff6dbf4f773afb1a030ca6e1c1e57ca50cad4463bb1824f3f4558bb936df5cf60424e4a482b00e0adc2521f85f01ad6950b47d43dc290fcd9f8f5cb0396159774c1e8051b9650fb0a3fe0389269b878045a650e0e2829f1417c755f8539bedc6288ac44d97dacc9cdd9cbb3ca0aa69aff013e477d96cec4a176ac3eb9064dcd44e007284f621bc210efeea783bddf137ed54fb474d61f7efc2f9fc22ee40de1378ef0a269783cf323fc2d52d1a370a2614b9d925b18aa75ba071f0cb1144df146a82eb68325896361582b07f961a52a08f031c483e49a7ce7a1d866676c77d88594bde13418d6b345a7c5e262e2f2174d963c5cc7570e8b5a5ec586f790d28e71b9f928c07756f72632069f6ad12c534a25525031bebcd77407324df016958ec94f48b21382ad8056ce5bc67f04637c3d347106ea3b7f),
(0xe52e144ea304d4ec87c45e64cbc083769dd80867652e53e719332fee3457406697f5c77246465db52a6d2fa9b5bcf832a8f655ed6e8d6911c76ea9a32e6c72c5992bb4c0e4aba3192466d6dcdde8017a92f8cca7d4f0c50e25dd2fba3a119e6c22b9a865e559a91d54001787c639a080c8eb269c1c82e6ce4d10e543d561c763696ac45b035cb9be1da238c561abf58d0d1ccc17dfe93a9cc1e6b0160f9d37d55055f028a02e519e40d2bb9652174cf21d5bad962489d61279d592cd116bdd3e3b39525d8680ee15281f5c7338d1ed677a67588288196137ca4d504437480aa52027b23ebd06f1a760e31d002d4077286b5c387ecb6494f99fde7a0923d2b49ee532835169cd5571525b4b220a10b9a09b6af7e2d522debcf3bd164ee6d0ef91d1a5d0ec10dc6ef1cb4ffb0f0f704566905968debef865b0aca4ff89bfe2fe1854251f59d57abd,0x485f8f1056c6eb339a8c7e9a7073ff15e9aa1a1d59c5246fe6a3a6f3a062e1c9d01f6ffdd34327a05a810f3639af36e0748b8b794acb1b785551d1017f93608c520f125a51f4baebc45b4745f004f86aa059d4a3da355210876ddf88f30e6e0e2f02c27880496c245ecf854ac478331071a8ef5475c267a1da9c7f6fab09b81e5301a863a3a9f0f3b31e82346338c8752240da17379358f89f3de49f79b5cfd9d950c99bd1cf8d2a722ed66f6400f8a2dffb9947a24e02259a464d2c2e404ba5408055f2ff5153b8878252dddc51d0969d8a3070ab9f8b888c9d3fbe6283fb6630c8e95b1e43d1f55c8533fbba155503849b5805376bca7eaa5f31462d6a9d109e680cbafcb8f69757b4656a2599b37ac7748bdf0c425b831173588db761e7ff0b2cc001fd1a71161f1a18a0f91d1cb32b49b4d0cc94f83fc256d15101f6b7ac2d163845c531d1,0x1f4acd6dd5077fcb4556f53b5013a13ebc3022ae3512d889e0e0f24348c5e4e9f7d3f0378337e0b882d631f75b5a97904bc527007533400254275f4b321d310aff3ed757f57f4bda25fc11d3fd46f0f8802681bb6cf849c389e869dc13c77e3afe1d1c261da88e1300dc896877f776ef0af5b248f2b4e08f00184c7f6a78b8f07ef296ae0bc365c48772a21b3df3ee6095048b99895eaf37fcd8ca4bfe28342862ea47a0e158facb997415b282971303eb4be7ccb9172921d401359505c01e96982c81e7cd526e514895930c4756cf5f0592a7305a3751aba99f328f39ec454d03d5558e1f99a2bb9e81cd8299e731fe566c5f512842d010caa338f107583b16de06439681d143ea126625d70a16230760c00307be95a048932d8b1922b8218d46f2fa3123966f3499460505c453f6f59b4461b9a41b5e3cf9b428765cce69f8a0625436c88697),
(0x394b8513a8c1353b21f1179932f020dda7760219d94b94f9c64ccbfb8d15d019a5fd71dc9191976d4a9b4bea6d6f3e0caa3d957b5ba35a4471dbaa68cb9b1cb1664aed30392ae8c64919b5b7377a005ea4be3329f53c314389774bee8e84679b08ae6a1979566a47550005e1f18e6820323ac9a70720b9b393443950f55871d8da5ab116c0d72e6f87688e31586afd6343473305f7fa4ea73079ac0583e74df554157c068e6b9c71e5105f70e6a47c9fb4a5b75f2eb0e570bce86bb77692eee8acd0740c81b64eb992de0cd35e230ebbd7926700ae928fd2435a6ee7f82e5083a31c7bf1896d006cce91c22e3aa4e7bb37259e0ef60d4af0cd51d21b7264a75f4aa9f021159a9165f10826cef8839e579064ebf780028a18940fdc292355a61dc63dc28969965265c5ad3b32d6c3a580c41096c8837b20e0d2436e792291213490ceef688f033b1,0xe6c387e56f27a93ebdf8f4ae921d421affc6570cc9c84cf835276fb237d521164a5bcf7a456b1b876b05f4bed140915c2bc33c90c741c676d358f666e1facaedec724f00e482b2ff33c20a4b7e2399efd92f070fe4e7ca6039f8cdd402543bbf40fe691f00b1f84c76579af4641ac94363a66bff196f1b4742a4cbb75e2166337dfcdc2aa18656d4a0d61d25cbdc2fc865dc2c26821d63c501bfdee377b6dcc2f6c80324044238aa8bfb2a1a97f758dbe3ac8437b11fb016732cec93541021f3af807a8e1ab2d98aa5fa7da94bd1e7d405a9812490569ca4cdce484e0829a9b908f76165796fa1ac301260d82f18eacb87c1ba44571f818b8572370b1bfd01cc9d6044f71cb6e1e50ddba7a994ea36425c2b47afe7abee2d3b44bc5e18c1c790402fc88b87b5fd789547b06c412951b849e291a86d23d7ff4a55d96492ca8cfab66c26941cf684,0x14cc11a7cbce65dfad3e34973b80f41364d69899a2ea7171e91cf3ba84408230b0cfc44c6bb6447b9fe9315c323f08c0c6e60f3cc10d0c83ac726a3d8b111b6e40a947578c7778c32e8165e2866bf2dd533864aa99b190113aca4342602bc09bdfd6c30969c3b2e24523ead18feb27a64618a08da4775f5085435d2e2049b1ab7bc70355b97f103f851235a602dc3a34a00909f382b2b9e8cbe0c824321e52a3edfc857f755d6abf0bb63cb14743361b5a6fd250ee693bc795c2514b1cd2762a63bd0d9677211c74c372d50a75e7ff37b85748aed924b40a77a6feec94526e8ca3acea125f5e16a2757c198b7519847840a9e5894855c1873ab425af62c077a916196e48a4e4886ae494aaf442ad3c94d04996c9bd2de175a24c0c31cb95f12d59b7b53586b916a91776903931ea94a5ffbfe39fca86a38a7e28d1c30b529bb59c68d7b5b8824b0),
(0x18ddeaecfe63d4d37ffdfc0c0596c1a1b07aebb32a6828a0f7b32848b67e11e56f1967a149e7fa6a6128ab629711814f846a43aaae4a6917610abc2c028cdddd31eb600db3b938a60799851c1669562ce74c88edc94686137e9dab57f8a21131719f8d23767ea38e1da4f7bcd0db6ad3412dd93729b7a4d751a3a38d1896510b12ebd1938030067ff2ebe6e7a5d48b77a810e4a616fcba9ce0ab032aec122c4d3fe9f46d40afb3cf01091c2cf4df6c105f1d35e9ca995afd5ec1f7041604a66a4f56880e21c5e03e6739709eeb08517f94fbe5da568f7f060d9f6fcf6c52ff4ec78f454655d653d861dda4fc8ed27c141b7b75fd179f30cf822e3c991947708315d5b1fe0a2696b80c19a5f7217b01576a01189ea1580c329f00a244929c9534c40c30afe3b8ffc308551a16601308b7b9fa25e0ba7d4ad7d5115d7eeb163a4627449b2412638be7aaebc0411,0x6184fb1f5b7c65cf90ffefea23a4e232be60e8f912bd13bbe08b0b35095667bf311ede03248743533eba0f8b2fea144bfebbb70141b2535da46000787d9ab758153411e65e4701fa45f0f914c374e140a581e562caea1b09e23ab92f92d4f2fb36c2acf47107ab32f65e3c4740a884fb28c8c67f777755efeed5fad597cddad011ad81f7ad712736f4a80f3de08480e646d30b0bbf3e606e03450c26fef9153fec5ed93e8f44c600d21f43034996e8be4381d5ec9e214fd7b12f3ede0835c7536f014eb6f6f6cad2df274a2cdda4d2017fac22ad4ab7ec105def7834a3bb815630826319bd032593110a3fcb36ff1a4eb20bdbc0ee447714136f3d233576fcd3b106da13e890fdfcc734c7a89ee465d7fed8e4b692271bdafb6a83a4c67d12e49ff474fc80d9c8cd491d78d90578d5b5cb93eb6dbf795a7b280f7f6424014f409a270ef769e7ff9e1103215f,0x123c37f38570b8eecdb1ee8ec686e605f8472a52f0b0a609213d725076788c66e6404d86b3aea53f3ce12e5c2a56b1e67d722da2bee9104cd0b59ce9139409e853e79e9abbe2e86379d52812c7fb0d4d646f3097bf0d7b12b4ab32219dad6a452016eff10f84c0f816442716e534e395d3c8c9fb7bc0375a0ce25411c78b7bba6984d68f7d690aac50968920701381a98031b75a44a1b139fb21a43d6a7b8c66295d066ca3a3e9310f8d20a8957bc1e6567311b87ef073dc670fc7e4431a6e51c105408f7f4799169d97e96afa32714422f0edf4a989b736ce51ec1c8de4a88eb0786f78efad07747227c18140fa06f533728a2b867efc40bcfbe398a70e497adc5738ff01497b8c11e8cce4bafc064fb26e65a13ff416edbaf24a16559124a56fe0c08238428c39fdee8fd12f5451ac9386c6bef4f6dc9d7294c0087a7ebd71b3aa3ec855b00da03e7362e6f),
(0x4e4923c77a1e69d497c1a7ae18d84c36f787fa675c51496841ce95a26a0584773d730aaf549bbfeb473ff90db177ac0845ee4a67261362390a11bbc6cd4759b88d57f1b522fdecc7318cdf7e1cce3ebbfd6c825418d775b8ff6c7f9c434eb80098a53c64d4db4f07387389acfdc5c49e7202470619e595839d941ab40297b9c3cce147194c5f31766ed38a3ee5a0d1d203aaaed4a1fe43be418c6148f0927658726698f0b2d524138497246c5e347aed20a90d10c63bfabf0ab8604fca3fd362efe4d509eb3d8894dfdbe4a8c45b355c300477c57d376bff0c2979afd2d2a31d720d4de7988e2fab9f0348988d9ad06302fffa4363d19e66e0d50c4c4303845accfbbd0166af442ec96fe296e65dddb5ba20826e7da5eae9f4a8a1c4dd1e55c665f8746d6ecc98d2e38cf3431b20c1e8c58853279d1b18b7a9400c12c2a2b578e77c0a10e5fcc8f0033fce953ce7,0x217c896fa69789df9f6904227962061adf1ec7ff3d6ff0762c2f12772672f3faa62ee5a4c466dbf466ffef49ef192e33e52c079327752d52cbd36fda9d8953b74b78a4458a715f2ec4884fd7fae57c42eb5d0ef7b23c16ae2e3dea483341faebea47c6e3d361622a630f65af5cd3d0f45b1da0691cc94aa37824d9a6b29a41b2806afb1fc267ed06bf2cbf872efd54cd51f42f43fb5160e11f76a5c3d2c5dd1eea34dcb0d0378edb7599aafc391a12c21596d7f09bf86b7ebbc55f00085b8b7b98e29f26fbeb9fd56c66b3591701a48cc58a1fce163d8ef1deb1a3e903b62f2ea9f5e147d850172ecd5d03ffcb3ece8efab04b32911aa399330df9dd80d95ab8b3ce85b188958fbd6bf033804e71c37bc8e246291d0a7e559d94445e69b63200344321aefaaedf59b88889e3f0c0bba914f526911a7d5ef60b3599ae5354f9a20831ee151bb51f04670d91227efc,0x4320deda955482fa84b004457e1b72149284b1826e199070c8c5869189efd9a4f8cc48c51b7bcdcc110c141e27b008c39d80a4f2b848f0f40a482a59c77ac1762d0aa2d77294dc0ddf68a4f80c4c6efef7fdd922e16daf0e1add5ad74cf73b632e3653d29161131ed444baf5802e16a235bfba07b43848204253fbd368e90b04771967d7eb188ddc284f8f0308b3b5178053aa85946c8ed2ae1644f961bfdd401849303c374e6f7550386f73a759efd6f43555806d6e1a16bff31c3d2fd6e16744d52ee5d268e2b88d844e577f203a79fc8c2e7e33798de3f43d7ec23ccbeedc7bf0eefa485d383ee81aab0ce9abb7241e21cd31384268e98bf4bce2627e144969ba3f43a95e9c3b99163c4ef5bda9c1a5f7b1efc48ccd81571190eeb410ba8dcafa28763119e161a7a6b5b15894d7cfbb1e46fcd1820d5b088e02266a04f19f975a214ea3f3357a589a5068ff0b),
(0x25e8419c102691812f5195e127013a8a20c0aa603dd59aa839801747bfd63dc05fd7712440628019e1aa2bb82573072081674bfa1573caaeea961ec83c032fe9c995b1f0ac02b155edcd694020b873feb191deefb84ccd285c9b0db8b93d8221cec671506626c44fc81d4e890d05ecf9c39774b0128cecc088cf5ef82051617dcd0e2fb44399d8d3791322581eab8b7c175f2fcfade4575aaaeb183aefc6200bcc1d6f3394a2cf18df3994e213fbeaa4cd409414a1776becac941795ab5553a2b6330f30d63c506bec71295d7705ef5d54a2597138a9c8de695bee6d17c627da64b0d82fd9d38d77f75123e24ea950d00dee382aeb954d29de647c327479336d5d72934aee55c9ddf1d3252bde9ee260be63cd1673d143bc12eb2557ecdb149861171c1dc44cc954f9524dfcca2b528fe0d556b0431048544669f882c73a1db6c616f7cf319de47fe421b8a3e48ab49b8dfe8fd85cc2b,0x908cce921599bb11207bd8a0fce424ae101865865ba43c3d8cb67d7c78ef5565e11ae1ae1bb792f23b0de008ce80c6a12f0935814e5aab73fe943bbadf9fa791203a456248ce1a39e5d324007b629677bb9cd6890c32da4aae32ffc383f4c6e12c3fcd7ee5a630070f70c25289228106652773aa447f82341d53bdcbdd98879667054fa6142207ff3292ec3cb22fe95d1e6c7908c6c8688daffafa58cfdd97d037dd008f071d5c761aaca08bc03de384334a775e2883dea07d935f0ef8e72f9c6cb84edaea937564ba6aec663895981d304e1604bb6881b2265e368f27fff82e2582668c5457532e0bbaddcb993fa4ce4994ba742aba59d8dfb234d7849fb8c37988a603ca46b17c080147e273c83f26b0fbc09f9a923426565ff308199894e37afdea8f3ab17927ce2b79176aafc590af35a4a56e237209d99e289fc17729e07a482b53d85a487c31b1496363906d503bb50ff67d9b,0x12947d1639888c0ad7549d26fdc60fdff5023fd1f543fb6abb0d9d1ce4181739c7a11a81d8b938682d2f27d16133df00cc4261380e518e260cf6d3f468ee595ed25544519beef0dbf13f31e0ddad49e5277ac95a700cb043a1606e2a8ad55860d8dc3d9b891af9e28357ae72a03d69ec54b0301dfce7588612abe67be91e1950ab5a4a288ac517c2dea77a092fd343474bc7ae58668af3d7010f42d5756a4bc2a7f3bcd589849ada12e0cfaeda3d278860c1d9f9de46f0322fd939fbfd4a4e611285219d2e2eb7e046a2b682393d1341c4b79a706235fd0298ab05268be1a2015844ef766126469752dbac6b7bdefb0ba6b003d8121b025ee23e8e43eeb69549d44d84c7dc318a0b9be9a746079ad6906fb1bc3c8e27c44623d8409d94606829a96c7b32a25ebaa392e0c4b41df0a5c87c923a879ee3c706e6af2e2001dc5104988b4b62d959c06ac738d45eced1c86176f8ddfd1d75b),
(0x31fdd7e66c5c9d0bba033c04b98c62cf814995b0840bdec1b234a8b3a341edd7df650339aad8e6a821d687400d833e7a2227d5f682a2805fc56692005904c403f4d4e67641185d162e6850b98e26c118f6f53b5d6bb168df26808b8c886ad9c9cdcd3c17e377480ca70c863e45a8bc9132ad90e6e3b6d189b96c5a6281bed2ee0398a1715ed6b82e833ff7deee1283275a628bf186778e23963fa228598deceb0ee32152aa18e5d5f102d414676759d48a9eaa67963e1be33a8cc159cf077706259bfab701ee671d6ef57d15a34204fa477c343db6719664c927f9c82a9b4548db872c9a16a1348a5c33b2c73d3ecf6da96a6bb26848b5f119aa8cde4b1dbdae5f5337dd0edc0565be01835404b5341fab294f752a37cc4bcad5da06a2fd6c7a604e01be5fc03c8a3bf299a27ffb09ff49554de844c1024e709d22dff131add33ca771f2b41f4305127f83429356b4191d5cc02ace05c2657,0x2f2ae5d23ab6a2f83cbbbf9ccb71664f2c3f7f71cba495f4ca3fbd3229620a10d3926c50d2153066f7e90d59939caceba9455a17b574711d67c5e565613d0cfbbd952cea2bc9fbc6cb9ceccb5a1bb96ccf180609c34172edff7596f383d7358dd6307d8a220ece3ff6fc47e9def95c227850a53495e9c6f29c59787e7fff291f7886f6b15e8cc93078c23aebe22c1049812b6b8a0d97649a0375e827cca6c6b5364e39478a3a8e9b7c9d2b22d329709b6189f85e906eb83994f8e044d9bcd98f3e0b774bebbb5e7f1d0e960c2bf4e2fdbf33afc905ca60654492d9d55031e3a9ff36a3878e15af5d80fe0062ff1dcfee6eeaf6ec86e5f48f1a18f4dc6669a637d8a6e3a32ef7d05fb4c28ae012abfdbe7259ede1fba687a07ebfcea71d785cf6611bfd4c834689dbd482a3e828466bbd3c3ecd7b8c0170633532282590f09bfad785d994071fa08e72ea95340edcb187878838afbf03defc7,0x5b1efc04ab6c10bbe92c1ea33be80ff4e929679c97409b7fa8a1eb6d3d5a97bf8f031c6ccd8084a7529c6af437ab7cb2bfbc21b42b1264de8c2a43cc3e1e3fad409517e50012b8f505a5ed72314aee9bba5188ac81c4e9305561bbaf9d0c1a59a400c1216cbc871cf43f33d14761eb7c1dc0a2f89c31bf9c4fabdb6917e2d26a7cfd5928f7475b3cf1e5c8293cd8f49320d05ba6c78a76f5ea6af43e62cb593acd0af2c0666ca5e1bdcb5b0e62c6c291869d07c40d73959fcd9b1c43d47b06d1411a36d8a4cad8a05f5b7e24738a965fcb7553a76ab10a1c6eac2a2e1a3175d41df0932a55f423e0655bdf4e3dc3e037ceb815c8c2ba89ab11abd82313f005f34db0312cfaed364b4f6101009f73fc5840b5c9da31a406b0d0c26fc1f1f9d8840daaad88b6511fc07f74995338bd3bc01ebc0f1940d66407087de11aebffcbcb10e802840286f59dcc73b065ad4c1b6d3c8753af915d069c),
(0x71f01fbd15f0b248fbf7c3ce1513a2bc7f36ff45a846b114b1a552a453e5cacae860c63a7fb3b8b4733e0adbf7fef2e0a34879a1b12dfff673bd3aa3d74df3afb322076dd685a5887a848d1d3b503d281e363b10ccb845c47e3401e774c79daf631eec91fccbb8cc951566985f6bffea219d7962be5e9470dca6ce4c6cfd0a6979aa4641cf4aac540be880a525b7afdce436744b9fcc25021618a9d51419000406eb6aef437deccc4da6272b057b270e4c18126870962b2204814bd4454bb829a9f077e9ae1292a5a9ac1215267d6b495213a49193aa6e78ce0fb9d0887a48c9ce5c609361dfa5749620dd75c72f86ec8de7563bd876717a713149175cd44eaf528fc2740f185d330e8852145c1ef0785e7c04b0264895460f244c3fe4ad360c7af9936ecde07e9adcd6c6080e0a1ed72ab54e36950a48be53030be65abc1647ef69e758d6c118666e3455ebebf0214a73fd6b70c4d6fed351a6cb278905bf,0x48635d51cdc5b5d099d104a5e577683cbb6153ef480e2540e6ad3f4f9d431b46dccdfe35c66fce9c076da184edc718014318853c70b8cc194247503dfd026cb6d7cbc3f8ab2e91b6135fabf7194b96f3cf0e1e77576bc89086569d688420aa0fd22dfdcf8ca35b37715f137f0b010b66f44764b2985ae2b9e5f6b517924e4e6a963e82b2327625d8008389727ba4faea7bd2bb5c78969ad50c1d0741482e33b1cc020c2d17f1a1278fb12081b3e647e1ad6c40c1652494db136aa7ee6e9c96652dbf4736c96ade2435eec5128f3aa56ba19307f7b2565b032d248cca201f01b5c165510a1a8421e6a3d4158f0bab5d8d87843417e6682ab5c4cf9da162eb0fba0e2a606b270c0c462aa1bf1aea87b7ae2e756b2b787211842fd0b17df11b113c79adf4ffecb51febb1a966647f38fda6640d5cbabf500d13cdd32b3eb2818e473de9d0baebe8f83817d62d1e3528e428492fbdf8542b477883d1c134fff2c7,0x3d01a9c1fad05e731a14e7db7eb3c75f09492b7dae94db02e92cf775b95c754bff0d1d9218f3fd6279d25ad5d21b26b0f8408583495d90fc44d9e5b6124709f3e21d2d6b9104c289b40a979d9c960f2a9d0f6bf00d81b518194779f4e1538afc9b7984e9893cc697c64a3ceae4a03b02efc02cd9db9c3c45092f4982210dc6e8915a98b2cd57442c61a9410ff85454ea9e2b780a0af210e4f8f5d93dc0d72ff9d60bfb9f6bd4417ca7496e3699466a28f97f0d9daaf6de644850edec99b1ff300fbe45936e268786fe66ea343a2080c183c1fc4dc15f4f634a5936241209faffff9287616ae21058d4b6778879b837b95cd4985c768cbfd169c31a9ab394cc725b97f925a7eea5b534234de0ce00d2f0e7ca276822ad68b7a05cb02221593c86d802b8c4c38522d4893791baf77591da2e87e9c793ef43359db84218d46b807e66cb24b25ab0dd885f6145e5358b0c4d15c3a1c6b7822667a46e1e3039222d),
(0xee5fcdfed1836a97567aeb5c4ab36d2319acb94fa51f29a159eaef6680f08d65c3ebdb28ca44aa2932ec68ab159718f53e4c744c6ad5cb770643804b6045fb97f226ed07e963ea8208c709d50ca40e7acb391851d5357422a7c2e18dd39f51e3bbc166132b20dcf7afd55e7d3ffeccd03f64dbc1386492d2217a5131ffb2e3850c44df6dd5e56b89f44be508c2e98d038449f70d696912db1de7886c24c48fbaecd40de063b55766ac61e208ef3f17855ea640a19f16b0b40ef0bbe2b8b7428a170b374cb1e527041a6d6e49b9af5aea3938a0a389ed7246564a2ee2b8900bc329e6eb2c028ed7343aa82a5a98f5cfaef96a07ca2f568d06d88cd896ceef39533985f4b2004756c21818b830f12d439a4c813af979ac483ceeb0668f1160b496d37271cbb44635ef3e5d6a2cd3f71e5f16b2398629a5aa9c3a3176d7d37dc07e7f6b873295b9bff00b5d1346e9e9eb5fa2b2469c962f626f023daacea7dfd807e65,0x8527b256df3aaeb743a0781bd32df813b178fb8833a372c3500d8f108ced18aadfa2ae0f0c9ccd95497aaf46257186d18a9921065834f04f214cc8f3c3a0695af8e1ac6bf98be8892cf85ed2370bb641d5ade68be93ea62cf3f1cf4ecebb3813f80980ecc6e531b7d0e180d5431d5c52b534cd172e901f7423f199eddc7d05a1971dba75bb8e2fb425c05fb2cf5131a09b5c1e527e75f787dfd2d17a53f947d09b188bfdaa347659d6a1ab692730fd60899c529fc37ec6e91f6979d5d9c664bfe210229de0aa2d95132f3bda0759700282ad7f91483791ab373ffad43101dd123a9c4310d5d4502227c97229823812701b6f4d6f02e149c035b9d1d7ec24f33681dae215f88cb6441ca90bfe6353e63ed01f7499719122e4f884cb1a2c8dac60652e70bc5e47e371ca1abdc6ec779a61d5ddb9205ec5338e4dd900c74dc1112327b1a5ed3c5e08114a15ed2da69fa0cb8ce8b4f7f7b30db01251e34f6fedead606,0x85a04767f9d355d06a667e9b0e994b90e40a05d7d72cd512586696b3fd2a8f0101e9d8f1855276eedc0a8beb6e2c03e71740b9e8c3a355bb7f40538d77e84bd229dd2be96387279be606c11e04576398b02573583242f42277fd4ebfb5bdcb8838da4b6f69e0563671ad1069d0d78add2f5556d62d7d74b128afd6fbe676455a3ce661c6686384ec0dca2701f43a3fd375a82d1541f0270acabf227fd2c31f04419e0c4165767f90fb81dcb754345e92d7dcee9b81b575c8c73faa00681aab87aa5e139b0aac3185b20d7a7f23fb841085969561c3058c09bfcec8696ce10a98a2af40cfafc54ef7ae77cbdbe900aa9fd53b81d1c152de02b0d410d727539150e32a65b02de328c4a164597a4df2c31414b114f7f4e0b30b2f6e0a60b2289d299da2466491e89bebeba241e27070a3adbde305fc991e7d841e916a455a7f36dfe027295e0666814a7674d7266bc0c6ff14e948a494fb8e180c3e6f34ac395d90859),
(0xd4add0f53c281664d3631ae4541938058859ff7468c40adaca6c477b3412742737409f41c5a4ee5528d5574f2b7e76d7a6247d680ce379072eeb55b73c8a8f6893c434ef2b0ce2e122afbcf068d6c2ca9cde995c4edac5d19b34ffd45b105ffdb46e8a198a185faf0faa4d3e7be398cb194db195457a1b27aa80b8023910418342b8cc116a89781349917955224fe9abb7bea618cd0f02f6fc5b648c1556526722f793b095c4e0f87c3e1f66b27e61a9cc12bde74636a5458bcadc7708e887cd47b2a66122bf70a4ea71d182930626eab9cf93327f6af554bdb48e209c0733cf338fde742b136ff1efcce30aa684d59617579b6f59410d4eda48babd2bf8b337cdffc842132d305f4baf6e7b3f6d1a1e84b9592d291850b344bfe94e40a1ab4d0ff2c9dea2873fdfcc99b9cd741ec220550eddb759c1e94fd5717cec986abd1a623f3fc10c5ce18779b3cb9e67b216a2591364368af1ffb24ae26a54b901d7e442b40ad508f95,0xa20926822436151317672b59d9563154e19091f29f260e8941c9ba08837913c6716c6bf1192e83dd6e1eccc8f4bed410069b45e1421fd7ded973e011c15c206e212696b61733284564d65efda7acd82778e90370cf0359e5c308dae955db763c764a7bbd0caeec722abe2b537ad4ec4e36d2154a5849b5e00c78471d3377de26906b82497000446d391ddc40366f025c85f7ea97bccdb82889c11b361f17fb56d35d9ef41c8d8072158b400eea337a6a3253122fb5036c3f12c1649270ac3f3d2aac49f205b92d0d9f0b1515fb23fc83637bf4a6b2280815505610604c021b4fe22e91f8ecf3ccfcd7e0c60358280b37589e91fd4202504b3f7701f1f423646d0516e7d1af89d42f8be54fa6e9f66c5d41e0a9acd16ac2c8543747600fdef69136d09699aa51bd6a89ae06131b52f0e6df87ce8cd78b80849ff4ea3afcaf0ef1d0e1291d5b8d21d0271d489e8d8f06cb210f2537b5abb407a8bdc6bfb7f556189a4d756a770ef,0x1625ed2c92d3a21f5696574773c3410e98fff122119c5a4919f556d45def0d9955c47b0f6bccd061ec47bf61215bfffa8273ab7572fcb6c7e9ed2a939e46a4a49908423e3d03dde5ddbb74bfc78c78291436023016afcf778f7ab59fb9f6f14122a4c234748ae19bf58630dc6fbf064bb4c8d3f70a6f1af2eb0cec5a3073563f5ad14ff815b95b98c013e3f790a3f244b40674484ac79172178953cce5e728bb289ee0c906ff44a7322d5990aa93bdcdb0a242e3baf7e9cdfab6c73c98349c8d588c7f434099a5ef0dd00168c34c8651b1a0a97579e809721be2988bcb5431979c0e27df9678521d14cb4656cd178cec8b0457730f21de58ae08fc310931b8a75e11064b9bb7c159be6d79c7f96f0996b688e4ab0255f2d0082c5e9c29677299a03f4dd7fc5a6cc065bff0e8d9a3d3e715bf712162bf314b5b1a47ca4c0ba1b85012a59ae9e81f992d18f864addbb26ba7acd38dac6bd0124ca991ab363cb86379faea47dc4e0),
(0x9d2fa6f9fa0f2cd717f4773021907c4b4e52fba68ae8bfcb998a639af95bf86f5b73e81ec089ee9168c0c603af7e430d9d918a4ed9c168858a895e3b8af9823e722ecd72376db1ad42e71678a4047967dea512563654987f424c9648d156f0114c5de8e5bf2defa164b39501c3ecb6e8a73670be1cab006f6712b4f8a09cee5cb0e6fb5c7647c8cd92864855a91beff96a223c5817bb837a3bee5c3dc486679f085198a715f0ace62478f4baa96c34f7730828192eed7f7ed0e416c6a7d7f3a6041e9da0f136c8700bc940e8abd7d79b72436cbbb1471aea436029fd835114d7ae9fe6751d5bc09c1a365325b999849a4c0c43b47be5df348bfcc24a6fac784251b02c5d1ea557a1c8cd7827e80e897bf85651f3c00b1d987f874a7ce2740c6eb99b7a89de290f3eb576e070a13ad33fab1bf31e8bd5db2f1973b8e44697e424c83d7aa5665c6ee445e328691e5c802e1cfcf0765a7755e8886ab58e035d92a1ea046295db285a13483,0x6d7cf527bc6723a33befe11c62f98bdf8d4f036c90286445da9bf154a89a7bc16b0e7f702f4c55c6cc292c62803bfa328fd353818601c106ad2d5d9148829dd2595679dd4bdba4e84f62390229480c752a818a52e7450ffbe9185d023c65f1d182f6c1044f70bbfa507a6cc778b8c3d481b0a8301e48f54a39607c4b4f400cb964db61865758785a1ae0504c65bb91e9377b5f8156df2333db6fe244339d01ca71af1727d9c122ba1b306fb3686b7d67922a4d1c574d37175d06bc8d99b0e590ebacbd1c34b6463d64644f4dabc11c1e483d27bc64881aef46e0eb5a84ae8cc1a3917694ff5a5b676c3cd44664db8aa624e05434265772296265a7c8e4c941181a1c250247673b89f1ca37b0b90175974ee95366695d04941cf17a22ef499d8e060c8245eeac79b0efb57f27019c276422350db3e4b1807889af316599296df9fa94630eba3cd7aebebcef567478c58f80b5c474e796aa0e3b71daa8f559e70367e8be2940b4a947ad8,0x4ba8a24a1f2b46d5cd322c20104f195c42f6ba89d67f2eff39457d03d2a8a21c58d2aad638dec4ee89d133ece20c1f16ea53d1aae7c745267ba13784b738499a810a747caf42ccc1f1a021bed6b71db626ee253737cfe97b638ad3d73f89b3f97e4780d276c45fd776780eb56137b4ff4dd98df68e533acf71b8f9ccd594641536481f281c3b440283214029ef222137c4d5482495ac47fe821d58554c14b4e1e7c809b8ad2e67f1de3c9f3026e6a42b0a9bf006e17c1ff2dfce618c85f04eeec35d1011f35d94b3448cc7ba6e58cb1513944cb2952852c829c16058e54cb0bac4f4eaf2fb8fd537bd09be6d191016c4e5b54cfd524d8e7f11da3030d528a47b1287785734208c523e1d490afb7eba1ac60445cd9529733da1d3d5d8dd6f7bceaf09eb54c02ef28546b4f6b386499013057279ddd8b451edaabd1283a0f03e42eec62c7507b2b4291bcfe8c27dcdd978325a00e31abfa154553576e38625077ec929fdd36976ad76987),
(0x89405914d940ba8b6062960f24b9f5e9366bc7cc19a8ba56a3c1cba121cfb89b0bd26cd70657da3c9b6c8cf836dfad904c7c21bba34244e39ad07c82762ea21e3950e05d37a4d9ad836f5b645d985f650d5cc511743e4d8e1018c1fb1bf83eae489b789b50d2081f637746840086dc8c1fc431d1e3d9dc929c0079607cef3f129d2000da1b084f1868532fe18f49b35a7d9e5db3e1f0043eba56f413c3c2a532e9c5bc2a1e47c305ed7525957fd457a3bb1c2030fab5deda304a76c0306b9259bb22152b0ee630bdd797cbda275e9adf18f93a82f464c2f90bcc237b09677ab157bf7b26461fd053f36cd7dcf1f545670064c37d3cc2f03ef37764dfefa413c0d84ca0f371a80b33b9364d36a5efdd2d4707843d5da1c19c0f54de33fc37aa0e623709b429a48e8de96af17d7197f8fc47f5e4f08d8409e471a6ec1821b049e169353554d6ff498ae444749a1f1ee281d4141bf3fac52dd09c1b58cb8cc37b27d5f28ee653a5adef3121b60e246f1e3,0x7516dfa2057e8ef412ded028e8b9a4fa77a99964315a0de58829743d6d28f2eb30028ecb1eb455bf3b81d979b45757ed23d730e7f8d11ea86a4d034d2632b4db58682fdb12739c410c85d61886cf8d807d607b52d02b665ba4561cadc0e829fba5d5224f271455fd6a7777ac537d9c0a8768b6632eadccf4a8567d09101f24663161b86d70bd0e9538483cd37f3ca09ce6a9b68d6a5c658781b17cd90003d2aa4a6a391d6ea42e106dabad6c7e5c6392b3a43e2ee6c7563b223f2ada1d806ff7c97ebf80eee365f0c2ffecb999fbb4a76d61ed6c1d7d5e4bb70a3305d344de1afb4b00ad151b40eafa2e746371034e46f2c87189d3e8786efa4524a76c3eaf20493ab8c0e523bc4019d7b22aee416748987ba7d4f2908e4583be20450da2bb09c2a67e8f36018bac52a392925a28d9ef00ec0cb857f566d7101a8775e7f2f99bbf519698efd91311f963128c71552d15c60240a606211fe6367d57510e247a12edb04882adf5d3576d8df0ad5aaace4,0x9967b27cf9c402c8e71c5e41b5d63ce3f5e74ab47c48355510fa6986db4a7b2a0da8961c0a2722f4791a2036b352f00acb5ae07268bc64db810af812e3af4ce5d76fd4772a4f758baa605201dae125758a105d1d5b4bd57053beb90f3a45c39ce0e3a0137b88bd8de2bd7ff377b4a5d67e7a221e0e180bc8a7da94ae4a0268aa1509d1d780369d89aa55501583749f2432314698a7cc0388e9af7badb54f5c528feb71f021c50771b5425c0474e989d6d554848287abf91ce40387db86bd24b05e3823475c17d7a47064da9744c388c0dd0bfb19617d338da41c1dd089c6502d1e3e39537647efb4d8f4340ee95e079cd6bb2bbb37694cabd58749b3088b8ef81a5d9208162651083c64d157dcfda9bc9f3d0c15dbb6c61a27d46db03d6ebb7a05997aa28dbad2ed464fd9fde53bce8254ccc1470e24496cf531e0e296c5082c79457cf8a7df592f3163f4393970375d6ed9b6bb7104322aeaa5e84e165af5a3461430b16f868ab51f63fc6aa9dbc6),
(0x78184df23e18a339f456434d4022b72c0f9e4ed29673a30bcf49922cfd95c187aa581f3c258cdef507fefb593003b7de42ec9d842ed9fc4727766cf22768cdda7226c45190b03e77d3016ff7d1e553786bb12c6f45b683dc4e15a9bbb87936d87f880987e6b7c71b77085db3807600fa9bcbab97a75ea10048806a346d515730497c00bed7a745355b48c9e55d607cef2dea91fd65b203b6e30c15914b4a508c8c8d04a4da7ecaa52fc680e2cfd9ccaf43b89c2adb5f230048bc330b9c500b593ebe03b69bbc0404782a58b78e2d5b14af2bea5d8d5e8564f96a3bea953dd1418baf039f298146b0b6efd649356618c43d0a9257433a9e4c81fa43373cf61ea4f71e0be47031f92c234440c67c47defabafe2d126ece23c9012d31b2e6a03ab4dea7fd83a4ef3c63cc85f85e2b106af24c400027fb11386eb4b0c64c6cdedb7474528b203270352a5a400aa214925e4402f8472a5993d651458287cdd24f7929b0f391d62f284c16d71eba63e3996d25,0x6a5d1e4b7650a638ccf11aaa2cbf91f8381cb09603423b27e9add5c4b1690524b2ad4e3635847ab766c79ea33b3a0255556edf28ed784c500d72ba56c1ed6f04e3388f2a5b98678029972611a4b099b6ed0a645bef9302fed5cae5e3fc3bfb34d87da03d7cb86227483d9766d295d181af4f7cd28b5eddcb92c616038fb931f48ea507db72b4c76ab417cbc032724d6ea30c8361d4e8d4784b153d5418ac52ef57143dbd877dff9ca7006a48e9765ba0a6ceb3ce60afa1bedd1add690b10a1a58f6f070ec3e9b7b3d56657ca31e03e87e6eda755585f9f43f9e9babf7f63db93e904e37fe31ea9acdfe4c0f728e42078a22e188c82a96f1729dd4e1dad7ea84932f8b145739af0b3b9def92d2276ceb3f177b6523d1802a977e9a24d1bfb52e37095eda32fe3361d3118ae567d8fe1cff8fe4b65fb3b5f848e2376d6bdd8de1720f751bc220eed73767b9214fcd4c95e01c8c4ec41722b85fc2368fa9818e0e7d9c49c83001a56acae3df66ed6e39058,0x49ab7891dbd3c10d93b8ba3143074c9abc7fe8545ac3d22b0e02794005cd046d9c595cb05112f48ce03b3c0d8de3d8103cd8cbeb115b9d244d331d7020df0236db7e776e8fe5adb324e9e7d05d005feb8a7234773b6d3983dfbe06894e3d89796236b6e0a0b86affae495489c6e5cedb2222644b0ac3b0da0f40945ddddcc571d3bece68d66f892824002f77efdb4b08d3b8ecc13225b783f6333d6ea618e16b9e5dd2fd219e5432cbef310e13ce71de692a0e7d55c88e5566e7405a813d47833721c358633e73992358af7ab456d32d6e6440a1d9e2637f721af89772bdb73e113a6b2ed6e47d0dedc538978cef3f719c5f987ea1d5b13f94e1a77015a4e81a1a87b46316f6c34355cf4261a7c6976d63b7c84c8158210a2a55f060e241e63a21723606f0faf2c4264f3af30ac111b2f1a595a2b59735b14b4a81796d10565ecf3899716d2a7eba479f93fc1be20f86b810c81701292b7fc4979ace07b747763339869d1329623a64244a307ee0a304),
(0x21c6d5ec2176ede84cb842edba09c3846464862b3a5085db524cb11ca7521e6e27e8c8c8ea8f9eb4ea3fb6b115810bb682d28c4d2d2d4ef403194ea41b1579e5701ae736f0b19191b358677db3087f79de49d47f4b9b5515f5f617bccbe2176ce3de42ae38e3afffb97a5a5a7c2130467bd14842a7129d4814641ddebebee08594aae035aca70b7701ac78c88243232344e9f90f449a110b6fdb6610dd2ce6a78787a94e5d73a8fe756fd43fca7541914b0bebec0db2c1d80d44ab1fe1a4593bf025aa7c80166b5113e9856308585254bfe2be18bcbffa923a8fc25d243181b8000a20f0af08f1e5aa12eb9978ce597cf60a6885e96fa89602eb1fdcb8be4b001244a2019183f48f9e1b35d6fc7fd70231ab4babce3d0a61fab2e68acbc3e60b7545b078af27fdc27dba448753e8c19e1e6af641520c14437851b3e67e856083e14f5cdffad646f2b129a7bc6200f01c59c57625469b8bfc482617afd3aa9036b9f9c8f6480b77f12673b421bed8d3207d,0x210d781ec621e5e96505c484563cef712039452c5d9cf98581ae4195d1c18df5fb983cf64584e615b64496c7cfd64b931a976b831b51d96012fe14413e61cea689f20abb6ad391be10b54f79857ceb0001054d79e86bf59f028e31629692d78a4a070e9bfabcee445fbac2fa9045fd82a3ea1cca6452614d7fdb8b62a5e82a7b1137ba12edddfededbf6c9d1f2dc584a7a2ccd780043ce522c040541543e37cfcac71059f125c996243931038c0644c2510c82b76c9f85ceba851d9095649e13cede1f8f748eece3e48c33d92b979447d72fed2e875ba02678de76a8833839819c4fda532da36dc78f2fe66c1229656f60bcaadd4def91e162d5a41bb740501e93e48dfc8584bbd9637c0ce8e68440b9ebdd81902246efeaa5a4bf9bd908036211283ff77892cc56f1cbfed934317aca14d8e515abff7cd2b73acabfb4d6cf987afc16163a7cdd16af50a7729fc8b691b2d47b0f9483bca6c38ffb1255f6a2fd5504bfe040356bb8362433ea6b9659f7cd,0x545a1f4fc1bb194d5b6f8860c7645caaf899f4ffe3cd4316ff1789dea5bcd1d564c0d71282c1c15e70746625e610de48d74a1541c443c9249ed3d59b97198cc18dfa91302d7b8a4b3b86f0f06a15d4afbbdc9346540f402b2af10ea2cbd4a74556b84375e02dcaeb86144cb322eb3d92ec565d0b78453305a94e215ccbe5b0aa05565862d029e8524d3fe9b71e6782da1a1be20074688b9fd304d718d98181e19d2e25884d1e01e46036351687e55aa78f79c7640c87e49f8c8664b2adfe282a145e85317f6732abe92a4f8548f6ccbb46e32a79320420e1bff8512a72aed67109b5e6ff97d2d0a8422e9c7cd13d8a140a0470c65942fb3b924e630ac41d4a663262c1240c5c6a32401d0ec6ee5d834cde8d1a662f719956b4658689472c6512033c9570a5b2c2b15b71ec25d48ffbca30ccd7fd0e68b0d6aee03de61d2a4cdf73b42501516f1887b9a3680db96c8f44045ccdbb5e257ce2729ec28d591f0c555ce04c6b0e813813e30b2f13e08f0d89d),
(0xe65e1f047c3d229a5b40b8795ed6977cf4b59b12d3b930f1d74f0ff56d2e138b4c31a96a4fc7886de5a68c03c4aa21e2c84000e65e1f047c3d229a5b40b8795ed6977cf4b59b12d3b930f1d74f0ff56d2e138b4c31a96a4fc7886de5a68c03c4aa21e2c84000e65e1f047c3d229a5b40b8795ed6977cf4b59b12d3b930f1d74f0ff56d2e138b4c31a96a4fc7886de5a68c03c4aa21e2c84000e65e1f047c3d229a5b40b8795ed6977cf4b59b12d3b930f1d74f0ff56d2e138b5147070b25feb8c1b4407faa489675fa78804cf2d034a156e2060f0c8616d109360e13b3cd297374d9fa2eb468035c24b29ff8370d729c8b2d3a56f85dd1916ad22bee8d16aa9b9278baee131862ac9e300a76a31ed9f4fa56d94e86d9379a03af26b5937fbf0caf0b0a89a7ca89cb9049b8aa82c3ad4b085c1dd8f708996ad43da1fc317aebbb5e5b6a164a374afa7b25db6e1fa353e7ae31e1343d48274d0f69d4117d585c8d66ca78db159360d5c8446cabfacc6d649123,0x4af8822bc64031f2a021f2c7a6d4490fd2af06d2fcc3e3d74a186889eb60d9fc7d0eb2c46c3a6b1aa2b933f6636334cb9bc914768f859293ff73d0576d28ac79de9710e226666043fc30a1a7d09053488bf0eadb43f5606d3347296bd9cc713ccd4b20dc7130e681cc5bf3c1ed83056d03228832f1f6c950102611fba5fd0af848fcf2646fea10eb7df101ea3ec34d4e5987b0db7117ae6741b10eca7e4480c6fc9188c382282a6a35f6eb55a7be443826602e53cbf02e1d2f808b94453048cc5dda0a5a6f06704e574298e64f7e1eddc5b61fa275e55dbb5c982ee314c80b75cb75dbe12144271cd2d431a0090c04c29a9b253ff270a153eeb177a8aa29f976bc3cd6ba6bf722434d77c139b27c1151d3199ba2a9dad67ae356106caf156388830ee584a2627bc665917cfae118de52872a164213d16b4bf8aa42f1a64901629e02d6614b5a277f407d29f9f18bdfc0fbadae740658a4e08b1a25abf4aeef7a940cdea1a75dfcb731d2615f28c64501ff4c,0xc7bc148d407bc44237339f09e3955dc41deca04cd83a074f1e0c47b68bbd14da63b2831701797aeefdc6ecd0814d598794b74972ddfaa9357de94ed60291e1426b1476bf5704c1d641967657eb5dc7218d349fa55c06cb31a60cdfee4be3357b81e64b27948ab7ab0ccb751b3fff9ab889a3ce40c2e89ab0dd7ae7d0e789930d37b93328fcadc19acfb1fbd1e0b65e5f20ca3d8690dd8b891d1bb344c5ae075801a48e85e46b5eaf949e83c7e67465eb96fe1c7415952c7e72d304251a9945c96ce89a9dfd4f285fe286d9607037c5d8636f3fda697c77272a587d9c1d0e3544c8a1fbf18fe5af4072d809f65830120d625968508678ddd2ff855a0250162f64a742775cbc32ac1da3daf63d2fabb8e9db44f12cd90d8796089a3924babf2a21b35535f7ef0163f83e277eafeaaa860e691d1ba885ab42bba3a5aa0b1312617d222e7417f2eeebe9fe408cafec88ce1f0820054920f0a0e78939ea8831a9b99a2b71c6a8867358c5103d4be9d1f872540c7),
(0x2492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492494213ab7c0db5a95cab89d5cb6b8e888ef9d3fdc2fc990d04ae97e4bca928e92045b692e6cd4e17585d5c713b53bf94c461fa7f94da395d10742a8d473ab9154c1f1fb1916ca08a58179dc1cd0b299494184f8c5d671809aeb6e27600d46455487e3db9dd1426c4e9d9afe1b3ed658eb300e05fa3f04454e126c25486ce9ffb09f05830108c22c87e2e02c99ad322cc8aef44ee2a5967da4e3f6fd65a532a47e42b376b0a943941d0285c47f5a7250ba6a081a2a376634e80f265,0x19f91cc9f9b04471c0e965a1b49abc44f9d3685993911d41b5e110459f3227c32bd4e61ea4cb82ee60de70d8642631d516a080c7b86d04df98c2fe57724bcd7180f4c672f98da85424f1d635522eef820328ea53df1df8dc5694b9448e37ce33bdd29b16419bf568bbfbe8708b6d92b1e3199da3c775e14888cfe33a38ba1184a8e980a139732f62ea11a18559258c2c4ec5575f1d644d2b5c2e6ce7c45243fcd93b7e1184cb808a7c49e809f939bf6f98ef44d947875b1a06aa3db83244722076c0de3aac690a0eca724dfcdb7af092174253e5bbf86a888e2a68eb679915f90e013c8484fd32fdda6b7285ee8d492f5bb77b25283a54b1872ef58bccc87ed4434ab3d13b4aa80c65323e6b60224062641fa5f1742ed419e42003fdc277fe38093c21d7fe84c734da7a1c3eb89f9bd46a324ac4fca3eaffd63238ce62b4037368220f43f6e28cf985d812b6845485eb3b5f0920c529a5e8f3245f4e0550474d56694ddc919c236cefd5852637dab831a8f919f6,0xe2dd8fe1fdd78cd5a40152dce29b530833d28b6194945a9af07a7ded1b01aa966d79c64cd21b463da80a87241ba772da1607cd3c02142e20e79a3873c7d2952d920c06453d834dacc07d20c85b86d09e1b1ca705b74d84b8ca6ca92bfe39a3b9f212c95f9b55384c4a1884148b046b9806ce6548145dbda397186f07e83a450814bc5aee2a36ca57a5d13f847bc5127947b4859020cb23838a0a4df5b2a61bc8244f1ad6d63753728e24adfb8d063d4274c98c5537d07ad797e885450dde349b1bd8a2c98e8d84291176e2d3828e03f0da83dc78fa10e727fb05df0c946c9e6bc34c93fd8fb57ec84ad379c89b66791f09e86efc708ffd2f7fad72f0e7470f8d05b088f1d1eb2f5c75854efa801f4d12cf5171bda57e4a2868b01811bb8fdee71d6c474297f5e18f9297b482e8694d5d333f9469bab2fe415855ebad4bbb2cd96e9bfd4605ebd49250dce0581f09f181c3069bc3d9b3a6269227971e51ffb0532db6a84f2549598141d0e4f417928e96a7624b9),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c73755d,0x198f4bcbffb8a65ea90d0290e50f6f2b9f4d9c8835bcbcb84089b926208041d989a25fd06bda9c3b12e02306a76911d352a03c009621213192a8da4ef18fb34f895d7e57e7198010cd206f1c72ab9e65438eb023740472bb5e502a520266791596efbde72e06158bbadc51e9e1e54b9d81279787aa1403e71cef845c567d087d069fed60406bd5c82ed9b508c2b374a641c5eb903884796544ff318a25c2369a39dec0fd66f56948740a36197346205a6c852eb3a5b2c4146c78c479f0ab35f16d5a5cfc97e60ba01caf8dfa59c78bbbff03f9b509f5b80b48b57c3c14dee8ea05da6ba59de2e077faa6408e5faa7b1eef86677deaedcc66320df8805e4b8cb37fea35fbc762b9761fff93bf7e52d15b9eec6a5d682f97f6335e31bb49570e8938d2509ba1f7bbba11237ad18cd1c1bc0cb0c8d45d326714b28552acec049fc5e6dfb9bafbb8a3eef8b8549b7221ff5c94bdf662ede18044c6cea6ff7076517987d1731e1705c8e1e0cf0ff54a5c7501c784ec47b,0x246c113eb4413e19a4cb4ad7a7ed2a5ff37f3900a73c1c36d8097f9169496d998c5f4f73c03052a294e647b0c674c27383565beca78293f7e63b77c7f395a63409988ff738bf67e10839bf112e72ecf0ebdef97171ba2344a41758b974d50248f9bd3ff08357357ac5f7acaaa199ab9fd5f4502246af30c61534aa5f66030da85c9bfda6ea2d41b667da9a3f93a5ebaf2eb7ea1f6b09286c645a3f390038d42654172f9614c1b133d6ad79ea28becf3bf1e1c87af00c525cedea432b5e08583b2c2dadda4536bc2e45259a62a10b923cc04f291c297c59da46ae9e937aa1428cc3aa40fc57e4ec753e95216e0af856408d404f227a9d88cd38fb8eeb1c828a314aa2f9390c99df550aeb1b4680118fe82208f85c2ec032725bc8d2ee9659bc0896e909e3945fb7cc26abe889b886d8dd39bec7c2b57bdb66c615dbe4c2090f2d1cc91fe308fe409ffc30f5c23eb7b282902c85dcf3540ef9e6f9a9d4f2639b0983e47bff660ef3f9e012b659c0ea26d945fa89ab),
(0x1368922b2ff746857ba00aa148e9cdc141340484d612e763325,0x0,0x0),
(0x542eb6c11d90fabea105eaced1c938dd59d6c8351271be7589280925f,0x0,0x5cdd54d5f5b3e2fb6e0c86b39fca7ae4e78931e716618843eb4f38c7),
(0x4720cdfae02055ff8dde5526ca5798a1e885efc29c5ea2f221682c6fe5954c70c27071cd,0x0,0xcb235c764f6bc7ce8d1e9743d55d9cc10923af11015a2332fbeadc512f3faccc4b69659),
(0x1481f56010b3685feb0a17f8995c223aed225268fc150d03d0d7354cd8d4e596cd3a051e0af8283,0x0,0x3b8551b8a574c00a8d58bc053a49a7754554a81a1c767b7ce0f366e77807219b3a6ea406385031),
(0xb43be9dd9b75c15ca11013a868950bf349e460ad61560db0f6e4099126a8d2a07c1f3ac1d2dde7116c2cf6dd,0x2885738d0db2240608456a2aee44df687d2bb8539dcaa8a31e284e53fd2557cfa0f60d9455fa56f215693329,0x91933e14d30a2efb21206a1c4a4b83cb1c9629d5cd9eb19132c3ee11a3a90c7b815344bf8195a7c0dc7124d),
(0xc337bd39489f63ec68c0a41fc6ab50882f1cebee294babbbd89f72fd883c10ea9d52a6a139d9934f5c4a7843528bd,0x0,0x4a6c2d95bf473a5afb8b0b128ec06c4175ea74450a6a883898e439e58d8e8d3244e6a705ab7e6d5e21a6c35529bfd),
(0xe700aca1b10295983e6b562596d0f74509c9c7e09b2f09f8971eb7cc9f65bf72f2393dc8fe80aea0d249282473e3470021,0x0,0xdf5dbd0337ee1aa1dc5b3ddac35e7c45ac201d27f065c52d89e7ba6183f6c1e66aaccc594469538a41043f802c9d5f4807),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009829bf51,0xeaa314a9b46f9244aba20326040c7b962e657bfeb2c8593afaa786fa89622f25522d419be01945dce2b8d8a3f4db06e268e7535,0x4ecee5483acd1d83b6660da98073e8c63da87ffb893d866219b4a540a5c020d0dceac8747c57efd9ecdb1bc6677595c43b77294),
(0x4678c217edc220d829614e5d0beabb0a2606870e68c51ec01,0x0,0x0),
(0x97f4628398aa96d21939d0f8a6006f21af8944cf5ff29fcdbef,0x6fdcdd1f1746f3ef3d65079155b7fe8156ae91f4df2051594b3,0x8adaaeaa083f347ffc882d40cbe9bb1333d7f9d62ef58f07ba6),
(0x1372c314b8aebb83cd912b4ca90979e43e62fa86adbe36968b91872b153,0x1226c38bce4fc2ea9e63bbea3807cd420d54d6a833a5df81ed1421c65a3,0xb99aa806755385c8f363defceb0a729511700bda503052ffaf1d7c38ff),
(0x31504d53e5929b635946902ffda3ed5092fee081d10ef1d26854698c2d6ba04f4bce6f0d,0x2b06e7f1014a37b45159d03a1ec18b9425145e876876dd089253b7af5a7ca2aa938549b,0xaed970d6f86d4b471400f38f23007d3a671a91d52640df8cbd1bdede84755bc1bc7bca),
(0x334cd97156c21345c9cf37deec8b97cfe1eac40be58deb1a23df60103c3913a8f9d463d50b71,0x59dcd5cdbdce5842228f8178929037f11374e74c8923a23250caf21934ae3c24990d9a21934,0x1f5ff151d90d78e48e6fc953a98cf072f541ae19cafce63268f4272ee121794a045aad184800),
(0x16719f2195f4e86e884aa871877d126af2d6b5a01292f16510cf6dafeca60ccbe92edf8644b6d,0x13599b08db3c444ed3cdf527e7a8ae0bf64f9a457c3029f34e06dc6ab527617c962e0eaa9113b,0x15149773cc4688a45598b0d8528f1c965d9bfe5243da77b5d253ff4da820c0e18b3f0a92d4ebd),
(0x2ce33e432be9d0dd109550e30efa24d5e5ad6b17e49058ac579438505289fb9ee8a65f16cd7c5,0x6bb08d9a1410b7e63fd12341f449e9aa181371494a413acf49f070cb79f855cb01db2a2d5afc,0x6e9ceab4591b2dc923e9f5622a5656bb830313f9e23931334072fb1e7ec664c27982983d0b58),
(0x11d751ff32b42ec3dd5758e63f33ec240409ad50aa60a74f1b89eab476a25033fb074750c04049a5,0x1173e7f6336e658613c739fe63d55b3212b5b6da0cdb7e75e3d1cd1791d08b4fe526702c347fb234,0x1d9f1d64ffb4a5e7b4314ddbd62df5783258cedc6cc49d7931facc392d375b8219ea7021894dfe),
(0x1c31f3cc5901ce3d5ab9890c56065a56c08a26152bd104c95cf62fd870b8f221b29908c23a2133a407ffdf1,0xb66f5ef2117c5fd65e781e7c5e7eee27201ce3b3102bdb15a4ba5ca9bde6571f4310dcd503eb73cad5e58d,0x1b4729698a27790091672cb72f312ecb32196736ca961f09c7b2ae1edff5dcdbed96c89d80acb529b6ada8f),
(0x1286947470ef1ffdecc619c9da45188b1b7404d3bf082d55b697d5bf8a9078975d6f500762dc16449f5d56d55f32396d,0x6d248532aeea35d6ea4b05da46de72669d0d543eb2fc370f841743f50e6542a49fb0771ce8abacfe8d200ed7e9c41eb,0xd9c8d7e9b3758b8dac231d895279d14d3ebfcf80a885f2417e5273c7a25efe6a440f69e537c0b960fe3d0f3e279627a),
(0x5c89a63f722f4cd264e19c53d2f407d55e944b7581dfbdaf02f33341a0ad1e03249d3b89bd917f77b7dde75307f6deffef76069819,0x48f5d850887aa9b30b5fa92bfb96790afd779c5fc09afb8236f77412fcf7f76d951adb353930b558c47057c7e4f1f1f9fdd983ef84,0x179ba11d818337ad5d7e7ea7766a303289587fe4170e58748c29e684ac6080d52161d392e5af054500359e1492684cd58136d0daec),
(0x46ee8c5a716a4915fc51012f36c5d100aef9fc5b00bc11ed942935edf07e3b77736e767c54eace1026d302ec2a644c3f143c2703c338be7d,0x3801a39fef2054515f1b80e8fd9bfcc7a9e34a1b15e01093c732743c63f11623d09185e91b2d8b02b1889501aeb71ee846eb71885f9ba000,0x420b3c241cff5ad50238012518300b1dddd8a914ff456dce2d1d64947832ff678435417fcbfbb087b18733184e459954ec8dff8978e14284),
(0x27f802232b022b56edb0f1b1c001a43450fd968b47f4305890b01ad501ae9eeb9d9bf7b3b0cb3aa5810b12f296a72a29e7f1eadb01ad061b370cff,0x143aacfe8af6633a8e3bf0bc7fdae314a33aae28f548178961788f45472f8c56f5d64c8dc6eef708eb0763b626f3caca9872594ef36ce815cfa5c,0x234b977fd2d1bb61433cfe3a0d74b2fbe66a426aa3ab163f0c02efa1c4ae35f4f9591200549d8f689fb54e6f3018b2fcfafcca1b0cf80a89915256),
(0x732701c06c2feef7212b5245d8ab7aa20dfaaa12e4dca0ad9952ae3e0129aae04b717671cf52657606d220dab69cb49a1f70a040e55aab41933fd7811d,0x1e33a986d8fbea98b3b54e997f9b8f5e5700bea3e306655617bc5415956d6793c74bb108920c05d84608d530dfd374d44219a9f5066976243e6cc277a8,0x19ed78024e80f3f876068a16597cc10e184a2318d2b1c38e8141c6b5bae42adae9e37eca9d3d1cf82d583e9ea3a4d6d1589320ee839b8cf625d77ff3d2),
(0xc9844310bd53e2307a0bcffa3b2c169b9876a9a11082192fcc50b0ec8208ea1d4914fb3eb0473ebc062319bbab050ca518e644fd48ceafab3a3f8e78e73,0x0,0x34ac7b372331957759a7bbdb41e8c70ba0c30c7e18399b011c0e6962d1e9705d899aa9b9ec0f2753acc8341b104c966b8023929da37989ba854d9db440),
(0x1eb326378cd7c7756297ccaf1f03b771b43a13d78983d1d648204af407cf5b901ed930d2d9f11a25419c73c6e5709747dbd45434c73446eb55b2908aa58c1,0x0,0x94be8052b365cfd0e0c52a8460fa5ae90366660d59c383de500b5c30d4b14dafcf8bf40a47a3834e63b36e8d723f25467659cb25b5a6106307000e89b172),
(0xa22092bc6f016e6ecfbbaf4776e70da02f0c91d74c4e30820508e234fadab609dee8879a2c565744c77c177580f96a78de2cdf75b8783eb35fb8d7aeb1d4603fd,0x0,0x94354c5f10ad66bdde1941e517c0d88631493957bf7ff6ffd76e28ac309433f849e38005addaa89ab80d57ae3ade69fcfd22320ba69acfcfda3d1e78ebf341229),
(0x48d4a1eaa5dda49bc7514fbd1a69cb1ef522a583b7471fca6842fd9dccb03fc6702daade40b46db909ae8b6ce49a38c3d5d7a2a16615a57219944e6c480304ddf11,0x487291e6365023ff5cc4d7531bb3f9dee56a6813e6e35c98cc9e203efa478131708fa47a94ddbc1cc80140b99bd413a9160039256146f6d6839c639565fd44560d4,0x1b5fb549a26d986d1e0d3f006e778e93c9ce93ac4146d3c2f7e81ab8e35e7c7cb11219ff5a2bca8e6054ce4059624bfc1431c863ce48ad723a7f326363253a23f38),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098e469cd,0x1a2e920ca6332811c308faf4c9a2774407e5dba03cd18fa14ac5d508ab3481dd77d9e50bb5c6705ad6057a81dbb90aad7726f370322e3ee11ed91ec89e1ef68e4086cf78c6c27eef7fd0c,0x3ff57b99b2beda949d909634562bd78b6f2e6825f5e723daa7b64e195457a4d73bead6b36b97adc17cb94e2225517ecb7b1ed4d54ae556a1306443be0a43ce4a756fb0b9a9c5d80756fcd),
(0x224d76f2796ed74d290c523d3f1d63dde7c0fef5a5,0x0,0x0),
(0x200000000000000000000000000000000000000000000009bfb4505,0x18e8939ae6e6fb71ef80421fb8054625e8cff09f5d0ee4ce33c1b6d,0xdfa4b067ce45173f5675dea392046c8c665a5f2c7d153e3326862f),
(0x5d95de32459638cb93ad63715d6817657760b03,0x0,0x0),
(0xc1e1c3f076f81b188092999cb75bb527089a17b9b8003f98ee5f7b,0x37b837251f7b38ac70d07defaeb0a05fc20273f42a1bf496ea849d,0x3fbcad367e897bb09fe792e26ba0d977be16ce367fbc8ca6f7983e),
(0x18233a63ccdfad6791e9c04dc9b7dce7227a8c7a1f92ac8916ee33b5e3,0x91a258839a5a4f9f4e516be23625d9c57b35cb6d8651b8d8b952b0f32,0xb0718e98ec7b1bde95a49209ee656d854cce149edb856cd94184742a5),
(0x121e8f1e06d866f7bf13c9bac0d4c512f90778b5a84ba0c7563c6346dade560af3,0x0,0xf84a5eea7fe55a3a932e84adae7f21b03e503d90ef75a8cdeea78b01c098e422c),
(0x427616f3231bc1aeb9dd94f0014c6edc96f3fa776bc5caa68a70ae14ac6a4a01ee8b,0x0,0x41e485a963d7de3253b6ae8e8a8ce012bf95ba47984d80c85543ac38020f7b359306),
(0x1a49fbf5ee7c23ada00f10c0ab537ebe0b49235f41d2806a34f37d767d3381b18388a411,0x0,0x1530243a3481dd9ab39c54ae958a4dde8a55146dda9e78d8b5f2aaf48ac6df852636eb48),
(0x7353cf8d9b7ec1212bdd22b671907fc2660ac8e0dd53e77d342e50ed4728bbee0da57c7652151b,0x4e246cd45aa074fe3c03cffdbfa23040cc774f054a8aa19ceba9c98e36004e4b651f0cfc2acd15,0xe083037181c477f7cde89ba8750bb74421ab892fe244752d3aa291d616e5a8395ee2218797ad2),
(0x1cd4f3e366dfb0484af748ad9c641ff09982b2360b68bdf7a6651a08dc6e86c8e2c3a6070437c8d,0x17d2d08e7ec7b4cbd5d6082efd6160eb275f003e9c29a81fb43c57ce6ba530188d21b868b68d01,0xfd845c090b3805c1607cb1e8db09091452fbc64e84035d52941d99fd64dc5dafcdae3339a978a8),
(0x3f11d5817109519e23fceefbc61b05de4fcde5d53c229b740d155468112ae84be784eb6ca845c5f7,0x36c9c33fdac833cb11f60c0b5e595486298963eb0ad3637948e3fc846ee8b03e77c760925d55a21d,0x5a51b03356968deddee70288982b378a7ed2c68c1cf8fcc8e560b0383102d03a848c8b715834308),
(0x686e076919d71fdba7d8ef7d757bcf331c9240ec299e30054a8d9d9561f3c6418fb9ae38752564540d7b461,0x0,0x4490ff140dd50e337a69400686edaef7f15ebcbd40317fa2953ec927610bbf2c6f0a4033ae8d01d4df013bb),
(0xc7a1556a89c59c8685fc52d074758d3654be14db740eb16a10a8dc1facdc8af8d0cc189eace144f3529cf8afa7,0x322120c910492bffd5161bf5238800ffad2866b962b14e4ccbf7d014968366e07a48f73f978dc19e42cc4cec0a,0x9c92c020b4885e77d7c721ec4543c62e00947a2fc8275d33907ecbc8f5b367f8564ef6684059a6c10a20385711),
(0x3b501494778753279d7cd61c708c0198df995a4b2c59520fdd765d6ce1f255d37864683602776220a1ff55613f91509,0x25e7ae201a7612bccca1c3d40052f4f9423a6e018ba76aaaae47730c8874f4bf7b5ef914aa9c717f390f37283fbd38c,0x19f132749eab46dc67a8b3ca4a0a8fe9b3fd3fbdbc983fdf85f8d6f124dbd1ff19a04882acc6f4587df12f8029bab18),
(0x2c7c0f6f59a57e5db61da09554690132a7b303b86142fd8b4fb457dc8bb4226ff32b11c447133947bb226591ad8ec6e1,0x1bef9de668b1c6e4fbc80bab559294397dec15b43446b8991115f3328dfceef91f6ab329e5c05c2b0351b89816c4bbf4,0x1c00eb0c740c1cbfca598c79a1cd740a09d6c60ee40ab8b13c56110f050a12e7c68320ce9ff62bf5ff5fed978ac30d7f),
(0x4a32edbeba8709c64ec36ad913cb24ff7db797348a3abce752a8f481e432b3479fb6334c716bbe24e46f2fc7658857ed83,0x13610e6259ba49f679a71cd4b20304b5a61503477db54d676018997b4759e32602d7a6a9f83120b4f675f11230d163ebcc,0x1f6c0c3c9dc6bdb0d138becef8793873480cca7945e144ffa1abe721a11eccd0192de8f3ea1aabb861525a87fe6dabb00d),
(0xcc0c0dcc80f35ae1589965d4f66ea5be99b8dfd07c21877c1c365ebf6510d40bdc45668235c39dd5527761f40a4f98a316f,0x539c6271170039b005dd0d177f3b885a21967cb861565e8e8600dba419d23a89128c38e0057855bf5bbb4795311b3d0ffbd,0xa4a8b508b6ecb51f54be122cc7d5a5f52b6c1287385c78b5cafd660bab1be88f53395a7c35779a33b91203ba1773e8a7478),
(0xa4fdbf285c44c67c36a40957334378051e4c7cf9945f1c8d5b21efa17586b2c51a30a84fea0182e8d17a6d7bc57a32d596a65,0x5e1a69796121967945f2a016f4b25ddd279ab4594ae2a59f619e14f52a89a5161cc227b45479f9af444fb7773d6ad4b40342b,0x5d21b174c596d6dd4da6e71503d1187963df05d9f007be5e3e78c28d998015f2176fa1e872c15e51bf862f9f956768610fc56),
(0xccb9d73cad955aa54ab0c493125cfca1a1db7aa693899066aa0f8003f87cbcee87600d82fafc1add62c1a8279590273598d722bc291,0x0,0x19f2815524945bf52d5330f12022fa5afed21eab079498a5b2631bddec1bca841d20aa0597ccaedbe36437e27eae494fd8471e260b8),
(0x13ce2a767abae6d8e58dc1c44a52c6e092ec7f89855ddadc2e8ba7dc2916b6a5d1a8a7bf5238fde428f7529e7c6e600d44fe9720ae1af81,0x768b2a416e862b0bf53a7611dedafa9470c85d558ca584490df3583b04f9d1b5cb48905eb4bcf1ebc7d5aeb5b7b92d5f49a7c897e5fdb3,0x90ccd965dc24ff2004681b0ed76a380e049d7fc9a75a60378ac426c84762f6ea9169ae3202285a4b441cd8865ea86961ef3466cd86b127),
(0xf29d882b5f718be0fc0885a48e76043f07d11a54a1bdb9093a2ec84a4b295f1d8eb693cef8e14111153ec4195a48394c26d3675e63ffa98f,0x529a30cf031798485b57307f66262130a8862696800950728d0a365146ac61bad9af8c95b943e30223b7552cebb044b76bbdb7119348499a,0x80660eb0dae2235887541205addeef23fa1237278769498b6bc2fcee20edae7a8ed0dd9d95fd1fbd12a7ad090e2440f5671ee8a030dea9a7),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e98cfb7,0x2e32430bbeda00870406ae5645d5610c64eeab95563f7feb3b4903504b67a3151fef79069f774cbfda368ea38fdd2a7aca2b01d32786d4b629d5e,0x13e46578aff49e5fcd8bddd493bf7e29eb70aabcbb3f5e750b26ffce1a0d82be62c3f7188ca7131794efcf31d996c30652fcb4d9ba8fade00a101),
(0x2db9d50462664b870b1d38f45b17daa909d924a8790bb82756f,0x0,0x0),
(0xa9266eff380069648e1d19afed13793f06f8deb4b2d8fda11960f,0x950b72ec365bc3e32bb05f20738c501f6755a3ff24b043c34f497,0x276177f09c037ee3e1baee4dec5f50f08bd8446e63550c02edb39),
(0x2191fdbc28b1ab7025f1b89f8385d4fd0ae51ccaf5d41d9f9de159e3061db,0x0,0x35e8229e927ff4983b07f705f1bbb34239848b7a953ddae3596bbaa9a814),
(0xeb6228e2b3c8d9448f8283f9bb7854c601284d4083a93648009c99607c18f670f621,0x22db5d5d3e157af8174bba7855017399545056b3ff7a3a5c0820ff0c0d746f83597e,0x15ca6299d542ce4c5cbe1c4d4bb3b462a1d0489ffcb18cd13bf768768f8647436528),
(0x40000000000000000000000000000000000000000000000000000000000000000000000a1ccd40b,0x0,0x170978c87610d73b59c54fc3d76b16cfaab5d89725e6d3adf1e8094e2513be2da36cc807d2df59c),
(0xa7679ae3f8b085e3fc2bc5938d4300341bacea785a7f6745cd,0x0,0x0),
(0xba898025baa2a2915483be3e346074be3f5500b808815b7084f121,0x26fb14fb5994fbee9225b8f725b8f6aa205c24c39b31c8765220e5,0x442c5a48a6c3eeecff1ef7bae31a081f2e6c06150e9011315a2714),
(0x825d68ceb39d469ebac0a22808b8ee3621c053b30171df4e961d00612b4b,0xbac37f0ebcf6bf34f21881c1508438fc89940376d3bb4ab37860c9564b4,0x5d8c3e270661690cd6f29d6eff3d77d71b07c46835ee34ef1513f56ee23e),
(0x43dd614c1812da0c0815211e261be8b2283797eb26267d0efbce06fe43cbd7a5d,0x0,0x22990942229451116adc4f6c36267e212020d43f3052424cf6f834f1a4ecc0a9e),
(0x146d25de61ad528d09052c9ff43c61a14647b9d360573cf4ce3d711f56c890cf08e10dc79,0x225438a01066f7f25cc16751a7b4bb9b5aa17cc03ab7a048136d3cb15a815a49c032e899,0x21a2175d329f7e7015ef94617c1398d0c9bb2d58e8dfb48e1240f37b021e3abcfa5a31de),
(0x283cf2f50e5239fa2ba0dd64285362227e3e1315020b06c973093b41e30bfd4a496c4a61ad1ff,0x0,0x1cb6a570261fae91f7f1f031d2156bbfd79e1204eb04a81b72bde6e93820a3fa73b142959fefe),
(0x283cf2f50e5239fa2ba0dd64285362227e3e130bf18192344178bc47cbf4c4f1049f71c2e518d9,0x12d33cd0b8328d0551ecf7030a43a86c943ebb8a7b930b4e32a6f22eaad7fae56415384c487d34,0x203f5d06159c9202f6e493bc45114778bb68514b9a43b0cf387ddec07e3fb683f360ef112f9ec6),
(0x5079e5ea1ca473f45741bac850a6c444fc7c262161ddae1d296266f63de35f5f14e7b2527b55d9,0x42bb5bd8824eebb5b7e25ba18810015798a3b6c33dc955a81c19bb3cbe581b7eac8fa1e623f1c7,0x3ce662e82d60dce1450e5c9fbb49b22b82985a87a7b6c32cc4aa948ea12d9e4a85942eadf1ba94),
(0x369b05744f86340e6237cc68da805841e2d9d440021c3fc630f204b9fb714115265d2cc9493432c419a81f85,0x2cbd2bea0cecd3a1154b970d8384ffa12ebb20f3a3dfdea802de84935498bb136a12b10b6409d9e2e7b79781,0x367a6f60ad1e1c9d38aaaf5791987041696038a4cf4fa0a12a4fc654eb90b791ebb5d72763884b292196a638),
(0xbd0d9a6765714990f63c359f1e8f2c0615ebca9949c3f2bdc4a3ae9ac96a80098477f64ea330b41dd930283444a2ad39,0x0,0x7cbf077560487b5314cfa09b5984fc6b1ff3d37b5db2bd1d43ef7634feba47a12d90a3bf53a88fe96996efc9d8d5cd71),
(0x1276541418e8102f280be13c89fbfb4c982406c8f83422b48af7c71fe8171c94a93a3c2c5666a21e0bc8f82c841778d8f7,0xf5dd1a3d0440fae5332b9e1624a7e248b8f9e6979f3ec31708f411018920f802f125123ef0b57c8a801898db03259fa5b,0x90c013e1753bc83424a9ff88178b2250f4c8d856fbd3a0296f86953e1e247882c07ed2f0daec181a252b37728f2aa63b8),
(0x49d9505063a040bca02f84f227efed3260901b23e0d08ad23166b2a53533de7a1b7dfaeeaa884986724a6930e3250f40ab,0x44c72a196537532f68ffb6612ba2a91ddcec954471612f181f05386b7acadc6e7756fe75d50d2e6ccdf3ee765892a6dea0,0x2a2ea6007e04303c73a3313594c152d896773ff9d76882e6f6b1833558e8fbd2de9c95aa40be50d390f5646b6173c6ec08),
(0xd1a0d21eecc881681670f5c6db77315c3a064af747ca705723d9865767361e02364d1d6d3dc371c504d47792c95f998eb1b5be12b,0xc24ee9730614713487ab86492f319e30d062b3b685710c7ca4a2b1e7ad9f390562a535cfabecedabfda057bde589e8d1c50ddf145,0x8ae0009850f58944b63ecdbd687db133de2267e38b0f1285d7566e995c673725ddbcdc691c68e8378aa7d3e9a6a1f70c5602fb0c1),
(0x154dec063797f5a6ae6c8edb21a64ab97355ff24ece06809a1a7385c49c9d9b202d136538ff5fa0bee0aa259574683c448fa9dc70b3db23eafb,0x0,0x1148cffcaa26f8f238c393223cc4281c40a9dd46af6c768253f2c1b1133f18dc4a851916ff10aeb806b5565d53c43f47ad6c9beb088e3ebc9d5),
(0x366c8ed128eefa4eea525dbf7dfcff03ee8560c627bfa4ec6d64dafc42a15a1bc156f2af03249038a92bb026b37de631242f6b15d854e844ef5537d591,0x0,0x176291d88432addf998a2df95d8a35d66c2c1d906c83fa2cb1ec0e19de1d9359c4b6654d976ff7f26e7a748b3e789181cc6dd22abaca862fb1814ffbb3),
(0x1b2fe6afd7f4b1261fe9b938c28dbbdc14ccbcc1bca72a00e2fd9bac77c0de268efe5198fbdc4e8055b91c0dab9ec8b920628d89a0e17a5c211c2a5b327909,0x7534d4f8788541d55c3b69e831493c683b914284554e467691d768664e6e0cb88ab3d555d9816a3dfec4f4b9b3bd242df2bdffb1026f3f6e64f35a1ffad27,0x1001cac1315220c6454888d78fbf30c84611bf5e4d76076881ad870cf72bcb499eee67cda8c33823a331ef556dda952565f09526efeae26347e55daae3d39e),
(0x21fbe05bcdf1dd6fa7e42786f3312ad319ffebf22bd0f4811bbd029795b115b12eaea9023b72a872a1b9af547866f47aab8c4e716946fac39215754e3506169,0x164fea42993ace041c696f4868e0a49d08d1e64b0fe3cf1f98e216c170858b5051cc743d7a1dad4f7e99416c90b3025c9c046f7a32308e6165c3e35505b7531,0x20cee5591ac93e3684ecee20db100b6d7292fb513d6d6e499bc4610190979269f5fc8dd5660fabcc47f976838a89ed1af89a99973886e845264ca6c1daa3229),
(0x3058d8d735ac597d290eb68994adb514289e585d8b9af8b8e11ee0ed868cea5ea6ae577a14589ac1b6bd21fca19aa3fcd0dd7b6c4ca47ab6203747306c4bcdd1ffcb365bb19fe3,0x1d613cbd103e7a9af4dbfed1e4f49da7db9530d8dc00657863865d5475e0ca07200fbb66deb62f4d3707bf66a82a58f87bbb524851f7d7234a7d7baa8d49b82c8ee49f13e185cd,0x27d26ad0c9faf0ad3a2efab7c77db5647070ebdf66ee846a6b7da0b51dbcab27066a74ea17af2ed575bd76c56374df39a5ade95a71db4c97da371cefddf392d300388df42c8549),
(0xf589383ff775ebfac423d8c97834b14100c92c8614a06a69ee4cf2124cf467c5f2422a02c968ebd832f51c0daf0359c0e086b9dc44e6ce02b3020dfc987df852d49b059774cbae40b,0xca2db5ae1b8babf449077286871a2c4f8d59e97130b4ce01afb9f6b89ab8ea884a1943d999516f4f4b570f8e7aac090ef9fa01e5f00274f433759cbfcc609d3f01681a1bf05495209,0xbe03353db217a8fed4113a9b2715f76e9a777e4f4be7750602f5af1e68816d207db1127839a439030743d92b1441a3b6b3baa09f344c8ccdaca8dfc0b79b9ba2af601fa6319289d01),
(0x124924924924924924924924924924924924924924924924924924924924924924924924924924499c362f4a03d8cbe245cc3e64a18b1319f50bbc61e859c98819fe8eadc01bc7235ca522ca831,0x3e02c19f75d09c0d99d1ca7056fe0299c27db1faecc21bfa0b9bfc63c4d5ed228026e3d2b1b4b991701fd4a1117e012aded42e5edf820f37e74c80a358d3d8766afc2ba7a56d3efc7c2ed1eaa3,0x1f886cd178ecda9892a822148f1eb220114a18cce2a59ad5f713234c94314eecaf330126092e1462e6ab7db8b1540e21a7c7a68580e8bfbf182a4b1f27c115e581f0fdadabff7f423fd876ccc4),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0840fcb,0x32440f6b1a9c0b0316b7dcafe1e3edb27d36ba2981e941467d61e37dc5d50771b46cc1d02bad79681bb4102cb38f239056f02ea17d4ca4fe176291e58a2d7500bbfe5800f8bd195c4e0f5068f6ba,0x3aaad5050290d302d31bad99d6e57d6470c5f30c6511b5deb15b9be9a74722454779fa8fcd1283e71667aaae1e487e99fe809aba850601c243a1124d24b0e6383cd1ca34ad288d794e848dab7484),
(0x202b8bea31f8fa825b05a565ca40641bb5b91c4aceb161,0x0,0x0),
(0x100000000000000000000000000000000000000000000a37dafcb,0x83431c283bc914f8a3cf4bc9e5030469b6ef7cfdf00ac031723d,0xe79360a43186a366681415bafd81073e5fe04647710b7e275ff6),
(0x75ed5b2cc33272c854cb7b33ee7ac084bc4b0a8c53feb0629,0x0,0x0),
(0xcecdee13cf8f482a3033965e6049c56b9aa793162ac077e1fe8f,0x3ed966bdc4ce2275c60b45237d52202be2d93da2ee361ea9fc9,0x3ba69a911fd57ae1f23e8ba2030ca1bef9cb27356ce33d31f8e0),
(0x5db54fe0fa0cecb31dd76022c3a9bf658cf06c090b0ac7037ab167,0x43a31b61b3313ee68e8ef394ea61c094f63e4569d6deca77b0cd59,0x490bb6acdb72ecc4c17c1c4f0d0eacc19effe0730bdb820875efc8),
(0xef6eb40259a69067d8d0553a577811929a428fae6b36456c4c6a9f8a36cde55,0x0,0x803b21b082f2a7c65be81e593b1cd965c01d6881292a11984f19dc5805b6ed2),
(0x3acb8229f7bdbbc3d028a07db48c96e8b0b1a09f957c8dba3fd0065fb79feb6522b,0x1157f0ead4f4893dfe40cc712879dc912fb6b55a7febd0bc3fe1a7497ad65da83c6,0x3674a540ab1cc11f5d54a120eee11855843ec4b2a9f33ef679f421c751cb20f760e),
(0x6de0d828aee5c045e2631903965b0890db211ddbd43dd25f01f0f4e13cec149130c734da7b,0x47c210b844b692552f3e61c1f21ac94d449ae2b7cfb5d79b6e01647822b454c6deca006c0a,0x3fed161a911b49aa81040384d4b08164fed401abf2b10464627067916560121b587ebd2d1e),
(0x149a2887a0cb140d1a7294b0ac31119b2916336660f732515ec73be8e5dd49bd70c419a8cd3,0x0,0x588fbe66960472f4f60874e3e0fd354a5c250ac0f3b8e67a5e7d0ead0564287eea3a6cf3ba),
(0x32421ff74b695c089eaec0628037b9f9577be07cb34cd048d7a15e10bae8620712f8701381cbb7e43,0x25ae1d11d1e6f2797fd3c664134947f6531773406b1d1185f70e9b5eddc09515aa805462a5b4edd92,0x115065e4f85bbfe50eb37bb7c64d905e55a748462228910b200e3abc1c522b4ecf793b53d88f3ac55),
(0x3828c8506ca15b274c9abc0ca96b58caad5be1868fda755d8e36660f14b54b4a9bec034141c3795633d084849,0x0,0x2d400aacc6443e7af0dab2062b2278de6ec9f58ae5af7dba79eba8a42c1513da009b561a27ab5eb0cce0e444d),
(0xab448d6fcbd7a27cf118c6579254bcc38c16d6fb4ce661fee833cd5e6ded0eb66f6ac11c9708fe6a9d20942bbdc89fb,0x588b6ffd0b0cd030d540037545b6579f816d4e93b1838a962e8e41ce128bc600c64f13720e08942d667d59c3e2d7bb5,0x254403c4a8019c679bcc9ee8125a36f4db3e78ad5f4433fcdad82c20d72c6b292f809a40ce484058b46b208d8441c47),
(0x1b4210e76a36b79246171c4d6912e23b6a85fee1d4a24f4a9c3d4723eab70b21afe02d7cc6376807a3bbed82aec3543e9dd02d,0x10169231339cb5752bf22e4425952e6dff55c2735834fcfb42c351bd304be6df7fb4b5a3c1e9f75d6be16145608034ccf07c96,0x1525bf65603b65e1b85fa45034d7d1231b7c781e1912f39e583006bbca173950ad0a430872ccd04d62964b589a4ff7883dbb6d),
(0x43f6b1d56db45d218034730e8e737f1c2977ada03b347ea26b8f494e6ecf4fa0d0c32608f4a8b799bf9c41c55e7c6ecf716655b28ddd68e5,0x80ed69663af4826c43bbe604f8bbc965ff5fdc7dc148933c2ac6c36a2b6331f1870baea4eff7e404db96243a591eca63fd815c98978478d,0x3b4151db1e1f6bfb44eb5accf1292dccaa8a7db3a72d3825c9aa3c3d5f4e8695804a7557dc9eb42b9b7b0da711c4d612de20998859c780e6),
(0x4afc3c144d85c1479b1fc0f0aab8a367760700a15bc8bfc9bba4286338ee1f0bc9e18f8b92f91157a197288e7a7b4eb89df6686a03cd07ad9d4aafd719,0xa358526aed0bfb612d4833b6390051e441c9fd61713ca20652c0441f89da89d7bff04d9c06caae5a81324cdba696e305cf22e85f6461537d3e0d1bb04,0x4a1549023ce1497e184f938443595bfea799b82c3a67683b5f4dfb4d38cfb0923f5ffd245c72f119f63b51817f22538909b99fa37207dcf58e216a50af),
(0x1642e1d60703b561420d6d4772aed082b70a142fe73f98efe3b4bbfd74e6b14221f6211f62e04e01fa20b4b539b4b3576ca98ee37fd74329aae86afe6239,0x14b0736a78fcb23314cabc2e9f8f5714e370c8566c94f823353c4fd10ef5d83a686dd2b3c47d6a5c859f118589ee29633c1f37f0beb47542c3d7c3cb747b,0xecd9f4e45cf3b321cbce9173157344c879fc5464af40d67c98f08ba49c74f2e9d84da00b05f9db4bc9835b3c019f2eb45baff6ab8975ac634dbe65fecb0),
(0x3fbc757f3c0d4a2af991594474052ad47ff7475436e241ebb3bdd1cbe7d70eba7aef1f00cb914da94b9722e494589418773e4ac9bb0cf16a8aeddff0a7cfe56f,0x0,0x35bfb5e0e7c6164b073d0b9545ecb5f1feaa63bcc29d805d01a02edb5af3b71f85cefa2a987e45acfd6a146be693d1d7d0ca359645f80b04cd85538c951f03fe),
(0xb9cedd6cec26ce51ad56cec7ec3415b504e49e31e332528152a5810d29963190f8a1a6f01c162b3d13c2b93e985d6cf507fd7e90019c408156dbe2aaec0d924ad908375,0x0,0x53c3a35f7e7e020c5a6b34d4cf34cc690145858e66ff800ba5af258197f18fc361184392b3bb7d6be6d92f6b963224fa9d9a4dc43591d15e534063665f4ca2f4653acf6),
(0x14d9c35b947c3f0a1cfcc03061dccc815620805342c1ee2f867865dc3c4f1c5807d182e59675b2d4521e23300eb7dffb545470318e106cc7bb2029d715d79610697a29c30c63,0x24dfff2181d1d3fe2c89b7eb59c3cfed83d760e8bd0cc6a995e9dc75214c8728fd9f47f8bbe11e2848bd0a9cea7342cf0d63a4bae5a68fccef81dc4f10d115812f9d05efaf,0x11f884d38e057365f8690e2507bfbb96449eea81c4bda33e275a999ebefbb4396955a85fd4fb0acf80e6aad57624877d86ed874d0395ec686db6579a1596790af2db2a2fa43e),
(0x13774d627f9ffeda710ff76d2b5d22ecbf6857cdbb530d5e5e8a67189c4ddb762f4c992c7957c21cda6a9fa12b8f3123c73af0f276f4f78d7689b065d62d6d3e8e5d8fb025e2c3,0x16c5de21da0d06f17707076c82d73056b7781bcd4759bf594892c10199ee470f2f9da912acfabbe9527fdb01aadd8c6844d85d5a464d9dd351aeea4ba3e352a1dd9f289b94b6b,0xd352d9f6c96de28c6c04ec135c79db7bff556748b7a1d3934a963ae68e72f9d614a2f71773595c8ea971e78ba999d7c3a87786383d0e5fcf20d0b86156f3505691d6bc825b994),
(0x49db97ccc8dbbda62f1ae4786597d092e3fc95a4c5ce8da91e14804a908c27bdda5650eb4e8bf229386234ee4095bed35849f55efafbc8c03c989bcd23f7d23d5aeef546d0b9f459f,0x29f49a032e00a5459b1e76fdb59fa46c8d4740ed9503452228570bffe7045c4d3fec61d7e8e759fd43a86eedd03af7a16a3a8da258e43d06c1d140a40564fa7b4425e436e6a828cd1,0x13adf04a2afd2538659098b287c1e45e42ebbaf6695f45d94defbcda5253acd3a10cfa931847d0940835b35ea8bba1ce717db9967b2c2fa7b434226525f91fe5ee8ceb8ae49b65390),
(0x2a1163665427a8f537b48141d35d887caa7b4dfbe9eab60fe3720d527874d462d2ec49f70753433696b0fe1b9ccb7afd8b7c9dfb6ef8af6260e58b63549d9817224a6efeb11238b61b59,0x159c5576ba823e35f62b4d881328acf2a1caf34d95b219064810fd38115fc747d8cbd846c1322eaecc7d94b48c8ceaac1cd279351553f4d7046b1178520d4ccc420aba140c5273d6ee1e,0x24b6e8d025d16d574db7b278c0395155ec818121758f6f6f781f7200edacc5aa534521f628fa9a4ad455225f4d0fa187d31277291c4d2a031c4d0ebe3428ca95c992c9793cc1bb736034),
(0xa8458d99509ea3d4ded205074d7621f2a9ed37efa7aad83f8dc83549e1d3518b4bb127dc1bb5c3a82b88ac185dd38b5a866fa42fccb11d492f4c6f0ece6e3cdf7a2cacf9c1a1740495df,0x0,0x592e82935c8b7bd3a5748895af2bc2dbacfd8f35354749ebc7ac120bda459fd9a5ee293199a717981047213fed65ddab9b76bb22e844fb16b21d14d587aa9f324915a6e671cee1bd105e),
(0x1d64c4015d55856156e3473829e3cc6968b4d597898b56457b4deaf33153704b708709c5b26289a22e8f1b99ab36a79a7bac609a766e02c60b1532171f5649270dd3783b6bb7fcf722d71bf53283c971,0x3bfcc3c1362a1e0306f7410221dd4586d033c86eee30a1c0272f799a8263895b6f7f4a040d84644ac4d49dfd084e00baa8021611729e45504483e31bce4354d3ac38bbc68e6cb967d6aad590b43ee96,0x3c45fc41460cd236b0f2766c1861e7aafd619e333ebeda74e56601f9dc239ea46a631241dd5f2280e0536eed52f36726ae8b5925e375209ef58295ba15a9f8cb51394c1b39234c7b00f3c320449a3b1),
(0xa0497cd770f65b56cdcf605e446e36aecefa1cbe5a0bd272e464e53628fb005b61a0614a10c156886506fbb87ee389e644c581905240f8a8b6f9a69192ad140124d84540cc6141bf082bdb117025f783c1,0x7bb198fa39b5b90a581e8e4e77158ee816c613e099183cdc59442e1648eee54e4978c9887ec6bd4ca6709cfd45c00b96a0bc67de7d824782bf1a96e860f2345901239b92be8aea6fd8b5420a10f2893726,0x16f3f79d6e45b5ef08da4db91ebe408866d705eb03f3dadcb332dee11397f65e6e7e6941b31cf410c7d47846a5fd60a0725e1303abc21da956129c31fd6b252eecc3af171f52b7cd86b0b46f80bc8f2233),
(0x271580869ad3ef0e46989429072414d40b231bf771ee21ea2dbc0c693737456b9e3e2a304839babf377fb53e3837e7127e47da4728058182b9eb5e7f6567ef84089e8a111e94231ec412f13a57d6823f532c64ed,0x2d5c8a39ac42d0d2727581c6bd7988f0789360fc5252cf1e674c194002abe1d181651461ca2968958d060b80e506b07800a03649ad8a09e652eac55a4e60586ac8633ce8896473cdf1349766917095b2e0348da,0xc6ba9107fb8b93f90f34d06bc5d61b123aa29ac7ee0c2565029ad405e3d89b7288d39b75c2fc8d2df172059e079d5440e90c1ec35e83ddb30bea231417327b92c0c2d1c214b6f245dfef50a4e30b885982629a9),
(0x11bd2639f87d8b9a63ae9b6e8f983dd924ebda65c4e010e9a53df3bea45cb5ce031b150140fd8f06d92feec5e98ef3fa7b802f478156494dc6a4e996b3669829df986a2b53514d12ded639a19eb59802bb8ac5d69de620e4345,0x881041cf8e657ef30042f552feba4c6d7f5aa79a91689cc606e1b41ac08009597bdcb6cbb07a4402c58a36bdd78f3bccec4b315598973eaa642b3da6d26fdf872c64c3b177239133fa50c59d59012232f40bba8f0530735863,0xf12c7a13d75921d50704176bc1afc4a10bb893107ff5363e34ce9aa6ea264158ad9d38b2ab2b2e9c5709dd8a8b96e44b0d6df6a2c911eec8424c8ebfbae6da83df10aeb843fb4c0d16a7289813ffce50f4200ed4adf1e02a1),
(0x162c6fc8769cee80fc9a424a337e4d4f6e26d0ff361815240e8d70ae4d73e34183e1da41913cf2c88f7bea77637c6018a7affa7b11e5ab1c7859f5ca3f0ace6e58910b348be97831a884b2453e227a3c7305937f206475a76537,0x42b8eb8c50a5e34b201eba7f7638e55d427be1a8740b52002451284b3dd4a01e5e24bcd689311066f05b9f20aad05bd476fe1db26ba4fc2ea3f4a27bf0f3de4934dcde30063e519fac81b1157d098935900c2d8a30c485ec6d5,0x2d3ad67c8b379279bc1bd1501fab926c4f332d3a39a7d5a5e3e69e563164f33637354c1f748d9d2860d9f08c234992dfa51166ac33701574b570956439eacc3b2b5a54b867e5022388177aa5487261bf9a21f5901b066073cc0),
(0x2ec84a9b1f4af5e27826877ffa3dabbd676b8dc4a20b820f3f03277092fbd2a48157270803bcd92ef05c2fd739f00fa322cf3863f89a886baf07a82cbae4772d63e59ca917463e2bcb3c4407309fad9d7c547bff5dbd55ecf9eacf7091,0x433e7ad5d31c4d7751960bdfa3c5989422a5c3d3810671e599f14478d0f02f1cbc4bdb3af7bac056fe3c10125651ab5d83ab2c710262e29ff9d3224f0cd2798173602c31f76b0699792f93eea1d41f1710879d3e10f8e5ca5f866a01b,0x170cf4687a5fff6b3379191ee91322d04802a3ed8174154e25be52792ba63e50ccc5ebc502708155109212680ef94b259a84faa6286aa98a35164032dea952b04ca8d2368a1979cf4be3e737a0035de70f30b2818cb3fe294e670c2492),
(0xb660d2d8bbfe3a90e066343ce98c6b84612d4aac8fb8dd076fa64bc0dd01b72d5039c2293e9236acfd0762810bddde02d972304350abec8dd8c27aaa32177c6278ad10c5febc3d0a87961c09191378051043669bcd550797e491d24582d5,0x169f7998cb1998baed03b0db7fb655c4aee9adcda1067ca44a7c284ef375bfe7d303f8ab3b8abda2fdcc1c58034f43c4988a17cf315b787dbbbb4b8bbc4d527f6be391ebabde1fb092722e75e9bbcac6b1861e9d3cc89df3e07c2faad34d,0x27f54b1c9918a92eb03dc954ff00698cd5fc6a85008fe15115ddea9a758d9a907230a58408f88198ce85b0136db4e6c0404aed16b8d663c5d6d600bfd8a615aa71d1af4e8438882729bfe4b2f35074ec92916dc725a0133aed4d0c2b8558),
(0x2d9834b62eff8ea438198d0f3a631ae1184b52ab23ee3741dbe992f037406dcb540e708a4fa48dab3f41d8a042f777aaf3c23c1d7145ec25669ebae0ad6489d93499effd9af3f7ccfd13c3fd7f57a42c20c1a4a99dd04e79b9c878f29248f,0x71865dc68b4c4a5da79f8ecc1ffc291bfd70b9f57471462b8555bd4c74d9b4d518fa3f53f67d45f0564fbe6b639d8f23ed224d30291ba8fb2dce9445a9961d8ad15c15c199c1fa26932863312c282435bcf0b79653e2cce9a5b753c922cc,0x17559bba9ef9660267394249070a22e01326806aa60cf26dfbfac6d266d70d0a9f3a580abfe8577013d82a5838d322cd66f2102ab5385a4ffd8b9fabbc9027c140a0749b73776c6b13505987b5259b17e1af4292d3994481662ba5b8c1cc8),
(0xc1c6e00647be1e39ee6c9780b825323ca7401f5758b46ad7e6a0b07cead1d2a0253d5e4bd27b5a17ccd7d8a91c9bbcaba3c402672cc3263246fe13dbe1555eb03729065b91d063835160a8400049ed61d07a40a71fd91362a24115906a7495,0xa315d27cfbca7b373524aef858b5c229969b98d047c56d6d3801be6c55c1c5e6e957329d0d0715c69f4a452f268938237d544216854713d0d8888452e345e1b61c769f96075b43672e65e7b20b830655a8186c24aa98315aee903365756736,0x7cd4900433817efbb29711022745d3ddbbc5111613da05952b2d1aaf70ea0d87b0b0885ffa7975476a860eccf6e96012a5059d6f25ceec02253762727c66a133c628125fe36cc4f0125e9edda9d94efc9202207faf0188a6af241b8ae5ec5a),
(0x3071b80191ef878e7b9b25e02e094c8f29d007d5d62d1ab5f9a82c1f3ab474a8094f5792f49ed685f335f62a4726ef299390e8ddc245d0bac26f0c3b9a7e7baf12275793a6d3e5f431dd779270f42acf7a93aa3813bb3e5732a0cee75a5ffa9,0x2498f89fb049cd3329d87431bd6d49631e0803f89b845eb24a3a74ed8f798000b24eb3d05e4c375c63dbb960cdc04e26cc65705dc04abaafd5a20247540c2de8c5bf2140be758f2931447e1a450ab999d9bb07cf7e922de26d0753f20d9be60,0x1506501d56761dee9d17f0fe31d4a82db418aac810882ac86c7d86e5f0e888ee3323d9c27c2ce6fd945bafee559cd21c1816f1e42ecbe8770bbf3a65c076931503aa02b8165ba48ba268e165a57c074b27c0a46b35e6bf9586deaf1b912aba8),
(0x139375b87f53d52fa63dad307ca147166641cb85a0c6396f6ea280e81cbc8838dd7341dfa305309f1dddf70dc31c05328e9e1e7de4a1b9df5c6be3a0d90e04f2b066a1c3f460846980fbd5df13a23d52980ff66b7add9958464d02d0ba0d8c265ef1e05f,0x554ea0bc910095bcd64c0a58d9bbf96f904e1c9d7cf850b124f9b602efa58ef9c094a5662983765fd4cfdac9f8eac97c7e4a53ad1342ba093005d0faf26d91c24198936a46c757a7b33acb3105c953003bb625088b655758f041d80b7f8193a7d65daf9,0xedc019c084de17d3a36c9cd4633dfb7ddad432a938b4afe904d70b5f341b91830b73223e2e28184bb9b73e50f7887aa3b3452aa89e4ab9b878a5fd51fcca95a550bc4982b8951b7c9cbab0f5487a969ff30d2a1f7e0969f871e06bfe5208e40a73334a8),
(0x12d2fe09b43dc166823dfb864c0dc0b3ea30b69d72dd50e8576544a638279840925548a2b81379255f46a26fba46812218d7dc3225a1a9683040168b08950523df2954307fe5d774f10d13afe5819123c1758a788da96cea49350a1d18232acb8a1e70f8d8ea09,0x58262b5b41c01625362622e9a15705d7a42a9bfcfbdb947eff2c549aec66881bad5a14d37c01e1823de235542790c7866bdc913d4e2c5061a7af73d1881ead88586aed7f05548544f73b6d8a5e9b1a32ec407cd0f46eda23217afac0ba5cf3998548cd24f8118,0xdc0644d9c7ef89ef897f2f4422ad737397cec303bd2e5f092136c0ed11bfd633cc5ec4642433529db2791531c4db87957e7915f29d2f3be815f88cac84420653488ae5a11b7b6d26b2023d4b7e521da3e647d8dbfe76907e43967913c8a8145cb7cb1c1267c3b),
(0xf3f628eb2abd867f07e9c8d543958ec7e72c0ebe492da2a38870db9d56c3a409ffbcc11da64d6256fd17e70700643453ae8c50601f30bda1732676e6240553ea1f45c6ff3628d5c68c9a57ea035372ae626c05232d68476d1f156e64face866f983ea551082ba20cdc021f,0x74aca9065b9617055f741b0863a05225269c90dfeb40110fb2a1d534a7b088aa44c48f0b56ebd92fbafecb61f58f995815c51df2ab8f711a26b151cab305b95a0151b6a1893c021e10ca9140c7e5bdf3ac1a8892ed3f3fc1e8158134dbabfcf4112ad87e025aae3de378bd,0x6f52ef1bea94a6ded5b537c538e9f9d9d1c1b0f0acc649e7f2af9a482ade4895ba997c36c99a203417c0119f62074f855e69e161a513383b891fac608c648f0bd17fc41dcdde699b8134fe2b30a938fe9e449277643cc93755a1caeb8aef95d8640f85dd8f1e0e2d240f40),
(0x38a1fd65a9717ee3cc065c02b92f0cc709d7032adbd13c5b4c82e6902d595603dd3269c500a692860def4540990613e1e1e9537ed4742f7c2bb70c2cdd6651a6d8a8f3b30112d5462334b1dd4f70d5540acc6b296916e0594eecf0de70f275d564cd38ccfa172bab8bbd19849ee5,0x13b4f5d272f9ad32e336d09f532d83506bb3c1b221719596da7e9712484bbac8b29ffc9c5ca811dcee655916a4c0c75a8485249eed17e3544fe0807cb49f19ad9c739ecc917e6a4942448d5077985ca3bcdeec03dabdf2fedd09852fddaec4c72afe4d7560c168b3ae7abe09a939,0x37cc49cc8472c42c16be8e3ef0da9dfe47c53aaba900c12bf22589ebf06fd121d04a2ca11945df61d27bce38b18eb55e6c1bc2c5d9c1d657d28cb977d4aa836b07d792a451227874152186a5712b19cf316a4b0cffd448a1d94fc4e48d7e6f207185bac3473a629e5006eb218875),
(0x6da4d6d7ef9204bb44c39be921c8704be533ef58dcfdd24b7e5c3a23c85c42809122973871277e135b406a627582fd4444e13c2fbf9044e3457949fd81ddf6ac81f4abdefccde99d4a2cce67937fb30ca3b01a22dd4db439ee435d651d9792f39ad3eb2ecc81326693fda40369e6235b,0x664ce63dce9781716055b4d9cdfef1ca23496d35ba3ec3bd62a90bd50c63e61456a9a349fdfc471b254d152233751b361c7d4a30a14fc7b799e07ba480f287a2237811398e12ee6afb8480d3115d2e3774eecde6540fe4bb308c77e378918037cc712f8249c3ee356ffa354b11783a50,0x71805c31ecea77a36f13c16ddcc49370756384aec88e32b1e95f2099c9eb0d722e5873a8bd72a85896464992d12732ac8bcd00d4cb174ba7a9fbe11641fb9074ad7c2f2e7b0d4f5d63590978d4edd0cc333a9051a500d007db9098335973337a5931cf2d758e0557059955fbb954347),
(0x1e470ab9fe29d51b578d12d8b4fd9cad1d260f54f5a3afa6fa27522cfa45a429a473648cad066519fbbd7201d1ff644585437ef2e9a7c17bfbe67b90aa67e9b89ec4a495fc41aa2255528377076624afd850949ab857e01c85df743506e9e498b281dd8801e688095516190e0dae290d9d5c261,0x10130e72ad6fc53bf32c7eb0f083933020e2d9ac4e6b356ef486cb044026ad16a6ecdb17741876ee9584f0e4f5699d961dd4e427a55e15fc9867b3aae97eaea0828423593508875573dd001d0473b2c8f4fb6e78ebd5fcdbf0fe6c114ce588019afd3bd215a7216d6586ee1ef0188ded2dcfa49,0xdecdac970bff2afd7dbb1a23b6f717b4a38499e0ce0e1be1b23e8818f79007f9a05a9fb7b4c1403d834c6039b08fd454828e754d64eb05df9156505834f971b46050054113e2343ed04e783fff4f813b26dea7d37f0acdcd5242191867c5a9a90f3c8c2f8dbcd8401f69bdf9b119add7b4b99a),
(0x1e65bf863f0a38481767bd4af2042a612236bf0e422d4dc7fddec44db122f50a412ecc1386315eb6443760029117fce79644c58688c1f83d9543d2fd978985cae296ca3d9e27218220aabb0a755809a8188abd1925357bd68be4a6ba7e876383f85c2ea8754c45b439d503dd5fed8c487b4b9a1a60cf,0x8a97f7f097a4f1a5e465691520aeaf957df9ea7369d1fd49b06a6216d72a10a51503ec95a9cf3f8e7a1dd6044b226eb437721eb63de600039560cbfc32c07f4369c169aa0e03dd2e1239da60974007f99e2f615f778745927342eb93f941b3679145d9598ce1a42aad52f4caae07caa20d4f02c09ff,0x148f284c37d1bf4af79879d3cc2a64bca9987fa7a678af3600f9935d2f7ee8247cbb2a2bdda1d440a38325702846a744a9783dd163b0356cdab096ac9663914679387edf625f9fec2bcaa7295acf7e830bad22d7625c6085986f84a596b3482db570b9baf6e24e6c5f0c53b6ea7aea63d5157368ef62),
(0x7996fe18fc28e1205d9ef52bc810a98488dafc3908b5371ff77b1136c48bd42904bb304e18c57ad910dd800a445ff39e5913161a2307e0f6550f4b5d1513e7f8c219d69ce4eec1587a012d997171910bdebf46e6b9b36f831f500c014e0a24dfde5cb4823951753dc03bc340a82739aa9cc5b58b302d,0x35af7873512179ce467e40b069e1556fd5c79d6b2518eaa0f21799e9e32fbbf4f790d840d9292440a2409c0807506176d4d4b6ad3c42dbda09c3f05ec1ff9013725d8fb2cfae944d17480a2567dbefbb8731037542b2681e897bf543624d117c3f4abafec9ec6100e16462b893f53302c898217c1c5e,0x423940323909b8851a8f29aadf0c67956109b4c17c3bef058a39dec84a9f7bfb844670235df961336bc4e0eb5354cc1f6c1ef4d5988832fd6bef03dd0571a4358309ebd5649b508cf6ee5420ccc74395f0c07b6a848d6741481f614e6e825fb5a59fa48780f230d646161cb1b9ab85b2964e8e9fa4ac),
(0x135012ac8371eccb52e8ca752dcac1f843e0e45e910af0b74b09057ae3f124e4ecc74436634172148e47a84f35352a3332a86f70723f5fe6bb60888d2115afd1984c26adbfb5af3fc1d2ab8820b38020b8ca61307457a64625c3ebc974c394b206a67fcf21908535c6878507e2515cde22eae7585922c8312a4614c09ab,0xa79b1678b28807715282d696a505fb459ecdbe8377863c5abb2b95d7c170d4a3fd62b94b185593f314155b0ea8055a8c3fcbb2e5866b621de5f949faf6bcf5acf329f5104055898c9bb2a4ef0accb6c58478a1fbc0bb79b9fb2ac2c25c481ed18db834f492af7f83c60d8e56de1bbf7a66ecdbee04b5f10f9cabff7b0e,0xdec27795e0ac22b7cf802fc60090bcafd4fafcfc7f5b085dd09819ad4021138989ce10d226f51bf33607053da9b93d22890da59378b1edabcce19411f3df5e3fba87c195a55a0b73e9042ce10dcf783c10b86b19738c53781372a9d076cceb35cef31a3e232eaa54ecd1a2b4cf7792b7e583ce29e1808734e2bce74e9b),
(0x4ab385c92aa7f27b5d7a028d17986f0e0f87cf6ea35bb1521e712af6e54170e9f7d063fc3184bec186d14f8f0a52e3cab4c9e4c8449e03507b4d996bf7b6f4fffad3a510e6c6f2a71e72fd3a2981748fc93caa03122638f74b0bc6392701807b6a35ed6b9471913455adbf77ec09c3ecfdee143a825b577c54fa4c02b391663584d,0x2c2a9f2feedec3d53d603c4a28e72dc828697fa5052ff1ae47d3d568f2d162b5538a1e87fc02c897c39b592073a5e0ebdd1d3d3c314290d36b44070c2423866b3ec59196d70d2c4d072b96bcd291588a49877627ded0ebd5a05d4263f36273b1a2a97931e5136d875781ce211d90ae0bfcd5f469507cf4728de2bca76e66da863ec,0x2655c13e06267358044d720b9fa93db03588f2311c1792c835ea0daaaa224b00711ddc7e802dae25126a79c10b3d8fa60fdcd70d62bcd779d1b43316236b8bff654a87283141946e237fbb824cdddf3c3d86c01f680bef6b4e35b080683bec957a8051d15035422fe9a9313833f1b790dc6aa14ae210273719aae5f3fcbc402e10a),
(0x175819cedd547bc68d3620cc175fa2b464da70d2930ca769a9835d6d27a473491d711f3ecf797b9c7a2168dcb339e72f587f177e9571610926883ff1bd692c8ffe95698577f31c53ec85e33fe368ce71d582d1a0dfcbffcbd460340f74f7b4541d8012926affee734bf4a9d85aaf60f36928bd9d6d6553c64e23e7f4c436306b507b,0x16895e90dc26cc32f09fa55679e2168984e1db2f0eb87cfb3bc6881f35299d0f9bdba4b6704118e173d64e752bdfdb31bae749bd27caa97e37dfa8cef5d85bc826b7dd878176ed8e96e689b5b8f67183b5caf9404c2d4631aad200601c50db29c4191b56389e9b9f6984bf1076e2a3ebace1affc0c8283929a723af3d565bedd14f8,0x42347c658c521c869cd5ed5cbe6e979c5a624a1cb94c4e774f48d32e26608e848997f0af0d4fbe3e8af1b108ab9618c46a5bb8e808b59408abb20ac76bee1c191ea4f58a2677581515e650b9a007b9776fbd469a155248228b8f73fd6cab36d7325861e7b07203126e0d73faa58422d51ecd5a47ff604be0022ad3cbe43ae5c6919),
(0x21e8daa3955d0c24ed1ba94d224f5dcfe5b317d4f69a557df5d236519a5b1894bc9620914160ad978a16e59928deab6687871afa9378a64f17a432fc07e1c0acc8ef98d1efcce4cfdb817e2d8e4adf40bc252b34d86521cafbc39dbb7ba89423576741a498886a577b18d6e965a469194de48a4753330793be629eedc6f40ec574b2887b552ff,0x7dc8a507181f34b5c3b55c418d6f7597d70ec956d9b7ee1c259a92eace11b5ed82aa76e01bd1873254d558e55c8f7a48b8222b7cda1be86917a19e3437f23b1809d51623ab5e95de9115a31ae96f8ade54ba6bb25b680dff3be0e8ebc18b97ef0fe4163dd43e57191a678cab6d8bf179dddadae5d02f903a66ce886e396bf552b0c6c1f591cb,0xa845ee2a2dd23c3000b349159ff7ca78ef4a6c178f4a2b9dabac0fdc434965d21ec8280273dec6108ef5155bfbdf8faf6592808513cd51d6fe8f323fb6b185749b9dc678946530af959afba0a3595de41051c19bc76e0ef2c44beadffaa3dad6d300c03019c4c18fd8ec0fad36eaae2476bbfc8483774d6aaa2c5c96136bd83a4c773adf341d),
(0x3d08c75995021e1e0594f6c6298819b4a8827a1eb4765f572ebd71e4a321c1efe4d7b6bc87e42488fb997c403b617f3f395d2a84e68d9843449a524a4c8c8c868a1f55c403c621482417c9c2ea35ab5640e34e88d480e1a79a5ffbad75560e0d5d79e9cb6f8f009eafeb3f35f00260592b3c4c7fd06c2ad1402b1dde86ba9eb132f1e7495401a9b8383bb,0x2366b83b07e549d38054403e35808e831e0c9c7a12f806b4495cb11a72164c60e0f6bd8889015c4c24163bfa16bcb89abc149b49013a41a446e0ede892e388d96386d4fa2504acb5d2f7b6a70c88e0d2fa1b4f015fd9485152834e90f8a0e206d9afa5ce470810604d729256f705e546e8f5c1a6153340f1c22ef40e36a8861ad6fce01179dfe41596f3b,0x13fabbefea92d58081bc7844b09ddfc600e3ed0087a9363f0c93ea552ce00c716df2e37135dbcadfd259a2e54f4402bff1e217eef13e7fbe5066ff2839f52556439d22b5edae04eca8cb5d7eb86a65ca3f995439652aeae79096afa8af6b7b7d7bbdd303de4298f101f04de4aea8c8a1f9cb4b0b2965fbf8bcc4ce2866f4b7f7faaad95fdbdb0651c9783),
(0x31f5e572e5c399c86975c307750012f692bb5480881e2e3feaa392dddac89851d1bba927d3a2a27f4861e975252d6daa7ee47e178a580e931de015cf35f52af6741207f8b589d730bd97eb1d434fb948ac4fb8409d0715eedf3c26fde1b452b76b227e893e7544130b43d241b09e9dcd7b197104dc96335f0b41d8f8e259bfe677e128ccd0faf5b2417454c0c4fcd,0x19bbb3465295a24cbdf45ce1458085b5550f6ca31ee17a3270bd68e8f91d1982e8a65c33440de80b6c293797c6b64dc7dbc75e1c9212b531d722c12e2eea24468aaedd9b99e7e02953cd7e2125274277c18b0deabf935345ad40b2f3c7425763f74350c67a9ffbc5864da9eb5826341de2a56f90f7cfe89d71a7236c266b4b6a6671f93a8bbf546ecd4919684119a,0x10fc233ebcb0061809e84258fe29805b18a5b73a3106ea8add041fac5efac9aec92bf127aa0efe278526a5546c35b759f5f1704b3c3175e6e784a8bccf3e7cc5a634823ed28071b5d373f53ffecf15f553f9b19df15971e09eb4a27af349fc2af1d0d9d024990368f6464990899decb8d649173f891466028fdf03cdda1c8579254ac1d64bf73476deb3f613b4f4b),
(0x2f6eef295897278bd1ab9c839f3f8bb1029ddb8d967386ed2214300cd2c2a718dcb7aafcaa56a246e803a90ceea5b0149140ad5c77a223a8e1eb0736ca6081dbcc019b3a5b7383ea915886818ca3b0bf0008275bfaecf6b7eda334ea157e700568d57abbbafff6ba9409c613c9fc81e0f0aee8959151ac56fa3e899400d000bfe14783e3b1f0172253ffe72b3bd31f0dd3d,0x274b1439e6b924c69cd95ced5489b567fbef014608065ed162463eb16f3082153cc12a1cf70413b4bd54037f6bea9664c827857027c068e4cd5c392f11127d708cd0248a1060275f0a4f2ac7e96c1fa333bbb6dd63688a81e434985be37cf7cb8746e51d42fe39c2538bbe9ef89b7e06c08169e3b898d47c3f127c8f2b0d5e0a0a575e185fb886f385099eae4284b1012eb,0x2decddafc03896e7fcceac68de66ae8ac74fddf4f0368e7ed46451888ea1a8eeed38898331a13b8585466e40388ee190a17e438ef67a33a6f1dc852109260f48c87890e8ff488517fd6fbcb1670a11898b077df5e9e5f91b43abcc9e452cdb62de29c32c3277ef3e3644640a4cc8a333bdcc3345f00cfe2676f07c89c7d8faab12e93f134d3488c3713b333704299758a6f),
(0x1a7ef798187c6f171a1edc6d85f47f07e0762da4170a885e760946d729babb56e34a9883232664a59b9a0b6e394e8d5b7d2320d6a6d391eb563249079b0be889c6f4e5b5991586b00716c336f46db813d454b953f25b031a44b147a0a4ff4cfa80bbbbfbc573a6113c054bc80ab8077aff8691864e713b4af28d8b4179397ecc7bf3e4e9bfd37b655ab597bdfd1f2f8e4a917,0x9888973b03c43ead5a7b54a2d18282292f0cccf7becfc8371bad2b82bbded6486231089e3ff072c170a7ca7e997591224bf6de790a99e83825fd70dc1e9562ff9e3eb697541f5504561899708af0482e51ffdc5846f50059874d00d81993e0379bba97f5c82de5b374e4622b6c3b6bf6083a483fbcb5bd28b137754eef1f4424bb030e88e885daa87f920a99732698a5eacf,0x52476a7983ab89e488801568f78548ea0ad0d076fbc4b1d06e35da667ec901d525060d476e9fdd875ed789a14ddd1462b4f9b618e8a45c9b27a3c0fa0f9a9c7f3934ecb60eb5c6781bc5cff4c905bf99dca3d410e68746c664f80c04fc0a7d33f27a84583de920432f0f1675d8ff4072353390f4a6c68a9e36c1e4846670be212fe305e3b745b39fddc99746520ec8b9b7e4),
(0x464d52d16aed7350a687c1f565a8600a6f63eb33ed36e8bd6c406596ecafcbf526136d18f30e44d0c3becc0c58cfa8c3aa667e11d1c64084e1631c6dc50fdc4b8afc0623a2f04052dc5d53794db6671ad37c48c2386c214fc5d78f583397dae42cdb40ef1a83a590d112b9382d478968cbbcae302aecee40e292d587a367e82babee63fd6cb72419fee81577e560483a7f22a923bb1,0x4181fbfaff525d8361ba9d27f25ed0190e80163009a8a01987c8296ebc7cf218b3b855f57d3504999c83a0df1c0f1101b4b34c9ea4f74f8bea715d58a975856e6a43a6b401b09181367bcb506ef2893c2bbf8efcfdc9665a235a32960fca63d26f648c8bbf45c46ba8f5eb9fd968b546ffd2e43448e485e0f6ab5c44b45ca55bd8fda3d8a489b37aa776c3817cca857b00b56e25604,0x382585ac7fc73be18c45e353810c0dd0757d8783b2b96b193335413170bd44c4f0891ab1a0cb627da60d2f28b81ab09b71f2b07811939a9d053d9c56a242b1fc47d654d489c0a333fbdfd2b2517f01e0fb9ce00f2a2ba93e6d410414bc4f6cca76780a82f79634b1162e5579a47e63b631b2c4c96e40e5d1de27f5616732ee0c73cd13fac8dbd3e75bee847c032abf45761b4c37570),
(0xcfd5ac2c2f44fdfe92088b4d3013200734516bbdfa07b39006bb3e7591835912a599487a3e0bcc5654d80096e62353dd550cd9c425505ffb77eb77bde5feae565ebba39cc9d474abbc0ff83b4b71110c6a84343e82cebfe2eba238ad552a17420a23ae404a1d03fde7a54f6964f4992da745008e9a6e445836ad4491dea12931579695ecf450acf1e9f72313d8ba0101b524849a7e756b50a1f00e4d,0xca03d6212cfa9757ad4014d7fd4a4e7716811e13d43078ebe8544d0d4f7a50f7792007f49518f7f82c05cd8434d68215833cbc9dcd80c903bfd79f4e2d15aac0dd2d18575b2a53fc65a964d965514476518a1aa42c5b0293d1f78adb284320d2a42a8a8ab7aa31b25eb22a362ad984be567d8149d09cf40ac4a06c81700826c7e4a04eca4548790822c1d8c80f16a10c09c4e69a2d45c4a5af264488,0xbe27c6e89187f684c42c03b7f87fcefeb69becbe0aa77dd7b62718dcea0449399aa347b58f2894950a744641240cdd187ffcc3e75f730340b03636886cdead13704c33f1e001fe2dcf5295cc5bdb55dcc54d6589fd7e2eeeb609ed461f52345e6ca2e5d856daae2315614783e430d7a6ae1bcc4db8a6b9f26a299bc220e7b5898fb64e6cc75ce7049fb15b16bb1d7103e3758a9270eb7f9157f6da7e),
(0xc646345c9bb8291c22690a426b47807cc91b17922fb9ad3e6063ed1eeecb277b1492f65ef4d27075c6cea44af50649f97b6402a02577cc60824c0eb901cc55cd91113302b1665321ddbcb5f49baa770c01bef8a259708e20d64586470eaee986e19c505871bb7356f42dd295840d08d14e794af65e7c022362deb2e3ad78fcf1647dc519b171a06889079430a1cc5c4adffc02b15755fe0a453f6518795340daae5,0x94cdf5a46fabb0052e5706b11599f63c4c8a07148bdeed11521b264a4fa524837131b0ec8fe6b8b4c6de987b8ac9af85b1f306fba59bb9046a62429e45026954a7c5e68fa60ba21f67746b92da5e531131072b4ded1c9874882682e26a47c8b725cc1d01822cf7c8f14f2c890a55fe5c77adc48f8ae54c4818a0646657aa3f294a4538d67a37565251cc1ce4536cb8cc42a760d42ddf275bc3bc242c33233001c12,0xa7a5c53e1947e916766dc7f1b3c17bb02ea9268140b190398ad6024e4bed1b4fe9ea3b369c94c4fdacb1bb560beb231069c5a56b7c7cf05da1178d76581e80b150951478a7984dea3ececb02f24b28cb954657d55571ccaec83489f9cc24f97abbf4d400ff0f16fd3cc2e1953e4b66846927de8017f7ebf7c98dd0f5d31068c2c1a5b4a1ed1f62b1dc859b5bbac870e65ae5436bcf3159e9bb14f23d34f534ecac3),
(0x526099badd160b13038ad88994e4421732120f939d874f61f824fba5b6ffabc5d6aa44fd195ea8c318b0137c83332ec851cbcd09c9c1250f62b209f7efbd758a5fd6ddce0714656ee24d3bcbc39a14e773ef1ec1c408a9f98224a1b05a60968bb936272328b754c02fd8c44d26ebebfd3eecb4b71544c506901bc5898ea4c323e89d9703065e134112f6a4ce5fd0b0c32e4bae4b63f2adf0cd99a7c4d14ca1343218aa8295,0x2ca25a50ac7827ef3997f043bf7750baca0772779e54980a08ab8653e18010131cd25689485c49b39952120ee9d6547f14dbab475e9eb92086feafa64791e33d4a50b6700a6e34277382ead62bdabf0f1fee243421d2e73b55ae7c988e2badf7a5b16a5b660b6e2f98fec41ab096b5bba53800444370725c68a42a5632722a6336ff273d371238a2c4b70e0db8e2efe8875b1332c6c0d141d8c1219a3dcc3a9600515d2839,0x4db6defd4081310c06ae6c27126d8bedbc6379ecd2aee57f0e4022e2644c6c8768c472725a40c65fd3cb62d2d5af62030b0a7a1f67192c14d17d9a24d0063c99b9cf11f3e155c59b9265a60fcddc6ee52aec97867a05e2211cb813a256b9d1189c5a85447c658a77ba27b37cf0fd509450f2ff2915d245019b61730f66a4e9a1304ef9b41968eeae59c80da1ccbcfa1181d6d74d4358aed8be919f87c48a156ca11687f4cb),
(0x23d61150411959458fc1df6613618fd4bcbcfb6a89d3a233c29d67cbb4d57ac22be9855ed25ab380fd65975034a1344cd6b9040aaf79948f9ba10bcd537452d9bd1fdd022bf324866922b3990b2d4af7d57d02b9eba46deca1ba1ff478b5db602d68dcd6d29bc5c2315b829e7f45671264630b9fd1a154cdbf48fbb626d0796a67ce21d451ae70198b01367ff83a25d54aa51227240cf172d553dc611535b9af04d2a327a6127447d,0x1903716f39729ab94699dd871522d33ba297be66b47f6b353b5ade1866b84f484a84c8178a8d9159e5462a44933f7eedd05957a6eaa4cf382a145d44167579ec33c9a3fe744b340b64dd4856710104a3f31c5bd5db0a9d63981c606856bf4847bfee9284a6977a63a7e729ee71c31b748bd97a5ef7ebdc78e784f6a31c7a3b96db2273ebace9e31540a344134626917333efc38389741776103ac910ab17837072ab78b161e68a91d,0xb0435186465f447419f2c982bd92c4646b669905becdeffcd77231d028956eb6414b4bb8921b5d231f9f74aa9b9dbdb382ddc2c0848d303a83fcb22ba3364ea32492977b24670ad0cd2caf47f4f8fec5b2c61dda18265acfbcead5d5deac800b41e1585df5390b4625201e994440ef5ff05f4bc41f1da43e07e18502e677ddd2cc7f9da1722c2fc7364807d66b518d030ed1b054c83d68365428af245bd8f3de120984f736ec3e59),
(0x8996a85097b54fb9eea291d51fed701706b67ac76deab4ad928f33871ca04efde3fb2c9878b08915ea10643467739b59dce816e0e5002c191ad05718f02ee9670ef69182f6ce698ff44c9aa2c592656d9c741a8fa07654ae0d99de2067de7ffe8b485b4722ae760d8263c5ebf8a8e7ad68db7516a6da504ba37291a47406becace6de823cf6fbba010eedbeebedde0ce46d9eea58b7bcd00baca060c108d81c784ed27dff6744c342d704872f,0x77a50c4f008fbdb16ce4bc6856c7450dc2eb3aa8f0f758e6a6176c2746d28039221e69d7c2835cd8ac6fad4964b04a2340756839ae9cb186e8ddf2287da1bad31d757d74a37990876db6ce1705be3383a1bb8bcb7f32383ccdf40f948e85c61586087a5793dd22831709c636a951dc11246c6e5047a62f52d2488a4f6b9ff2c8e4f147ee5b182f824acd103c52c2a2240fe1fe0ca74fffcf7b7f1ab1063414d55f1c713ba52f0bd0220148a5c,0x610a281851fe62c66c9879e2c86d1c8fcc6525f6bc3fa04a750206b3c8e421b5ac10e0694c831da82d19362937b0de13756242828e1d98cf4e639655720b84c0b709009ab321648cb016c6d2baeca4f967cd6d5077ee1a4da5b61ea62eb941c868f8fc089d20afeb4aebd9de288ded944d93dd0a256396625acf7314c0bffb320d4cb838d67f2fec846aaf209ec62a54d0b2d19b248c77845605797bf3bf2675dfcda2592b0a1f826cf638bd3),
(0x22a84f0dacf6cfc119b83b33eb36d3080cd4df155413eadae8b6ca3ebc99f165bbf938cfb80697c7e12178fda33f02d5b6c106234e2ef71ba2dd12b06c201112d1a8e3cf3923265f1ecd7bc3983c4c448834cee0c5af4e4f6482e0cdc0649b528b9f25b451a6ba416c13530870f319c0139facc6142c1804b14e0a05782d8af1b3bfa2a92635feab5ec3aad9f2af4fb3df7be85756a1fe8dc070c4cdcf8c25a0c67644baae896552f79b69ae72de7,0xfe4b6419678a6e2277e73222c1dc2dc685384963a6fdd054b9a5ab50521097b787d06d7caf3dd72ecee4426a3f8e0e066fbc477f2826aaf5dfe20d3e8b780168f9572594a48f0366328084d7b5db0d7036838fcc98bccffccc7bfde6ae4a0ce4f0d01e2a7482768fdc4773c40fe661accd1a499061298e220feafc22405f01272d28bcd5713c2bcd6c64aebbda9932190fd10a90ed18754d5eacf3e34204eb036f745995b1bbc9fd15e9818e3058,0x1193ea375d107bb91bf80967af4f15227a10a23e48ef4ad5bad5728732a1d92b035bb1d71b2a258c3deee27693388bed10cb88baa88b4e8ce2bb4cbe239aec05d97b84aaf040b1cb782158c382a3bdd8dfb3525a9edaaade99361a894f3de6554e45cc283437563135d35ec7e24275f61ba8bcabe4c71741865bb164c5ed990b553e8f1fc16041989be52b580ac0189e86b64f67dcdf832f1f59cc58e3590d2037223f52297ce310af87e9fae9d42),
(0x2e4e11870c8cce3946260691710e82da2c6cd58256129073b496609cec2a49e765b28da87f2647005cc9a1d01900eb009ba94afc61b07dc59b8c10bd58a6a3efbdc0ff46d89df77f6c7e9890a740e8023c5f563b8dff25c7c816bfae189197886628f6c7c76b36f51e64ceae68552dd1cb758ba751536764a6a7772a6f6bb1ae995141bb1953291ecec8fe3ccf142aa333ef96c80a5720828335994d150d2ec678e734e9cddedd938f353210694c23855d,0x229a706d46c2fbf140d76681d01fe42454968eb913c76b3d09511d9bddcb0418aa14ade94b7f03bb5db54a39a90a2e24fbcd1103cd09c9b078bc48159cb770a99ef79cf7bca794a990af98308f69af444ba0da8ada01afbc0cf9134d55ceb78af6d894be2ad783ae4ed1f7800fe85ba33a9bbbae54c9d54a9c02401f5696c0002e4bf27e709f4d3ab340eacbff0ad6dd3d3b04f8405fbb19c638732fd32640e2fa845f95e81ea81d59b098028f9c99e3f0,0x2afae0a4d3fbc54aff0da4c9c293fadadbf5e4f349d90e36c683b323fa3a5f8510e21764041f7e322ef68d2bb13b05aace634269124aaf6a85926ff48b19ccbdac9cf37a581d1b3f20fffc40268f1b930df163a1b0e0d447311934d60bb6d379fa612401462735fe03f441335ff5389341ea0504de62c27d0c5c70db88ff14054ff51692cfd95272581020d05b0a057212743bd0eb10360edac947b03bee250a0a515960886742c0eeb63be05a440a3528),
(0x44a63cd5526da84451da1c43d0b9245a796882804bb71506ed866ff0e6ca177004473d48f63cf058d198f78b55db6c51ee1efc0a75ea2217dba40895beedbec84ef10c8bccad2da7c88059e294886c1f5d8b9244c7aa837859b62cdc3c2fdb51c5862cce1dbaeee01385e0a9b8a5d65231d7ffca4f74ba5eefe7b8b69c20032e1bdf926007202759417fa83ddb9515aedb0349e1d9429cf44443fe2898830877938285773a4898ff169359d85993b3d5731a18309cbd,0xf0a01eef959e1320ee028369941a85160eeb9e405031138cfb3fd842a27c4fa0a15eed3a4c4875eb07a51cc1ab08a44e0d1afa51d2386abcde4925ad7c1d4d40ed6a77600dfc59324bba5c6c190062991c7fdfe1f18234991ff5b73620997f757221ea5458cba278bfcc7192116619931c2e4e0b5217d49ae0461a3c6627e65cc5719fb1533fdfcb07cb617701690f01fac8a5c3a937d806074c1d05b23ff75a6bd275386bb4250ac5b3f7659d0d5e708c0bc8e7d43,0x24c9c1676e84deb27cdd84dcc0425ada4ce76553fd3f0b563dce0b7c14bd294d52491c3a9e245bf5aaca0a27c887213b1d33589347e68b62e666b449428489134dfd81cf33001eaa4c3da1687b0f99b805cc7af6dfd44a4d079ab6031767bc03d0eb97312f2147f707fd87c0a7793514dbe75703ca70b9a563facd767b717830f7ca1084455f6cbb94c0620cb9244b3ddcdd88c0cf69acd4223e76782b27d21161fcbccf3a293214e2a37a2d39b6a5dc5f561485bd25),
(0x7a090fa33b15d2cade7610b46111dce6b78ee1f0c14b265728a69a00c21b9676073cd582258b8dfd42c766d3384c28f8aef98a2ad20123c605e6be596b657d5797fbc2046a72378eee854da03f3aaae7b9cff854db322deb759a77cbe1801b41a9ef36dc4809129d62d87132f827504faa2b14b6a6134b592442301b2b88efbf87e3f3de4124d2b945b330f336ef2da07a845333b05e900ea0721a0c029c634e9b7531b1ac1b9fee5e14fe665f83b098ce3b798ee27d6d610a0f1,0x0,0x294efb65749bb8f68e356045fba76a1278d0f6de90e9c965f202fae1528b8636fe5953fef2b9ab0b73fb0080ce63c4cef357312ca289474d6a0fe8896cacc0fdfc499db49ad4190963a3a7f5f60a654c60777e515c6e490f705e7d574475dc30351abab57670c45bcfcb7bc4264a601a4b5aa00d6648e28a7ede6794b99ad847f6f26476ce46dd0c5164c12e0d14d6315efde16bfe56730eff46fc094ba0b3163806230d0c23526f0fd0b2693a9a3ee70e745ca22a12b0ecfca5),
(0x337bd298dced34ed95d9cf0c18f3893155704751918bb42cc52648f851e3a379cb0daa12e7d6dfe6d82c1f611bc02148e9d1464a10987b178a7d584db94ed0e0f41e35d9dce82f704ca03cbf9aacc019c263bcc3cc792b5f559d2a8a031e75e4b534dbd564563406dc8bbf799d5b907285f82c38525051363e2b0aeba107b0c4ad7d2dba14a77ff5a581c13b90d0944e0e4463d95572f5888bdb72d059477fd6a07bb4c1503fbf5c8e5d9a74ed03a0427ab4820edb1b83e13a36989,0x270a74755f476dc93abd7e43acabfd9a5d8d35c98b76dec55290b595244e258556ffc9639667acac79e99f771f41e20c0d856d2eb321598f80a8b0bfcf30da5fe81696500bdc2d8ba97a9a307e6f45d3cabd1c4b69af6ad00e4e43cf0b80fa69044dbc92ab774a40c24eedee62c308b98aa5207e973c528dccb9591a79fe4a8609c6709a5b770827451f5d964e2ae454b0baaf4d4f382ec5aed4ada998a4ca9313867b67bd47746bb937cf8882af2157b80c480010ac884a1016b40,0x27d401691083112922f1344c5d1ef81af39514039c53a36494ac51d1fd840c3f78b206377ed9e314ea6a5cef8976485c9a6f0bddd7609180434d80fa14a7f9886c57bf634b156b901880f0ade00731cc469ab57965832ac831b5df3df2703dc173c3bf634bd23dabea0654bb1b1a0f1995e1bf406bf2074aca1b519aa3fd8769f280f4b39adc6913a70150ea2eb1b98bf417bbaa23a4bae2e016d34ac68f19d66a823769cf7f0b0e988113359db5064b1ab5342f37c34e9a5d897f1),
(0x1290551b12fa5b8d6faea32d182f8b06577f70d570605651b6395b7cb1241290b01643e46e4a138e91954d9f43c92a41d49d45b8326eb5389b914a62fc9e31722154f14b925273790ffcb7c1f071bf7ba59bee7dc7a9748771822e6bd201524bfda6b4c6c973105afd56252e961d143b42f20f4f2952c0cd240aa1dd540de15e716e6a9690d8d76592a2a5c428b5da9505ef39d5a030ded54a499ce8a190c96fcca89902b44a17e80201c269e4fa73c7c3c268ccd33dcc07df141114eb1423,0x34d06f4095d86628e312dc0bd850fd0c2e5382cfb4c90f576ff0f8476aa6de27a1549a32253847fe54cc01c442c9f1c68e52f4eae31684f418be7b8b206f727ca42965b45cf6a34d416e620e596de1eb1b662f378d09c7fb0c1bc2f22893c8804bd4386c7bfaf1f107488711e1f82ac1aa51c8906cb8324a3e120eab65d21a28c417d203b2a8bf950ab5908d3b1f274690947b52c63286bc61e29814f203c2a685d762f5df103e5f139e64c08737e9cde1ab28207f1141102f9f3ccbbe887,0xcd892de6e984c34b28f64fa22a47a6fa48e00b2f3f590c3cc66eb7087724d2ac80990e671abcf9295db371f49b54e0a63fe960eb0f5904a1bda65c239f402fc4475abf42bc2b2d08afb207f2c8c21fbe675138569ba0bb0492312975de67f6e548cacb956b2eaa3e96a7a59d5645a74b12cc5eba4eaf6c7e9be386d97b52c8bb629b2f7b1e6755a91dc2396a10f016f2b5ddc843a7fe5673884753e1ad88e38de2992ef2d84605a44ab09ec20e1ac432239e397cf6c3088d8bbe592b44d63),
(0xbfb30061681d8f1682a045f91751d5b0e7c0640fab4fcaa635980c87899f01e0ebe616fc8abdae34ffcaa6f819018b60fb4a683d5ef608fc889bb3d6a0bb6cf82a16a109e905b39fb0350c3abc855d96dd33a2f410f557d73787fea27f376e8cd29422a5d078a94c2f6810075b7bdac59935bb80d523828c4bee49605abb6eb0eca1c6cdfb21e02bf76f6ce1d48b877dfcdb27cebd658e48af870a5d29c2c4aec0289f28fc6cf95f07cb610d7c3f19cb3aaf988d3782281dc532a2c8ef64cf98b03,0x0,0xbd413568c46401b1db2fb1e267d071e1f09891fad05276387f781d3009f11fb793f8f73a17d30219fa0840b93c47e6f3349e798ab4c58d641459e0a12b059a8a2fc2d1a29d2b54f6cf6d0d00a66add3b5b3381050d19e70646fffed457fd79b7d53ed42ab449615f5aaa89355191f0b06dee781108335ccfdab639a56b1b9fbdd457b6b6220a92bb816edde390054f28e5161fc407b7262cdf376604accb864ca90d543988c92336732fec8e4483095d479b2f1a57e4043c9d2ba1b36aa15a3825e),
(0x23ba98f21dc7af990859b0446e34d8eac4252ab67b6b0f4bfb1b04d1039dd21c43467ed7f721d4899d9c9eea5b6dc623617afc488d03e027bb5d3223da4f31bb17ff3451767cb2eafd96ad4031fe6156b922c142583f26f0a70890129c90a6e4874ff7a6a9f93eead306775760f791b9c4482057d909e0ea6e6bec4c5ca02325d0a7eb3e6c51d9efd00f648cebb5d5aac74356a79bfaeb70347fdd8a11b796047345256e3a4d64ea8d2cc125513a7530ade6bbe4dca8eda59fb982707c25e1dd3c076aefa1,0xf82c5c0e3fc75f409331fba7786f487038fbfa217a401f6f5e7aa8b0a4bf4625751dfc4e59e8d26b042fac6149c35e5849ea32e77b390a51d579d79012f6b4ed65902dc8584f42eae2ad60c05f5e7e1a2e77ff870574ce03daf04fc32f8115dd95118e8e2db141a1249c019ca1443055ffcd7512dd66d82f7be79973ffee4c1f989a253da46f5fa18060f267aaff7d5c86ac4620a8fbc13530cd2e2d30a1ff563b8f7883ce03743de4a538419d7c9ad48596ab3251a9470edf423a88286c172dc6ea309c,0x848f9510692f313d90704c0bc13a466ae57b5fbd6ddb5440e3f9969d1b39c69b2122f4543fda2dba39ae6dd2c8e2090c9e544dbe75dc9b9a1fd852e99fb191af18ea909b279701f3cf8a7ef00240778b690f2f59a079d8d7d3e09f07538caea6cbc4a2318ad18482f3648819ac07efd0826c3cdc90923edf4e83c4bec66131b7ee1797d7ca763b78bc7fe39539f95ee81a9b59b4233cdb943af3ad118fe140734a672bdf0871195fe3ea39471570a5bc3311eafaf2e2f620e9151f8af78274bc3d50caed7),
(0x32f67d7e81583ec8f13825fb6b8e2353c56cdf8fafc4721ea998c6fbbdff919d4e39c2973e41e22f96af51705a0f7139a160336fe01c022fcc316bafc1b92bf854b785791e58d8184d5c76f8ec0f4e897a2cc1d708ed7c240cd0a7b87c1017fd41bda13a338522eb6387a8e78f1d67f0bdb79294706fb6c82466c9d46ad61783eabb36b2ebb9b6e48811e8e4b5095ec6607349cbe6ef14567450209ab0592cfee1dd3a4fee82df35bbe3b9450c9b96e8d277fe689db2e942d51e8b662d9c719a5d2c84fb90ccf5,0x7c14038edc7a2220993fa195a0e5c6b83bc033691c025137b348e5f1acfe3bff9e7c53bae1ce072b5f3298f384f4563f6c6050887daaef932c1afc567224e925fc6bb460403eab52e3da619c8c892165aaa57a79a93c30155561d43c60da057fe275710db10bc6616dcee404b988c8fb673ea3521e477bab678acd0531188820b97aafb1a12fee7466414c2c389b22714f9a73f840b041e52ebe458146d96564ba54b6998c6ad1a76a75600680ab3f4fdda9f34ab4152fad5be41d8f49d4f13267ce13cc10a7b,0x11f5cfdba85eb8b9f5387b1bfb7f7e624b6110f0deec7509cbef9e13dfec9cf2e05567cedf9c4b126a5a786e6eef4f786215a7351163f9199c22b0b8ab649c6e56a8396d1b0f5f96279ad4eafdc9a24bca4a1dfa837b734ab83b9a120cba65ef04b422fd8f380542ad15f22347734668092f78df0880716ca499dc958515ce0e701a07607bcfa251e9ef14a456fdafdb6d9bff2884a617ff5b00e4b092edbc36c417fd151ce8ed4aafd577d54f7f1f2e8ae3899c5f222d1fc57e5bb51531451234dc2a66f70103),
(0x8e237a02d4c01f1c70c699ef39fa6e87a4a1a786c039e64985041afa1feacc20bc2d18b9d3a3c0d8ba44f9235b2f11cabc164f76070e1e194f81d658324e74a29c47da43cea3cab3c7c3e3d24262b10b6ec0d4a1bee65c3c8bbdf3c88a04e2e8595ae3ac580c0a84fe7fd1505e24871d78417c8632c2431aa236810d1bddc1b62d9d3fc7465c9489cf786fad51e7985257e11a532e89dbdf92ba61e0708d443fd980b3008d446b58a7e911146cf91d81713a7fd2f5c0bcb419adeb63f6336b652d151da89133421b9f5,0x26953dda440b615ebc330df2c6acbfc5c65fbd24b4da480801d152d7245dd23d316cf8f568b1cba02568234539db520946a3ba70c4d90b15e78093c412f736b451ea8c90d20343095ecd660a3200261b7c1158ecf023cd85fa71c734a5e1d3eac080ad3d929e6bc3392cec5550bad834d70dd57cbe8dceaf0eef5259e3bf130f03028733a7537112c4ddc1e4ba94907b2ff74e10737a469cc7d8d6a343bcd4ee87b05b77b913ccda1cd3b3ea16b695564fde87351d4b8ae95bc916cd46d1ad95f7334308bf4148945df,0x46797bbfcc14c6b90f6b4adb4255477c7f9ccf07fed2b99d489655cdcc200cda996b382db0d1cfa17707e1e3919466aab8ee4c59c02fd8e4f0191254218c813c724ea3d66f4f6b7904c9ee71338fda9b589585a8a769bddb5baf693df76613219aca46c71c2992dd8d4fe0e19f1b27a0c4fdd3f9b0f26df88f1752f29c3c6a44cdfa371278ef881c5578a2ac89462e644df42bc3971b1a4763060ccb43a5a8efb035fd02ae152e1e3944d796270cc29f653eacf270ab5a218b6bc6cdeecd024cbd443ca8430042534ab),
(0x207b1b61a59de71bffc5622d2abfba41ff1ef0c84aed3b1fcce5702a284b27a57b004e2676dceb918690c2ee94564190d3fb1928789cb9e0c8ab2b7b277eeda728b66b607eb86dd21526438f8c2b8d751ccf1096f61fa413d5eee835538a1dda186b4506e227a990774435f13a934d67b0d504d3d649ca0d2ec34985419cfb4945542655f793a3b8e2b4d3b29ee5db03f309e4aea0aa017c4eec7ff1613760875356dea8011f97c07b825469d4e596ee11f8a8135d7d15a3c9569b8dd16a3a85dd6914d339e7a8159d9b8b,0x176d64dfe1eba3cfdabf2d63b1202f59d51568cd69a77432d1720f15f61f352f2d11ff5aeca70268cb0018b362accb46e3f5953a4a48403f482df1b6b79955fced34ae929181494c6382e376eaaa8e092c74d46dc697ea6579e9783cc20e18735afe831f0b224de69462104a0d2115214dda947f391bb5c79f2029a23d2be2f9dcd428d168d4a6dbabfb31545d1bc51e02e9348bd93250ccccd7bf32ab80a85ef9f95ae68591f6172ea1b6cb6f8911ef17ea1210ca24121f7c6bd8c8740f69ac63ab5700426e1f58a12b9e,0xd2d079bd7f3c69c4b95df2dcc9ee97e4f470a73736b690442c80c24e924b67a0003dd6cf7c3c1382f96155738e2f6c29625d07c654a21a26431aa90ac3e0ae732716bc49c73f2da2221de2901e35b7b38bae8398cfe415012946ae9710e6c2bc923a772ae4bf07cf8f37477bc613150e76f0cf933ef27680496ad62e393571c99f9a6511eab54aa639d1c531263affaba05919e0acdda4da04c9a7bb6282569746a8c7af6429df16d277114f1294b631f36951b86bfe6851a8e3846cb9e2985e8c9a0f99826c6e35b52e8),
(0x3df4e4eff19faf0e6a4ff0b3ced43f03dbb7d42a74dc4cfc89c748c4791391ba1c7c1a41ea8fe8f34a7fdc8522f8fb61163a5daa40b73726bd537140a23b92e84f867c981c1d724287bdb8a4460f921bf31598896dae251ae24d6da49a87630ec37ecad70816277cffcb0e3a71a313530ed48e845096a14e5954c278b8320771e2f241382b69af02f18ea60cc03f030204049a18bd46cb19146f305114acab29e2638158ab89d1579787640501b59d92e0b7240d85ee63af0c67daf9286628a78383db75cf7c419d52ad72a687b9,0x323ed9bdc1c92740f5205ea97fc038425d66de0e8ee626a016732d143a1220c5dab46b47f64d89743a81f0d8d29a3b843d21bc2bdcef8730ab2e56ba0e1309f1c107ed4d2477a22850373e40acf954971f0df16dc5daf3c9e100807bef9d3a864d43ffab54d79f3b8d4654cbf4d316f16f6fa839173a410d256ac6b5d58835d5c4b3c09a2d31e5fabb92ef310c2df97622b589846e9170edab3884fdbf164a42d3bd0f08720d8c745301678e87b7270009e8dcea5d06b497701752c9755f328fe3db20679f23c6bc75a9f29c715c,0x339f341ed7ffe5068c8495996a52c9d9586ec88779a7bb8f2eac1a718514ae79b45a5e47b5be5e60e6feb98d8a5ca06ce3687f5efc5d77f42404805de0543cc1e84fc67ce35ca909ae70c0fca364d480e1505b3569b703c2caf54e4214711a7715034a0b72486b5ce5a26b2cb52ae495a957cffcc89be1b3e16a3e3a0f692df0c55d4b38c282dbe9ff596b60f0ba381dd189b64ad62536ec86ab84e14399487a2d905b8f70027cf434efc41719c5261a1ff36179a592caff0e442de9fef3d80331d3f29f8ab8ee2d961683e82298),
(0x2e77abb3f537c34acfbbf486db1f2f42e4c9df1fd7a539bd675576935acead4b955d13b16febeeb677dfe563da3abc88d0abc63fb089695d0dfe94f079acae2e3ba4dd72151615b1e5ce4a7b348bad94f650326712429bd429ba123b73e58a4b129f182146109d67852c02be96f1ce551b59aafc88c5395599f89a1474659b6713aa18299b11de7ae9f525f8ea89f3511bdd996aa63f6aff09118ed970181363150234e51e1a2801349c1d0426d483e8d1d1cfc91c0418866dcdc2486c28bccdc904f067401a874c242c44afa6d79,0x284dbbcf8ff4404368998c2d9036790f58ec06dc27cc0709a3b33edfc38445df0f8668081582f162e0759bf9cd2572a111bac7537c29a4333620691ffca0bc08d2d7758a0c9ffcba75f55c42d40bec301f3729b1fe0e143719025dafda5a605672fbfbe175738817060c28a3068651e44ca0e8ae7ee73114354c0d513448efa26a8f69ee5a42377e3053490e8c6261edcea4e9fe77c4c4766f1cd8de5c231cc0ee59d55941768ab6b3a038a0f0cba95d7fb62f810b9aa883ab7dd6a89f1710590cb5c1be262da1eefb86b861d447,0x12aa683ed907782e11d724f64c7d90c2e2a718a152835f6c296b4f3b27c4bf1b63ba86bb594f94ba4bc66e23166ea02c3df7edb7c9983cdf804e8895fc64202fcefeb7f88c3f4acdf61a6ef43c23f52c059def2cc1c29880f20126f919efc1439286c5d1e5a2abbef2afff0a7808343d358748f2151536185e99a9aeed89f81b07b010622425b240a96815149bc744865ce21f6ed605bee07fb168611146fbcdbdd74fb66183ec8720d8713dc4f5206ecb92b62340fc85c73c7bcadda2cec6b7c5899cc3c09b66925a73c624a0a40),
(0x7cc37f2b0e311dbb7a518fc44290280587196e99dc35b7a87ad754d495886b3d697ca3264fd7338de94c3a3331584c7788f2086c1eb5f564512da4e55129a691c46deab4700e85c52fa3a9d05d5bc2598eae64576315ce42ad3751a21fa0c2c3020f80efe8adf803ec5137fcec683e6f612c5d365eeaaaaeaa7f65ca4d8954bf1a647c3cee145c6418d2280eb92f6d4130d15f849f54d10cf754a7e7d144f14b4fbd091ef609b1ded57cfa7625ec8bf44eae6fd40bc4b83d38a577b348af0f482223d72fbabd840f74a5d52395e6a30ae54da5,0x3eb940dccd9d9f6a927aa42cd0115e1880675257462d8b0765d72193775a23a27b141c91bcc4e8bb9a6c99cd7f267c392e6f25633c77c872cba231696070918dcc1ac6254d6f4a2482572cd160d6e61afdb312705e765838a2206e7475f065fdcd88bb22f96e419ba625b61930a8fc629ddeb38f9a8263f918b860574a77fca179d02b7c219940e6b422c94bed154495f030ae6fbada340dced52c6cf9e4f33121c5fd7a67e6430188a366711c0075887e4185d65f385d67b27498b1a668975e83259453abac64ceef2fcf974cc05ecca8cadf,0x1b5dcdc2402bfb89dd178a7b2de1836af0652419885534cb4bcb393c6204342ab3a18866b155cfe42134185bd0914452eda9ffdb88bd038b95fb6f0b52a42ebf9fb58acfa6a2a27ddc043997049736bda1b17515557b21b193779d9ee6712b8fc13ceeab37bac0803f725121ff123da6236923c09f024b101d8e55ba2f4d9826f0cbdad1c710f2055d9c9a182238cbca99943c97d422858a89d21af447744fd15b5d8b6fea156a075ea95bbbea6dd6f3b6dc42209fd22900d8661daadb70e02221fc1715f0c1fb0065c0b556e5d270c2c2b40),
(0xcb63df0e5b69b7bd417e78436c96eb0e4ae6489a58c99dff6b098aad7228dcfaa4380c2393c60d6e4723a11cb66036e019c2b814e9ec9722e28a4dc14958cb27bf5d43ced870dcb89d1268f3ca41770b69267159a96a6b38184a9f5730595da0511af02c99aba2c1bd3da73153d970cb4bcad5945054b330b3b98062347d40a0336ce162a5f33dab6623cdbe99fc69d51c4780741df3c1987f8a1a0bdbbef9e65cef19905d00531ce0f441b162d51118611bb915d04a47518ef72295f7b45827af1587af8ca6220a12a234f80c66ab0886f8e03fcf,0x2eb7605bef723ffb9ef88d5af0b871a1e92fc4f9550185b6e068a370e54c8f847c1ddcf558667ea488b2d5cd5aa77f2c2b060a7b26721924da16296f5f1b337079e244e8b72fd344d4cf5d8c0b6e5e67a7a94bb45248fd87961ff1c80bb8c22b8be8eb35341bb74d53ed98a722cf71cbed853fffc35232fde0d998a20ed4c18721db124750362b469b5c2fe0e98a717a4025ae50137b6b90ea60a4ec66dc9c6a3b3f2fcf194d735dc8bf6fb25fe55435d44c3a91317530cd06901beb8112184cc5e99386f920fb52183cfdb3905566e699c51c8aa6,0x98c66f55a66f5abd07d3c988274d80517de02469388aebccbe78d956c68f570348e87b65161e0145071ae964b67169aef851e754bd38b299dd3434994bf8c3657917485fa43f494435f07b20a1d03b657cbb145b3f3512afc139d2749c20ed42efa41c09b0420200977b63a1a5b38fb4a4603a6cd5c032bf73028690a6d6a0c0c424c80f377a5610d70bcab28401e6543d1efab7adfe6c3c2d55acf6f72cd99fae70b0bc9fcf86e35743d573cfa7cdf3f447696db911996f211bbb87950f8d49d3145bebf893f0c2fa46cceb3746288aa7dd3da38e),
(0xbe6e9381c4b89137bf769195571d83c59c47f79400049ef18d54e01bb95067c435706fc1c627aa3cc38a10fd260aa11701160c24485107505b48f84749281c927b6f563d081b595304354fba1c8e836675fe53a141c9155704d07c8a7edd1a87fbb8b06d0c6b4e5e42f45d3026f6c33c22830956528eac45965dfc1d8b1ca1ae8bda4d621ff10316227db2ae07e16eeb211810dfa9a6a2a29bcded57120756c5fa4085ada36126915a81e3b47e9e15151328ffc63e1a817b5553237652a42477e9e6878b07f54d7dd3c3282ace77e1a012dd847838d78d585,0xafa7039dfa2939d131ffe9679cc8276f6c75c251da36d204ba14123e9d17de4ff8a1d33bb031777396671537a81292e05bf83687da72e34d69f850cbd4d521294757cd603420cba3ae31f9aaf617a302525eaec118ae001c0ac8ae720b2fcb80bed734bed652c7601deb5e408d3f2c1056bd508f462ab7c589b33762eed4e161e12d84390c03416ed9eefb428d4807adb5ac1544cf21020aa6ae366100ecc0a47e02a1e126809ac0000b7bd9783e61aa14682569d2e777ef20851a324bee5e2d7ac7156be96baa5cbe95bcb93ae37e0dd3c12d378cf1593f5,0xa145cebd41742aa9f6e50bd6bf6f2d9afc5ce1a1220f54797ebff4bf5f3a733f71a58565a1c961fe1100f6b3faa08420e9966bcd1911aa00cd01fc9c8d6e763fcc815d13c250fdcf910921984eea1ef6fed6d01830c500aed31b75df9c5591761b0ea36914b1661371e0d4bb89da585a34e8aa3f0e26eb5515ef347262f226c83e58514172f7555726737cd83be2b7b814281fd4541df4ff2e32c5e23309cf0d056eb2e3877946b708fed6f78842d114cf3f3a2dd075d1aabb2c465cac8c50ff39e438538fe57363cf45b688c49c8713ca432804545d881cb),
(0x1d089ad4defecf2c7278ac85bb67b7899d02e6acbacc8c5a931a125b5851e48b678536c3066e471659cc7a7d80538b10cc5a76423905400094884091ce5d04bede040dcb49e8af5f6334d9ba199c9f1bf94d04449c801d9314f37a3f3d8bf13e8ac1f1c082d09f1724f104923f6cb11edcfe0fd9126aadafced88b2c836d2a00bc2c540f39f3befbc9a586d058c265c7d85bf41154e1ba96e97a85c7afb43d34cf6dfdc701a05b1f578d14797ed71c5892b492e0bb5c58002dc1f6e6dc475348b546f393789177eb1f1c36f7f53df33ad4a8ca60f31515dd551edf5,0x18c6fd985e45970136eb74b85e9d47d69a857fc1b352455b7450aa022f69b9a1faa94ffcdee41cec5ff115836b146cea14d58bd79845f7788425bd660b42a1d3c9297fbf9a4ba77057db27aa58c361a71351db1934b1e421ce205a768a0abebd7962976e94f187328642a22bc2dfa729e313b9522ebd1532d29571e401f065e0d962d6c66d15e62880b2c47c9faaf2f2fb4e478e3d3718a3362b749c22eaff78d0b49f6182785fa3c544f77739d8f8de4f55e6b9133876e3139321b3e9bf45bdbbfcb902743b5a17cf5e0d2f4d196c49b4972ef26b6c5d064bcad5f,0x4f44608085f38fd7c134d9166e934be3466d1c7d3b35ebb1e5c64444de8d2f04fd65a4cec5b0c07339ea223c24944add16a8e60363639d5335d4c4342dd8cb433c69d15efcb18b2b0fbf61b4542ddc7ef872dae37e64728119877de7c1e9e8101570037663b42af0996cdda263f86cdfa42d10fe725f6916345a30d1400ac6587742668b8d2799e983d1280a969e8a0293e898dbc7fd52637338375959ada3a357ee39f973beb7c3db61696927f97ab211b5b8a51f38360b69dd5b4e9b224694f37a5b7e889d91e05769fa471e8a33321e4a07b5af1687689daf23),
(0x68d741c5e2f0a5b459486786ad5ae838c078811f7e2d8728a3c088e60948e0cfc0778090bd876c4a6a7225173288c50abfd55f9956020846cc5a318de61b021637c8ca5dca7e16d07996e0c06fb2b1279202ead3bff26c534cbb4ac94f5766da49ab31affb9bf4ff617f6204589f15299243b08add030e14dca7f4087e8429357ab7825d84bf18ac1ed0c55bf088cf7b8aeafb6acd4c8a7991c6dbb24372b2b0495d479081c94508bd3a4b567b1e8d82c56547f3731577975ac82e2291e5ba136e1e8732e597b412c00aa188d39694b1c3a7500047066dd5d083f9564b71d,0x4f1a261a72c139527904787c6d75f84b472a32c724593192c6d8d016e9ffea107378f9ec36fd109d77a9e3e15e7c8a934c8307d717b527cc57006a58a6deec95fc9a8bdbc41ce66bca0c08f6b3955759956c011bb4402a911461827828763b653b1eedd15beadaf32096054b6a0a204b06136ee778f1792e0690a6369ef18f30ba0d624401a723455ac0885251c116273f5be83c5fd6fc4d827aa8a483cf0cb28327507f73ffd36e32b4eeebb714e23ab81eec8bd9b58903ec2059e60a1638eedfb53c5c5417690f28e7ba2753ee8bfa99505c711e15fc2c26e8d7320e515,0x23eda4877917d2518be62c9f25b606322b0e839e2383625791d785a928a466fc69eba5474b2692207d2e2fc583f63f7a85961e334ae3f3e54e244f79aa71fe5c7644a02e8b61385c4c76bf811cbe0ee290c7f165f24c9ebb9b6fff08530ebbc896c15b1be15ab0c841ad6262829e364cc26b9d3321d324c0c6d4f99f1b8ad5cf9c8ad1c6617d20cf88e5eb48a0841277f16f401de4730319c595199054f6369209df3dc14be505d7943e051c846ee91fff378d2bca3abb366051d4f1be1fd702abf8ec394d60d68af80c98d6f9018a9d0defa5382327d39e037e49ec32946),
(0x1de561c16db69f406d75a585676eec382ee25cd1fafafb8a96b1e70998a5c81b3de213a9460b9de1385a8c939d69003010b3d842b986945c3045b821769db39855e841b4bebdf48172ac0616dfd9f48448a2d4f661bc20e3c0e16853679fec543f01d12b2ebf78dcd2cd52f33d455d0944d39ff6107f44c8cd4f4f890b9cedd4ce4329ca8eb2689646b11b36acdc92fee9e4df21f2642f4ccdc61daaaad921a8c5ad2f773aaf6795b7aabbbf0aa5fac401d8c560cc8cbe858ea521c5edeb47afe7491c6d7012b7b6731eaff3c1ad3127669c487e96eef73ea1127b33ebaef989,0x17229423d2e244547e7314bcfea72b337526fbdc1553cebbbc4b7357f8a0840f36ed6755aa57c404fc574725cefcbe65286143893e162abfa6f3cced45f8f11543680dd988fa69b8d7f86e93e5a8a80bccb50c5cb826762d677c728042575b30146f34658fd3293d30085aab8e4790a51f843ada0ff792abd7145c0e60536e41f17eb492bcfa3962dac5a5e6c8c86528d27cca8d51bf22288613d6070ed4f4e817a3c691befd7a250adfbb7693904b50f801feb243129b6cdc33d3ddd55b752983c37f44fc7c97cf95d290719c4491de0e5fbead5930388be50845dd3aa5ee95,0x69fbc65933146dc66106dc28920bb0b141f0eecd215730af50d4758720362f5bb9f5607f2c12d7602aad52e90d35d400b9df8572f4ed82e210a24f9db2fa1f75b719e8a2c5874186a0d96f060f77a6ec15d3e7918f82bb9702fd8155ad3fefc075a931f28c4a3bd6dce7d7c67e98341cb8d10c166b801fbfc6ca319ad4c6cdb789e9e756061611a4a3478387af6fb977d610142d9f02d0537390bf13bb1915c1dc9091afa6d82e34344d7aa2fedc8b86912dc6cca4da94dfb2eb2ab6d5dac3920d54290ed1148886a66a53433547c9e95e44000d788ddec25e24717efcbcf79),
(0xe811b1378ed1b6dfd3a1efdadecbbdc412af5d9d48447dd33c52150ed845033b7686233fec756907437db5b68e2ec63bdac2bbdbf3f42fccb1a25229c3bdc9a5de61f4981231f639c37abf5a07b3b0fc0ace42355dc3c16b52e9fe755bb5fdef20bc2abd1d86cbecc3f6918f66c68cc4cb0f106219df421191e600b72d1be3d71f77eacac45f469d4a282eea5a241728e4d4f4c83a876306b2fcc3e7e2a548e0934e7d5e546b8d5ba36414acbcbaf3ea4639a95b5f6e0ceeee0d6b450dddf17289ca604fd04216e5c091a63534945db21b50cc58d767c19e71c2e46ac5c594992b4597,0x10065320435f2edce55538fd59123328b1544703b43d08509d1433485808f55de8c7057eff80bb73d5325111fa894658302892c7fa6589f1aff20c7da38fb95fa66f37dabc4b40fccb988c160bfcbc4dffc049794d337bddaafdf72fefd321aa8f1ab9f758383482800f48116b6d6ba7e59c7b3264a8fd66e0bae09aa3b1030671ef8866dfe9784ff685d95037fca0a7957780f4cd75035abc62df2283bb7e6479de5937d4c490786b0c6fdd87d76db8359288ed4c2879785a07b1fea8b76c20c9c6e1b76464f68daaa389b7189610b2cc00328c4684b502f14add6fec6de504805187,0xdceb043999533917d818786839850449306b46af1fa7da0a175d766e42a19ecce371513ab62db967799d3b7cb341f21e1d560af169513ccac7e7e5be39504fd4014975f57561f5d4c0bbc729004126a031e90414926dd591c58ac0567d1c6f5bebc8a6bf9e46f4dd9f9101f55db43d927b987c4799d6c8c8da612e5f1eebac5f2543ae3951994c35bb3ea1f12bca0a1df4dc8532d230471434f08fd80da44dc5dc61e6b1656a869f7c9ea70b0b3eb562200ce4a521984fdb4cdaa9025531ff74da625badd1bc6d37148c1218e1bac49e602ea9d0e7faeec1aa83de59520b010488b0ab),
(0x1be35ac873bd9d827e29158070beb2c12149130f61ee8b911fbf62ebf37f2c99400072f9cb3ad4bfe5853a0384ee78d652bc1f6668cd29d3c09f7830c8f7d54ccad52c5e3b8d41256d68c6e15a1d90f26cce2cf2b4e161850543f2b2334632f8d1d27ec08f8daa2ee705581a6027378bf8e1240d8b1f5ec613fade71ae86fb9278f36d5711adf0255d73f7145aaed659c03b623bc2b8381537a0c527faf6f9d400411fb7440f85d7f91e7ab24e487387d02b2a835ba63d90e00c9bcd1027f731cdcee2b46d68433f2b6bcd08d1aad00e5dd4b3710258f03a22a46c4722f11e8328ce25d6535,0x2cb027805dd3d256b407965f1fba9b9fe3f85959ebbd9c8e90bc7e91731fcc7d7307e2f324c6e7ea4c502d7fb095bffba2aa569a26b775e78d139c25db28eee1c3346e3ea7bd1d8f2fdc02c89cf0a67f08a5be1208c04616357a7519f97287b0ccd3fccdc1f4efe823d530c32e86b2e262c7be1dd55110c6b1e006391e116f68c7c9dbbdaee5f7be9dd41b9b0e21535d718a1fc87cb9aab42c62dd3678e7ef2a99f21d669166d3bb79f99740860c06ab751ee6c1b2845efb22694b16d13d2a0f9b99bd8caeac9835ee53911db7b89bb694b415328056e53df1778efc5eea55790ae8f51f0a,0x1990940dd7508377611184cc3500a290df432afdb9d86169d0770920e7349124c40b9851eb5ef6ffaa144421da9e4109565ad8b1de0f43c49cc0b576ef39724cb9781fa5bf98cf590bb2544be70a825147e1ac2d0076cba55c116246cb96a33f08e84d024894e3a901d098f005edd665bbd25e56e4e54a601399bfaee763ada4097764b296ca7fc79f07b840341a510adfaf3bc8eb4263c7a49376a28a50582a9105acf764c9f4d3276a7ccf211b572f1112d9d2745ac0ddd722e4db48f609f91fe4dc6ad67b9216fd3bd27ad5cd33a8d5b0d39ac22d0777b22adf03e387b52c73248ac83fb),
(0x1c6ecb8e5e0051960a9fe2ebf2f26c3ee6ef806eaed8344af55e1fda8f40a8783e407538ac32fae7a500d425968721328259cc0368d92ba4e3629589bce4ac774acb563c12b7036b288bd2c3c0e024c728ee33d37269c86c9e5e466fae4691f7adeb9b3a525b6e81d18872d2e407fba1b4bd89d2ea0013623b269f544ee3d897062be72a354b126f68d35adccab17371510b353458f68312615551f533135006781174e527bdf4b1224b39f429c7af6a66e75ad59b70d1f283cb8ab671b8257f9061e90123eb2037da438846693412509b236fc0bf21145049d49ae2eebedb588efa1eceeeefb,0xd9f39542b7cd489e033a39275de1682dc7c3e1e72d547e1ed36e0b68248ed366491ac7be039be174d909ce65d8a97ab5c3e563fca346a6e06e062947ba99fc5d188e3b53ec601f12b146c17e5c2a881a0c63b74de98638e1f75eb8bfb9555d90cba27422d0c2953a887b565b6a2d22658289b08d871d92f964c0e934db5f0e3fe8c90dcf75e0cd1363771cf353a9ca37b1bdd43e0bcd8b1f9d5b8ae54cf26b8a4cb5ee1b453b49c340f32d0c8ce5df85798be3a461db6982fc7f8ca2a19f3314e04411bfc7bd3751dd89c462c8920c1580e985fa1e4c5497b937463a26c45da844e08c45dc53,0x1a7f138eb451ffbf34113c87a497bb846a58e0ab60c4a51a2729b5f694757979df7f2c3a2ecc9d38ab324b141cd95ce07b82c84addf687c23d2ae0af47769e315ee22fc4c04c4dc30749bb3ae677305c1a50697fd0d0422f40f19f52efd6e5a20be233e83b2fe0450376c8911253ad8046a3be28b2eff5fe6211d949f12c5bd5a54377db4743805c64ecd04c66c9722c8cc6a98eabde7a1a63627a1bb0841e703ff9b032c232f74b827ab7c4efa389f71f60a9cead1b51e68e2e7fce7634a54f15cd8be011bc5041cdae94134986e5b63452bbc69692d3ee9cafd0955943a5216804176a47614),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ca33d49,0x7908668ea06bf4077fa1e4cae080e480cafecb42d7930163a3194dd194f09bcd90a23e05925d6a5d75855a79da3327f74df6ca59206c278bc8076115b2acec6d9f56939efaa286ac844ffcd84d122ca3e05cce5869f3f7c5509338ea7baeb4a93ed923f72c66e0fb8450d3a9197c4dadfc5fb86e0cdcf52c37e7c8776fdb341e091de0f06ad65fa6a3855364c2b44c681cb05a3d6fed8d62d6f88ae29bdbbc9bbef00cad224c8e43f51270bfd483b37ba5be128e7b8ae676b6381b5f37d406cbfe6dacb2be8a3fa459e123889630f6b908f42d1872ccd414894ef4ade40f77d9f195089ec6ed4b38471d725,0x36fd784cfe6ce9f2ca85e00fe26a2f99870f0c8d337d2006ef8598be102d5308d8aabb77db9a8f49c0d0075b5ad7d012a4a5fce6e1754f935fc6ec215ae526adcc8401045fe8eac92426bff1c6c5e0549c18aeed1ab45aed3c47141e373b40baac8649301fa2aeae9b3ebbe37354355d80001b6212314cd351c6ce6332079588098d4c97a8dc826f2f5d63eb444f3041bd9b3c03fe7183cddcd18f6d6ac44e81d999b984f9d45c4b327f3975a7fa4e1d2e12b81010e61bd9f7f0cd30a4ef7e50fedd09da454ace397c78adfa266e65c92ccb1633855f2cc22894199dce4c9663ed3d12c199482e6f755c8824),
(0x18f00680064dbc44a097ea5500f02a9e1456d213e67f4e83275,0x0,0x0),
(0x40000000000000000000000000000000000000000000000000a5663481,0x6a46cef0a135ed1a3126e51106d600d21a8dd55c501b0d3f834e26fc8,0x23346cf2acfb26921b245205eef035efefeb1d5495daac62c7d9583e04)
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
private def e0 : PLift (validTo 13) := more beginTable 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e1 : PLift (validTo 32) := more e0 19 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e2 : PLift (validTo 42) := more e1 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e3 : PLift (validTo 49) := more e2 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e4 : PLift (validTo 54) := more e3 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e5 : PLift (validTo 63) := more e4 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e6 : PLift (validTo 71) := more e5 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e7 : PLift (validTo 77) := more e6 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e8 : PLift (validTo 82) := more e7 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e9 : PLift (validTo 86) := more e8 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e10 : PLift (validTo 90) := more e9 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e11 : PLift (validTo 93) := more e10 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e12 : PLift (validTo 96) := more e11 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e13 : PLift (validTo 99) := more e12 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e14 : PLift (validTo 102) := more e13 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e15 : PLift (validTo 105) := more e14 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e16 : PLift (validTo 108) := more e15 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e17 : PLift (validTo 110) := more e16 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e18 : PLift (validTo 112) := more e17 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e19 : PLift (validTo 114) := more e18 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e20 : PLift (validTo 116) := more e19 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e21 : PLift (validTo 118) := more e20 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e22 : PLift (validTo 120) := more e21 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e23 : PLift (validTo 122) := more e22 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e24 : PLift (validTo 124) := more e23 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e25 : PLift (validTo 126) := more e24 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e26 : PLift (validTo 128) := more e25 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e27 : PLift (validTo 130) := more e26 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e28 : PLift (validTo 131) := more e27 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e29 : PLift (validTo 132) := more e28 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e30 : PLift (validTo 133) := more e29 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e31 : PLift (validTo 134) := more e30 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e32 : PLift (validTo 135) := more e31 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e33 : PLift (validTo 136) := more e32 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e34 : PLift (validTo 137) := more e33 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e35 : PLift (validTo 138) := more e34 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e36 : PLift (validTo 139) := more e35 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e37 : PLift (validTo 140) := more e36 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e38 : PLift (validTo 141) := more e37 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e39 : PLift (validTo 142) := more e38 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e40 : PLift (validTo 143) := more e39 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e41 : PLift (validTo 144) := more e40 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e42 : PLift (validTo 145) := more e41 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e43 : PLift (validTo 146) := more e42 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e44 : PLift (validTo 147) := more e43 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e45 : PLift (validTo 148) := more e44 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e46 : PLift (validTo 149) := more e45 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e47 : PLift (validTo 150) := more e46 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e48 : PLift (validTo 151) := more e47 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e49 : PLift (validTo 152) := more e48 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e50 : PLift (validTo 153) := more e49 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e51 : PLift (validTo 154) := more e50 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e52 : PLift (validTo 155) := more e51 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e53 : PLift (validTo 156) := more e52 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e54 : PLift (validTo 157) := more e53 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e55 : PLift (validTo 158) := more e54 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e56 : PLift (validTo 159) := more e55 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e57 : PLift (validTo 160) := more e56 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e58 : PLift (validTo 161) := more e57 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e59 : PLift (validTo 162) := more e58 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e60 : PLift (validTo 163) := more e59 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e61 : PLift (validTo 164) := more e60 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e62 : PLift (validTo 165) := more e61 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e63 : PLift (validTo 166) := more e62 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e64 : PLift (validTo 167) := more e63 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e65 : PLift (validTo 168) := more e64 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e66 : PLift (validTo 169) := more e65 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e67 : PLift (validTo 170) := more e66 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e68 : PLift (validTo 171) := more e67 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e69 : PLift (validTo 172) := more e68 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e70 : PLift (validTo 173) := more e69 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e71 : PLift (validTo 174) := more e70 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e72 : PLift (validTo 175) := more e71 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e73 : PLift (validTo 179) := more e72 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e74 : PLift (validTo 191) := more e73 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e75 : PLift (validTo 199) := more e74 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e76 : PLift (validTo 210) := more e75 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e77 : PLift (validTo 220) := more e76 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e78 : PLift (validTo 232) := more e77 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e79 : PLift (validTo 242) := more e78 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e80 : PLift (validTo 248) := more e79 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e81 : PLift (validTo 259) := more e80 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e82 : PLift (validTo 267) := more e81 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e83 : PLift (validTo 273) := more e82 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e84 : PLift (validTo 278) := more e83 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e85 : PLift (validTo 282) := more e84 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e86 : PLift (validTo 286) := more e85 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e87 : PLift (validTo 289) := more e86 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e88 : PLift (validTo 292) := more e87 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e89 : PLift (validTo 295) := more e88 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e90 : PLift (validTo 298) := more e89 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e91 : PLift (validTo 300) := more e90 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e92 : PLift (validTo 302) := more e91 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e93 : PLift (validTo 304) := more e92 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e94 : PLift (validTo 306) := more e93 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e95 : PLift (validTo 308) := more e94 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e96 : PLift (validTo 310) := more e95 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e97 : PLift (validTo 312) := more e96 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e98 : PLift (validTo 314) := more e97 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e99 : PLift (validTo 316) := more e98 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e100 : PLift (validTo 318) := more e99 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e101 : PLift (validTo 320) := more e100 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e102 : PLift (validTo 322) := more e101 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e103 : PLift (validTo 323) := more e102 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e104 : PLift (validTo 324) := more e103 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e105 : PLift (validTo 325) := more e104 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e106 : PLift (validTo 326) := more e105 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e107 : PLift (validTo 327) := more e106 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e108 : PLift (validTo 328) := more e107 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e109 : PLift (validTo 331) := more e108 3 ⟨by decide +kernel⟩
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
  ⟨join u.down (fun _ hl hh => scan_sound e109.down v.down hl hh)⟩

private def init68501 : PLift (Valid 68501 68501) := ⟨fun _ h h' => by omega⟩

set_option maxRecDepth 24000 in
private def w0 : PLift (Valid 68501 68729) := extend init68501 228
  0x992610da2220d0ae2b675610ed27544452c4108ea21e31482610ae0e138e338610a70af4a1912457491620e183e108225042fcd3437993201c26443863041cb04df196ab22e328531c50c160855f62e80820df943030812019cdd81930f4452308211414b26ad0f8a20844137f20308b86558cfe4fb10b1070c61082155f620d36c7d90358e2863081e08742bcb0b9c1be2aacc10c710422e18a182c10a849fe1056332195b83863081e08445820994111a0851ce6947c338431379020e2483db0890c21903030615d1a6fff745264d07c210422cf502983c106a8613041a097faa09e304c92fa23b186a30f8a38620866504b1da1136c964408204090548185b11640b8a208455f1f76b40b430582110a19198944637cd131450c6108219711c44518420855c3104220fdf9282472a3a6528d86902184ee5a78df20471c4c50582158ca14c3c504c2d13084de1470d21070c6821693dbeaa304814640821150c160835349179abc366fed413c71d8c2918168620885dfa8b5711524688308410c84b7e7081ae91221412060e822ea228e09e38620846208420224256e814c7266a00f4307c2058215c081a13036c50431d304edc45214640b1050c6102c10cb863081e0846a54c7c277c2dedcc0382017ae3441840b042bf02214288604bfe1405a89829648a6382e108219b8d20708604309625c1860adf7d077b8045f53c41cb3c5bc9124710432154294685b13308f5718420845924395475893c7c3cd11640a18c21044a1000c313f9838471839652bca4d5870c2f08160846211418674408660768d608099708322e0ac605820d8c921f0c20c10a5428a908920431c745143184208757144451a202c10a836d8cec6b83440f820d562c85516203c10a83c7e78408221668881e10af7fd2ff704f1c7c511146882086700c245ff87ed098a3860b04231040d663cf25b18c26e6c0c210422c238d10160844107f348 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w1 : PLift (Valid 68501 68957) := extend w0 228
  0x26aaa60412185f06fb08a3206108211a812021615bc06f6630088a386208451ac9c32248a1882154966eeb0820d057fd164408d1453a10c3d810640c20782115c51041b48e3148101226c01a4177a63089628613042318449638442050c42039260e78c43e58208832c61051242079ae0612a21018b00eb84a98584341035c727088c4e05e183c108a0825d4f8613bc3c34c126a60c6923862863081e089432c5b288e8a38613430782154106848fec0e1948063020903a9c2492e30882c84d61840f0423d0c81838460811ac0892a2209a440e1024408ebb023ce68c2058211715f3c2708160847e19c30273378cdef098a20836305840504dc20b07ba2e28820d6882083670c38a41bec615310d606028ba2628e18821544514305c2098215610820d056fc40c31ea93fdaa310e14872e50f8a0b8420865024b09820d047fc22504c1404087041c2b49b3541d3cb1bb246103c10aaea48b104108a13bd7dfbe39235d41c4e602e102c10c854905efed095ca18420845012416863081e0864180a850bf3182c314a80540524982228c2078215610820d9841021844ca0886ce64440b6841032443c20ddf12d310693443c91c305c21043372060e12018716add646b8dcca19c710422820943ea706c106f812300e1324063a480e122c986cae88690b5070c4108e6e98d8653040e0a0237090786d569a2dd287a306c108c40aa59ccb039e71a38e0c1b417ba6368e3a28e18c2104324c104a2076889238821103ffc110f08d0de6e9d571620a184e10821590c68904309951d00ee0b8a0b041b12ea0d2fada11240c20982119940c62448034841d20881946d9d8b42832850c1e08468 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w2 : PLift (Valid 68501 69185) := extend w1 228
  0x1c944c3c52043da0440991443d50440d910f1c3666029817c7a30e18c21042b5068c7b7fd7074a0715c1e083751d32840ca58911328555d4a90bdf4e17a943a28c21043381070e96b8d2103e9c0f840f04233026361025d8bd11d0e608a530160845c47a80ca388211041fc40d30447023901ce05011f844712087616df4c591c6882c41c3104332107ba496506dec2e89c621503a80e185c108f241818609dc28c8db1f84b158c3441042a5c104eac1010ce06faa28e98ac3019ac1839a21011261cb1b30591c74513144451431842088642c210f08504342b018caa8d313e9898a2c41840b0432c3bc7aa20f4faa8c2058215739a70a1882115c516208211079fd5613583709f3a36f094605820d9483c23582c930748a4036c62030c5b1b87a627849e2e28a182e1082195883084108e41083bef0a20469220e10439107405b4c4390458cb62863081e08545c205820d048fcc08a3080c670f19e14c0c204f6a15ab8bf923a282c1088bc31041b6909ae28c19ce6bd3136ccf1ca40c21042ae8a30816084740cb4882d215fdf078ee0b3205c510423482e16108e04142a3eb50192260ec61840f042ae18c205821150c4106de31281e10820a081328bb6a8ca3898a0b8420855431842084548c20836f4893d318c50625920e3415ca2507070d006be9abc217acffdc10fcb1072470c260864147f3070cd5431c13104e11070c260b ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w3 : PLift (Valid 68501 69413) := extend w2 228
  0x39c610d04290d9c086512228b0c0a090409e38420e1a26863022102a3b79e218e25181f08260856249d7c30923d1f05984160826270c6c13570926e9c3df2857491842085626491c72840c214170a5504c5764d37f5d1f146882c4058215ac204c08139232d4ae005c205820d160826714809af356b5bc39e668e18c21042b80ca8a38e48878609080a0d48ed27db1dad4f1eb94130422b379a3f8e34416202e10821d056fd554c0d240428a3102c98480c532038d1050a0810214bec615043c2a02860b0422ca388e38c20582156102c106b7e7d2a8f4610422f836900ba3a2882110687f860b2288c315861082114266a02b18410a85ffe120b90691784a9025187c51840b043390c4ae3041813ebb78ae2a549e0b840b0422c205820d6880b8420847634808134b4811503c205009a2484c14141866070811105c21440d0e9fa215f12a0d2a0d10160847715705f6a0b040150409a708211d4130304d0d8b9c2a0e494e1842084641812480950434912080a154c28244f3852434c14071d24040ce20315584e150f00c20b820d9892500c9083b785bd41319bd31c31431042ae2382c106ea1840b261c1313c5275c1beb9a0b427a48b1070c410c822fe408124436194e18d0c61898a40e19a7024588995c17e28a1882116b250a18c2078215d03 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w4 : PLift (Valid 68501 69641) := extend w3 228
  0x78a2470d504c6d104c1c22101d3060830c68d4d162a60c04a1431842086567247190386286308410ea09cc1f6402c108ae7a15ae0f041a083251857069887dc914305c21042a9e38a18821157a5082110b2fd811b1d019c7ac2b181f081e0846260c0892470d16183820c1976feb606c43084106b28e3860b431840b04322e10820de840ca3442c60c13f25c84978789026282c108ace48a592130422083fa2c040827846a02061ddf2f8ac3732850c41088f041331240851aa8810544670a826da6898a0b840b042a87923e282e108215e818043870aba2c53a1621614f531e8c2c407c2138219060c2b320bd41572a6a0c210422a182e1082116f998358e0f0422c0bbd215989c37ee6888a2c418413044a0208c19df8a39e0aa63e0988042823941127a609239428242e6aa1a6d1038ce35f4065250a461a20b10410cce2a020c2921ae08838e303040d580e50b30091f9eaa2228c21042ab8a208354249c2d5962e28a185c10cac0666a890d76aa26f57d41842086428bf0443c65481c90c38204c81d40471c6a30f8a0b042a82094104ae284c106da42ca82184298123f3ce0ae898eca75a1fc9680c21042a091f8e3150575545b32c50c1708410ab0a48820dbc170708b04141a4f64b76843f2c5e30c21042ae4923081e0845d8c3084108b441c305c207821504efc553639b59196cb1041b21e302698da908c658f7ca1431840b0432d106108211c82503089508081024ee90a820dbd01842084586d2f7641608351b24471c1708410a8297e1b1783487792c71f2c49d2c4cc905c21043bf089b651822c31040e4841d03b62195844c5111450c410aa860b041b80810c6183ac4ae79208e5221a2d94541c24b11141e084652066491c50615ce1abefbc382792a8820d5092c6a302e10821554d13c6882084416ff14c1034415d304c2c31417c2161d659c53175244a30a1882157451431042209cd8c0c6e03e102c106b28e0b04220aff8ac8810492e4f9605a903f8e35186108219b848160880cb34120a0ae202596ba24b286103c108ac379e2c8e34407c205821904afcd3020a87a69d61cdf9c32d4c17a9426288219610820d040fcf248302465ba3b02b53288ac6058211bde203 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w5 : PLift (Valid 68501 69869) := extend w4 228
  0x38204ac7cb5051525113a40b2382c10aa3a535585f90308160855e724531c4c5184208641abf34204963b404467a03624882110694e6a988c92328e170422ef9220844163f1031844c314c2173813bb5daa8b6ef1504106b081e0836e148586650082830c91cea2270962812817441042a819544ad8a184c108ba481840f0422081a95d486c8e909a0f041aa18c20582111e8cf4e9606f902c414307c210432a3658a638c21043a0409c1cffa50183843515508d71954b14305c207821546c670c2058211e891d0acd2ac25c468892658d1070c410cee1aa4081837e9c57add16f24445184208550e26097206883861b0432097f8ad5f2541f6212c45a422481e8c20854107f34828d1131823442927204c16056ffbf2a57c75c9835186106c10af01b4102543a70e95304451a202c10aa082641c65cf3e95c4b902860f0423196d56ed2b8e9922628e184e108219b813c604c1c2154317091444f17f246f902f187c51043351260cc9058e28220669ab8413b4839e7e0174aa80c92678f1a58821504afc440a78d0cb14c51609f7f9c3a648f8a38630816086621471d2143091001e123002d882083673891073425e4da90b238bc61f145880b043342871208613bb349d818ab4f1647058211bce5102ca1537e7dac26499e2c410423418da20883b34e54f5c140cb1041b384a40af76d898a308160846210f5c2599fbab0ba0a78820d944081a2431ac2be13041282098d244421704141364c2060a09171e2dc8c420825f144c510422095ca9d31094b1714170816085541f13764611c6882c41c3184208941fbf24d0904549bdb1f77bcec0820dcc20550df0892d22483c3081bb2043ae2b480bc2104223e102c106dd0ae932eb8d940c1a54b53e5784b49dcb0386286308410c93041297ca1840f042209df9039e682416086098f81aa09461a202d0c410ab860f041b42638409b227ccdb1c471314170816085458209b443cb0481020a97affaa2ed6688bc616208215692f335c7694d1840b042a0adf840d10e1ea0c520431c50c61082196a30c210423730206aa26340821842836d60ad3b80ba20e186c10882563753777c79f2c160835cf6cd3178c26288219075fd419b018cafb00e4659504451431042bd9ea889a6821a778b621c305c2078211a9a0431c62427c77e908cb7a2286308160856848a10858604c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w6 : PLift (Valid 68501 70097) := extend w5 228
  0x409859410860651019c930a1eb3a6342c2616d1061e2824cc918471247148c2628d10168620885041349818418344c45d4af0eb89a2f1870c1e0855f146880f0422083f98ba60b821c318214082222b8d3079c911c71841b042b10680287d611ce680e5ca078211c554c7188312083b537501af79c0f84130422d8920b041b8840d17e92bebc30f9622284c1088b842083743c664c2d614811b04c70a25540608c80257eac26d095ca1430582119d2248146820488e35aa32248e8a308410a8b0412c70b521b994358e3e28b1070c6103c112b3248bf923081e08541bbf0582c324d89d586268511b894344184208641268a68af4a1672446491c3104328829e5426217a59c3c94c169cb15a40863898a2860f84130462040c41f9f8c10a2162968c92338e238e25186880b840f043b230f040c1025aebb15c478a70b8a386208553b69c34407e18821506c59ce19fd34588286308410cab182e08456202c10683cfe220184b63762ad6218819ad5d845298e90dff306880b04320cbf821bdf28651c4c51620e185e10821d90f041081a509fd415e9422a48d4618420865dfed445d4916202c10a8267e39a42019269018249858303e1340861ac0b671a2161856d19829ecc05f8a2e282e105c10ca85962c528471c688308410e8277e50839e0925a4108384082a28e8652e8aa93070c41088572cb625914f660820d6cac6ec5d18a3aea02d0c610821d518770a97c40a3d11431042a020b419df9221011a08838241630ce1eb8a42091a80878a0c137dca3ae368f384106b16d38588308410a8f8413041a085f9aa1418606e58c922d886d2298f4609821150c1f081608441310718b6867d9826b2870c410a850ed40540547cd05e18a1882154104a98e3e28d1061082210aafdc2d63b9c3d34c131470c6102c10cc89a4e20f2238204095873aa0860e78972050c410aa860b041aec605820d0add6fe301c235186103c108b1c8104220d9f987026a012448e3a12dcb6b1887c51041b392286d3a3824e4cecb37c44505820d44902e288211c430c1208cc1c640d32076302c10abe434aa8c210423d0c4068916cc8b8026082633953535d22031822473d520c09a043 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w7 : PLift (Valid 68501 70325) := extend w6 228
  0x1335020a2830c5a4ace96c588386308410aac414318420855a20c2104239083b631022cb2820619687f76b42e28e18a183c10aa51816860f04239ac0b01a20a89842a09922089348067142a62b31c3f17be2e28e1882119c531f0c1108383772b7d5c5179a903e108211b982cf3983d70a030248360191476c5572c1e083681030850d7ebbb7645630b1061082159032842020442da28510e3410d32981021990828d5a447004b1087187506103c108ba7e68c205821165f2b196c70c50c610821906cfc376802c2dd1f1417084108cc7105a4108e0430881e537c0afedc1c31840b042311a23ea88386a98a06682c2649880c13018c50901613820688499f6d89461a208c108d61024ce79cf6f0fd658a461c31842086458209d4d1171830a091987b544368a90c20582111ec41041a09a3d9f16441ccd171450c410aa637ca632248a182c10c8407e60e0b820e482186c675e145c2328e3e283e108215c820501ca4070dd081ad265d586b893c17084108b08160836c3db348302141327ddaae2a6d3816083564716208211c4c7d31982074d9ba276c471c6104c108cc0821841410242b2709b9220c81a20c20582196232c70c6102c10abbe4894607d1070c610821d458746b0a4fc6989720410a841fe490f8e71a61c510186a5c1406390368e2860f042b18c81898468609dbd3a42772856903860b840b0432e18c21042382ce824041567ba1ac3c351541931345230c207821916082410bf7886026d32c404918a409461842086621947c268c0d309cd3853121434416083652043ce098cafd54545983ec81042348e9040d523889d745e30b106108215160826a10c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w8 : PLift (Valid 68501 70553) := extend w7 228
  0xa0925209685c42039622c805821147250b8a2084410ff082b1fa6ea88140350491c5c516202e103c10e8b0413f302069ea37507490394807821198a081027a2164f0c036479e2f0cc1ca40a18c205821d74514305c21042a9ddce146940b04220d9fa619a2063860ddfc7aa09d8f7501f084108834d53633dd1c3143078211721c712d0952589b9222a48e8a34416202e10822d096fc841a1810c214120b28580f6841c308d6c25f113c6c4913724610821589a3142954e436c0b0923e282e102c10ad499604e06d52115247a30e182c10ab862863082608558309ac28c42292e791f885c51c31840f043a0fdfb219609821692040c53041c518b8e108f8c90818631818e10898e28a18411060e9912913de07c209820d98d8440c66130812854466b62924c13c70582114104de1b2fc288d77a78bf201e0846a34c5991144c221338d09f0bc9ec099923860b0423286ba4428f2c2a05bc4203822a61bf12856900b1240c21042b11220e50c61e994c1672208678240818240f5290d274e1594b1430582156883860f0423b922281a208610b61c3466d0e1d3050c4108a628820db8124f5863043ce047092a19c212963cb284108c468878e1024622b1b0298e2861384208555b2470c6102c10aece20f0469ed06f592f365e163d327b43084108f4c06f0288e32503e5a42082becf43ae22f4c1041b18283e32b01810ac613af604f4911144108ca48831282610c6c031a80698a1d2fad8ac0946131450c410aa082655471c24030d1abf44782b3c7c50782119c1503 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w9 : PLift (Valid 68501 70781) := extend w8 228
  0x5024883b408610209072c21010504095c87b75746be502c106a082591246a3082115630820d03ffce04328164809a71828210f38a4101929e8535b1c305c205821188d2073c580308b0e19c19989644a3088a2c41840b0432086aef11a6297960b840f0422a18820d4f6aaa8233d4d41f14410cb121f48717982f186104c10c82037090fe616f060994c4c05b1b1f53ac3084108bfad384e083412bf2443d231808347dd3c63b670ef204c51620c21043b7021854a9eb35dd12f4b158c3e2882154565235ef0e23888a38628613043a0c7f8494f157dba3b184106c6a8838428e0cd030ab693c84ba3e1963bc81c305c205821953902860b042298a3862860b840f0432d461842084511441068307ef8408819c110b86d02196127eecd5866b054c4106d2210382210327ecac5811c7178c3860b8420866a093f33d31be40ac61a203e102c10cd46183bd9d9e3a28b8a0fa20c21043330268811b0c0904a183069bec455a1d146880b8420856624308130c3e164478504b8015c70c23ec81c31431042acc6278d1041088217ea1e5ac4101a280e11c630384430504181ad6b6542e8ac61620a183c10aa2282f0c6102c10a8b0413d1a60c096142ba325405c1d8c208350412b6658ec61f1450c6103c10e8207e43e3123ac1181026864ba83699638c81c31840b0432ba923e28e182c10a81ffe10f5370b4c4ee670a184c108a0826774130238811228d3c61841050e957c4561e17345d491431042a8209bc304e0a37ce8c230a482c106b084106dc1a1dcdc53708e3b30445098211d083d63430c72e162fdee8c128716017862084412e936793708c21041af77b1f605593a908fe58c2383c10e84dfe29821709821e506f7a7d5619b942c414318420866861b0c1a421f0eb62de483c106a8d287c5058211d905c62944c34cfa9d51174b05e183c108ce4b080c11222e49810304c96738b2266482c106a6283c106beda8b4d785704d059461042a0c1fa4d221b6108b96d1218367594d51cc89c286308410aaf181e083704ce1030c1210 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w10 : PLift (Valid 68501 71009) := extend w9 228
  0x584efe96989d207c51d1416085661140c3682670e8a58ac61f144c51c307821db4253d2709461d144451a20e182c10ec863c09818451081e129ba7a6205668c2920b042348220cb105be68820c2a8616084ad398cfec2352b9326e8e3b1a56058211055fc31c1af02fd411f53436083531cb1a20a188215de11440c20ec3dba225ab3858a50ef2016860b840f043aea6df65a1e1d7aa0ce389461a20c2104420f5f823b66981027d903c4813c7124711c705a18c210442ba7da23441042207ffa648ab862907840d6e26809e6f405880b430582157f95a032d962228a18821904bfc10431ca0c12f3828ae258b6dae2bd281f0816085498209041fcc7861073c260f2c54a447a5911240d101e084661070c670c4820d1b0d263b00a18c210423210592e101b335385c650fe9238613042b39220eb0aa8610a1d508ca43d03386882084504132a039c2a05bbf5844325110eb9c31a48f461314410e8237e28870c49e1026d882bb020fcb6a8d31c3505d4f3c5630b1070c1f081608951f19c2139626282c10a83f7ef0880630a80408242608860449ad86e9a1b48824c1b915c46453c711c50c410ab55742d8106660d10410a82b7ee9850c22012ecdcad686e5c52b081ec2982d0c410a823fef021942b85c8a73be25184106ca10504081362850164cb1620a182c10aa0825ec28531f32478902b1858820875f2be3ac0d1041088357d0c78a310c683e5b22228c21042a8413070c6108219190822c8fc241c670c238b2382f0c50c16086641823427e32d523611e6f8a43441c318420867c099799c2f184a30f8a3860b04331026109b22907ac08ed848d6142f5e1d8c0b041b29ac0ea984266870a97df350718a70820d459038620845041373218415aa0c9d9bc437fdf121f08c3c4a2b8c1f4e131470c17083e0885f61d55443dda02e7f3855e980b043216ff8a09690461810b0083021825310195c471c4451840b042a88a386286308410ce01969209a6319006530dbc32280649a520bfc83be0148c22282f0c50c6102c10ee871421638419078161bbc238e0f4310422a6667aa346a68d2b3041900b04320c3f86aba58cdca17e40b1050c610821d9044ca0aa27a6d3ba236ea72c82d63088a208541820ae834e2a5e141940f84208445820970c1e0835314174405c205821908afc41cf0819271f80756c50c1708160845842083504670830c4218e20844137f80b ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w11 : PLift (Valid 68501 71237) := extend w10 228
  0x60441036810ce0413ca1881c26a2967a97c4c51a20a182c10ad62930684ad0e5a16719c34418420855a8c0b431840f042a099bedeaebc2fc805820d7c5104220d3fb022e34018e118b8e11a9946b018d084ba566b6049491620e182c10ad020c121f337db63c537a620836e80c3c564555ada02979622282e103c10ac872c20e384c7a58d64a17b244c51042b11a60ee56647c5e148c3862084673434133bd51f2be808524e1f141e085790d304c30758860e0881025a5067b029559e231c9e0b0423b04a277298cd67a20b041b2989861036a32c671c651c4c51c30782196880b8420846a45008124b2c631019214308d3434cd4173c934858624c1c12072892046d631b08a10c1c204b2d736ed89353e96046c905c2058215160824107f10c5dd10f0864070dd1440c110f7d580659930a8388e3b187c51d1436086701de40828550328130c0813b4ffaab625186102c108a8620836714d4c20940924bd657147260b10160846768a8080c506141308cd05dc1a20e18a18c20582195092c70c4108be28d101e084500f4fed747c2270d46171470c17081608841fbf0c1301ac7581c6bb446881a03fb285bc910432081241cc16124459022284e102c10caa1668d461714410a827bcb68d916b4b1840b04228fe58a182c10c8607e61e116bca9a39c4c131470c6103c10cc85b4ca898498448b605fb33c17084108d411878c0881bc4aa6061a7e75b036011e1be2c0be59a2c52856902c41842088416bf3032dd3032e12473850c9fb8793707630b1050c1708160865fc71d144108f24087ba088f9249030a8117945a1ac713142e0846936078110f ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w12 : PLift (Valid 68501 71465) := extend w11 228
  0x8506e363a2285963860b8420855d09420836d1104ce20f2da660085020e8381b507b7670c20d82110aab7cdeb88e38d106102c10aaea79e308410a825012ab5c6552c609034407c20582195e213c7fe980f841f04328920410685ffe68841c1a54d5a35c121e4f1ac71d14260857915b59d25428d45c1d290968374416503e104c108dc4a0c061207be528105686111ab83ec8184330422fb38521c79428c81840b04320b1f844b861e290b8eaba20e13ca747db60bf141708160846a04f18240b4d98474dd11c59211b1ce5130ca80f0c18242dfc15c5a24a025a26889205e302cc51620e18c2058229260825c35f7547a30b102608541dff14121334530314d2021983067854ce69010369ff588cc03441842084661443d76582cf0811026b173f5c491c5880bc31042b382a90104b3bbe83d805c505820d9952c608d1d614131754c7c7196399efcbc3e28c205821199c1020c10704d86dd2101e60b965886382e1082196103c106adecc14fe60e182e102c10cbbaa38ac6011142608441f7f24318111039d15c0c110b085825184dd6ac02e289e0b4310422955304a902863082608641ad060a63d96688fa9a2c409821506b4ee78edc4e14309821177e4d15d24410c85d7e688c1484741eb892b301f08260846a14c0d5513a42f84c1a20a184c10ace18a15d174f135d346b4982228b10410ca190288f194e1840f042a0a5f98b843203200274856ead11d1468820856b081027e71b4b02832861082116f9614d9137245190368e0b043297cea98ca38821106ffd63106d605b1e110c4c26405f99b82f184106c42b05bc0989ac6167bc2a618b010f12c0e9940882bef385d3784111511041b78c616b927bc33f0ae2b1870c50c610821990c2863040c10d9c64e5dd845f7fb4c471c6108215f0c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w13 : PLift (Valid 68501 71693) := extend w12 228
  0x4982fa07ba3b6668e8a20846f549206444270d7922e2898a30816086620900cb4815cb5847070813f783922b089e922083586f9c3441c31840b0432085f822048d575ea2f8d1017084108ccb401a4690fa628819e11018c9303868c040c0821be69858611820ae80a7aa20fc4a622481042378220852c2a0f865c38a4eb1a1d91a8c0b840f042293d74052c91072468838630841108204094cb7a43f65d014310422b69678820d5880b041abbd9a2228a182e109c10eb084106bb0755d17e09e10aa963aae8ed8a18122fa78fa58870c6102c1088b4311820d414270e188211045fc40ca09883aa82df1840b041b10609a806422f00eb84e18420845c30d820de481ca61378905348a3081da60b49144318205829f06c1891217045d54d5184208451b2417441c309c207821904efc50c14139aa4a626da68b7922c41840b0432090de7a4269d5018420845cad238db162082154cc8a97dd16202d0c6102c10cbcbd48c0be39a48a320410a864fe1a7776aae25634ea8bd92286308410cf038a29018c0c0b1c20ed840828d4292e90e71306f90138413042abc3d605a116e7d31042296ba12b23a28c20582157f4918471042211bfb8186cb073dd9629c813c71a20e18a18c210443224285667244bac021878812e88213050650821506eb3c52144f9c1f041aea4a14640b10410c846fe4b818c22610302039a2983c260618a09dd2df0ddf16202d0c4108a0826931b0c102591d0ab0f5d4e05820d60902c40582116aa6818de11bb5882c07c1088397e4aa42629819e69840e12676fa621e9385cb2c5f903e28c205821de981d33903c206094b2ea02f00b1016083584208358420836a4440d304410f5841ca0d627aed645c70a5509820dc440c7788302741202790859a5d168fbd31842084723812c62510c1021e984c2aa245962628a18c210432fe382e10821173f21c6d0a2521eb8e182c10aa5eb1a617041a0fff862b03866b05a6310624ab83323bf79dc13c314ac3aae4a60b8420854123f0c1808 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w14 : PLift (Valid 68501 71921) := extend w13 228
  0x26698a060c3a5d95ec3be3081e08354b246b1c6108215591c1e0837e1810d638430b34810214c8170900c206964fd5043a50fe383c108b441041b58ce0e3842049925fb5ba251861082119033445c71885068480d917c434bc291826083673816504c21487c204083396466b4d8850c6108211767a7f16c591c1608441accd288be658d1058813042a2c10683405fd4c5172c5880b842085564ae60db103d345e30a18c2058221072c619dfe04c34843cb55c1060921d2f6774647fe902e108211c8d3d219020629080e581a62cd2ed787e1ba0257281686308410ca174c1954b1842085415bf35048306db8d5aa22ed385fc90982115b673c260834107f10f1508dba43634c1c31842085620441c31503061597ccf140f9c3f8e3518688308260877231b1d851b444d14d13fcb1c31042b5a4c0cd6b6356043c914e4088a34410433814a88616102470dfdfbc034fa68b1e588e4a128c3441840b04422c1048277eab6382c081270d66a880c9e98f719a0f840b042bd04e0e120d726f0308ce38f8a28620856f197cccf545092c5c51842085663036812140c504328630338129d6ee9ec0b1070c50c6102c10cc883c7181ae10860434239e108616908b8e31899e1856ee2da36c4e4cd14640c21042afce975615820d051fc4402625a421b829a59a620836f151a8dcbb439fc54ae20837110b2c121419e14c0824b14cf5c6f900b8420846220f09836e81b42a4a1ea8820dbc141809d4054b04c4ed02f45131470c410ad679aa983aa616784851b68b2236482c106c409810206cb71ed604a2505c106a08252efcf178c2860b042a07ff9469010a0d545a95461fcd05c210422d7658ca658c2382e8838630841108277ea041d47c453116f3417860b8420855036795478253c70c410a827fe1840b031a6103a423e98428e1a5241a63d184c51c30782158827fe046977c60df7d51475344ee50bf20170816087415bf048 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w15 : PLift (Valid 68501 72149) := extend w14 228
  0x181154807cd714d39c266488211b4759d7045c124b08630b1ce4480c11201c91041954443c1350082b5c9d0148c34416202f0c410cb796d0143058211dcd4043c27e1a855104282a0820da411de3480810506986b545af8be08f375e09820d6cd2c17081e0845bc1a8097470c61082154c51c305821107cfd384421f2483de0500c206dd7881d0c21304129461041b58482070ac0e082a4a1d011259c254816471c310432d1061082110a8a11f165805e302e104c108b562eeae2724898a3862087421ff0c150b2da10828504718a70b09cd77531dc942ba48e182c10ad42aa6c6a634e962228e18821594431308d31b78930e72d9e144c00b840f041b3024a03ac41058aa30120c6d0107247c505d10610821998d1043c634c091081ad81dd0dc1c640c210422d88ce143058211e0c3953040a134f2c5118181602468f82d6c76db3c7d0980b0423b94a8220c682584692422dddea561b1245630d1050c410cd613a73b19d588617d5119d943fa48c1204c51043a0a5f9a606c826240a0406898194904ad4e1561b6d5a425c811145880b0433c063a4154e2c8c9d3017083e0846e2852df14273759eed0f461d8c262888a0b043382610a61e1a71a66a8e11ce1dc940f0423792e830a9772422af8b106104c108b0fa6bbd3089239a0f0422a18c20b8211060fcb1c52032c530b38a22028530f0c1344155f354445ca70b8a2084636844026f83bd5c6a30f8a2e2882159e130f6d130f0961083c91433cd20b ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w16 : PLift (Valid 68501 72377) := extend w15 228
  0x44b82242842dc77e71645e3544b02cc8111416862086413a56157ebe35184c505c205821553900b04220f3f9e19441010e9e5bbaa293e68b320651c611c6103c10ef48881841d7e979d7102b346103c108adb4332c8d320610821504afc531b65461f6a01c30843ce3583123a020214d1120c125c68a1cbe2b1870c4108b7ae68d46078211f4840679c60f6810da3490c30a09c9da15477c915d244c514305821955edd11d14170826085433f006df1f08952074505c20582157e12a90c21042a125f82a8e38409827999a5f14fafa58bc2f069e208456202c106828fe4089060d04dd442bc1704123c104cae0651a416f12c1058221613240e7a481e1a20a02a2f0732c8def27888ca1c305c2098219e825963b1b6c70f0deb0cfba1504108822fe29612a2081ba296288962e7285883860b04333824061b5bce2a8ea258c210423102628b24c0e79449698c21838261433e2b82a5284106a082671c18d54f61822f0fb658ce3888a0f841b0432a46184208441a33ab48745171416860f042af8a3a282e105c10c83d7e61e90e091371c4b43ee26dd81fdb9445990218e308410ea594c6a8fb923082e08541dbf20b7da20418a35008b0ee2755c77e210412809ed205c2078211e812d204c1125411c2349312381030c8d56d212ee60d1050c410ab0b05453e018ba9bf6bc2c407821564498207960b0422de1d39606af2e90f461d1458830856088448b9894bf2440ca6043cd6482c3040d23346cdb11c718420844582095a2954c6108211e88107148303048307090ac2c637847c51041b31838671039609818ec2c0a2ed8b5204106c6720206f1040c30222e1041838259e6a57c710f306f986f8f461f141608553a062ac0e18a18c210432b7aa782e108211160824207f4c324c30a3485ca2484c3185702342757034dd6110494368e2e28e188219e4c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w17 : PLift (Valid 68501 72605) := extend w16 228
  0x14111510514f37c6e9e70d106105c10a8b0412c209820df861136c55ec5e239e1119d14d7122c280c9258bd9227a48c2078221066fc40cf288405040c324f0c32f7860a509aca18420855114588386308410cbe349e30841088204c428d21d8c2228d1017862863081608854ea602c106b9e48e188215096fc630c3dd0600cd1034c92444c560708316f330a98b5a9a2628a1882151e0826a094405cdee0e18a18c205821591c68120b08518382060919807ac3c5338160835e3942bd2876303c10aa409634410422a182e103c108854bd5b66d0c04a1072470c1e0855fa6280c2382e102c10c8099906cfe986cb820e08a2362be24b41ae898a20836205b3de1102825292c5630b8a0b31470c610821d8984db08c0c21893c70dad82e0b426e483c106ca290faa6181077b3ca03f1284b903081e0855e8c28620846f1810c204a78496abe218420835ac71a20c2058215c8160c0911133c604b4c231f4d23480c24460ee957c44903860b042351260e088f94a8a19e89042692a584142a23955ff78688386170422f8a38620845145345c510422087faa21e10cc8609e4ff2ac252e9e31481f14688308410e930413d94118a0c8860919eafac2a52688f79a0b0422a89e298c89226285c10a82a7ee1e69860c48860e31a38c092e67845b10c705820d6882083670dc8f5444913d109820d95011254520724c11b0c2a31117e6f08b14a1041ae2aa4eb222a49e2c4098215059fc410b081a05d1a63b696238e26282e1082195c51041b8b820e10881e088e2e90cb34f88ad8f3b278c2104236048739a31c818a40da3882158ca58206a21d3c75e13142608358e40d105880bc3058219f033857575ad511c4a80820d9418071894021eb4c61ab8e9b3070c17081e0854324b45a631a48b1050c1e085542b3aa086382d0c1608641bff25c1d775051e0882d624c1ca0d3b09ad71f7246a304c108d2240382208f0c2826dd599517c79c915d24588208554ea72a0820d049fc33ca103 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w18 : PLift (Valid 68501 72833) := extend w17 228
  0x2820e09ef3d948bc42ca2895874250c20582157c5171417082608556471041a0bbf9220ce82a066881a6a885865183a4884281a1e966a89723a20b84208458094291870c1f081e086458209044fcc35a07a95454be70820d8cd1070c63100d630b1d95501c34772fab039659e0f041b4a280611840e91821470878a1c13ef3372c88daf75050c61082157dd4d1de40e1882150e85ead21e2cb1a20a18c205821961cd3c4451042a107f8a60610ca10d2243ef0c486582206fda940528e70d101e0846409a04848150c7c242656d2d0bcde2ab883258a34a058215045fc84c3742549ba037799e3a2882119073de60418620b3d6044181043442ab2465418e40b106103c10aaf648a188211bce25028204ce9849aba2064dd415b244108a382e88c4127888a20854177f6103c56042a114c6d2044082060989a5a4232488b201e860b042a97c18f35e1620a18c21043209ccc680827e7888a20845840b04220edf9222e0883865d9da8877c5880b4310422dfd278ddb304e491620821904ffdb08124fd35411489c2872863491714160865124088a20844117f0474821035c506994fc4b22e28b1070c61082190488ce4d605c51c31840b042a994a1a20e18c21043a0b5f8a39c12572689c7307630e182c10ac440ed0ae309841810206b9e4e1949428728610821516082587ed444ae50e238d461714410eb860f041a8ef01aa0b041a0dbf90f868a29861ab6fcaa889207c51a20e183c10cd4416b0c4883aa210d9421e39a408904618382585102b0338e344058211719028620846f18a589b3f837c6104c106c85a41185a62823861034ed9aeb0bf204450b821140882d513c99445198a027f962c4184208841abf3032cd40c4c530349e20f09a3080951031823425e43b6b0b1070c16863081608664 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w19 : PLift (Valid 68501 73061) := extend w18 228
  0x340923849f16c5b233248ac61840b042b50a630b02a88f9440e39cc305824101022ae19a1c12afeae0b630481041aa182e104c108ba824158624b3c41088297e88e124f657569884104c451040e6c2c0c1130497ef88186210fdbaac3404d0143184208657f621d71421a5ac286208543282467ae2d481620e184e10821947e274c4a98d11042a193f8eeffde98ab4aa228d2850c410ae01caefe1d213b940ba20e18c2078219a8534358150c3d21040d5e1a6a098a7405a9025186108219c850a096a11d312533417084108a8d28611c7c51c310432803a5504010a026282e105c10c8357e42059a62678a08134bd45b7d884104a20b9e208352471041bc822041ae5962b32873491c318420866224819254b1c90d862bdac2ace683c106ca42e58314181250392ae21d286880b0422a461f1450c170816086582a2deb74752bc9d9178c3082608641a4920fb06013141e083535d341e08453aed446103c1088617e8203a229501cfd9c3948128c20856b2453034500cb48120b24420a0847c318d10209fa66a4338e3d185630821595c1d35810c304d64d7507512c6102c108b860b041b39ac1039483e7aa208d8a61639aa06e64ee98c2389238b1050c610821da1b1410265013b5c745111450c1608556843f5453fb3c4108a2f1d49686d64d18994251858820874207f05309ab8065647f1c688308410acc110216510f8612b20b484c4982e2882118876a5b5591e11431041b238704a8670c22e1364a68d2b3071650d10410ace29a41688c4538be80ef2050c6107c10aa8630816084680d239a4bf7886b829d3d541620a18c20d8219f0b0813db555410c12802c106a0826648120e18d20351793c4432c64491e2406c10ade0b8b8c3183bc12f3a824f784d1980b840b042370221c93861c33c73f5768418a70eb4a05c2058215d811030442072447c30d51b89337470c1e0836216018280309241c3d540418620c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w20 : PLift (Valid 68501 73289) := extend w19 228
  0x4c13180c674c0ca2081d58084a1043383637154c5ffcd1c307821194440b34c2072990c62890d60501c74941c244fdd5e8b102c104c6c848687406c49131470c170816086642061596aae4ee0ca38ac61314410adaa161b481858ab5ead217d6e8091fce1a8c2085751105c250c5892080c160819514808186450fe90b4ece1512444514310432c21041a2c104e6102206082e0615142969646a30e182e108215703b0ab0c4ca07c21042a095fa449632ae861b4604d4c591ed8a6382c106c638d01612b22dea8b10015044ab3c4108eea8241c2825be0904343a112caa8de53017081e084661485c24030828372e91d08310b6f301e08341a9c993ae2511b6a8c210422158dc03e2e0d638820d53833c7b52c7c51840f0442944a1041a15df92a2e18b0263144069869521853ef8e184c106ca218f0c0a87ac8083c21a712501becb178c29181e085681da38304081a68c2d6c8e8a58e187c108ac8cc1840b04222c1048f0412083f84d6f9d8da125660e3201686308410ce8124210384208714305554e34c428982364898a208551b24611c70c6102c10c8207e7861a822a50abe2d5cc05c2104237027a41837053f176c50c360835d2cb07820dc4358a64549b10c21041b20e11609eb0eb3b435e48b320688308410cad8716a8ad2056302e105c10c82d7ee9e50a2041514f5b7b429186103c108b148143058211bcb0617c3151ffc8bc300cfe58ec61314410aeae1ed02608b86f6fd6a4962185df8fb43f5b05416203c10a82b7e40838c208d020a053448e394238db209e1a6cf056c8d317520b820dbc110b1c911f09160c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w21 : PLift (Valid 68501 73517) := extend w20 228
  0x43383a62821b47b4e0654118ba8089205883081e0867210f2a17482851436d11082862070d150428d24349520c0c28504a6f3046650ce38d1050c6102c10eb082e083566d0418b00a3ffe76017860b841304322d2af3445298298e35184c51a20c207822126083428ff1428b6e55455178660a18821137081e0835c640820de416033412070441d61810ca3490d5999c31a48d32050c1e085633818440821036cd3105c630829544c68a2170c13d818b85b885b6a70b2d306108215591c1e083411ff0481032843ca081850ae65bb75a18e94386208451da74470c1f08260854122c555d81128a35716202c108a861b042299980f90e21a6402c108854fe32c6e48ac8f67306102c108d01940a2384502061dd1c5445a3982bb96388e3084e08646b6bbda6298f386a30e18c209821961082114e19d4c4e4914e40e182c10cbe283e1082111333a1d2fcc10f092d9337b74512fbbb031135aa894f306108219056fe14914fa8238e38628630826086640c705c30f19010b64d2071893161567d2a1db16c44b0b42083750445cd09148280feca1620a182e102c10cc82041202022ec8c83f4051900b04238aceac802b888a3441c31842086645cf5443cf04c70b68940e08140b48421728c2030c09e8365eada6d0eca8a22984c05c21042aa18820d424cd1430582116134d138e60bc6184208645c21041a0e5fba3a534948651c7c51620e18a18c210443410784bfd4e1b5660e92070c410aca2083824103920a6904496382214945da6b707cd2c4b903082e085743ce305581e70b0258bf206883862086670c20571c206c249a389cc1fe942228a18c21043ac21041b7040934764d719160d3149942b1870c610821d16094625b364613ba0208351d69c20834182779c12b0be59a3a28c21042a4c104b38cc1b1245630821d0bdfdf78210557082551d3cb18471114410ad6102c06f84216904081adef9a626d5383608341b41c1d29be2c4184208445a183e10821542613c160834197f2043da3041cd2071c631b2ce30f ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w22 : PLift (Valid 68501 73745) := extend w21 228
  0x4c26a526909d20611c61082158841cf28d0d62b1b5452b9834416204c10ad6124496b842161a460871a806982c101220cc1cb9424b285e30a1882199da04309313963647290248e2518688386208773157828fac2c6a9e20836540f3891080dd30c28a1030811040df6e9754412d3a80f041b5849cb8521d24098a3860b042b1104241b9fd1558412508b201e0846972028d20c0e114f1815434813084c960308d3441cd3131c50421a8338c561947178c208447c21041b40631262610a15f118b0c7846102c106ac41041b4962b061a2fdbe2345384cd2c4108ee49a1a65afe6378556eb6b0a183c108f0b8b036102c18504618902a040dbe85a423c19e3084108ac41041b3846925a41221075126919b7c5a90208351d8e802c106f018c63813480e3060947b9c3b096238e3a282c10aaa14c148c0f0423c82784b1035eb8ba07404106ce290b848e5eb764621070aa43860b0423b9a734ddcc7dc05b8a0b4318420856c1c67452023995c244cd226d0d54bb5043491114160857b0484072436f8c07fd7108792251850c6108219d036996081952440823133c13031c940c0c23500939f7a43c64d01041b1342201040dabc9d5470c1e86130422f618a22ea488211f555075581cb1a121286110f7811033416c749d8aa83bd39e208363245302848102459e3c56c75acd4c4106dc1315f5173e0184208362503 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w23 : PLift (Valid 68501 73973) := extend w22 228
  0x8111338210c09a11c18a44c0d505f2c26080d7f24a42c0e682e10821189510758e002b0897e78aba588211bc324d1ca1482df24408bb3a89e3bc963862863081e08659deba40b041bb8609049fa037846265088a208457b246880f0423f0a0867820b6f3482638a6901a420699a4201a2618b0c6049ceda23e648d461a20a182c10cce9821b2a4706c881e9a2014c1a8c308410cf0634f1a1b62a860c53060e70221469a0d7621c3ee0b8a34414318420865431041b61010c6109c240831441ef8cc20192e02464246b0962588638ac6184208654c71f1416863082e0864113f1ce08121767dc5c142660e188211728d74c5c650ac61042a09bf90e2c6923b6f2240468a1532fca429d5385e30b10410aa8c81fc710423c08384404ceba715a13d1d444106d61126265ac5034975d4c4349171470c16860f04323e102c106e059c1020af06a78e199a230cc1a6402e103c10c915eb49beb82628d104108a37dd01d1416085541af0b5b151d6a40b042213bf8ac06890f8610316e6214042d2c7451a20a183e104c10e8265baead912bbcf05c210422e182c108aa892d4175245880b840b0432105f8818cbb75dd5a18957b54414fca825c81c307c205821d052fde20b7c52033d13140820aa28a7f6047aa70d104108bec81c4710423cb0e1e102421094c7af93c50c160845e7401571f1470c410a822fe6407a4210f8c13742bf057862d983084108d89b6e883b630240c51898418241df5117669c2716682c108a2cefa60f041a083f821b612b004969b576d8e182e102c108c412a3ac2b52350167cb16124431c4c51043370278c0905a61b66fa403f885630e183c108da604917278faf4e1f1416084630851042cd10f ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w24 : PLift (Valid 68501 74201) := extend w23 228
  0x5861428242c194c5b5ed114305821148dcd1167942c41841304320853aa668c520651c688386286208750c1cf05820d45d93c6ee50c120711c410e8f0412153fb021c9089a40b8120565018a40a638b106102c10cc88821aa25ce1114b11c71d8c3863081e0874582097365a013431042208ff92608516e5d4c39ef82e104c106cc606182206d1282078ac98302c0898c6163acc8e5820ae1027db754c459fa902e1082117ede1a03e11adc144410882dfe71220618606ea1feeb8a4e58b7920f0422e182d0c1e0845bb9413041a08bf903866981961da2d2808865883207c51042ad194e7ed88bd9b50518983441431043a0cff928087b409e58a81039421810253ce79b029d95005c2058211788aa02b6a9e3441042a09ff84cf5cf3605a4d54c70c4108dc086d024063868bd77c5a1de404c106ca808922418786097eadc4eec4351844505a188215438fba83b181e0844137f4030864100c204092431022fc426e48820d610820d5ccfb2ad0c238e188215051fcc0d10eb45a2988c923441c31042aab462eb8e8a3081e085410bf6440c7088613285517348313084092464318bc2c1ed010526088a0b431840b043a089f86518614182638aee36c4b2502c106a812870c260847664c7c91170c65086d910818124459a10f09e081cac242cc2a8b7a4298b8a34405c205821d04afc234f0890c133869a63332688d4605821150c6108211c080ce70f1918441cd14418304ac5dbc8ee2058209610820d9850c340519118e10f82099c20409619344c7983a28b1050c1708410eac44c05820d4104ea086532204cb1f9ea5e17262ea0df20160847b0c9b7be3a61f8417041ab7923084108dcf0820650306e8334016b185c507821161ab9e4c710b96588e4a05a183c10c824f2edfed0a02b17604f673c58828620865f894298e29186882860f840b044a2873c4ddf821961060c123b70a635b734868453c6d1e70d10160865e54e80e183c108a48e0f041a0cbfa61b7e3e6a8a320688386138420866a44c31228d5030e08138e3ce121886cade6b098a208447c21041aae9230826084413e95a5584b12c4492c4dc9131450c410ea67f6582308aca58a84a164705c21044208714275faa41618a21872cc0810ae323406d7f3c5630821195d30614860206085a8a98f5f788611c50c4108b58e0b041a3c104a1a4895206882085412ff0d67398ac0e320671c1e0846905c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w25 : PLift (Valid 68501 74429) := extend w24 228
  0x302620329b7763b62628c205821189134879620b5863040c604268e1b3557c4e902083670c10483a144c0d65180813050e8746db607cc9131450c61082195e3098a2084741c12081d60435ce1696211d7a6218eab6ac2d2fa5405b8a3081e08641026ab42a83ca4c1c7942de48d101608650412de14b2b22c51aa62863081e08752cfe9d7bf20f69944b095104153ebed54401cd119a9420846f3483c704c10f0c124ac2bd2e8b8a3081608452d660b10160847504448206091439c2b3285e30f8a208558b660a184c108a082752041c11076d63100ca04c78d41309065adac2f952a6386308160856e14d6020810204090b25dec0c9258c21042288a0b840b04222c104b081608358240b1070c410a8217e090137cf94862d6511840b04233026269069e3f298807ea22a528688308410ce409e78a488b84d2d2f66a8dd03a238628630826086702db14c0c358160709120784c0c75ac906cb82d59620836734c10224550a0883c30409b02f7d77442053c70c1608450412e18c210423b026ae1110aea956835e1aff347c51840b042a8638c209821156303e10821104afc910b3c23486c60c50504e2f40aa27d49e29185880b042ab1530471c4108ae28b10170826085488d0a8ff6c27de1625347425082114a30820d5a90208359e78a42f648e185c10c809f90687e786db0027ed8f8a344184208566094093c1680c41307f72c4451042b59ee828041024f9da02b4811c71c31430582194104ca21838ec3a4e98acca05c20782118914c64850ca141024f74a132f087867aa295286102c10ab33fe3ae354322a8c543a23c481c3184208853d244106848fee08d2462e10a68e50a808712418b0afa06dafef8894278836588c9220c81a8c20874137f0482c12888275e9809ec030816083572cb1ca402d0c6102c10cbdfc583ee8e182e103c10a8327e41c69241e2901825da6f276f0e182d0c410897041359afe2ca4ade158c3082e0846a18d31334344ce70e6b306d32c6bc917141e086743056c5669d918f4b1847104235ba8085a2a8cfac2b4b20b48c286208467 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w26 : PLift (Valid 68501 74657) := extend w25 228
  0x1026281840a03a407348634913d244108c652a80492040e71a1ae2a0f12fed988729022c81042388213a425836e898a0b041b1a410a7a69e5c5d1c7cb11146103c10aaf2cc05820df9010758d3ca44d0de24c20f44d80a0446d30501c27a4a690ac61f141f4418420866a48d0cf0882c724840a14c1ce085bfd9501146a80d1050c6104c10cb441840b0423910626c88c3c118204088606d8db6aa25c9ba613041b59a226d06093d00ebee09fa5897204108aa248f461c30f8215046fc40d664110a0585074ad94d59611620a1882119c520f0810b0a29384290ae088a9a22282e1082154451041af3923e2882116d0f2a83084108abd286108211066fc53041811040c268710f591cd99f547451840b042bb10a2413241c48a81e88a23418257b54eb095e940745162082151e0827104f08d21f1c377bdf8ab7c44900f041b4a02341aff8aa636248ce383c108caa9698c40e994610106dd5745610640e18c21042b12a40480629755e158c2628a182c10ad609861e898616c82a3ea8a806c8652aa216f5484e490b8211cc55080c13144de6136c550f09fd9a61d745e30b104108ce09878e34021e12298cd28b8431858c50a394c8278a0c135a1c26b63dee682c106a5dcc1a8c2e282e10821963a50820d04efc261018910308209eb9d531a86ea4298e3e288215c4c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w27 : PLift (Valid 68501 74848) := extend w26 191
  0x12083c60503c110b38267462eedc03b0962b184108e2133234a6311e6898a2c4058215a477824083c110328d20b0c230809d64448120c19651f292202587b3c5f903a2898a286308410ec83322101bc1a9e607587d32c651c591c6a30b1050c1e0887c1db04c20648430224160a34604fb42a5611f3280820d7c51431842085703020481df0967ee5b6df16c334160836d0813d142f697863d2c4106ab184106e018c120226102622d36d9119943441c30582157b9270f461d14160854117f4446ce1486d205048640b3c20530c63431d52074d12186c15081c20414532aee099e015b42809238f461840b043296cf298bc61042209309d52ee0ac61c305a182c10a826c014e457c70c16083558c20855c13345c3cd1840b042a02a541cdfb02062d5e3ca421ec288d10588208553c707820dcda1055487d62b8396e683e103c108e078442032a62850c628582a0899282050441078281692aa0efacc985e22d892382e102c108cc2be10c208102524c57a5d14d9e80f8a0b0422a2258a638c21042a08df8480e1aac98b3218304c8dcef0ba270e0a630bf5484451042af5e4e1a8cb09821165a7bdd91d141708410a8427e1860c526d307584cd2c17862860b840b04329149a23b285630c2104324c1048277e1830497047ced8d461a20c20582154b902628a18c21043209f1a8d31c892809b36788211591c70c1608541d7f3040c13a4b386759828a962de48b238b10410eb1fa9e13041a095fa22087945ac653672e8c20d820d90b ⟨by decide +kernel⟩

end TriangularPrimeCheck

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn hu
  exact TriangularPrimeCheck.w27.down n (by omega) (by omega)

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
