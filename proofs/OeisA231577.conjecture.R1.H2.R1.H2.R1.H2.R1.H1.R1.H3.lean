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
(0x2eb4a01732f49655ad374bbe305d2bcdf488a96c3d229,0x0,0x0),
(0x1912e948d867a29b9512268368c05f7666c51b7b47451367cea3,0x4e771d8c0e1fa5aec52803a43b120d3c59436b6170504f4f8b,0xf711f4ebc4c4bd606f98b24f6d54d7b4700c4ee871a1d766f2c),
(0x35482fbacbdc398a9cc691d73ecefb30f4a04ffdf61aa57604a15,0x19aa3fc02e2e97188e7ec5d3887cc1eef3a3705af5cd68fefdbdf,0x2ad074c03987c371a5267e1bd367cbb00c458471170a1a007750e),
(0x3228f4eed9ea522b7d96ef4ba21d984562c3e64991ccd2e74a4ae4b,0x0,0x4da5a21e06b61716be253413245514c973f0efb985483c20a6db81),
(0x89be789be86a77a56de17b20b22f99c9757ef3c3d3176af6d02a270fb,0x0,0x7ca0a4f14dfcbe2973af49d0a0410e115843cb12f75afcc432fba29fa),
(0x3bf5d9a05dfbd8751304d7090b909845cd25c01a7b338eccad24cb43e67c5,0x0,0x1cf8ba9fc851a287a762e067c9e9b06fd909180da69d68619b2e3f9dd37f7),
(0x307ed2de948f023187f0606c01b2c6f7166eb0d9eca6a328bee774c5b66e93fa50ff,0x165fbb6e7bf35261ee561bc696993d6b574ed7c988bdb248f65d6eed65245a2a6a68,0x2fb61b82ae990f3af2012419ca1bc0085462b207c63f21bf84d4d5e67bb90f91c58f),
(0x12f18a5ef207dcdb5919e5aa30a9d5b884c87ab07d986b7c9ab2eec0af573dda4764df,0x94b040d15a3aa6840546c058d6fc141dd2f2848d8f9c1c0c87e9435e03622749891a6,0x6638e3c07e01eb9a9f4857d91bdd0fbba010117885927be3d4b951f82c2380d164014),
(0xa15190c579f3cafefccfd46940f7394df758e9779de1fe9d96fa237179f15c9032a1b6ceb22d6b,0x4b25773bdc346c3d97e1c9d679871709b4c1ebfeb71d57c9296dcba3940dd95bfeb98d962de9dd,0x73cc3c82805d59c6340f008cfcd5dfc68cd122a7ea480069a060bbdaee2582c0d4f398b380b8e9),
(0x13a0da3339dde17c6ffaa56c047283ae893623104ef5017c442abe4a42713546c41acd5393d7d1493459,0xb9612ce15038cb322af11d6d985619b9ea13b5ca341cb1076b6ba0268fc00b25d0cfc4081d56bd78090,0x580bf3e61dbf1bc272e99cf3e05f840de35990182785ce3ed456fd3b73e9f68bcb12dba408c1432db4a),
(0x1762b2afab97c50baa86f311ad5d7238d43c66af085dfe999f912b3e99bb87997a90c559ab92439488e30dd97,0x9946c7fe8483554d4e5df03606d9be9ba756a1872bc4204b2a5536451a9a7332b93f982e26f623236e14a609,0x108fcbd95807caa90d2e679a33f618773ce5b0c6b8d37907525e901409a4bedfcc7c1817b55dd92ae25aa8c4f),
(0x27e5a25933ff2d6ba72dbb3068852c9e74160c2f1d865c0c06c0fe857dba87e45a803f70055e9ddac0b0112f9f039,0x0,0x1144556b12599d5c89356ea69b628c733996a7fe26c2a69d5cc50548df25eeaa1c0034154e9a53cb1bc19e85c1f27),
(0x22060402b2278c6bde012fb1b822119ce05f0d43eddda45eedf542f75048b2d8d8f1f081816f07001ceb0397cdcf14fb,0x0,0x1d4aeee9e9137d3a066c2e02503fb06d3f5bd1f4d2bfec1396c9e42460947fab87278268f1701e7da44fb4baa87702ac),
(0xf514d186b82308936e174f3967e9a2db2537b9b4b1c8791b68938c5ba50a3ea79ff3da6f94f56adc31e167b4e3fb60b11a39b,0x0,0x5f64def3683736524bd7492e0a917c2f1df4ffd991ac9dce33ef3838349bba8406e2d83fce971528e2f3682b90b3f41a1b2d1),
(0x29928c7c9d9e50e0bc83e5fa988b54a9c82951963f856c7b7da1f2c8ce37b8457362efc4e955c22c54d4b253fb625d4ad7d19e84ade4a8fce0beeb,0xc6d06d3be7d23ef6f16cd14f8ccd69caafaf9bde7ae28ab485a6d937028bbe110575dbee7aabc5983d38725744749392c2e2e15c656a96f49a99a,0x5552445f6d9a1b75e3bf93537f4bd009f45168b3aab02f9927cf9514e7c1f088a6fff13b06b6ea72f951c3288e9bcd1ef59b33643c222ae5a732d),
(0x28eaee96496f0f27306f6df4634a10179a97d1d744f9ba7b2dd7d3c5f33c3d1d1ad2d76cb517dfdc7ce23f995213c2b0e54ffbc350accd799c93ddbb005a7,0x9f533b2bb1bb9f5c00cee3f170f14e33fd3e049019a6532c67338875e41c310edc27e9bca06eb91d6598d7795c0499a4a32c565da208f4091b21c6e83269,0x657490b8b8dbe9606bd212cf275041cf5c172466bbaed5e3b6d50c8d96d5cdd44fa150875c4af141af45dfcdff69e71e1d99cbd1fe4fb005231909ec3eed),
(0x98cc7956054ce7e7de2b110133d5dfabca4f279fb9b8b0c826cda5356d31e7459c4a206a41e916b826a80fb475b686760623f9c783ae1d029c47138797e6163e58047,0x25ef69b8faadc283678ae92f5b25b583c782927e11d0317098503ddb6e8f2586ec65d817d01eb3403f65ad575b386232d9b090204a41862309d48f8361cca1307587,0x4e0b65b28299d4b8f4e52244fde421f8aea4b2e97f70cf06accd6b86ff97ffe46ef01a7b34c16d1c85f1d303ca756ddaaf6eeaf9c513bc77af9aaf7eef373ab47c17a),
(0x4c663cab02a673f3ef15888099eaefd5e52793cfdcdc58641366d29ab698f3a2ce357443bc8cb8c5e6b0843bb5b76f045d36f69fca126837da02955c10b8996110783d,0x4829f180f328eedf7a977653d5562d206d8e36cc9031c6f29f33a4ab09ecae85c41a4e4dff408d85550c69d6fcd79d8cc2ddc097cef2313d55ecbcbd93d25a7b4c9b13,0x48a00791ae8d384a0d807c25bf096609e28a59a2b2cd5ad2203613cd5caae4fde4cae2c31e426034a84ae155eae9aad2e537ab74f20b414e45f2eae765a29f836f1d39),
(0x96694770ad37b4483eb264bd2f06882d1b25eb013ad1ce0506326ea0977d1fa885fa13a8a2b03dcc73f163b752141f4c73ceb6737c548628b13982ccc3f2f3bd1301bc8f,0x6f39cafdee71b40a66293a361c5506b5c7fd8644099888eeea1178ced861e58bf54c6850d8449cee45cb5e35128031c0569afe5f880842c4dd324bf5ac258024ead88b22,0x65b5fa715ecda144c5329d9796f1cd8cdede724e54f16962ce5839a394ebc3de9ce2fd5f45e4c965934f93fc16f60a740bf4a88a828c99a32d924de866ad16edbec8e978),
(0x1df3c784985f4736ce21c7375932ccb939955579da5bdc84e4743b9951405dbc15d46389faeb048eb0ff450aa0327066868150cda91c7a21afe74d90c7ac580a5f7d60b971ac90b,0x0,0x1449710ebb1e6d48db5e2c664748160d43e1834bae768cf34d87dad0c56aa85d502aaf61861858c60c307f8f4fbc187a5f87cb3daa3ea5c134806506f1e45f492b13e15b93e58c8),
(0xd093866e27cffb38748cd7f43cf4effe162d17a8f9c1902ca99e26c634fde8bbb1436ee6cc5863b0b394055afc9f98c32ffaa983dc642f9cfabfff6de754d4428f19ec2273939d64fd,0x58080b57d7d528ef10e309cf90c0a502954ee712e099a62295add62d3a02f8115554d56e6c353ef39d1894a93714b52925ae537445cd7f5d7d15f4a5fb8138f8ea72eca62ab705a14b,0x1041cd54bf1f9c739fb46e26d8a6f44f1509a86a0dbe294ca7bd6ed30df369fa429a73f8d0b49e1b709983798f6dd05fbeccedf1ac3bc3b121d90316f597d0a4ec42f3a97f93126752),
(0x599f63c3551b5df2421484caf2313f1f2d87602a9b512bf330e1f4a92ac51a00a62af9a72b534276cde2dbe2c745ec1123b341af2f968711d679ac035c64e56d5289766f1471be941a9f,0x26dd3d56596834f659e5c3e17e002ba0a0ca225f98a2cd72688ca1e0880300ef901a13f6be60e7d02738f4b618e7285b0b8fd47d4f5bdc2c7cd1788c18103c59c69fb9c5631c7e80694c,0xb8ac6c4c803e7579a9c8ea29dae2eb4b77f37e1a4589bcfaa3881af63904e5d7e381583dd17f2d6aadd5bd6867bf54c8f763c1da33d1c994e0cc10a5d71fa6a11acc8da933b7f365768),
(0x235a7bde818677a31c491011fe61a5225079b2d34e9c9912427c61feeb3b182dd98c5bd30d7b21dc461e23a7465bfc77b74fe73d9fb663dee751fdbf0bb7e5980a5226f6017045ad9a3b5661,0xadea21c9efa6883aa1c4295f5fbf29995ce2b409c740c0184d35a0b71fb7884fe3599a47a8eac4074699a5b637b83945e472d7be8ac61c48a66557ff19237aec2160e99e5318dfb53638a,0x161038fb9ce9d69b1b33bddabe15cf482c121bf44117fe793fbf264996ddf7e7da9ed853c59cabaf839048fee235ec34e9c03606d20c17cf1decced576ed29dd6e881751f6a1f4af575d9bf6),
(0x445f835b3a9d522c7ae8e6c7590614b9b1103bd2c19e51f3a1ece8a261c19c33cc50b03da6d2d0c7ec99ccaa2b7291e48015dad14c9d7154763ca9c033266b2991f17be4667ee21f24f8a0c32ada9c0c589,0x0,0x2ce7ff066f2bfbf6d738b52f80e3e14b411a8b949b20f1b5a7da0625842e4080da511ea27a2305c99d4c01436f321c51db7c7c9341b0029aaf4c8f7a12b752a88519929080c5f46b505e1164bb9086b1a7d),
(0xb7c0b1052d86ccd78a51ec37bf4057b30bdba0c668597c3ec32cb13466b853cb3518d9a5b05691194cd7e74a3f72d8a2e96b0fb57fa1ff68b6cd6ae72565775c963b22a3e368f164c609bbf326daf87cbe7b,0x30709419a4aa45d09929c8903cd3baa15650a3b1a71b407b3779b950ee6d346786caa1c8dc041c7a4782d3ee79ca029a71709e400d8098187e255daa48cc5b7fe86e01eb900b3b420a9d30faad91fd7ab4f,0x364c9bfe48d7ecb8e27fe9254d3dd37ce4b4ac925f04f30d963d08c3bf01aff3bf53506260b69830330afb1cfed770e9d3972f30dacd11df4cd2a89daafbb37974d4243f21cf15f0fc25de612b2d9b05d35),
(0x602edca8b5d48f38d266e1a52e1bade7b834f627da9ed708da2964c16dc47bdc5dcb01ecba4d4ff33e48c4a316391cd97693a3e8d6bcbe095027d5f573040e55dae32a90743fd7a8b5146e20ea3b908ab556cf,0x165bac508ec3a2390e0a1423c5aa0e2ff13fea960a6913ed66e21b7d373ef49081ed4509dc6002d73f98ac7fb9bd3f7c07812f68c89b551039a7208e20fe995522f8c39679437f609d11ee4733cdb6d65dd2bc,0xaff68717241e8105273668e206ec12fea90f5534f5190c4a133960cf74cce81ed94913e59bff30a05b29afae1e3b1586a9871c22b9dfc4e731f4514d6bf611cbf33ef4d2b7dabb9957538334162ffd6701709),
(0x7e11c457f07a9d7963899a759a5e1db3ef324677392a73516ff0da2c5d6b6148017107bf0443f39a38ef9895ae3ce22af92d803a69de3183dc451d1f691dcff08a6787a7649c2e607082cd33348ddbfc0a0396739647b9,0x5749b32e026c5a1a0dfcfac1cb33ec14a3aeeef5a2aa59e189a72413ff7c9913de9b87c8c594cf360315ee8f37e696bca9e55c0fa021d696403a46c4f21dd316150613a3d52dff7c03a6c5376ab087ade608e3081c5073,0x2d5132800ed021c608c5ffbe673891552a4fbb1e3f88595130f5160430605c323af830c56fa9f503f650a2aa187f3d3d0a0f897bc2c3cea1f773096e0fb2ea7ed9ad5dc57b1c45fdc8d15abc4942a99627d16177a0526b),
(0xd4bdfb5465cee9bcd7f834a6747ed21fa3a4d6e93077a2996ce6702adda53429826ebd125732ab1440145179b61716815b91e64c03fa5a4d0dfa22af485680c2ee5d98561a31aed24809fbd113d220dbe78b736d0271adb,0x0,0x54cd0e22fb6d73fd06a0f52c77e15d07f970fe67ebdc28ac8e9f60f5a99565c0eb6adfd01797c0282834ae1fa7d42a7842115dd52c65a75dd9e02fb514c396aa098e96d22e3a2d4253877d4b426745c7b7873b32f9572ad),
(0xd38c2a3b1c7c904cd881bfdac5375bd1962999f44141f69fb059e4e9a00696ae86c33de28cd5523e52f83444874a2638932426ca4b14d460cbe135ac7899f24c4b5617978f5ea051292640eb81d32e0da037044dd3f569758b,0x7cb8adc633ee3a7122d844252742a00df03827d2cc4d0cf8f17f58696da6bc532a4c7354ca7e07fe16602d49c6ec2fcddc008f44f95a0cdfca2b4091368b9d577aec3421ecb3ad8163ada93af2026038ae9a5891d4363b6d9a,0xafa6c0948cfbff9d0fd171089f38a2ea167a66929ff793b427af044e6487c835159de8293fa31e6f7eef63831f7333ad9a5f72169fc9ada5635c404a7c47e02b548bbfadce91d6481ff7234002d8da14fe817d503b7845f470),
(0xd292c28b92ac0ab1f8e8bf62c51bb97da621c1086ffac70b1e35cbee6f579cea0120fcd4272da8ff4cde030568469047c95a16cac19c3497ab8b83ebd1aec0b642561acd1690d6a566988de150f32e9da68f353f4273d81584eb8e7,0x34c7a32af60a688498793bcab1f52e8fd25dbbb9df718c9305c2cd1b33ce1f8404e62852f6676576062cbc134a6dd25b4c8367b8fb7dcdb44537a07063636de898ee901c4549a82fad6154879e30abe43de3ece2a348eac7599dab0,0xd95c6f15cd8077d0f609e52032653608feba88e8f6152eeecf10ca040f8498c371e1dcb1f955c3cf3d44b5484780c3a29d7036033f1809b8e93530a65dfa404343fa97c51fd43e04fe844950decf2e3d84e4ebc3e9da34d4d29246),
(0x8557e7299a14e995cafa82916f891a69ccdf87d873c8f162ce5558ef30899ee13e4eff99e7ff2df00a90e631c09409686e9b103d8e642c6f5fe8dae287b0eda8f850f19719d0d03f9975f3d0ec7ce221d153c0559e9091671b264b6f41f,0x5073f60333103606dc0007fde8d0875c93ab0107d5b3e03307fbe167145ecb22de7e5620ebda6a4f42cf0d9872605608fd3b44aba5c0f3da3c8dabd837bb0383172da202075b05ad017c013a1b94b55afde02ded0a0320854ffc4a57ba4,0x82841435a65df53f3b6cfab75edd6b0e8bd71b8f9caa1c8c2f40f2cc6500281f591ab4c710b17e0ddb1cf6223712f3ad91c92e8d39903b06b0b4736f432f369848ad96fd09c40fdf72b896bf22d655d3888c2f1fbe87c0e76a3660fe65f),
(0x185f326adaf166d52c8541cdfcf26f184b4884ffc267b7f95627e6710bbd8c84f21f0b52c831878b8e7249c685154b6c311484845143d35f689cdbb5d75e3631075165093eb357ded25489dc313188168c139776a544e9c75c815be1a2c7695efe5,0x8e0204915eb09ed7d653bebdd801f0fd17a7f6a19ae2fe6389f61709b7bb881c55e603c5fd2421c6d6106f609dcd9e31377451e4a640265f8ea92787ca864fa945621759842b46edd38cb71dff4c0acee75ad3c5d2fbaab3b8b43d73a39a9cfa3c,0x107b50daca19a92a0d6a15a62de5b870e63a8778111b0b8d6da1da2e45510c372f28a4db17c9a80e4f126e7550d70755c4897dc99ebf339f66d5711c0c78bcc0b2d9f99ed42874195bd77ad351d1a1b207171d7f203b9498ed2ce5e51e25f894b25),
(0x30be64d5b5e2cdaa590a839bf9e4de30969109ff84cf6ff2ac4fcce2177b1909e43e16a590630f171ce4938d0a2a96d85eada0f322df6c8bdbcd566c448f7e541c20fd02583e8e1d5014a313dee3ef8a59ff5008e9c972f386a196ad48f56f77b65,0x3e8eb384c0f554894fc1db905a2e01fcc772f72b5bfd728cb8c767a5b1080726c9f0d27e0b70b30ce3d7801ba9b0012e14d880164162f8151ec1500007856fc0739d2984a1ae859adc24e2b61d940c36731b7760ef2ab443ab4e2f568ac9305463,0x29d2b3c08915bf5e20893b42cbee0496e2dc31186598334221b6fd10ffaca6d231540cb3c249ac0603eef66b5f229ead19935c91319b6d35d7d3df632bdc175c2833dde723f4b011f8e20fcc78b21c2eadca6433cfc1a4effd9ae4e29655d393e50),
(0x8faea5887aa168d1a48b9f7358f2b44122ee7cbaab53e22bea694f62ab42e2ef27ee60db8fb9d88c1651511f578a9e91e5c64b73fda89140d9a9d35a2745784af485997165cb676bb2da26f2436a74976eeaa0d524c31111ed88ff12716e7e48eaeeb29c67f35,0x356a1c38a54caa41e7d334e4e0d0ffed0304aa7dcb84ce77c8dbb74d813a3941942b76eb13ab652af2b1d1b88af90ceafdf2bd1938056960b72d78717f8e3c4fe20f92461f673f3427317e37fa9e05c6edb7f0968aba09713abc66514ccfea50102286a63f292,0x43140a007506bbe5aee2b2d49da1644b535fd77c1ad03cdfb639de1f78554322162fb3e5dd811c7b1e54afa52f36bd0f6ece556cb9cf69a3c9a8324a9738993643e99e86c7954df70debe63cfc1e450a18f93fb6c7aca0d3bc5bbfbd660909802f66b81248d6c),
(0x306d14ba6794b69be83d2ed598528cd0940df0f9ca0e5d925d194e497948a30c2aad4f950008db03f6e5981f583930419c393d1e2a6d4f57535e9896b2582096e3cf5762344f2539c23915a72bbb6208a33016dd5755d3e5e34e3543f4251dfc9199de1438b4c13fd,0x1891b40cbb1e6c389b9430bbc0d9d4e5b4b23db0c4a4a8cf88febcbeb5f0a69a68d2c9eb34009ce318585fe372943b533bc071ac60d743a642b98a7c5b4456c9f1b85df6684ff8aedc016533a99d7833975f5d753915992de13f81d1c115f44835db8cbf1e107e31b,0x192c3f4e27f1ec5eb708b434ae0aed13f861e4f46de5ad4a94ed99f5c4ae09b50cf60e786ead7f6fdc5f69636e54be69965a4fca0ae46add8db69881638bb990b02e7056233a658e74aad4c8324bb23ab5aae7f7a58145f847c10261d088c73738028f2dbaa94733c),
(0x507c8c3f80400f31481210634956d3c27ad2dbcf696fb84d4f741b39e5f055de2cbe6510e93ab7e3aacec0c1b8a5acd04c22b230aefbb924998fabdd0a3f26966cdc11da4c59e6cc55ac72facadaebde599fb46a78e0fb34ddea9712457842fc1d66880e530aa53a01a5d,0x3fffcb658f70b8c8c171612c616e84e0ed27be23bab016311b7b647355289ca31451c8129e891d8b308f6e19c5026405dac032014c54001d5614e25b2cbed8d4a1791eab27594734ce27521644b5359ea40c3de412edacf4fec455e426a1ce7fe9b2e359d806c167721b3,0x480c95453cee83411712a1c526805c9f4f128662c31d58685944e57545893809aa23532807419d63459c2f343f465c1b75ab8f00d27953b313177f7883975f264d4757d38d155c447eb6f8e7fccb19608147d15284dc64110b7c7170f3d1935f9fdb8f25faa83f96529b8),
(0x4a14a295f26af5fbbbf5a05562608aa7e04c5390c76b740228413d8f2a4355089deebdc5b0aaab80ec168c2a4d937d2f38136f420f0f828836c0946c9284972e525207f1038a6f82c3074c0e48930204acb672e39f9ebcf3e7292e23cbab1e9e74e55d2da056d4235c0abba5,0xb9fdc42a92886eba2dc74ef7e44be1eb3a257054b6edacf173ca5358db170b706f9bdef8b78b0b8239a2524ea77d0ea519102c279b994a6bd67498a5b7dc3a6aa83d5b902d3740c4555b135aba9bbe7952afb0b74d899c8265f28efe44f04a8f2caba12fdfe556048bd3d34,0x1f6ba5c33b167ff71ed327e294c159de3abe0a894d39cbda2ad7f9f054ae8743cf5cbdf74addf2529ba30e984b34ddcb437a300f91718eaabe9e775a6abbd201176c7e94ab23c28846e6b5a86f14d06e1a8e24c4f2d1d240c6d08448f207ba699d158c25519421abd474a343),
(0x14ab32075471d4017fa9cf1027e93234e303a288b5e9a45feadc870aea6632aa054586deac95a92d0049da438e3adc7a9119baae8ff451fb82dd08d481808792d079018ae63ad8e09a9d339082c96b6389b265ea3e2e1cea0aeaac9af5fda2e940a30249a21171b45fd72b0e02d0022e368cd,0x2bd079c5caf5f66bb094593247d2e63d0e787bd82daf770fecc55fa56f952d578476d23c37d8ade10121807b7c7cf5c361d2b1cb43b16b5e3cbc925aa14c3c6e48d9f3c84ab33366395e9ca1169c53766c6ff7cc891d4016e812be1cddb580d8b7676a792cdd027def0103edcdf3ff27a2d8,0x11b052694e29c68405dba6cba5d2fcc964c7c03325d3741b326223e30b8ce68e9b33e2999691a3b58d52ad38ae1876913cd2909369a4e83a0d763bb0b3f7c7da55bcdf49fee33ed05dd268d163075014e33d28de9f6e2fde03c31b7716331dd8a57c8a065b9ed88bd275473b1d64a67d1c040),
(0x4986a7b274ad8450cbd3833586262ee70490e27d2976b389e9557a11fbeac95b744c3ea159fc4e87327e7845e1329269b07401e8b25f3f73019d38be1997fa1f4db8d958e45e2e60a2430e9404a9e2eb15c8a962a02d9af0a140070713b1857e5f2af3b9854d9ad3e1c6282008d227874d99eaa9c3,0xecc40b11f245503576c7b6843934d6bd1bd05529615a447180ce58fc766d62fd95f50ac5e4f7aeb50148c71cd721bf4598fd0a04574174c83e287add684758887695ab9937a1e219b2a78e972766df9fabed736e1e125e2d6f5a23e1e3adec8453d87c155046ecb3d60bb423e33a1d6de72b2b52f,0x1018a27571a43e7c3747983bba1b0af5698d9e0b4035ebffcc3cfbdd9e29fae1117b2f049f86c999d28776311ee35035f9777fa4c41526410b43a385a12f29de68480989eb3442b8a1db4c8672c016b7f0567d02d6b9983274e2d5bf5c097cf3676d4b156107def54c1da283bef40606dbabdef1a9),
(0x9202c745027413a1f2c427af6a46136403b137c54d3718c8febd1e4976a45f9cfd12e8dfab126a71bae5e617c514cd80a1c85f4a7937e5a002549784d08950e8312df8d6161e0cbdfad907451f4b8b733342ecb5c34ca5ff275b51cb09f77794de03c4cd9e3af97f3f17ff7fbbe869eb16cdce9fa23a41,0x233777f23469d630b877e174708b83d3d8abd3b9d5cf61f9ba1703ed27ac209f8ed23031964bd2570600e7a4da941981e2a3dbd16edd5a5db9ba7bf9569aceeb24d13b3f288adb15aa12fd1e0d2561ee5eae15463624e8c99b35ff798b16f5025424fa2c66df657ed355ef31ffa2c7864241b29de2832c,0x60c000c8b815bad0a61801c32d76f148b73e2d26e9af2ba02cd2ffff96509a7e843fd546f53c96c4f074ab582545c48e693ab3a7606aa4b47f4c8901c6609eb09b442b54a2b67d97368d2e5d61a2ab3b3b9abb997dd9d75eecc540dca9ddb7bf913d69c789c98d6ace229df9dfd19d0348e83e8beaf287),
(0x566104082db8b0cdd095067cbc9a4b106cd5af1ef943326a07409c4b049fb3bee8f0f7f3730dd5e7fe69e9e82ba3e3a76325a08c98387f189224f07fb0416dc5bea337e2d4c88136d1c31073d05e7efffb3994c29d214aed5facdcaad621a7eaa8943a634684a897c14b6c474cd3b57d2ee91e6ab7ab197863d,0x3c77a23341bac514d76b745d62f3f29d5ff7197abf0fe75f967c0ae2bc05c88189fb8b7c38c0050be30c6af2aacb75a72e97b3db15fb0f498e1eda83c7006c2db62d691399e42829dda58ebb415ce77ed92bd07ccb84c91057aad0c655c0aea643cb0d79ea8c7f8e0c0d98bf61457abf2113f660544d5552863,0x3b120a0ed57cf9834617c65eff4692fb314c5da7f4f0201355462c337802edc1d70de03601136b897ef03a96d9c4b5f50bb6e8da06921c0201f89c3542002a2ee67be9f311eab88d7da93f4a6384df7ffbc6ade5c726acbed383b846d31623f58be8f7799c0d2cdff6cc21b0b5724a64255cf902140f21dfe2f),
(0x28794a2aa3281999ba2043dd7aab3026592d9fc04ad37379b92644c7c7011823074b8a925d8c34045605ff533c11fb424d2c135e4e2217f08d98b57d09b26e23c1320cd068c0bc8b477c800a6504d6300a197eb4d43d639cef9537d31bd6093dc0e32548d0df97ece777c86f4c1e2a5ca2cb8be51716f7f335ebf02c19,0x39e70a52a587b61754c29fd4d42fd2cdfc5c4b85cbd0a642207f056f29605306c94bd5b821e61504500b186c13715650ce12bed9d70e9d362f37792aa0267d2118206b1921818a1f5a80b517dde6adb9495e9f47099d05ee03cf3406ec9ae207e2850af8bfafc3b56193c72ff626f15c2afa5cda081dadf9a4ac03f21,0x1d865b52942e194d212af47e4e5268b8c1bfbaea1e92129c729265540c08729bef835aa3c8b31b2e41da63ff1fcff7cccd4442646e7f25b0e5ae8bb729791aa052c3fb4acb949451ae7ebde2272ee84b77584cd303e5ad5a8d84bd4c662615ea06798563c6a95bd569f9634e9cd3ee4dda8f55a3ab704a661a5c0c7b70),
(0x1923029b81109288a4922e491b6d772256c6f5c1cf679f475858e457f1b17cbbb2cf6e102dc66be132e4742372672448bbbf08b6ab01a8484a9430ff7027194ac9c63c51471442e2a558719f31be7aecbf3b7a4ecbb985efc3397ae29dc95049fbcf0cf53feee33a4455c3fd45bcbb9184f6f1afbf9d2527f0c9b451ddb37ce219,0xa445deddcec4188f9cbdf99f6e29f2447edd6ff999fae1b6a1c60009000711de674c57f00451978dcc1c7f91c4c74df1b33bc46a037b70c02598e0a0708f3f73c9382238da9c0a38f332521383ace7e214d61ef6b1fa137b7163fa37dac6f67043ee26788023076d12e4e7942dc016716136f44293f882e06aa2f0a7aff971be9,0x9e7878b38cb60b583c6d44957231ab141096fb5a269e58d58dc0e6930e8d7f0915beb3cb89a3a09a5075992ac57b27a8fc0841627269a63025c6ad958603129af0cb74208ed9b8505f5f15e73fb7a5fc57c99d0d31b2b504e663c455b985c9721487233c958c7715eb4636cd9d9e6af9f624796fc83f6fed8db94b4de5ec31e66),
(0x46c9779e7dc9758a6463b8f0778937fad73b7abf77eb788a2782998e493c177849a7c3dbf70bf23995f3582ef73184ed8397140f7a1aa38f8de707e8412a56e93c30379932617e3a86eca3e5322599989bf8ea920c5d3e3fd17bf81a903e20be6a72df692b3931ddf1a002024bc101971d63f0888ac2594a3008a6602d3603601b1cfd7,0x23fbb1955bb7f7f58654fde17b7178758d465ef658bb8cf92412f4f82afd6a25ccabb70562e81ae68c9f92eb0dc7d7ac04e1382afc56ffd4f6d36904780f0226dbdc964d86b5fc0e486440b92b67239b118cc3e658b35193df533f1440b5b7b94f645ee491b74fc78f4a3bbc60c1da2528ea41897ea8a11594422fa4cfb46f90dfe0fdb,0x5c313c7ed8f019fc0dc0ead2deda9afb7a1e0a7beff115442a89edc28bb8e2d596d32d24c8b1af9d33360dce6f039f0316ff42be57a93952180e968794246a000c70efd47b85ec70d2c66b7679d0776932316d4fcf51f05715ea7c086b982d00896bf7b24c256679b58c409c74cde4d0d4d6d1675ec386e50529cde5a570946b560961),
(0x187828cd3a8162cfc901b6591cea56be658cd80dd5c36eec5abc9a58128cf394c1b04ccb285e9df072578365f9b3a1de51c3cef44f11137927a5bace16677bee87beb8a369a0ba8c0ee4d124f740cac98e96aee201a1ac3399921b8057d278e489f73ed41ba9b771085e4debe5b200dd07a7af25976786beba97fdf3afd00d39cf3cfa4286a90b9db,0x0,0x15cfa5e408f37a1dc3878cefcf13744fa9a4700894b9e268e24d22ab29ec3c32318d3113d74016d5c1bfd854e6c4c8f101abaf0af77367db81c5a0ca058df483fb272e1def55f66de06608e5247abf9788575ff4ced8d01a57bd4b79e6a43e60101da058469df2a29b85628f2ac80e322403a008f330ccd17c3c90329202840b7836d6d07878b6fa5),
(0xe8e9be5f7aa3114b508b0c70b9fb912ccd1c6185b077fe1440aeba21d293278a32a2def6c4829dda745e7ff8e88c9700e8c89027f799ca1b7822c1dd27c184e6b698a3fd71d8a16422ef80619c3f60a32d47a8040657e74d7e93ed0c3bcfc4026425c749b7dd00ac32c51d52e0318dcacba07cbba0dc8562c6ba4dd252bfd582e44fb6430133ef5b4209,0xad30c72bc05f865a6b5dafc2443132de692e878b1ef9fd893f44e790c0971e972fcb7b589279cf1477c894c5e4df39c92206620d60dd0f9f941164e131d686e065742c423802ed777dfefb3de07e4cdecbdfceed3109e8794415c670ea591ce695d09cba252538f07491984c12848ec23b5a77c5f632e3edbad15bc378653c890a297b62d1606b7f7fed,0xe0656d1cb18389faf667b02bbe71b0efbc58a79b6abd08ec22919e90427b5b70a5d1f6d4748f38e19444198dc62914d322d248d8ae7a2a78bae4d31ce79b8b0e58a003ba774fb6a0647d13df6bc2ac04583e93ffbc3ecbe3faed1e10d756e42852534d9857a72f6a27ab9bdfa73f96bf5e9dac2ebfff3025477f8db353cc692ea6d3ff02ef93fc64f8),
(0x197990d27169d5e43ccf355c545783e0e66f1aaa9f4d1fca37131c5bb30818531d89d062fd7e4943e4ba55ff396f60841975efc45f14d21b0123cd3430592a893bf8b1efb875339e00bfadd803e825358155010d420607f99592e3d134c064587f136f14a95c75485a4037e96e8d904bdf0e2a663c58d692719695ca9425386af5a7b4192f92043ed4457b9,0x3381f101b4bc2f6d6ebdb548904ad829b1cc52f1c3b00329b43d20bfb31161ca0706b5f57cf8ac709ef9eab12e681049ac54f8970f51953c3008e6d3b19a4aed811743f3f987635036cfa8232a15baee3bbf3807799fdd87d3d54ab6abb6411d0f3aa74ecc880d9c0ff54d047999d04363a643145820bbc929bc8502c5b1f954b6cb8df899c9b2730c61ed,0x2c63a4602701464bcc71eeb68cf5425b34dcb467a4a2db89ce51630f226f43bcc4af1892de508ba4c78af26d976ce39ae7a2c4aaad501d04baf4b5431b4d07a38155d207a99dae94bf9da8631a430ea2d5b45dcf14a23f28662fbfd4aae6332aad7ce29f46da63c5eb0fdb8f504c681f93e8fca52b114a3a27098bbd7ae66aa1602e90d1270c09fea896fa),
(0x26d6a93e066e75db5e817bff4a8a088c41f0c52cbeac2a0660253fcd019bc86dbf599ad6db2ea79ce557e19a034580aa857d20d26761932eb1a5e01a9ff200ec879170ef543d9a0db14f228b8e58c03551bb4d6f6db353abab8f6cf04f835f5e766877ef0ff7a84731d1c59af7a4a0046d0e92d6b7cf4903bd6dd94f5f10bebde27c9a4a67f6581a18f178457e3,0x1f1b89c3978be2d8205d449817ce6ab05c70dc153262a88eae33e0d306a1e3da3359d2a88c5016e68aebb05de01b28e2329e2ac4fb17b8117938476f2394b8505170ed936a55d87ea6bd3a3ef6966ca04b20e9008d8ad029672ffd8aea6d734698f28dcb005d7ca2d439fa0ba59bcf3b8ad5fd57bc1e2c824a41dd21fa6d31e8c24a2bdbd6c3e9c40b2d32ac193,0xa90d98adebbbbf984b146387470cfd41f01db825a9ebf690f3209dbe31a12100b89350ab6dc7c7549c3fa20314ff93206dfe14e1765acbbf112c1ef16db0d42df7ad4932e5d04b97c06adf149a7cf238688d41e917d9020683dee1f3841bc09c9ede146c4515ebd099dc55b5f7e6171fa9fb64b4d24f2457e33a6909c3c4baae9e2e156ec54eeaced3c4106266),
(0x109dbda2e10fa43dba11388d1747649b88b50d30280fa47cf6d480486493c4b6b579c45c5413fffadf6e0777ae8e17173e7d30db117bbdbffb6452f2d21d3f0c799c48a181bb9c014addbe43ef5fc8c68ae4bf5d8e8792f84452bf31726bce351476b22b3adeb47c1356028f28cd205f34560e7fad57a45eb40c5c88b1969fcb2b0bc60fddffbfd59fb937a318d201c2901bf,0xd60313e379e424535a3669cd7bc34b2977c1ce5817e75d5ae7b7c07bc84fac5eda86ab284e01f342a4bfd3332ce6a71ba6a7e2c31ed2b29b252b8d40e6b3d5f48d6cfe771751ea8c74bca6af5488ee2654b4f8b6f340f269d6b8539ee23b61af9916b5eb449c66d246e834870ec561f53b372c1fdd51d02df8df1b79c7673433d1cd9ebbb1c81e4d11bc294afd69eec06c12,0x44f2d836badda9c361080a5c52e3e90aae82a33987fa52fe74b9539a680f193c0b1ee610e8ee300e5561accaaf71994957bd7d36174e6957a8d20aaf5121f8570d823c176f6b89a0129c68ac12257249da162f80bcaadf47a8d9f7f03b2459141a67c7ab245d2967f259d07086afc9e3197d5097c86ff22a18ece69627db7aa75d752cf6cbf860e24617c32b880b5dc9457d),
(0x2528f46ff9381dfaf754b12b30366e54010b7e1d5927738863751d5f65c5a325e6faf00dc71bb630889a2dfd3c43ce4dc084b3397b2a6e4b0ef1cdacffbaddd7231b6d4208849393b7f0cf75c58d7b1334e449d37dd265581e5c7369a51f423b09e461b43db7255bac7522e4728c2f1c753e739bc1c2146ebc97f5176ba27c6a365c0544fb181d0aa4aab108acf17d46e7bde931b,0x0,0x12af2140f82c0b9be91de9348b8650d20b4bbb252996ace7c6f0a4ec0e669245b48a88f98c9895deaa468e63740ac81686894572669a67e2a65d86ec47ec4bbbd19aea311fe914aa5e52e288e439752490a0dc89355d605f4fdc1932ab8906b9f160ad440ed50a7785db7edb1638b4790bee28296594abcc13b1d788ce1e21fad89a93e1af3f2b6299af5f4fac05a7c6edb53a19e),
(0x435a3b0af3b5b656e049811e4762a7f841e4d495319781673444453ce87637b4b2a6d318f8e23a37f797735afd3ae5ececf084d82f3ce7e80b1644c98f82b215efa1b607af704b7bbd647b922dd6d9550a3a9528bb2e6d3e4ea0b3ac0df1afe004d00ba1dfd2d14cbb08822554180949d38bfe903206d6baed88094110a1d7a178bb4da022e987d447945efbdf9cf1d476de158a6f,0x346ff25b07e37a7c8e0e29928165c0203ddeff1d6e94e98d3b76b3869e9d4a77cad29f73a9fa7715cda1b25e39840b1536969c5cdb69557fe7e449fb45394402d899459bbda3a545609c483d454b8adb20b5d2e67dac8fd5acfa0759aae9669f2e352e234df8f2bec22b92de7581ef634f1a9cd10445b4b2ada52dac11bb5e790cb92e679577c159c13300eadc1aa8148b6f41081e,0x2d47a7dd28ca47e719afab7f68f098bc51a30251c3b33b34ca96bdf46afbd51c0d4aecfea65021c4a67afb3056c11923eba005c0544153d89a0e35ef120b440b787555aebb3de6bf69b3992242233d05841d3f3aab5756180401d6b27ada780656d698a2810377da3836d79e27d252cad85e8950cfb6f0b86fb9b805f9ecf3349ccf92899b66545a10123260430b96c2e7759d8338),
(0x63df721728e30020cda1c4bff95dbdb7115b40dd192ef2ce7c4df82c6daaccb1304d9d5bea8d6af0cda19dd9e109f43161159457a65753f7fa6131c902ff5ea124b35a492044df90fce619f2e6605df873d25da51a82cafa04875169498390778633c02f19f5a7197d3d3267c8b65d2d5fe14e1a5ad041c3939b169518a93dff2cded1b53981b00e264a3796c37210134302a200c3697c1,0x5f5fc9cda4640e3b954ff68d82986dc2bdd61c68df1adc7c478c73d4df1e79491ba2e2ce920d3b6a927cbf8d82ef1c26d181de76532733721cad5aec070339c40fda40a2cc7e305c7a7b930f8dd6284c3bced70299450c5bd44f757b0f55cc410f328711fecd2ea367a920623c524d93d4a7328be9d6a38b3b3a1c44a4cf5204e96c931ce2d26f556f63676a9a366672256bd2bd5f1ac0d,0x1342e9b3b269057d64e1640d5fd6a246356e40459b9ca3f287036e09af111d62c892f3e8ff3199a684e89f6b1ff290d6474a2f4172ab7ea0c7c3c7b9a45c885b43ade61480b0be7d5650cfbab800c550ad5d44323eb7db602899bf1a1158482f72a898630b760a7c0465c472546771a21ce98f261155e3c1460a7ad4252825332deb04c48c6e5c0f5eb7376824acc5b8b1a8f8c8bc4b8e7),
(0x15291a2647d98ab0985f85504315f671586f9eab8697f555654174be3b88a98400032943f453f1571a928b12640d3d0a58cfdc6caef70829e6632431adc23180634d90442afd111c16881150ed1b8bb8faa0e00840838219d2fa0d1b89183e84a009bf23fd028345e71fdc3935ff85373111e2d08da6c3395b70cca5591f1b5440097693476617a77873fd46eac0bb921fac194c5732411a85a5aa5,0x318fd4cfde9ebfbad4364744fc1def2f125c1126eed6d42e61f2e58a45a8bccab9b93cd7aa3a42ad844ef37802a6755611c1ca53c1359b5f1c60a57d5bfcbc0a1e25ac7d2772e71526b1c56c5dd9070af7a0a67b05f89d6aee861688768e480cf731f1edd0dd6715741511a270b6755d041d142dd911cf0c9d7771dd6ad0f60498630b4056203b549d7912440eafdf0db9c39752656f7a5a27b6c,0x11873dc83c105928ba90ee0c7a5cee730092ba48b40be8163486fa7d7b5f03321771a41bcf8c396ece1f4f4251a61291658ec592425348cb0c5142b9b5051dc2d9720e8c05120e801b03bffd1d354f42ef6415a637b0f7b0ef510e8c7be9f1d025e31e2086e46c7e45627dc4f413ce487d1b7f32b48958c18b50ed35220b4f3d7736b1b62844a05c4a43488aae739b8cfa818ad6a666285fccdf6a5),
(0x1faf1af77174ea798b26864cbd72d29096baa14433f767876d2c921d168410517544bbb98fc5f04cbbf98bdbf96f12758e1abbbb7bba42693cc65221a27bd4be8cb01313119e0bae5e7c9c6d7c0658e8bd4b4b928ebb035827ee8fdb808bbfd6741dd2484cdb3f781a464d50ec1c28d9595bfc8cdf195c24445e4bf78789f3020e8e13c114f4846e65be75ed84dc4431b2f268ca36e17868f76d4e55f5,0x0,0x10eb9736a4d23b78e228689f5b7f51e4d32867b04e75a9681d769e515ae34422b3d290479729a7223fb140dae6b3826daeb5ad3ed771d28e346825c64bd277a09cf2a182d677eb90a260259d5c8171dbf16c619187fc31622b3409ffa508f95267efb35d185359f2dc590af69b569d9b2b66be73a3e62c106b15729dbf1b9f69d550a8084a0500cc0f27369ca6085da955f84e0d575585c4503653d0b3),
(0x5f0d50e6545ebf6ca17392e6385877b1c42fe3cc9be636964785b657438c30f45fce332caf51d0e633eca393ec4d3760aa503332732ec73bb652f664e7737e3ba610393934da230b1b75d54874131023ccce0b5aa3266e68ee2014dd04bdd5a95266a0c2033dd99f45afa767164d4c3cb5dc293c7009be39c36234fb0bb111c6e121181589701d769e72b4315a1f10aab6cac3fba5db2b77c5084915a3,0x105538ed0805a458c76e357e6d678ae7a2dec86cac1ff3a185e24ea65fc03d42c7343b15eb13418df3bece12e4fcff8aa5d70780e80fd1e795d5cc0c1dabb45e8b16567b8096967366de14363f6b2039ef3aa42f1446428134335ef9672856663b6dc783c15c5853b3c61047bc49cb76c409c5cb1b1eb6171bbe78da15c4b7339c7efa9040530ed41dc8eab05e93075f2ffd5c311228f33b44c2601da2,0xd74383a67670df21de234b09fc148d965c026963745b5ed05b6414736c7b02ffd188e9eea1c1677d08e9db68ccf3ff7ee97fc25b421f57d82b535ba4d1ba8e44311ba212877ae37fcbdcdb876a2bde308e2817cdcc6c11bc33c583377515c888bfe44ff3988f52f9400942aed732a1a4f0fb2a1fa0a4bc57d3a672b657e67187e7b72607052b47c7b032976abf3cc203af1d9de9a4bc52400d0512fe0),
(0x2228c912c6520ccb0a0588cabc3fcb03e28135dd8806bb9e01b40d875c466197d26e1a640f016712baa90ac928ebbfe6bd34d2662164cf997585d08c432d815d6fadd4908efe6497fdde58a609b6d936f26356cae1ccfc8242e4bce871d7cd79bd2ca5c402ac239ec748d093a09d146862de9deca68089c4f2d97f4050e543d60e12fa8e69ad40e4c4ec8bb6a489303e164c9ae7d3975f2b194013b7b8cb,0x19edb20c1629c580a08558d8269d1f7ce815ebd53741b3efe2358643ea879b933cd167f1e1292f8f399b122153952acb0f9790adfd6e7d8b9a4bc8d45c43c3d65c211cf048d42245e8f0f32692a9008b3ab40443354f301606a5e34afca69f22651634ce0347f3d4a510c743858203637a126e29636569d823f9b547821992302674297c3e2d5418155a55d387bd585d53c92f73bc13f8cfc15ca9458c1a,0x1be3d0c8c875fbbde101109bb9a090d0dfb628203c2f8332598a9b8a9c00d43d08bbed394d76eb6e6c87d00e007fbb64d8aaab78730719d11a5ccb5d63e84a9dd2c92d886f6c871b8f567fccced2927e16b840ff586ae27b3a0c522fa9fbb8e5432b6bdbeb0ff387a1f26825927818d061e592dfef2645877eefb99f5258a53ff3375c9ad0dfedaea7cd72cdc4fce7b513c036d4ffacf122b43082f1bc54),
(0x6ebe3b8716e466ab8a985b2e4a75cc79b324a712170adbe54b43aa50123dc84a845ba51cdcc9ab19af17211090e2f25ddaec2c0ecc48e42b6109f74f899599c25b9c0bfd3b24693ce42f036321c44288acec775612a856160c8afd7a2b52a5e406f5e169a89fb58f973f9d387174a9266ff4ab6f9f877adbe54385e417bc7d465e63dc7be8ef61e779f3acf4f0c7dcf7033cfcb02a8cf43fb632b9e9b475ac1d,0x426972ca6ed38b3040728f5614061d022ba83f713755025e023ffe0514915dd0df013d186731946f64880f95b07db0504b9a2608cfbbd1705d94d3d8a6f0484fd5d75482b3fb9e252423a2583d3e5c3ca789914c36ff6a9640fe05d432ecdeeabf61c8a63a70ffab38afa125cdef529e2045bac78913e2e4268037344f03ca3f5dd8c083849b89f1e388fb4cc97c6ce6ba390554ec4ac1d649341e7589288918,0x3f088a928f9d048e493662e27ebf171894106b4728054e3f4714cec89f57461f12a213202b6fb3c35853014d7b796b5c761466ae2ca6d835449f6b796016d678cd285a415f8daf9436f9c60414d03ae1f627c3257813e8118fcbaad22bec28ceb5fd364937aca012a5f184cbb84dbd9ab31e99c6f6cc2ee5886b7a78f168b59617b5d539a558ade6ace71407071e08438ac52ac673c753010e62f7424233bf7d),
(0x142479b3c219eaec936556159b6b0d00e2a55aa33a50e99ee4807eaa30515cbe0db2eb380fe86e2edbe8a4f3935a4735322194c37108020023d6600b677645c769c991ee3f11cf642340cd0db7d44259fce9a05e58f2488d145b3021d0fc3dec065368094b8e7c3bed5ac3df3b02aac5816d281030b398f8f9c30ccd691553619e644f3afa417c76147d8253d37ca9ff714b35b88af6558749e3aa4478e92675f2b,0xcf9e9cf5970db27fa3d418ba1541ec7bb96485253df93c1efc72eef20cabe4c9a2af8defb2f3a6f5217b4dd9c9e97de84a28af54fb654dd593125489319199e4babb4a9554b5afcfb3b9f5ab52c02804f9d489754e7766ce664101358714d6d87c92207eb693ec07126492a6816fedff602db12f30e08d0955eb0c12df60e8806cc9dcb66e9c0ba6866aa8a896d30823ed76eeb5c86c94719ecf3b08cdab28a9cb,0xab1296085aa1e5b7d098b152da461827a7854ab0c812d5e4b6aefafa655ca6bc2d9ee9c664905187d6cf6148ef766263960f3ae0b5d2068372a3e9143d0cf0fb015c00894625960af6f5e04ce32bbbc9118c522c29656cfa735273981ac96534d9d026d734a6d6bceb8445cf2b1d5590be289782cb3b4b5936c90c0a97d8a09369be00dd7874a849a82c1444b6148c21bf5d73e8fccbedb42712f94199828f48ff),
(0x174a2cb7d86df7a18a6d2b88fbb3c709060f30ccbb6d8e1fb8349274c7de133bbfd6dff8d264bf662e44feb9a260625581f6d401fab14250296fdf0d2fa0c0ae925110bb78ec97cbc8c2ed17dc8d6cb80c8faff6bfefa7fc224f3bb47ee215571a9eb6236d44ad82051b3998c00d5bdc99a4d9bfe8583d3af78976b05d10ce9ceb902d7d0aed014b4ae1db76b490301f4ab0e42fa3ebc8279cdbe7ef16360c1c66e31,0x148fab6976b228e7e53311ec9a9d48170ec78352a081dc3ece1407ff4ec7088e77bdea69acfa43f68c209899303a5d3508dfb5e493ba7940d80644ae562545870ee9bc1d89dd0e7b4f08937f01bd0518b5780bac4f9f9fc4609b7deb73104d44e963c5061e127f228931dc39518566c92f13620d69e57459ebf16deb8d092797fa14e7545bf6d03d6ff2cf7e298cbd87701fe3faa90d4c780d74d575eeee24dc46599,0x1362e8e2087bea95a16adbdc45f7bab888a75423a6e63c7a48537c7cd56eb5256bdfadea5abf360168cdc0268130d2857ebe2d095b32469850993f6f8655937f099ffeee4f77376bd9840a27cc0c6410deff2355cefb023ab16314e2148b716d1645bd78d83957eb4c662c8fdf9c278ae4c4efdfb3173d7ac834d35b0a6f0abf5642b43ed57b35631caa819968ad7fdceef86c48573caf190f24e0301bea9ca60ac32),
(0x9cf673a979b001b0c2c30a2c50fcfb251cca58cf8e1eb69e5ea2b01cf514fc77eb45d5b11f55e6c2534e170c700cbe3a70cad78ee6e2adffe9846ab10a41d31789344058bb55e879f6a7578f94f953fbd90895d503d2549115c8fc3246dfe076d50d5f14a2b3e48360f145d378ab96d45d700f2ef2c8489fcc96258dda8dc718144412e901617f82aad1018e59aebaf04b66d59debd306560dc1cf27f0cb069e6b84dbd8d,0x32f2c4465bed30094a14e6166ef2516069d20994df6284690f80123742d59a7317791c9f821297cdf30d41de2ef267367b22fbd3cbf24733f4c6f7756015f08419ef5c42c4ef0971685b97169f68edcd7c6c3fd6c6f70ec0e066600eebd64dabb6c600aface5552401d8796f48f0632f1c574dc505a9ba3a3e615dfc951d25774cc7ca8ef3fe555dfd8e9bdd91de93e2996bfd8ffc7793edabf495a203379b7128f405c56,0x6790eda5146918c26432fcd7382b96bfd0cb2434ba5972ca73b52355b2774074a078c50be1637bd1e7813676e3e101d5baa67aa4cfdeb548476ce017d57ab99a8450b95ecc9df10680690c74a9a5847b82b237ec966d9d8cfe76489ff6382360420ed566597414008264593d63b89bea4ab95e3ce7abff8ef7c4164c1174c5dee7db8b715a72beb00418247237cf0ce435c93ecfbe75c9a591ef300f176e1521e4033a3b5),
(0x4dd291776da6244a74f5230b993189bc71a9e6aae0ebc3c39d1a032c400702b5935db0bb8f2f6e010231d4e3940ab0d48e76261fcca70796e5dcb5100bfad2de4293006fd5151fa2f0916f642590c85ce601cdacf47464f91d7718359a7c45fd0df6372da9c908e610ccbede8f5b7e8195b9a36067f47f216b4893713ffe7090ebbd7cd7cde79f8931d62f7b2734bacd5996b8f24a9f980d712019545beedeffc90644267c4a5577b8b,0xbc355c0b5212253b964a05a7a490fe7b8bf0b0bd47ed398ffe972e1e15b822385f6c8f31eea9d87b78493fba77999f3a5658b99046ea6484867bb0438dfd0aafc87f21c1fec681f648a3b454a69ac9987c0daa4d6374064d788d8b0ad4f9c32d8467ea061e67c8d1dad9c40a874123bf8f31384401f089d619727f702fac372f843de0ecc1251288c065379998c71632522ace3c6038e1e810d67ccbb23fa516c686450ff853d9be06,0x19eaf5ec5eee9ca023fd2df65a291bb4f873f359fbeb0708f9e8c14ebab42c376baeeeea86f144a8c062f5c5ad04533d24fe6d8ffa96dea2e363cd58bcf39497a9b7d7ef1ab4bcfb2be312006b236790311b26ab44fb0d7f6747f6949e568f01f28700ccb2b2c0d71dcf4cae44414e11b1ee3759bfe9581006eab603038a506440839a6a66926b678c4568c28f641b75301931586700d4327fbfe244cb05db605f4fa649e8089935a60),
(0x48bb0a72dd39856a95ce190096eb8bf95d3a08d332b456b490928f771ad68d4831f94f6b4991138e714d1235b01afdc2a623eb21380319d7c65284373f32299237b7e22883e3fdd10753eb5a581b8f40d1f52f77e36d8445492d488f03a509749b3ba2c5cac54293380f4f9d9a914834268760f4e5d020b1b284cb71335013f11fd238b681abeafdbb69f7be28352b5a2d6892b3245421721cea98f8c7c3c78206da5c26b74a95aa822345,0x259b3d6732efc4af9645a577a3ad3a8da7102e7850187d26da3b7f6cd22725970e4731fba97960e0b3f7e339bcb9199330298ab2ef080a2d47cb987df306d35bc663d6993fde34e7a35412bf82db1aa335d22b6dde4f6cc8b79ceffee535d8171140c45f95cad20fc0f221905cd6c4f94bdcde65048c7893bf59d098705e5b0c320c383bc952f8d0b2c97307f051b5e4edf00561e4178056c3b2a9cbbbd41a56b4df8d714da8dcbebdd2de,0x10be562b669817622ac6a436272e96c369f2cb8d70ceae9e72e1e0551ee233ed99b96593bbf388d186cadd4c13cf8ebd9dd807259f7a0c6584e342b43a8fea56107b9576aaf9de42e7c81914912f535685c854da7c57c5b212b9e2c778533efdfb9db6e29fb6abfcca31305d76ac4a0c99e06cef451e1e453ec0d4a524635fd3bff540a623504c2d295abca72db1d14b927332e8e482c3228b7dd04c2fe9373ed8f316a8534c94ec2e02d3),
(0xc2e409fc41b652f657169d0d6d48c28a966ce3168d780f2ff5bfe8149a1f9fe26f2044ad178832f142f0f36df2cadd90427152beda2f48336ad70c37a9f486b6e5d39a320c85d219aaa4a271ed452e6e03b3a31fdfa0f4811659d4ec2830dafc4f0891f410676f7b94e904a7df78ab411d020891a3a95bcf9c37ead905c58263e2e0dc1257f9c120b8f40ddd93e7c77049d67823e9add6df415224424f31ac90524638a7a05179e2cf9fb63b617,0x39519aa0a9d091a730e3bc080053bf59be8b831fcae417e8c7a35dad6d2d33c6fc9cb00030c2f366f3f86995078dbdad9e98ea744794329ca849df9eb70c46befe850e4df8207f7e6c7596c8833f80995717af8d5dfd3d890d56bc0986385bc0a592245ed1133e89ef154358c238893e78e779822bd47560e335980264ac1494cec044c2b6541835d2956464f6deffaebcbe1db94affd9b7990289859f7c38ad30f7f011f592aa9f1c463feabdc,0x6fb8f55112001e99080be49bb81b9f1ad42f6a36ece7610e7ba4e00152df4c9e6dcd832132003d738a8a4d4156211aa093470a05dc63f19eade1ff24b03822a135a3bdf9ecdd8c55e31c8aefc9f7f504c5cb9769f7283a38ee80704b067143877dd22d194aa33f64bd96452462c6884d9944cafa12972fd088f8d4b43a41a5fa151ad28b8f33492896d06a005689082977043e3e97a8dddc17167c9aa05f39562648e1c0f80095ea30eadad1502),
(0x671b85086503e58433b306b6ca812e6c31f53b643e783488ef93b758664a1b265baaa25553231e7383da59c97b2333980226d436d88e63c2b3d62586b2fa4e05633722e3da800c57743779b125f749c05415599d2cdfb75b71b291feb9092186edd5209da70ff61eb6d6674c38f8da2a217bed68ac5f06f961dc0c43d975e1a2e1f12a2d4149bc701e3880e03b7d12da4a681614514202593d80f633b2d6b29b1c850aa241c1c30f1d9cc99f3e07ad,0x3c6bc3679bd2dca4f82659587338b5250158a4f5306bcf15299d44a184bb1f235785874cf99198123e5874338f6914345016e7514727e383d5d04df4e3332d695b3989d1d45b7777e12afbdd35391804d5cb84c119353f06a56550d30525d1ad2298b8f1d922f3b168683ad8f828f1274a367ce0c9d0796385ba5601f9eb3bf50ddcdb5bd8d0a6e38a9619e3deb5300da02e99d0f483aa7b6bf4fc7f81fd0239f46011a9dd6adb32ac11185050133,0x23a3c0a3489378bdbfd97f0ff9eabfa6f643773be235f98f0aa2bc01f5c046e2ff70bb29c42cbfb173c7e4f783d375e37104cb43633c960d8281b6facde1e914654ee7233876be33087083690604cec7bcd1c1355829f343419da67dbecc3875107c9914f7595ef089b4955222e604d28ae769539f0c8dac0114da7a4ffb7fc94102900c0c15dc7d3cb5e32fc52a802f742e7021224920c71d4f5b6412f4684142ef3993ae45891ba214a4d0ce411f),
(0x4ca4547790a830b96ff6dda85cd01c6c03f57f74e030555ade871eab894eab24d7e8bab8e8f36d8950dd0cb814141740886f7143c1a1fd56f0b198b65b272f0120b2f2a2fac128cc7c9ea16885cecbb5e2703bb3e5244df8cba535cf2ec7a116b48620fe2e624740c322d3b59e57f2c14c98bb7a4b3cd9a734c5ed37168530ce8969c4250930530456122dfe821edbec57d2129697589ad8d4feb24cfcd60a3bd544c9d9ca8dd7739af621abf431369d409,0x199e7fa52315faad203af7f7fa5919eee42d3894e81f4fc6f7b9d3b7b479bbcd9fe246a152bfab927f1a51c6aa3b70056758adfe8a730f850b12d31cf39834825acc04519d985897d31ed877590b051a236c2482777baf9c54af6098235f3269f7f34c95fd88f5bfec9a75e48aaffb69c46c7f030968b5a0ee61b6878c6d1b5ded7ff8c8b6a19ac51589e4df06e4f15d077e92051d08d0d2e7442a9b097075135c83c5dc7e28e86aeecac0fb02cba91e668,0xf5ad700d8e11351183ad6dd669ad9b2cc2b54daed0440cfdd177d6d8a1536b9ad42d84db6b9c4583e36c653b07286f768eb552b94e20bd42f4e53785defff753e59b69298415acd31b0fd3c6395aa8f093a9e58e7eed32c27e0510bf7a1d3fad2cc8e232548d7ba1d1b02b1fac53cf46988d9b05e17cef8eafcde80171d683fb2288b1b2e9910b54f348c8a042c1ed13aad5d027ff87ea402b5a2fb154eb1bf49aaadb12fd09416724cee3c81ac65e49ea),
(0x37633ffa936f92cc929c879f8a313e42bdef4faa111c80feb82e25b9c105f517eb7c3489159a2bfb68db2c1f2393660ee91b6ad28a8648c81f885601eccd57f0b67b2f80291385cbb1a1510b44078ed4f2085a2ee3792fdcec4e3b1f06fabb51c983ae36d13e8620675f8a5e99cc0e528df897e7476ba8bfe9c8474fe2230b63a55a0c46cbad016b434531b0e8f5d623f6dd9fc3c6eaaba052762da21f4b5829207c32ea0a6bbb8a13209e7a5b6bf23c5b623a44d,0xc7b6fc3f1dd0c4787441aeb08ce846b4fffac1d8b25fef378e55a1d64f9884b5de30fd84e40340db7cfb54e895e1c1293f73467c8d52aad65072d4415cf4d6c2d105c61f499b41f51edfb5802ef38ebeec3182ce08656a07a24c31e61471fe1bf98d86fdafd3f34c1c79f7d29565ffbdb34b67ef3d5ce817b9ea3b50964a5ba8087b26d6c013e58e70da4253285ce39076b40f6cccb3f6709f46d23ac833f9ffb30552340634fd6e0a68793f4c0a090b8be6c65c,0x2d9be1f643ded28c4052c1edc69e24f7fa5a84c61fc30aa77688d3e07e5bb89b72b30d6a1ed8949e26b34ddcf0a43ab92b08274888d5afb8f9de5d84c623acc9b4c66fe120d89d226fd89285519ef450e4acf03e085ff8a1b66b234097101df6264b1947885d51fe651b064ddaccb58499f465665745ff2bf0d663c8349a66f5cb63820a1167b54720c1e9b47f852e8f8163d361013c7da53800ef053e19543f0cd93ab2b9080104140c66b9bbfecbadd3ec5282f),
(0x529008e23295a687045e93cc9d3e3f3e0357b3b0ddb739cc9fd3e43972cb63a2944b1d0c96c692837c6e70242f418fbd73faeaa4047b35605333d8108793b7f2f59957f612dd8c94ea87a88cc0ddce1cb9d9d8300dd06334005af9648a4635626d22b5f4e15318b7d4404c8b378c525326621172d2db7dc41e9cf60f8398c00e50af6b279dbf809de829aa3c2afc57db4d16a1514e3b13aee226b32ae0a91a166563d55abbd55453da399010b0e75320fca81706e1566c9d,0x1a204816afdb2d9b17f09aa3eb41b7f5a2235a08bdbc4ab56f8251e3ed6960a5bf8eb19bc8af0f452abd005ad5602ec20caa55cb6d1996a074490ee22417b62928a9b5376b3c3f2a4fe0120b666525df72abdb1907e815af3547171e464f6000bbf394e40617a7671b20f3cc79a46bc73297210dd8aefee917f8b0a62de030dbaff89c56f6bb903c0d6ee47c6e1535f13a2ae79cb7747fbd8c575e36ef32798e25bcd7b254c8bc62df12e7cb8522a9f47406ba4fcd8e4734,0xb265d32c4c3f027b31c47b24c65af3575d1b58251dac5c94561ef4cfc89111b77e6e33659f9dda1f3e58d448608e3cf814cc09a17028afc4cbf076cd6657f2a00feac1aa574a7eb414a15e98d38b4fc3fef45ec922f074e05d45b3f3c62085d09a46da6fa8e73ed642939bbc9e38dd3fb6f088a043503e06a516ab50fe3c8a0c10b5980d120047e4aa46c434139bd5e9161a36de3ff9740184cc769daa7311ec3584a9309a18ee68dcacaa874336d72d4742628659f11b3),
(0x1b5f744663225c0bf78faea32d823a7da201e0cab1df0cb1414b02eaf4cee43443b0f3f0da08b75f6064d70961edf4f5e78360f2c9325be0c1a3b719bc0c873850305a5c344720f47696df18472228fc3424c5c0f9d4ce0328e6ce59bf4683267b728ebf28f9ed0086b1bef8aeb432b9e789cd8d815b8c9f797efc68505c745a01161adad8fdc62341ea87fc13d8c878f50e636d32a506f4a10e3bcd4a0f004afafc8d3b71063ef49ed8aa0dce769d66e0146e27ae2442a88195a66c31,0x52593ba427943ce6c601d43f844b02fdd86551efc977b7981a24ceb204d4eec758405b3e675b329ea898b2ef6683fddcdbf27c36b531021dd7655653f04523a693cdac329ca44a3979edb4df6d03629c47c56d04814e01e49849ec5d665d539db6d5aea40d67eca2772739501228dbfb8179e92d00247ebe876ab1563ead50d0dc32687d80540c938fe257eb1bbc69829fd07122aa69481246e9cc9bc385a867867fb7875e3a9efafd2654bf43db1ef3cb611042d4f0aa6324c13446e,0x2c5a064eb6b63c63b89281b9afeb4f72e43837b1224934fc962c68ca7a89aa1eb73db54bb00bf20b5ba09160fde70d1d7b14cf0bad0d4de10678577867eb8d2d1ed4156a304363202836bd4e2777c5d64c626ffad204f211fc84c8238d32adbb506e16614532ffc693f1cbeb359848b30293c6866df9c5fabafdc6ca69dae31f70a5f831b36f472b76c430ea0f446dd6d74f38aae125cfa2a5679b747ee5dd2116402ec7b0a03877d8f3f6dd52faf60352d8d3ed9ad4b5a7fc7d7f914),
(0x1870694017e25d4e6f37385b90519558caf4cd42f86eb4c501db88cae631f79ee9afaccbb9aa68381780083d507f0404cc833c3ec3c20627dae2bb29e9f4ef7a37182bacf26cc15c4321138f1d026fb7ac4e14cf1b0e0f2eb234919c00d6649358cb4d3e82250e2522d79e8ff26cdcc918a45962a61622948b893165706f25b53f83124eadcbcaea5f79de163f42ae4f7e5bb3429e9670595c3435d2bb1c8114c45ad75b35237011d9e51ba2cfbcc06884ff2cd5c547ec25eebe3adbc4193,0xfe7edd420bb0295b0e67a3ed5f62a2ef3e9bc0ed58dba2a1838595b246a62e0c09a9872abb859881ea041759efb04c85ef3afa1cc36c4dc9838058775516d19bea7611892199b54df517094aa06ff368862777a227610648250a8d898518fb412b31a729533fca501b6137cf6174b7d3115ee41d128ff850ef8ee8d7d61e734ef608840ca6054c7ea10c2c4579acf5b27db06631ebc9d2ccd18eb18b22c001b0a1a9586c25df68a41544f5356e861548ba673aa737280420d9977f470692,0x23c6ce3f43ad55bc7e6592be6e77e328de33ce0265c0a83cec555f7864a5b7eb33fe39a458981004d88af794e4ac351ecf8926bed8e344f5d56a563841a0069ff381f83c4fc8a6048d515839ab1b2ead5d911db0104599c047c707cab6e1d5645556e933f5931c781fece32fc680263e7f05aa675224b16ba23cfba80a009a568598b378f185834ad3898c5754a1cd797e44c9cab0914f7f952d88f9c8ee12a624bbde17e55fa629bd950f51b61b609082267e0c847414453ea7b6fb6c54),
(0x7bb914d478e9f85d13078d4f8a9d041183774f2309b07325596764832d5cf5947f095ac75beeaf9bf6f829b6678304584b5860fdbf063f29c41bd3843067fc5ab6ea5d1b8b4692e313d7730482dc5591d84b495878f72cdc662a2125c43d5d14a93809e70e3ae921a24b180f469246305ecd07edbe8cd41bee85edaa95c3f619a5610f699fe7a1d12468e75d2a65b5572f394d3b0473c436efc2242307ed32795d83565b365e5593db8137fb376efd07be0d376cb349014abe1b0ba2b68e4f,0x402266e35b7371d4f0655eb36e01f09b80e55ec375bab34b71a3b3f9dc3cc7433ab9c74decd68fffd2c524cd3432e57c723173e8bb0d0f83dab4cfae76cd85bb5cfefc135e782335f40f40e36dc4efc8466f3e36f495453656c39b3f18449b7691dc47fc614fa47a3eccfb68f3a3c587edac19932c182831fd71a8f9ba58e705ee654101c26a389f718012d8428719aafa4d76244cce776d9c9d1095bf6c0731a66d74ec828bd78e7cfc0ecc54f925f12d17c7b016634c1599ce7932567469,0x712b01c1b7e11d497333b1c8d4376fcce9ff4b6a6e7a72e3d167d3b3b4c76b808b22428e2814d95917e6ba7665260d33bdec196240761a5865391ce007a0c6d85bdd9008c43ec9318fdfbd5a35c7057f382a58abfafaf6611dcaf81a42b350e8fc4ecfddbce7b6289aea4a4311e90142ad2218abf2d1b8b143f49c0cfd429268a570b9af1b38a58d859e86ce55c01e01bb42e2e25fb5a7571f40a3db8c3ed2fb3452dba0a7217d0c543fe6e22294f5568f19cf9766d4db9a1b71adb649ed9c),
(0x1eee45351e3a7e1744c1e353e2a7410460ddd3c8c26c1cc95659d920cb573d651fc256b1d6fbabe6fdbe0a6d99e0c11612d6183f6fc18fca7106f4e10c19ff16adba9746e2d1a4b8c4f5dcc120b715647612d2561e3dcb37198a8849710f57434bf2043a26c1e3e6ba8176828f5ac06dfac9e45039fa3c5fb55ddb3b76d17c6edcd3fc8ee2eaac1eb726f641f94d11022addca47f308e8523575a8b270e5e4de3d3b2ee5c25724424e9ce8e962eb6b47b60dd22abe9f386945148a9e23c3d53,0x0,0x1dd8626d87dc72f502c87636434b275579b62993104e89c9c1845aa3ab4174e404d29d69a37dbce72f8c21b5594ac1447ba2ccce950c33b13523009ae0c5ec0a6ee75f5a84422f2161f179f5486d01c2d825788b195c13ef75f212a6331009c71451e9ff04b84c13f7113c6d290e89b408b0d6929bae847b6ce97cc24e3fd9e270e80d83bf7139608f8c52a032f2e1c04f09b31b7749d0b13ed7d64f872a967d3971d9eb8a4512f403fbd4a868c5fd2a7e9545a34ad3f46fbb74c044975c263),
(0x735c7b7fae8a3ab7ad0078e1ebc0c7cede546a320707a5f1b6bc3651026d8f68d5a36061a91a811af4e76f162c7fe66bd00246e291588d3982744c49da7e9cb02bd4ef7a7b219bd44814cb12c38a1d9cf3bd53b00ffded068ef136663788204088e8d44de69cf5d3d2d79deae351a21bb3a04d8163bed8748e31d4ef7daefc25a239254dd889829ae4a510963f7e7099c2e8098979b8c99cc22457578d67f0ca1c7fc179725de1a0721828ba52d2c05ced4530abc082f5ca2e6c6e5389fd246c7476e0421,0x3c0fd7b7ea33e17ffb3867ea4baa6ccf14ad3d0d1f8a008200b5b98198790acb394a8e5067b4402f5dfa302af9df55e503b1579daf86bf4a01d3d83d50f1b99d1c6d0bb6cd5b3de5fe9d7ab83dafd692738905c1ed66a062a38586ea4e989c7d648dcd09155ce944f2eeba373cde2d11067fe3709c0740c6b31358cd90224bcee9039c612215ce458d2e8f075e68a8958ee96545a438a0550c621d9aeef6169ea608b92b519d1c03830084cc281b282d7bed5cb714bccc2d9ef0ac4f6c9afad255df89676,0xcb08431d0fdb782cf4cfee6e4a3fc41fb7a1c5d86d6683011e068243f310c2c1e44bfb0761ce921b4e4fb7d107d487de944924c7675199db8cc59cfdb672e5371c975d96025be07937ea554ffad9c0a0a6498533dc259eb75db2bc3e494b748b231ebb7faf271054e2a53fc405a12a74f400c296f5c08b39a82ea836f7e8c33116bd7878b2492eef92a526f8fc44c5c5493732cca2039b7c8c71a6e89095e8ceabccf5d7137b0264d7e216379c13b1e545dd6445a81b40a69b0f635497a5460d37550265),
(0x40f90f659806e5dce6afa10520501f1ccd99a7c141f3f58d0a4ee200b943c2060f9a5c7292ee6fa4955cb8718b632f2ffacac749bf33b1469ace657f349f411a4c08c51a51e93c5883d2978556f9b9e88faa32aa3c2abff2da89e0371b00d2c7aec7ef5e3dbdb5667f3a11d2fa9064095b3eeac74438055be06f702fe1b5cfb598dc78329bbd80e2464394927f13fc8157ffa5802d85f0c8ffd223fc1f72eb043229e030e03dba7a07c76d43eaf8ae8b8906461ad160de93d57617b21da4c21bd34a82826ef6c9,0x128e34afadd8dea6056cc88cae55183b1dc14916d3550af20c3bcddc0a09fc15519ad6a0896df9e833e3c058186ce365b5f45804e2d6385f1aa1bc07899f165d70db5337f6a66588f74d57c764fec1068a332e19632e88521e0a6366358a2ea69ba228f29aa4a714c5fbde09118c05b48d03398e3b6edb130c28f8e51f2a8fcc9864a90647a42c05aba7579ca02202202729e1d8858e28135272df386ec04f87fefa4b05183fc6f298700f96b4a9fa3e8595f821ebdcc508d8da842b8f544a105fa47a7482c0d8,0x35307fce0c4e6034b082b64df9c98ce786efad53ca7bd4a1a69d5842416182ad05078a8336480ba1ec5b36cecfc3c29914042519eea6c2be508422816143ef0b15df7012c6e6b2a4d9a635ef5ff6ef10250bc1cf734f318386e4b528fd6dbaf3949c9637147a66ae66332c23bcaca6a24065a41fa346ac0af195bf41cc5092bc1c1f689f0f28144117304af53735a8098cb0fcf692e0214661c7ba9d292817ecca8510b0fabb3482569cb8284fffd07251974703c5428533e713561f24e37721183bf5ea0ed380),
(0x13f8c373bba3929db43dedab3d108fd4961512a372fcf3cc60c1f283713eda7dd4acd7cf77c3316a940efd330976e93f18bf3975db980d2accc956beaf311932241a44ced2d7ccd1cd4e403ed0016069ea4eeceb00ba6343831c1b5a101c1c56faed88e42eb982f4800a4dbee88767243db7274b2204af6c3770d37451f7e2878b0a2a5a1184d7732980ffd396e9ef822edbf51dc4f577cbc0fdd38709302a97c46e1b091d87b37b76cf9492be713b59488cf2983cac3566423e3838555904c6face77cdfe091feb4adc8bacb1,0x116d01808b4ea929d5a00cd139c6e135ebb51232da274527d07ae7a526c62f940032b7347183d9e4a4fe43664198fb31e6818d49af7f95e0c2c05965c5d5a4676575781b5b7c72fef594e9e529f34f0164e7ff59b154943268b2c65028239936c939a0c1c6990685a352e81566f68a2ecd44f82adea8ccc3665a70b49ca5df6c810717eb72c7e99fbee735b7e506a62a9887f02dcd48db6aff3a50bfb5fb78d5aeafef4ff65cd2f242bdca28d90ae09079bb9bc1d34caa33b98ca27be2b08e169da51798eda9ab800a06bdd322,0x262ea9967c244781d95ca79ad7ab38b35e887c27e0d6b150374a310d0340a46227f683ce9ead41369d39592b6a6a23d6e3bcf4ccde1eb8fdd003c4aa9ee2c4be4adbba321f4f6894e19dd03b272c2cebeaf9c9dabd3ee171a75dc2152200ee335d7cecf69797ae0bc7df9cbdb4211f5d3baa28a35ae9db44d8a39d54169802ab28c8896a22ea69d0972a71ea5960c694afee0f68a378b78c1146384fb009fefb04d5a6e9df32439a9e9b66c0790780ea886c373af0a1579f30fb740d625c61bc2693e5ed5aec3f51c97fa9387),
(0x2f65c800a97bae9b2bd5233d074875ed78b434b88541b0743c6d16023a57be181596a46a1b52520cf48aa819e0b7b0391b073d6d3326522021f5152f2f546d48cabb63b1fa9fd86e5cf059a3cc1b3f7c2c554600a8eb95759748a3eddfa5de381af62655b8971d8b31291ab143d5c7ddc9b6d036e2f3169dafc14e88d982cf5bbba4807d98a07284a065906bcd5be84f0a31badba2d0ebd2245e678ce5e37cd7020b09a4b33852c936075300cb860d04458b45df0dd0837db85f63d9e3cef51aeec0cef434f9f5c05c29dda2337e8389,0x297350d7a4211b54b02592c0295f7b37a39f5c61de96630077528058a052a90c5b50cced0e4103b048c199c192fc54ce4e94799274d6812e52bfcbf806be504b42467979b843e26ac7bb857e2d4f05cfe0de155d3afd62376e8a0c671ba9f49c149fc7ac9ed3b93263b289ccc5fea34da7d5a86f10d1f07896e75212a3a0727a95e75278d1ff825b734fc242d79cc6a40f79a691405f1601c24f8e6d6e78ae5553dfd0f7856a6187f5bf8164175b74797c344fbb91bf4c251b73da49496d497a6c5ffbfee01a17cd42d2deba7049f1e8,0x12a0f2d6a9263d57391dbd7a56c5199c91dfc0cb84c99a44aabfc7f58c4d40df53ad919daf8c0928198e878cbfe903c8d49e3555e528d87b3ea07ab41eb4d46e16adf8ef33d370c987a277be32f233f3d00d2a4cca5382119fa03de0ec397b6065a8bbf7798991f80e10342076548c69c33f873cf0f431aa9e0e74c368207a58f8215a2ede9b059cd5b48f2ac8bbf87c3a3bd6b33d0251f3bbcd8e8f38eb06ff4812048e03745eae1fd92ae1105cb22c4974a30781e21f18580dfdedc5d11e16a2a04b817141359b5423a234e1627034),
(0x11f79529a9d915beceee0bf12472b0b3789c6979b5a431fcf062d83693e4d14fbbb2ae8076b628490dce66511b62f16ff7a1245b6760f2c6eac3780f8da671cb488b6e68ba24e0f29d06a07b94bc81d54404bf3127a1f34daaf551562d09de3538bc3ed0ecce7fdf5351f382c76649cc70575a951e43edfaf56d04ac958843fde273c08cafa3165fbfb1ae325a3c9c21d0ca3c4a9cdef25533ef3442ed727df4bb00ba703fe0fd860f0c0309bb105eea73e2475bdc2e673a7c86ef3d77c9e67e9b5db85d3ba3cc43a7fec1f907fd595fd35d28968b1,0x550d81d0dab6f3038f90a2b4e76ec6e4cc95fb9ec5cb0dac6df10260be62d3993e06fd6d02e227c9349dde4c171db04441608eecbab85e2cc408e339be15afd69162322c882b519e0c3c01d79b61a9722096bb0da4db502075c08bd39df1976f8ad15fe0f04e0f889c977f60f4a78ffa5ea189783314264545dd8102243371ee948355669e2f596768a80b459e709f03782aa3ef25687e47ce96677aedeb914e011df980de2a72eb62bb9edab5c8b6294e5a5e14943ea9d9f7c3884525ba6b276f612e06a91545b36d06d26957b4932fc181a1269c,0xabb6de984ec9a7f0110049a1afbd1e9346b064ecce32d3f435ca80fb25e4e9b8f5516880a266d145a5a79d68e574855c53157fd306d8f3bb2ee23f1912b0c82a310fea53c0726ad3b79651155a4f1ef696211bd3eee3b5315d8e79355757d64d11f647524bbc24ea55935c2353cee90f2ab951cb2a253bd991447f14beb409ba544fcce0e49da4fffcdff7fd42d36b3dc7e3fabb4a1d72692a286183455ef5186d8e309fa317dae9745147b14ee23f1699f349f2afa5d4c561938f44fe17336d813ec8e878871ad3b04868e57bdf081f58ff0564a6),
(0x2bcb7b958e01250118643d1bc8d78eb575fd4118aac039d889f0ef05087dbe3259838959215c023211a71965b2c12c80eb98c89ecbfc4fc4dc3c74a5e945b55f80d3dd1f45b9e44f5ec0272d3a8b7c77d5cb9207d09ac10d50b5f6420dc80da1ba4ad91d413757b05b17c0bb07967875a45144b4d783b8cd98ddf4edd1ae3dd26aeaf120b44dc9310265ad135d4f5583a5aa37b9674d6da9f8a5cda4ff7d357a93e8217db3d13c477b2f84392373bc4287930bb517df254bff3ff863615cb8eefad87fbd3be8a97f6fe158b66ceebcdc60d732c8a391,0x0,0x29ee2ec94ec4751126ce874bbf19e97228572708b934ddf13dc2391e29de2a80563689a909d6ea27cd19640bbebadb78ac30cb45125c6f75488c1f2b46ac98f41b124a4f689430a5b5364efd57cb5f2e60e4070b6180feb71459eaade45f022d5882d35aa6087b7a66590a470f3aa23db229db839123dbc20aefe068793ec14dad726f73121912392d4cc6e29dd4428928089ee5252ebf28e6656ac495eaedfff0f5f489a12669df729a3034e992375e957f8c8a07da67d4394bdb2492a291db0ddc798323154de1b7b26fb74144baa95d8f8db0e8e9),
(0xa7e4e09befd09710760b296faf08c5eb82071e529e3b1096f95162b0057c1c794f358f3dbdc3ddd11a44189dbdd01972a4ef7a14d33e43ca9769dcd901ae4a0b88015c87a2e9a0523e5b89e0c81575bfaa9187071333004419ff06e9d8a7f65f3b26be8533ff97a14ca3c8c24debee502655c01e36480f69615c43a3082d6b4e1136351a91f5503113db082ae4d3c19d07a4401f141dc4cc39102ba31bd253909f529b2ffccdb46db811cfdc5206f0adf5c514860dd77390e3507df67b92cf91cf21c18f9fb55eb8b4358a9e6515429d63b0f622cf58309e971d,0x26309818875a6a45db85dda2f0e52bbb9d458d6c54e302898758257b6815f26dff32bdeefe422085124cfdfe07d3d79865a20b36b79f6be877fdb95ab9fb72f39ed2a54228a515f8a58b16a26331c5ff00a6997ed77275d69bab30988def7971b92a875d4e3c2d44168ea96915e3a706bc8d2e3ee9589c19895b80a8c52c90a6f73fd9721f58b84b9ab7d6aa1ba0fe5fc23d670dd27df1358a6d7a77aa276c618e017054d9516bdfef07e39dd20aa7c0299f693c773283811f07d8e6435265f1ed68db1a9cd3188593d23e59a131c2bcaa2a91a3427329b9a7c9,0xdd75a6ba3a8f3f14f14be4146755a8b11fe54685c61adaa525f7dd9c9254c8b4195a1cb5c4d80eb01fbff7a5a5e2887191e2e8a9490ba027d2e8287176bf6d74c02a2c32a1679ae5329d063557fe630affd3f1fa3ab5ac6d96bccd0c843112ebf6ced02f9b26cd16ff21fde28284731668b61d764ddc0323412a5996ada7f7bc606881dcdef01acfcbde7842e8b7eb8da64ac2ff1ef9c9e703d2dad96f5a0b8a0c6ad9ee7d7375af099173330ece879c0c3c18dbc2093d285dbe4eec6a53993cf9b6f7b0ae65607b5f3be178badeaff20a41a5144c643e2b148),
(0x16f6836ba7ac0f21d84c9cc2f6d44e7dbf4acdfb5a8df362eb9306f466992ae6fa0f417183363fd80ed024b4f67264fb8e2237d7b5e81c1eec8a3098c719195763c1bb5f9618cceb53f9ae50d0b83538045d305e9f0a47ced373430873cf3ba6579b1e7cc549f180a21fb2c690ba0f60e3294072293f286004d8c537527ccafdf89b6f4ca970a1e5267da781794c2f93c14a9aca21a963b26688b2eec08902d4bb712c3c4fd2749487590a7c3e64b164017b841d0d323b2667ee75481176208e927cf77aeae9b69f897258eaa937e769716d50b494fafe4f6fbfa289123ebd59,0xe23c1b5eb463f559a56031249f0e8de9ad372a88f43b7fc63c9fb98bdcc28266a5c878b4ea33191027c310b7b04dd05d0515b3296c492f232fa3751d6cc7f437fa209144e3eb646cf4ede8cda109f1ae2a9193949cf4db5d7fbe1c8a8c2ddff5577dbecad287320f4e2be12e652c7fe3ef90b91399ea020f358b164d9deeb46f2062f66ab5cda1641e97f3a26b6fc1d1c7deec0b6bcf4af4593500f25e3056eb6502c970cc646fb384ca983a43cc39ff58b4bcc161f06cb25e7fd234ba36b0c409c14dc4609bc2eff1a9c4c95c02a0eeb6e9bcc11ccd09b88ed90b8f7b8af61,0xb46742da6ed5c349ffeda5b372e2e54e854b78162130dab46844f4a74bd99ec6ee6cb270af15fdccb48b39e06448b5b28e8b27148697baa52e2e5f00dcee0bd37acf3dd65d9152f43943f014f03788e1196311e7e5e649542b928890c272e3d66b2e9318bdf5c0cde96cd9ba34630d42d10c22a22f14dd0d28f8330d50dfeba787fc744e06899481aeded542b4c73a6a07086256c0731936bfd8e9540748699fd326e9bcaa2d0005009b165cbbd798b68c9df1909502760ac414f1a637df0f856ab111adeb25b738197275a09648e126ca3cef9125fb3569f8b058c597eadb2),
(0x99908edff14ea53256805857d2abcce8ef444180ed954ba587673e826e204ee8a84605a71d7acaf4e30ff57a301d03524684d57290803c0ecddc24fdb377d9786b1f950f3bc5da65c195bdbc73cfe3e69d2f3378c794c0372612d0488679dee869dd5be2675e7f0c3c33fb8fe7dc46d7d6c633b5af1a3566b6a503168449908c98e6e4d205233906982b5a6b0bb3931a605b1e725ba29c8292320b0f2841c195d17efe09590c518a55ecd8325ec3bbabde438f51b6b1cfd8cb41eaaf8fa2a17af0b4293aab32635f14a684fa38f8cbe28f64d72da4d12660a2a8cd740a43937cd,0x898e258432fd6c15e7a57253191c98c688c688f3ec1a4ccb7e9e60c2b9bec1ddf07ce65125bd2d855fb34d5a7f3e1a7d08e3217a84b8f499f30844246892349a30c32c89b5b2f4b4de54e7471999160b4969cd1bba05355eb5905587eea69a569cf8009a20d7efaef9403c04502fed6cbd3dd62dcaa33f29fcb20bc20a23b707e53e83f3f6a7ad1414a5847a6cf2ce3a2d4c793b7db2b9a2f5a565e1cac48ffdeab0ebf28e69d05bd73fb76015ccfcba3de5076ac1f707c101a841abe5a68c2517f38309c97c19b00a862b6ea5da7e18322669b039348f997f397a01bef21cb06,0x5a59c2c16cba0e45b1a7f7c0480a5c74d7b0818b3481f31acfb67687afbf1dac1c554d9a27a6ded49f19d045966c44831e733d51d7fa333626228dc52f0d577a4dd0fb9c8e1aa60fa9452776fc98aa97d352147cd2dbe0934f83333bf657c1af7b4134ea36955cb067880e78ec3a4538b63f6556a0a8ef434259c198272775f86b8c2962c091e4273d20fb85b7147831b1c03ed19b60f56cb564c2ac67edabe10e590d778887359854350e1a009593015eab34ac48274fef2bad8c11aaa3091feb0781ee9f5cfaaa015653e170bc0d7fe368717da25a9f1d2cacb1e10703b837),
(0x2d67439f2605e8338edf62c6a8ca91a5c18084b4331699717b05727543188b4695a312733bb53e76590b879c8a2e4efbb517ad8607295b09c24559fb96ce340f347fa2a3b4d4a0a14085326ce23787d62eca9cf25275bad7fa30b55f066af3bbe42f5da7039f1a551583804d595de29dd82dd2be9d53e326feb3ce3b9e0f3ab166d8214adf68d290e5331e5111f29b9f5a8fcd8ac3e27d5832ab23f5c7b285dbc1d603204e24b8525bea67ac9f839391ee0c4d839fbbe0a82316b992b24df0471880811f365ee3f4d1eac2ea84e614936d75d54ca3480b1932160fee6f93fa131ba833,0x1a02e8ed68b8a12ae09e84701e10ae9b933b798dbce33ebfc9e96e749f8db68329aa2831e00bd6b0a7740c03da2988a92889ffa02e790a2fe88742183db03c9fc01c1b7d5fd2f9c2bb597c278ce915e7bfca517394f1272a0d031d14ca8c6c2a2c72fa901339b4d206dcb5559664396ccf4954c9b1ffb4df29187d93cd80c084261c2a988d1b7e93afec4f33cb122b2fc4f7a635a29cda518f71b82bd369fd0267ae5eb0621c361469e251237efd760f2fdb0bfa2c1a4579878a3179552e05b7d3092dfe5f9ea858ff2ff516fe3e89a9dce66363a79a740d1280bcf6d66ddf91126818,0x6a17c75ee0cb7cc0cfcc971878d692209dec92c5d6894d1e1b6e1fd408c5e15eb016691f3410f8e5562d984d3046b18f3e6980690abe7664b55f30980ccc4ba0dd4971f577d8eb976e4075ce22ab1d0cfc3043ffc0e552eabbef0cfa7c2d54a365c6515e2973f33e2df5d8cf565ecce0adfaeba5317d55034320a8225dd6796c4370db8d2a324f39d092cb138abba6508fcd5ab9275d28f7e40e782de4a953b7098fc6cfbc4a5a21d96c65fc75c27e197cbf9c765986db53e694dfc8cde384e468f06e63f061c1168637ee23afe63171cf9857a0ec5aabe9dc1b441350848551288db),
(0x56fd502459cfb2de0f27e7d25eb639c1350147aeb7bb6ca81221cb92a72b276772eafd261a6f52293d66d5d8a68271fb08241a591997ccd4128581ced672052ce209297c4ed4fbaef1cb38ce91fd47db6b150ca12651fbb8b16e9daa37884744bdd128760add7ba9abea41da1e73a8527d71d741c6c85508262ef3758c5cd74fcb31f0919c16eb0bd2a25f382ce666302add7dd6be16e37e41f3de93f631914c77bbbe130cc5dff81306031b3701c46a62d96e4e771f2e17f7255e25ba5427fc897da4624946be656debfd52f40e25c22a5e037d3c69a1474fea5faa680dc73251e710549973,0x56ab89103c183c89c6f1ec7cedabb77d4bd69a745acb306d772be7adee5f293bae239594b39a7a0f87404ba04b337e3ace0be65c278ed8f60ec0dda029b81dc03fe07326e6dde8a3dc7f37a77d4824d529cfa94244ed6bd36da14e33bebc6edf678718372a5c9ccc23b633df05939beef6b83cc7472a5b119e75659b76240c450b2f6de985d9255b71c9e6e1e4d1f98a030b08b7eaff9261dfc397d65381f3883248a743cd7a0d74462ae5784af236af14d4b3815e06ec3aab3df8d405c68be90bedae9b68729b24d42b61698896d5901e484f25dbb17171d4db7e152f670c2802fdaae7462e,0x23be49961386dd339d09226f711641584db71c28fa8536d09277547fdb02707a395cf2f882b58504a3e6f838166048984ad5d77d44f844a9b294292b9fb30c6f1018faa74fd888c873e97391f582bd04d7cae3a80806dd708deef2edb2731427eb08c9b4193131741a12a97dc41feb7f9ac4895a782aad48fe087281e55b3a3e51903489f597b5bbfcef38adb402803485dd4f9bd2a05de1a4a8181a2ce908a6eb80aec1cddca28abf1a21698acc043a5479424f71f2283abcea105e08206fd33d843dc93e5b70f48cc96fc482acd64e897ac33f4c7d0559e101b4de27ca0c611145eacc5a9e),
(0xb7e10f93fe73bbb29d56c87e2edeb80ca04267a472af07fe1c0fbd9c7014996c73246f07a75d99def12b07277b9a4341f9e0a8ed8953ec046352932e5ba48d5ae477ed8037ca8b469bda404539049c54bfbbb30bbe4a78cd932754ea262f7514433dd01736c40db11c77ac4acd55beb9ee1b599ebe735436c09f226852045ed88f80ad55c6a0607482b5ee13e08ede7ac79d8631c5b91b099ddd2c2d1b2ed8fb590deba99e63942aa88f537cdac28b091e95bf60fbfe02ffec0df74d4859a7292d50fe56ec9b2bb0968d05145f16264b0ed377ee8e0e66835e65e6f9757e0bdc460c27bf0a583901a7,0x6e508336666429e7b1e8fb6a00d5d053f84b464371effd28adefd479fe49e63a7ac52939f589d99054eb145291fd4f079ae8f1e38e32ee8d8ba3363e855bb0e4d0fd89fb4d1f2df94e243f2286bf353fdb084cc5017427857f0feb797666c0bb6412e05ce295bd637bf746e7bc5f9685447aaa307d3d6fb942ff97165e70e9546f7f9178e6a630b455ff257c23e81a5bc959395a799e5d8085914df4157f68692ac7a3186fbccfe24535f64aba98748a2927f74732751d80558a480bdf088e331ca8f6faad3171c172b4ab327669c988be8a167b3e8241cf40805e5bfb10f61f03696767cd796755cb,0xb2385e8393114b688bdace4f8e12701a90cebf0e599a1ab21ff96d1ee2b5b09721ec6935f4390ba3b6ac4f1e32d7c40e8a91f92ea4d4531d4e45f483ba980d7034aa39b3918c4aa72cdcb5283516379e993dd5f75e3a15462df9de105de583cd01b851f590f9d9c981f09436394171778f70a72b32780d3b9961a86e82b49c685af817db7417cfec7c027cad9ef480b0a472c8524eae75e98a2583b576f5f0cdf55b8f9f85681ce84dd7274bf522079133fc138187804d25258a6d1db7d6fe541010e72b69e3dfa9343f7428bd8d517d46d4d4459858bc75f23ba08d91670ad5f986244804abb66fc2),
(0x6270b0631c952573ccc010ea88a6e33aebb644853e59852ea41b85540f2536029bbcefc80438065a43aadfe41869bcc4fc93b923298f9b34cacfc4f22b236a28c65122db575619883eba6a619089ca95af85ad6d42d9bdd39756e7f372571ba154fb0c85f66b4962c382304ccf034fb40a5c60aedfda30ae91b8c08fa373785d7877871886d7eb1b7051bdf5b6fa5c95d5d719b4fa1063e58c73f82416d187a4eab4d990eb6c4c2a479a4551cc50ae56395a732e33ce736281d5cd598ad3703497c58d5c3591b74f440de43032f92436296ba916ef821e40e856894654fada6af1f95f28fb3d9008c62a304fea364b,0x2bae79c11b489c572773b710d93766cdb3d26a53ba1f1f94c8bf8c4661ef677747b6df353ddc9d8142282f620c09a6f8aced15042b9cc9a81d44a2c0516b3839e606c705a338673760cfff612856c1d3714bf37d6829d04234610ec2ea6aa50adb0ec82c7574ea83d31d1d159b92b38be593a90bad45d4ea48dc80551a7d6d02b0fb57ab16d093bcb468c7170a985befb1e97ae6d827a574035211dc0e5484f6c62d405663f929cf4089731a9d77df35242fc4356e3ee9db3a5fe442b19b5c90da085a2d78925968555d903ae99791e636619a34b3b87ec953341f83e36e51d41784839d8b00ecb03dcf3691d0e476,0x27c37f591f279614dc56da036971d2ba60cbc2026521d67e75314152cf11dd260a74f972e94a5f4e2a37c97ea898a83a703a1ecf1de4838c0f00899b73e999f3cb0359e04d6ff796b7a238f54c6991f1ab739fad07a8f410b294f0f812b73542e1ebfad605b5a658497747aa377f0fafe2f08f2a51df0749bcbc64a3c8416d2f3a1a9867ccbf621eff4a700fa31d4171a43afe83eae43c3c327dbb18b71ad212313ff0a63594e9ebf1fada5f12f375aa185bdaba82e8158c15883e60e9bb4099e913c5104f472c172d2d91e2a5f5166cb0c69013805c50421c89ef2b3e863e8581327e3f33304c56bee583fef27e1),
(0x1502b65a65a543bad223fd95ecbd07e77de62a49f13ede1b65228e38072b5ec4665125086357ed0680f8854273d23e6b82d4c8185ef3f7ed2aa3467f621ccbc1dcc575699a75f82c0d4e2e3468d90c30266b177179bb40671a3fc1eba5c5351e8aacb06f6b856ed35ac9f3f6e22bd7d5fa2f541e5931c7ab6f19e49deef026b5ccba0f926f6fb26b5abdde7d8b6d6feee03031fa437cbe2131796450cca409ab39144d0351154a99ebaba6395e589cd2326bb0166bb2f2273ea2c4088c2e498e1d30542b69fc76f1938a1ffd056c756000d755e92cedb137ee33977509031625cd78d3cd91af030fe1d05e25991108c5e1b6a7,0x5b982db81b95b216f31f2b5052e4cc6b944b569186427ef3c50ff8ef3b30c014ed1afa6d5daf9a886123511d11692be6dfc242d54bcd3c7931718c11c95b395751856a320b747aa1fe423ad64bf7702bf206a038468e2a60467ddc64c28a292bdc550e84f2a2a879942d4a35f81c82e91ed8c5b2d0771fba4696eef12a8ef698da9a42c013724100a4b20e8a1f6d1cc8186463de31b8ad2a34df557fe15b32139b7cdbef70adba036406b59e0f6761f762ff6bfc78c7f26bc9b0c1440c1e4728919f190af558d8a57203ec93d0d9d7edf839bd8702ddf1e19d418d8c53e5cbcbdbfa18c7bcf72b1b2cd566f36ef3555a338b1,0x696f5ca47d0805b929900adec99a21e55e92db5fab683cf77337211adcbeb292b85806a9eba03eac4fbec3281a3302aedcdf367cbade187a7183415e658fdef8cd396635cc45df8ac235dba53795b09dc7f8aed5a9ca5855235390bf4c59316f315438f370b86b7eb83fd146dcc4231771a9648fcc153afa882c92cea9f02ea0b0b71b723342bb05f33e5c7e65de1c608b020ee2a44f51419d56a3ef0e1db9c7fa92092ae376f873dc959ed097ca2e9174efeaac1d363054cc035dd2715d4df8e5799fb6d1b9d080a929ad4384dee45c1c499adbf79ceb1d0948292ddbadbdcced3f5efbe696ef89952d37fa8d2f7ff0afa37),
(0x465eba98d07561e2b2b040a74745e2413fb263e4ff0a043370de1e4a04be9d8cc065f790e211a4f0d1f12a0c444d21329b906c0da21791c4dbf1475cbd13d04f3479d11952f33f8f066e9b1e98db23e6dd0d1464297a338ebccfb850b5e95b162a08c4c90ec45975ca699852b30a6ab6e6d074fccedd11047510f612bb1fc56a1298d25674aa02e7f453455c2edd98ddd3324daeab33eb253e2c0cfceb07a8a034e3db930bb23ac2b2651ead526c3497b4bb820854800fe871e062c8e9ac441c7d97d7040a114b2b203415343abd3b12f649beaba1133c0d91e39ae317bb09432a2abbf2771a2872b16e4f285184d2674600c6b94e2d5945d3,0x18a3a83eeacb64e8bbbd00dbbcfedb78ac73b8a35b7e7bbf929b8bbbdfd08e34e2aae862787e17d88f2b77fc0848ca5aeff0c0cedb6bc86a8881f3a4fced14469a5c30df46e4e6849d058d7330d6c62450df98c0e670822206314eb74a1a4a4f40038bdc41a107a0a135f748fdc23158096080b10714d8e190f6a362c721b572dbad1a09df884427997a8744aa101f39ea190dedf26670401bf3ee91fc81a99ffef1b162611721ab0386e59e3ac77d270d196f35f00a9714f557aca42ec64c139ee457d357181d38d4aa0e12cc26f7193cd2c70800d54a0479f837c8ab3cd7a082018ed599433c7ea3920042a56439f259c9a3da75b6c9b47f,0x30966a63a537b7c5fe568948b51909c66801abd9cccde5ae5a4efe2a9e228b410a684d83915c3138090c7d889217885d6cad4e71c36b743b73668a123a24a4eae8cfda7a8a2870411d9d83cf81624677efa9b84e4da6c31ec407a8812ab3a8d040be902e693358b6b2cc3e4ae07201548a416913297027ed3919ce4088483dabd4dcda4e9a4ac913231bb926c2d439c604a4e54d216cb0e28090f307a744d99dc523cd9f261d5eae63839d011a4d0b09818462aeb3c8a30922b901e2d86f35e60a1ab8df3da71dd73153f09d1229701397f4784dff4021aaa410cfd7a919484936220dc5ccf6316484eace39676742e76b5285badd5506a66c),
(0x2215e26204f8db69ce8d5f510685d9979ada6862eb88da08eaab96abda4c54502d3163ea2d808be4a5b0d05df1155c148359f4569a836a9b5a88de90eb9598e65d6b0148442dd2c9471d9322d20a2563d31255e0841730f923749d47181d081ebc5c3f5163271b550e0b25c80eb90bb097ccf8aa7433143e28b43731122810b9009f2d6f863ed3100ffc44069aa997b09e89519e381a081e35531940494944fd6ef21a902298f5f8bb894c2abd8351983eae556950cfd70521abf581bc9475b72f9499cef4938f4a9e10061da7f069f46112690b4a908953e06bfaa3494f963bb9edecf4e78e67f864ce07f0475fc57b2471a1909fcbed19b237,0x11ef67ff0b7e91ddd000aa0c9cef2ba72dab5c9b0b5af8b927df4f7a40eac8b5a3f2321a77020e48eae10afa661f4f3d1b30bd134ceb38e8e771f9249f7ff328cef97509e038fdbc8be9611dd21d5050192fd881338e5e102e8c2ed16421306e2df12b444676f1c7907d49428d53c0b21b66b0d6bfbcacc1ba381232d0a630e6998f32ba2640d3d2f311a6f353b9fc4fdf5c8f515e730b0bc76a733efc4a988b4fdec54b45a5ce17100cbfe62f0df2787bf3fca05a90f47ae9fb78604cc05eeab38bba780d524582b2ad3eb1956454a9ef7a5d7df931a662fa8d388b1303309a2a6383a8c4160a095b869117a7b5f6fb154c344973283f82127d,0x10361a74b201376439a51022489f1c7841744755b97eedb4db0b5378d58fbf100e03df30ad4a591b655edd3287e453f93b38363ed620c31bf7880e77b7e37af283e5f92b02184f9ee1fc2ce6ca6adb69531a612d928c277d481497482c2ea7b0bc51dd08f5f4d2dceee6022812265523ebd627e165de34c6c0a72b4db6fec672540bd21d7753093463f9ae601d2623e94d1a0b01d7de0e7c8104de2ee6fa20de7a2a8e835bdc1fc7142bbe9f383d50b0e20aab6612e2b55974508db7216337de954b8cdcb5367a75e845de2c38fd84d8c7cc47f76ade315ffb5c3f7325753931354f4d0b3e4e34ff6d1e0b2c968b287845d878fe32513d1088e6),
(0x6641a7260eea923d6ba81df313918cc6d08f3928c29a8e1ac002c4038ee4fcf087942bbe8881a3adf1127119d340143d8a0ddd03cf8a3fd20f9a9bb2c2c0cab3184103d8cc89785bd558b968761e702b793701a18c4592eb6a5dd7d54857185c3514bdf4297551ff2a2171582c2b2311c766e9ff5c993cba7a1ca59337af42d0c646b5baa59c252ff849fedd12a494535bc7d47e1a14f8f301ebacd813c7da765af01cc49db1069916118a53a32241ec5cb82532b947fd8a9ea9591f76d451d1c11a79e7451787e7840e7e7a9fd1e6b783c0a67ed0790cee7a31c163f32f15224481f443eebac94a343e3f2742a8ea00ede1f970961f93b1fa67,0x0,0x3bb2f435ae3eabb10538f094546bab6357ed582a5f674f1bf562bb5803eb43d814174894fbffc4cf34ce3e14fa104b1420267ba8d1ee150af696d331fffa3918d82fb6e55cbcd9c03f6a0e4a0a2fd6438ae6c2edec9754dabcd61a77733dd8f18bd7f285f35c02fcc07747a255a6cf6cdd66d7db13cc106cac3229ef2de1ebf61691c05ed25027e45f75628baa00b3b4c36d7a6bb729823614280debbc7a778741d3174e7dbb3dec92df44034c676f48c424135345ec36f2fe224682b5880e43db184242902abf338e54f38ea6a7f436e2ee74517d66f1e484a0a04ddb8bbb000148eaf545f39566b015b1b12ea234a293b69807f9dbf5988afb),
(0x3891e548718801ad5620749f1351830f21797479a855d13f68ed8a64ef22ffc4a23acfe7836f229851a78634385ea0810b71a66623cafca0924c70280ceab81445645a6756f3660b7bf607ed391bb157347bc9e8095743dab1e2fbf0631bdfd6872342d0776439802e7116e39bc01cf9a81f052d3cba5963034f846e4ad9697afc99a32e17645404c0512a25e0b3635ac312ca98d5015dbfb885f1f29ee0cf2f0ec03b230fbed3a352d46eeb0301a6b4a0dd19cc7b0cce221cd516f32f70d62a80c8de8f7443a83cffc20c1750467bc8e8ff443f9b172be09186ea05d12ff0423e92234496b6a8e1573cd88ee3614328b74ec5a75a0d065cc33d662ca5cd0787,0x2d9b08a2938c62d93910a38ec94757b595621cdae6802d6b5bbabd3e5a6d9e4a54aab86f8619cceaa423ae4a40415d501f38c23e1edb4d72986d6b971e000388f81f091a510a9498d412482962ebbd7ab5e1d86e88f21e89e3571484b9f50d60fc1051c90149611c28da270513dc08394cb43686588e08afcb43c7116ac087d0bfcaa959c51a50af2e85254c9c77885b32c2be7e6484a946075194df9f20a7002a3b8bbe6f9d655c38a9cf06da7a198a74e6ad218ebefe96fc65b814d543513c6fe01d7b6b1bdf77ffe489258aff08ae2bbb80e02bc81bb9e662d0ee1221d9d989854be0970ac3824db0e5f68a082aafd7d81a6f77712bc1d233683ab4d12e0a,0x1dcf44c1ec7e067bedf6517a59ce546639e6e10d0be989dfe84014c09846a1d96dca55b84403633bd8e279a9ae10e551351ba750e7987a054f610e61109b8740c9a8fa546c89b2101727506ac96085986d008bf0654277d487f61ea48092af07829addbceb3dcbd0b4de891cc809de1b042e77bdd2922910da2a25fe3ce74fa5dd6d4a3b916600ba2730621058e0a6318ba23a988e964f7103f18c79c3f0328938c451d46f238a0e7159a8b19241b497c1199a478acfa0ba3f752c317adc9301ef6105ef412a29d80f55d5fbe43f8ff86e10443e69c709ac75ba3d2afd87f4b7c12a7c2225b9dc521f1eb2cfc6bfd2253d0e7608cf9e0438d1752f98f55e7ce2),
(0x128fdf3bc540a08ce042a6443256bf00f6fbda37eb3c28a8ce6df1691e777bec853b4c37f7207759facaf809227f0caa57c14a9983be9ae4b00114cd243d0466a6c4eda9e887dd7bc4acba99d6bd16309d389e402310a243c25e7aaae0852572645791ec672ce2de0f3d1b82af1b0981eb2a2db2d7ed25547d161774308f569c525f7046498d420f6ea664df736fd1e63701be1edf8b1384413b75249ff47579de1b27746240d0896fd39293dd0d9fe007d4a802bc9e2c077ffdd2b3f74227eeb72308dcde5a09f8ea71f6dacb85e8d6fc9e60fa8de210d92db9f50811ea185b4abff1a1ad5387342a3523636c4a99e9b6461e9f1f4a996377001b6ea01d5441fd,0x0,0xd4817f78511da1ebfcba2c757cd92f62460f5ac08ef86e85c199eb73ab2e8dd27fbb74a0d0d9be6d69e0626e410f43e5a62772cabdaf95c02e529eb3dd6838e807d5414c82dc7244f10f0bbc4af84d020ac6b070a74a319bd4369eebc584b064134a65d1fc8e0f7448a470e138d13205f58da434f24460755f4386d51b542dba91a9eb3985b7d2ae8e7e2012b26bb339150ff887f174d1b0339f9332c069d701f4efc59f42cc670e2eed79ded744efec00cb7b71070253bf0579d1a0eb30dde3ebb4cfd5a65e7871eff2899583029dd27b73284ea921ece6c129ed15e808230513513a75c6ac9a5697b4507575c36fa0ea9d804df32670f1aa7c6d2ecb007dcc5),
(0x629c51ed87e754ec6762134a4b6cd6b52019f74911af9800c8a8127e71dac25883cb04e950dc7a0e045645b08742f348f232dc4f8be496dee705be81d084276155f62e96a351c8a184d59f5144cc85e2433cc8b4ba485e07f895ebabc8c356efb5113737e41e753bb0f4a226423fa282315012c61b1bd650d8855c9941f97c1e7159ee9b9a9966188892ed3a231b1c4398a4aa9a22cc07338cf4d46e0d4077ab8647738f97998a0fad760b8291c82d323ff04f0f9f46fc0545b46e6ae442aeefa52c84ade7a26b627872a694339fd243151b357e1b455606af7989f8b56f540541194fd54496439d7b82ac988983301264800e516c946d897c44afea06c821e908d,0x2e0fa69c2dfd249a32d02a899546f23d8bad928cbb397cd44157bcc6f70e6ee92a21c91da5fe321a35efe3215a905a61e509441cb5a0ccd2525f0175abdb9f217f082d06fbb6a6fbf8e5f80154a23d1d0e3d710a9a5db1a1d5875b002a155c71a3a313c803f4cb3e04b2ead8ceef6ae8b83ca80c277259b9a56cebbda50efb22b0ab3cca046587e7a6f6431ef4c326a587de6ec61db422b3cd5e85db2e364075190f4b98c382430e9dcbd1b3808c5342f0e98eb4c420b4d192306c3b74b0f9ef3f5eff83234c9a4a04b6491e03169640a3faa3c5e429aa11565553417fc8ad14db4c62ddc3aa29f56c7b8f7dcc604f1661e54cf693b4483884d3696ea1c852a456e,0x5638c4fc6a3c4f50267ec4827281c617fce3ae18ecedeb35ef1ecc53bcd5eb8ee88b17b47f736756f3d419376d9818e14dcece2ce1a7a9dcc45e50bc77cff5ce79135cbc18e8e9b6b86347d7fad4608e22d158f1f52328e1cbde2a43905cb4d348b8e65d2e3c31aae922b979bda8db74d8291543b7b023db6d746f7c0f77f8fddf6b5292f176f2ce8086874af84c4540597fae8963e02102e9257faec525dfc843fe93dcf05477dc6f53e1ffea8bc4734255e258e925835ffe0b25243133ab71233f5e98aaebeac764035bdd0d0192cdee605a1c15a15d7cad6b5ce5014737c4780e3eaa696423a53c9d5bffc4ae7bde0cc953efc96d1a8cb72f0461f802c1e33d0),
(0x46903be028afd914ea3a7e2db9d8f1e3bbe894a39957d6950f95c4bbdb18b9f1b6ced693b48cc496e7ba7bfe41ca3876c2cfc5062beaa2b5a0f06c42846590edf6b319766afe15c1143d9cf0f76b1a0dd87d0eded30ca8c95431c793fcb947c5a76141b34e8c8b83a6b00dc7c087e91989a97c6f2285fb6bf9efee32eae5b68108b97476456e81ceb960c7bd6901f9fe866243ab85e140b26b46dcfe0b8f47928d7944d7b838db61010c118ee7e11efddf70e10cf4fd423cf0c9d400d610821cca88791c621d9123801cc3ceeb135969bd330db8bb7565cb9f0ba77f269f94d37e3ee54b0cd6cdb978fbe603292aa32462166318eae322e5098fe3fc3f51951160c3ed,0x2fc4f4eb4a58e465fab8108e193c21e0763026646ef57761941e929def1400bd5fa6024187b5b6ea5e94c4fccafffb3ef9bc2c0241951a172a978a25829f747be5c39781264f7fd47ea0f790b295f6ae84c4ca45ae6568b5748879ae9d726488ff82d3b728be964f464add618dcc91ef855102e054185ffca95959817363a19b6a93ab55da6801492120ea96610b10ec463cc79617696c31bf21b6c5d02168546921dde3e4eb2f3c119178a66278567e319ab0c973efd294ccde0cf5780b6825245b13eaaa0e868792499e2211c0c2f7076b60e5c659f8abd265cd36dda49cdaad3cb8d459cb873de77c304919650f22edd547233c9629a43ba528c0b92d0573fe6ac,0x25e0a89f0534d5a51d016ee183558e93e416d08324ae3e45f8e26816941a1f49d81341616e9878de6cb1e12a88e03d4781025c61947544c8177bb737fb18d64193135c37bca4ac85b224440535265b28a2186b3834ff07b2a2a0cfa25ac6716ce5e13b929bc813e0c750528ea4eb62d85b8ec31a5224453bfbf2672ed8ca426fbf1b4e54a85bda8153490b93752e00a9a101267d1f899a68ce51d51bfd909761e846151c01071380f4163532ba182aea51267ae1dc2cb5a93dd002da683c4e50ca6301c1ff70f9fcce9d8a0439dac8c8199b24ac799b41c22544786cd455a41b72d0c894ffbdd667dbf404f5f173df2903f42ed22ee34cf874b38f193e89777b32a87c),
(0x2541161c907b16f3f2c971add4267174e3ad02b97f6d47e222826a25cde445eb852ba3796b4a71aa4bc78c86746beb5f734a015d0a1f9877343feea7fe363f4c2246fe696cecb52c37d7a763982023795f53c661d41ca6fc8adb6806396531cc722670d7d27063883978e2c67dbdc128e395e31a0c920c8539ac941a11d3d7228fc3358f2c1dbc847c1f213ef4c0f6fc2898d552da192a11a12e4fb7645333cdda4ce1d7de85a71b3fb09e45534a6e5e9de1a8baaed96247c6b78a3ce4fa2d3e6bf8841a00858ac29291a4228ea970946e1a86a9ec1fc629fd8d76a3872d964e19a377c059504b8c566ebb57b25e5bd8e7fa65eedd4a17add0d5b2389f574bd4da148eefdd,0x15b499d5812f8dba005a27486cc2f4deae813eb51548b355d163220de3552e9aa26d1d05c412fab2958ea2f822d79935dd092c93f97492be95e3ded8c6148e8764b0ce1008900f918f4291c2e06606021195639c46fd2f4c6e7043c76ad87dffbaedd13bb6e65aa2aa37eaf19bd91637731ff1ee9f5540663d71ecded290d9a07049cee2457a9eca8fbca8081ca80d31a87346405b8acd17d945095acba8b410cecb247d9ea18c890e8ad9710fc0ff82bf388b92a29881b6cb061a41e322f1389197b07aedd7d3b0168654ee468b2e2e9b95f24359037181d5a541608c955cd57c72e131eb2f0ed40274a6b5b3c85212eb2364e04c17a6bad732d56b5857d873a0ba8cb405,0x67218a8ab8e8c024ce89040c4350b8892496fd5c780b824b3d2e6d80e10561eaca2683b9d36ef49c03ee0aae8381ae7736bbcf357580c319433976befda38887348a317d53012c5052af26883a4ca129e0ccae123ca1c039113fc58dac717e10127615f8af566ee77b92d71000be889fef6f32020a89283ee4c80d299ab6426cc53fb6d8ad4de923b994efd5d7e437ef0c1317b832dfc21e09b56a9e29ff12cffe0d9fc4995dbcdf59c71d15a37ca41dbb4a9b6a05483fc519c0a283798d0c481e03edc36e71ca4176fd995bdecc68bd1c8e2fb20e225758e3243ccc0b48e5fc05e9a94c0ae9aac61dec42509cad37f74199a9455c34d5b9c7189708ea2f985324f8944f6),
(0x17f5d5ef2158c828c0c8d0b2e7b2712233588d3647d2297a7d9baf051290c5a33fc2cbe25e6dbf6ffee867de295b949eb3d8c0a650b92ff5b95d76b1310c0ad4f39957a2f3eff4aabfbbba3a947e94af5cdea3cf273266c2c3d5b74b49510be0afa4f1b77bc8bd523f36e62eef84c5e8a0516035eaa6ef41a5ed703d253e11f6d77847d00249c9ac4a510233f2cf378b12ca359f6c57cff9ed38e7e3c590a0baa1efea888289052a143fc5fa943996d929869a7df17f1d6b6a75f1e383475bc4c97c5105d4d6708265d833c3a9d0411cf1018ada6414da21e47fdf40ef73aff06bc674ad41bfbe1b0443ae477074f49b04ef5a278b96a315569bc8c31dd1f69fe5e6963c13cf11e98badf,0xf345af174b43b82db1bbf7a97224af1bb2cd8379707b2ff460f1ad7a4cfaa459579d87c7a00b2f8159913e3f1a6b2b5149ba3f80ab35e0d89f5849eef08e9485b725c1247194b1af7df5b53c27c5d1963f6ea3e66ca2f23814c224359ccb23dee69a09260a357590514194bbbf59f622dac69f9249dbbe690caa09153947e2d36f5a6a256e0f9c6d6d11624be40c4ff55f1eb411c4127782c91f2267dc08d4a27ae8eafab2b5a093d423d23e47acbede848798937152d67727af5a8b0db395f236726f5346fb593e819d548988b36509a29d5741426fefb3f1b5782165868ee698bae87f49ca318b699d69673c0cc9ec3e05b69924d5bc9cb370baf702b568948ae0a87b80164df4e793,0x17766592c3ba077df5930dd235403ab61dbc6143666c1425b1cd39e1c751e8e85f8746ee37486596289e18eaf5339c95e679a660e7c67c21436d74f47021ce9e82f02a07bd5694e8dd12f758b4e7bc21e69e7d8c07105f8e0d237398d77d9ae31bece673bc2e698958b43eaa37ce2c8546eb1e3be773899137cbe4fc3c034e8ec5500401ab2b8c3ce3ac4f7f6af4cc90445adb08100ff32b63400ddef64eb680129a495487169d9f13bb009ad54346f495700136fe669aef4741a023f014000d852539080a2d5103fb9b7471215c50b41e500be4b48db9930559967952c7b14996fa15bb70f6cf7d2ff4501ba71766047b5623af85e0d0fd54b4dda4e5d4195e2f25716bacf26c8f69c4e),
(0x3d2e4a61c32862ad7e05a8c44af9a9857c04ed15197e7476f1847dfdc8a4370a8f009c237697a74d0e3eb3b36d074c4b4aa2d20fb0fa668dd5fedc9abe4e502dce3cfdc6cf507af37f5c1c519b493f68670d9db0fac3b1e6073fbd845802dd1d501ddf0f79d5dd6b9f983e88499e5f0a6d41853dcc4a2143c907bc1fbe0236f3c056ea61010aa02a2843b4b4bcec3bf7367c2e79586c0fd170c576f728caf15054266b663f5ec14923fd130359eea82987b2921e111a25c076cbef82a6dfc5e21b419d5df7da8c4717f08ba2993561f24199dbcd081eee1380198c82c54b0776d1a9ef94fe3de502ad712809ce11b1cc16edba2bed8b082d731422203ac80d16fe045d7ea68ea803863b958d0cf,0xad0d10dcc7bd26cc7cc03c5efb04d592bfa080988c6797e1a7fd14eeac4bdfb53cb5315b2e7eced574bb77ca857b59b0caa26d5e4f83ecf2ba8e16d42d67eaffd14993e650f782436b00b7ad61b5f47d6fad57754b5a4b460ee5effba50484a23d688450b3dc3f6f8f15e6e9e2aa0f3706c263e799956f9ca71f248c74d409604c68dea2b2e8544bca17e57f8f0c706a2ded8078c07452bd542618b58619ba16c83deb2adee712195457d9c8f56be3869f87470ec30470777ddd8ec18b949e883b80126ec7d3a40dfafdb33b6fb82b1f1c6f592812f7e3687b963ad79f5f7f1eed062e90aece41f6bcd69cdaa6c05ea4c9b6e2adad2644f3bddd9b88772e596590223af3b56b017feb89d9374d,0x3469eea29f4ed2751daa500baad7eec5305acbf32f7916af8f96542aa4f57eaf8280fca7ad2bfa9050b9b1dde6d1a92d01b58259a0eaa6bc7f8b34e6b71035f4f71ba9f208dbe30da630b19d6eb8aceeae945c01e1171acd79296676b9d2ca2191d0c4c8379112cf72df07959302c716e7d0127e61b0c03a497fb9963c36e3678835b7dc2f848ea1868357906028ce58af2413651a6c83111d80dd831eeec89ef012f69d840d3fbe74a1d215aab2755566944d23c64c497fb60bc130877a6f31de86cb380810a6a2b97bf6fdc694f2489fa15350bb314684ea08a71628670a3c7760a89ce2405fdc17415b9916db9a78dbf039b6167dc163c0283eb5209d4f87e651f6aba6563cb0e2b27b4df2d),
(0x1959ee9765cbdbd1059158721bd4f702e92f62ccf363088272044b6ca507cf146898c3c2d81dd7b57f76426a69ee5358ae048b08bb6086f7174761e161199f6c55f680f45583183d6612def63ee75c459add29eabfcd8f46e9da94ff9eefca473ba4cbaff7b71ac67ea6c7cfcd38cf1fd81d0375e716cacc0874abef5b65c70d153fc7d10b5c6b14cc878b90dcb44bce313992ed7a31291a603d5bd119a04d9c55b3f5b005cde81b8748405fd6f1838a81c51ca7473cb3254103ab47a4c58a96ec9b1c7e0bc813f5330bf7259a57b50d398b76fd181bcac218c3e64c4607f5d511e85050953faf575de13ec1325c24bbaaba6aa777afb09b82b2a1360fec881335fff57e49c64a98f83ea338e23a1a37,0x189325f49961f8ff1564330ef8a00d13f060f16cd07f8154f15a0422eb04da2e1acffc92ef320759245c5f02515341c3b8b8c12d1188d3aae1d1371efc06c5914f514b5af6f359ff2692771b079b4be4999e647f4bdbb5a65deca7769853a5808c8c4f677c9aa9166f0d2b84dbf5a4312f013a801e4870f2d530be19a046184de1eb2b61ff7b6d9a843af38bcdfbbee8c938deded46ac28e710ecf992cc48dbcf799eeebb7e4291fb40e3ac25839b0f53b9723087c97c505dcbd8ba47f3b76210faf9f983b3b762f8030e5eb76f815b29c5a424a5ec4d482cddb29b87779e1455b8101396568f86a1dc30c591283ccb529576141a7e19775723c3ed3125cb9fc7dfaf1f8d4d911ed4c884eb3490ed7ab,0x15d328dedabf461c2572a93a6306338e54bdfb7e5d1e51a3e1fee2fd82c338af5b909735a240e1886368f8e1b680c8d64095f31b3c51dd9106e70896360e218b7dfb97b5833f3c40d51462ffa26447a16cb685350b8ecce0f4032c2b4415cbbcb298cf0e22eab814c6394601c304ac80c2c1ba80cb2a43937e3c28d27043a6c538a06d4473d3a41b991bda9f28c6da0b30748b77345aafca404ad77a1c798d7f8c59faa2a1fff1625d6fde82e5c47abe5799717c24ca0be3e563a5f26ee0c7894959915d27613247bfd7388f022685adb9d8bc719fbc56b1584d2e2bc2479156c1c74a03e78f374ffc2441462006eb048b07d15a5101d2694658217f8d0c8a48a14bd23410461cad0a9f93f7dffe1cbe),
(0x15597c0e7f1c46042790ae867f421d829235097bf561961f2a091b77970fbb215aaa209ee94e83e56859a5951da309f5f2c7cac7b47aeef3a7a815836b8cc7cc08710d5747659f5000ab95cd0a60cac6e50a52632277fe1acfabe72362b7ffe75bc51b6128686648aebd7796c8268f3234714206c89582642abfcded57b9791b0e650cd6e372261a0e353d4a0862d27080c6e47b0da93e48c485050bcff681ca7327fee54eaa095ce36baa6796247b5179314d2b481dd24effc671a1a97c6b19ca5b0db1b4ebbb522f00c972e17fa48e6fe80ba686cc9dce8f9dc9ad2af56003fdc4d59df7b7d45e3aaed160e2cffaaa3dbef2e89fc74dd3d6846dea09a11f2c0ad261f803e3e64e459bc99dd2675ac1e0e928f,0x10adb31b7d1c493868e3adc67626b7bd007259effba80491ec2a2370d0276285f4b9918afb01af21894811ada1c3227d610070026e212b67d2d32df0df0bcd9d9a7a6028b29d10af48c009f267abc1f4876ec92c2f9d277c5b042349df54362828e4811d64a1b519bd5c596792eb58b9b56424fe2d4e71218ec00cfee5762ce4ef638cd1748e3990cb963e0b2e4eece9da2dc3b613f37256429fc082994fe0b8bba8f04e6c66dff9b520940ebb4c50cea1f38dfbd79cebff59eea589bb6f6da14559e9cb10b972521bed8d85f9f5165f6f65f378e65055982eb4c0516267a1d9d63b5b32fac355d06f98919c068dcf4b860ff174f4f813c02b30d1287f1c2cb331b9e5e2e10dad85ea43e8563fb57c046fb0b1b,0xd33d1781bf34716761f5485e9cbaffb4fd78cdb7d3f3800d8486b221e33c59dc6d749526d566265364b67426f688cf91647fd1c0f17881a6d61c674b89de8d437984ca228293daf1c912c7dbf802cbc4ab0ddc98e7977a5e4c8387423f3d084b0a8834cd5faa75d011b7cc46a9b2c35fe3dd2e484423dce32542ced3d713560063680304a3f53c112f90008965cbfa981730cd8b001e95f375eed038aeec1f1be3d27f6fd8fb3972c95eca14c8e66efc1e78984b22b259fb70085f8f3f4d5165d804b1178cbe8467638df4500dbb7fb1d9ef445a00f9d84107b97d883e37f4d2d76e31207bbe76f837e291d9afd30d1ac7b12c649d08810426fe23b66f2960bdc1ab217928979b0c7920ff8899077d73db9b06),
(0xf8d2a45b34a47810dd2e0972afd3964037c54a72608d74b462f207a8ebbd07ce980e1d4d16d0df70c7207ac77edd520a700bab30a5e7f0f3efd92b67eeee7e618934d94d686907cad7433a623f4e6aaae1491f4a0d118b0e4a155093218c8b9e7ab68f8ebf5a3f124c43c5870991488074c7c397446c82def042b059faf7d58a59e1396881954b35c4b64d5a9d0100f637bd90d4239c84d8e51563d7f6df72189e819dca1d73f43fa1d471a33111de303a2d6e7ce6959cb2a4f88f684e77d1d41f9968847553a039eddf7185aaca5dc1a8d0953db544e5386e532333d91be8c9f280b459146cf82a1f1d217f8cf6e2b6b2eda3e3f8050e8e7f70ea13fb8dd24ec51bde610e6fe9c5d4dfbb706370f15c8fcbb9bea7d26e8547,0xd40430b084c49156faf038c4c4906d6ba130d9411372efeec1b5d689334fc0e9437f114479d6e9e554ff11a88c86d0b4c3ad3e4cdda2c30954c2701c9b123bd3fd9cea1f6039bb1209e8bade2ed4fcb71aa138dd6fde15377c869b3a298af942059ba62833f5e8f2fe4a448af35d2f640edc6a680479843f1208183cb3089d5cad17ec018aba098d51412d6685f3e23f5c7450b0d0fe12fb720a119151836b3575b688931f52e495c0ac4f616d675c3f00e77123a0f7beb351d8cccf67ce4a47aff5a380306c49e49d3e8c9b180bbd32bfc46a26bb0a98a4cbc230bf9efbdeb120abb9937f69b707302a0b5af2d13298c4e5b57b04bce39c3b7f465c7f2bda89638d91e6b074eeac94b3800ce0e8bf7048e5b0fb82162d2c24,0xcdbdfde281dbf57e2ce98e659caaa9822d56a0a7cf629a513b6c16e18c0e3bf77c3604d9b29c7a9d4e5ff26eca22983d9f95446b9f778c3e6024889bea326ad56625a75556ec78f8b696d6e4ad872baa93e1ff5bffff50f06a64cf6c0a3d96169194a7ecb3edd61ea26d8d0fe8ebd1042e1100b4835d11ef87a17da4aec69e76d0853c5b76c56ec790949b61b4fd00393a42561f3c2e82cb3faa5488172061749c9db5182c347ac7de3531c4226b40fbf25050bca92c74741eaba975d9191fc72c9354432a7eb4f0337f1565085635d9240e3548437f5c9c0ac052d84a54298cdc1ac15f7b91a4c9252e482c26f753c462a76bdc2029dd08362e94ca390b97bc85d8aa165292068edf9749a1fdd8bb80afdd3346c684311976),
(0x1f1a548b66948f021ba5c12e55fa72c806f8a94e4c11ae968c5e40f51d77a0f9d301c3a9a2da1bee18e40f58efdbaa414e01756614bcfe1e7dfb256cfdddcfcc31269b29ad0d20f95ae8674c47e9cd555c2923e941a23161c942aa1264319173cf56d1f1d7eb47e2498878b0e13229100e98f872e88d905bde08560b3f5efab14b3c272d1032a966b896c9ab520d6edab4f5ca3344b72fba0f8f4e53b1ef7ff173a4e96a9ba0726e30673cf44016af98e2ffded266304a05f510d9461f5edde6bae359c30c8e7d14af952443399f146baf253e82cc4c1a3bde2012da6f6060a202677a2804066407dc94cfe1e2e0980a190c1680e7f40c84d7185046435d950f089e077cbb65cceb648b202e986dc4a749db8462254ca5fca19,0xb16288520806a1359b6ef2550194d8687dfb8b610706f38e2f089e73bbd1e75b99dea421ff01a2a4b04ce5691f86fdaeb0cf5532b2a50e99d6311d6d6ef547665dba3adb15e65d62d024dd2b352343820643cd08b03e68038757cd41314a5e18ada0800c58a46062b92e222a44a2b7e64b27ca9d40e49b96e61adb3ec90f4ebe794f91ab819a6cacfe9649d473ce726a38a7256bfd5b8caca2d2fac024c0848ef526a21186751256f860f47343fa6bfa06d8beb9827d9a7f6b0f3b6d65d49df74b8233f1c16aac73cad2de6c69c863796c232e279416dfe87250252b40775e91a54040743f4fb43e3d95efa482e64e66ee2bddda02d8f0d2a7b5d3fd27cd37a4989da1a24678042a0c1437811906731b622f409a9f85dd7a21,0x3eb4b1518337927e833bf862b3676cf65a843e14f91332f576e648c619024f10e2a7ee030649ddb9d07ffed7742eb9883a4c8313f6104ace7c9888c4b2b47265783fb24cb8fef40a6567835711b12078958389bcfe7edc499da4282add9c33f5c47da3cd30b88290bca5399aaffeceedf99796feff8ad3ba7c9b604811f94ef13b5e1eae560378a85b7a90ce108f946d318f0a898973780c956de031ca5f51c293023634f922542620e09271bc8b3b9b8e74839c30c564e19e5590b861bf8931ab73c63e14513f422049738a298151bc49a52f5664af267ec9da98206ec13eedbca17eb85b657b1c5f6c32904740bddab342afedf9c180c4ef3f1a2eb3f33c1090c15f671d3089fe5b10a08ef19d331e01579dd78bef572b75),
(0xa1f0a8385e8615a9c23ade78522c4c1eb6333a5b10f0ce0d479fc752704f187b04ea579927619108d0838bd654256abc9e1ce1f0d8e9c9a8668a698bf6faeee67fcddb617fa9710558b5f71edd409f0d869fa47174f1207c40a26e0ca0148a298702fcb05dfa0a0dcb713f95d2cdb197bfb4d669daeb9afbb1bc87f66d4c07c36f0af4b95fc4476fbbe1916fb313046d0a0b2963e36f6eabae9cbecc0ed38cc3bd1d40f75cef4de28353df048b9fa79d340942de7227468c8ea4e5fae659aa02e867f456be30021cbfd7cf933fceb54a79843ebbecf54e75a336868d6abee7e5432d3a225335807493e7bb12afab56e867e040f7fc9afc1432c29df5d9596b0b6370ed2148ca9edf6c2c1e2a69ad2aa913e2b350cde2e3bb79468cd45db4d895,0xcfe157f9baa6b08047e5e869db5e0052cc2ce2b5016d29678ee637b3d5c039452ce38cc29329e7707b2e756e7309c4f5f325649635ceb140985257fba4bbaf67b472dbba424a18bce6f31b4d3d44da46dd2a929b81441bdb80fb4a0ba94650bb6e9227b6ee195aeabe17c156fdfaa85de31aaced9a72417ed13636443bf4e2c88003878bf7afb7ce67f0eb9b896c99b081e5f58532b6da66fcbc74b77d7c1c0a0fcc4b44a02fc37a2a2165c98266795020761db359357e23d98d817a2bf67ca865bdde94f269bbb8af44c6a86767e986e2476d449f010ee2022d56474075825cf4a48dded56d311763d3b808c00a5c6d8cf52e947f35cb8dd64061ca681cacb439bf2f701ed15556f29d98040753e9747a72c739dcafe2cf2d15e76df033fa,0x465acba0dca01536d31eaa2742d6a086bbd47157c98349300d9b15d123c38b431acca94c113aa54966989502b11a066a2a98b353721549fc8497de2739e5ed7af99dddedd7e4c3478997897281700dd18211d6d2ca5d334b17bd9fdbe259d2ab43dbcfa373c91bd5031b3de0504f32a9ca6aef3cfd6ad0e044d3734114ad6a9c1e36c6eba74e54ec375a3ae83d53a19e78d3162ee5bcfda19f0cfacdec330a80fea57fc2bd05a0bba84faa83bb48e9609ad21d8a650f687b1dad59396561e3d31b77f24ffe2d67de703ddf3bad1332ec31464d326e3eaf55f9a9531cdfaa25d9190f0b75a0fdc05a9b484d50b2abd0d92bfe284b055dab82abdda7d3d1765c3d39a4fec1b243dcdd7ffc99699b9642d0c57119ac140d0ca8774588a1759c43ba),
(0x367f4cf12bf7b7f738d8e7a59beefccb2e2cbde422b94ab0b8ceaecf609e6058145b04039e8f5a57979ca3667049d9fb9ce255a01ac020610e82df12042b5fcf5e71a29846daaded894181eb742eb370ac09d695d7cbdf73334008eb9b8a9b31fe4f487b89a1696ad2e43529f4a46d8940e2e301dc4a857aaec17156e222f509d7adc11221d20d6cc9861a744f42429ee1887ca62b348bec929b9263e3715a18d42d278a4e8ba1ea6d9e782a21ab4bd03c4539df35a5219e13a92b15e0384477364e0c060c653a080200d8265a1e1510c1b260669c2a06733b028175aea1f6aee4afb8efd3eb9026d52a1949d356bd4f6044acb5ee49bb9cd684e8bda694f66cc448f211da9d44a7f7190f11d57f137784c58f81c6f735a6bd6fc668cf823ebfecf187b,0x299e9324bb6f3a5e791fc4b9af639f35ea1ff152e1fd96d8c3c9b0226a661e244cda1317ec9fbb70a242ed3f5ae74b500b1434a0ebc5b3d2057e9b555ee30b80044709fe3a39d98f620930e62ad769862fb2aad54cffab21b84f4aa0c1213ef483406094bf28f4fd574556e85b1bb66165361f2fe7ff80e39d2598e67456f5dce4d05ce0e2e2aaa185024429b715010d5815d92897b5d0b941d3faa4e5ab04b10244949973ea870d899a5bb7ece847d67a076df94a65342fbaa371ae4fb99fa1e55b2c225636d5b8ab32b01d6516c64cb5474ae6ac4a5bb6c5a19fd6868d01cb0f0e653a96f39cba15a4f1cc80d64a4e5672e8e8a482dee6d761079b2a9b068b464ae03215da3586ee97caa185acf265651b1ba6ced8c3dd58fd5b69b56fcf9e4eae4fa,0x1df06eeda1f9a64e1d003e28275247ea6c2b6ee8f1180f001499e94068b4151b28143d5d3de2c47270042143b4b55d5e65889b82761903885ff25f7ca3c44c67354f190ff9766e8bfb52f9cb3a4feeb2f4a5dce1bbfecaabfb032625871f748b9f0b254a914aba71c947ad2b3084902a33d58df6bcea3da48785a43a038389c054c9b604e233478fb75a241fab62fca16eb6d327b744b658c1171199781bf8bc734cfb6f872a94d8cb4e77e3c25df2a707f42c226840064d50370e01a576948521d9cc696e7a43030d8cd9c51d96e7c09112230e36307c89d2a0935a3d32a5c706617d80cf4d9d88ed980538f1d96434ba9337143955497bbee2c13eb7a7cb22441fcde16be47987e5cd0be526004dd57e43581d1d2d5b50a60dae0543fc29a2cbb4267),
(0xa63f140786aa2d85f01d6db84a958ce3ad87f65afde66d7f0c75303a985f484d1b5bca7b80afe0006fd9dc62c5eefae43ce2199ecbdaa31f922dbb0633a474de2a0e4701c342f6e7d9490d608bf606b6227362ca0016120b2c657e3d5abfccd9b6f6afb42609485ee4d5d097532d6e2ed91e3d5f6fad70f45da9e109647d1a4fd61dddde3824e292426d56019bdf99c9f852b63fda2a65597d775a35971274ac30d2a701e1406b4691087ad23a252390bcd6c8a4e4c3e4501b6fcea484272b33e7c79edea77e769849c17b049d0577044b9562cf8ec50a1f996ca7761ed9091dc6b6b0fe0343f648ce4f7367d5903257e4cefe6614ff5d6b941b52adb3d65d931247a18b68499070a978d3b43561d18c51156a4dc270c5f1739cc74e792554eef4344e181a9b337,0x8fae4834402267ad9c805860215321e6cb24da259f41b777f7b109db5fa0c9e67ef726244a29bc494d7c476ab0ae009893b567b79ddb38e19e73f21f8b55afec6fdd1c793c64b885f883100fa3c5ffafe54acbe0cf441159aa9aa178bd792c9f7f29cfa5123aed8ac1634a1147171802905ee038e9c8079fa9c25e640ed8b9eb5d5e6d7545011ac33117bab99e1d7bbf1c07213eea18e15070b7a1daa027eb19a8991728706c720652a08b262b637f188d255669fcae08073788d8a191774c0c84f53417a68a3f985c7e955c0ce7d84d02d9ff0843b9758ca5a7ab64275fb0755554b4d72c0e83f1897e8c9ba6c1a2470564c78c9ad263d4760eb3082b960e063e3f9597fa4ec89a77ffb24696c7594105d497f9cd37dd4acd356f72cfaf7f2a7e0eb9780dcc08d,0x207b5d02b41b5d4be0319a4c0eba0bdd518440ea008fc97e395007e97b55dcdfce781dd7905b22f71284b63b13e12be0b9d41fc75c5a7fa3566d338fdda63468f31f622104e9ea90e918baa82c7dc819e5483d9d79d3d3ec417805d0ffcf8515ab851add6e2c02c753138a500f5f3d755e8dd6ce37575f8f9d02ac29be54d4011030432de928be4cf6df403f2ce751bba106deec3d52341de4877b10b1645940f764a03c500e6f901a1d60a646d07801e1e6474d681ea5572ff8c0c5886a3a3412a267c58ac7fb04800ccd646163598fca54654a57bf039c5610693fa51c46a64605d45b4721fdd3878859401340679633278db7066637388a04349c08faee1fdf0bd66679a0437f6de42e9f8b901da2afb6f5c3e364b8bf31d0665b27ea260074091ad9cd5088c),
(0xa259998f59823074cc7cbd25f8d60b965776c694dbf306ee122a711938cd0c9b4cb7a3bc9babc0c06d3ac138754b6102e374cd051313834cd4c0a8a40e6e9a20f511f157b8af651e6a31571048ae428ddda4ae7944158d9ee95b1d47ea9f4e0c9cace795ed2510acab78cdb3c73a5d99c00787ef330f604ea377e5c32c222bb1f7192aab02d40542d4dec5fd92385c2f3c80c5fac0f8f3963d6a6a264c1fe9f883789d53b448f11a52d10a3892bd3ddc39a05c0c0314ac99c47330f7bbd771246ab7f1ceefbdbb21666b4054f955509a06cfe86770e839ee618cd290f099b3d68188ee5172f119e8c6a900bd87a71dac8787f8579afad78b8c3a252313b0bce5f44f185cf7b63397650b6dcc2044be632402da187469c667a1c3383b23e91ffe6cf94adf3316847db,0x4a226a60f6314683f81410c51a9817448578c3edfbd821d1051dea9613e56bc5445f346a473c0cb90ac3ed8f5e970520f61728b4bfc7bafa3bde1d6415cd62dd3382dbe0034108a45c3b3adcbd573fd42e8da534c63c0d58d7d376e7663c5ca99ff5d8dfd732d25e73bf7001f98228bf4b72c1c7addeef7f6577e0ea851d8acf4ec122c932b36eb7e2afee5fb8578197dcb721da285db745540360a204915c03707ae655856cd55faa384ee5225c2a6838116f75e54bcfa193fd92e9a7740fe4bae78b02913399259a816821d7b956e5829ceae2bb28608da69dc7365989e89e127a0519a24728df233e0381b01d10468e06c0304a8738cf41895ca0d5fc91275416065217ff5dccad044b24d2c58b030c6e141bad62e84b89d7016ec0f88a50d5caeb575273a8aa,0xf767547c8caa9e37d1a855d5636f4646217eee03c2daad05c4a9cad6978ec259c6da20d403d599381add304ab873d7a0a90d12817fe2c011dd3fed67ee7606e3a34666f20662a323524691a06818e0af5eaf9702738f4d8cff7991a7d99229d97875808b7d860758b0fd2a6fc273c0cbd38d43e77b358d06810058965052fd8825efb622109b3d4f95568cd91af7caadc1d431444a03c14c7a22c0256379b9f04585ec800839e3ddd1f27e66c3917c340836f5e68914ffd3464cc51b20df451e69612786382bb52b4517e7f081ac9456b992e40a4f47f239850ce31947565e4dbbd3351460fc0a62d7bb2c3d82284008d5d6ed1ff8b07ab1634709257a811d5ce28c317b78f8fdff3cf7e41e68f11a19ef626cf8b5ce44bedacee02c869f4e22c570fa24341fb27f),
(0x71525e8196c2ba19c764de0d2bedb0d69d36a30cde136dbc84a30c8fe6fcca7e53c1055a92e8bcf58c7f98e0bfd6902e3fe8c7cf67e8effb060c8f6653752e07bf0fc973607ccce121f4b22bb922a8120d009db4b2044a1dc67015ad6fe6237fa250b578a51fee56a97d663d3644c718e16ddd2f2910c6ef437e00decf1956d1b9ab0eda1e2ef1d20038ad584960ba10c97c6c58142f7e133bca95b7638de3a6b45ac3ea18be36f3ce0747c73f04cc70f71768b9d13b21140c76f46bef5a1fb81ca1248d30225832b0b80438b7b0148063e1bf02b6438a59fbe176ab90082ed2c3e1c83f37a9809fb22ecc9201b77567be1348ababdbc0e873abe2cb3030f2b173102533e1809ece9aa6f0525893e6dc0d3b03829cf3e7be0da77948a599b2b51dea9febd5adb5d3cc62fd5d,0x61d8672a50b4eaa3719f7259797381d595d7946afd01888242ff9014c03cd8b6d6dd407569ad348561d27b02e747eef569079bf45b325ce3b1a93fbcaba6f6146d5ab32ed589d925e5f0ec39071e8e7cce17d43e796d21ab60e14ab3e8431585ac94d2f665e9c9633e360cc8392b8cddbd763e0c20f9e2b1f6f69084cdf4f3aa60bce33edff4167ccd08ba4e6826d8910a7d61f4325cad6b888fb5c2e985808853c578b71b5d80f8378b2ec25648e2de18051479cbe39e012a19d59267158cec0cc1764def4035a769848db4907640d55911b3ec5a117c53a2cc09d4cb4a25c71ba6bb29f45f8f9bb1bb4ad96aa94796be5cc175d7bed42e86e6d2998c3da67bc12db926e04ea4d5a8ac4e5f54ba9c6e78c64b2f82b639d095132d9104ac22152469c0bba33a9f9e502bb098,0x69ea9f8b2bd56164e48f575e6306787b6ed082c0c0d9007a932b04c5a6f3c051da879fe6549c3a26059746ed782e8ee15dd4de9f97221a22d28f1b9136266be63bb77923cc17a82d49ee5d5d2edc17ecb45f57758c77cd810bec9be70924ca031a871a6074e06881b200d44cd5f7e6a94467b56c3f37e426de7e6945b4e0bcc9a75789b07c276c94713e9e0a0d7c1abeba6962345aa8c39e986f48a032aa0ef2ac7b96ce19e5612dbe193643f179adcd9488c9f5254ca64bac187e8c2e0ffa02b7ba89f9b2e2cff739c60d61c74ed0ac3a0461d4b7bc2c31bb6da2cd5cd00628e6ac44055033048dbd3e628eb662d86901764ddbbef06087e240edefa617c9bbae0469b61b0db8ae44a73c9ed7864f994dc2b65ff103ad19bf6347a30ab9c72d083bd0c895b6eb8dee1d5e0e),
(0xba9dba9fabb8c03d44a8fc104ba0d4e3d9df977f5566e4bf288aa97416aa5e1f74ec2d5c24a5b4e0f3c5a50fe4de3638d99242068f6dc36f8eadd94e045eca058fc69836900fc55a3618746bffc191b14905322fc4d6d93253db728071ccc0efce2a65da203c2cd96c474ec23ce391fd11da29fa26080686028965e099f0e0ed7bddaab0e2ad1ae296454b772e61d6937e70f482e7e16d59d35c51d3a934c017f85e5f8080e923f87504eb5810d5d1b9a3382f954e8563a7646742e6b7f6b333a1407d9dcc1d65802e93ccb71564970a0b7899035e4c16548ef2dc8b11e604b5dc1cdbbcba714e60524a65620ba10873a55dff5d3aaf7c59b0445129caba98cef2ace02b1ce87c7708394ed7f57c4da3086e60dd1ad944b6d16ad45210c228d4a7e7801e2d59e930b5a57481faf37f83b9,0xa60b61905ab9a09a2cbad4ccad5938510f7b90b8bc0bd2728bd75e38b4ece091d7e044d9537244a6a8ff24137fd24cd78825bbf86966c854c82b2013da4e5bc26bf51bfa549e67a962101dbf11d3b11c29ad7de047b408b9f61df8c1f627729bdbe9ab769c29b56a627d105ce3f1db643abf80307cdc7ebee5f663f1acbd255f6c4e2770ff24b83e66599388ed19c7269812f9f02d489ec152bdab00a4120e93510ae7088e0d73f5d7a3f599c076c7d9453586269b5709662ae93308909186bccdfa259eaabc3982888911004e09ad343a7d26a9b6172d596ed8949813d7e11f9458784ebbfcebac93a75940681c62811d26e488237d0212b2d6d14c8c23fd9d50779e5591bbd3d44bdfe88b0f66b5ad63af9ab7ea4950fbfe951c7bb9724cf4c2656c72295dc6971364e8e73dd99528c6,0x98550dbba6d876a1e823f6dc34adb2570614298ab035402caa5e51f83d2bf0373e83336411d733d6be634f9d109698339f0752aace12056479b9b1b3d7838639ba7521e451e6030424e5cdcdfa53e94ab94b12ed631aeffa7c71a9ca68b379e0ec0c689aaa8faa1baa93ee15bf1f464e03b0a535b52e850d1b904da532409768c36ba1edbd9875d06116a010c72df336099d75ec46832840bdf490211c49a881ce246b1a04e9a557f8236496296fdaeffc3c0a04dd0bdf70ebfa4aaea65b5ca239f3c4cc2c2092cd89f6e9311090c5771ca3d6b6f857a079bb2e62c448079acc144c52023aef57003eb15fcd2cda54b4e755fc9f6159d7e5383d1d7f735b2cdd16edbc90b1d1170e9b0eba9da82270a8fab85e01f7c93b69eff275b320f0966d66abd847bd3f4bfe78b51cd484adcab3b1),
(0x63d149c853abcbe3456f9b02ff53c09ef793565a7dc00f2e37415aef35f79464375c2bab1f221a25aaa3a16fe65cd3649c6ff90cde4ba7def583011178da6b72c58d2b7e7f424f81669b48959c469b5ba19ca57e08fb2320a9568ad8afde92dac478318691e9efc533a88c2268ed81202ac27f1feac39eed41ef59dc0897156f4696eac2a8deb3375e7c8483797118f3d84b8ee8dce355ab61df4d6e14daabdcc43a8c3529f45f10fc4dc46bf56bb3db6f1c9a9e6cbeee89807f58c890d06ec034cf8df9b2ee03d4fb023750f1170b077e9846ca7cc1eec90b8a8ae4fb35225685f4df372293c2d2ece735dec4a72ef172987ecac94bb64f09dd4886e84113a42885dab1cf4e651173863b8a572cba685ab93a15bf3107eb7abba8bf26eb7fe13f6c3d83d18b50da2ab6d3524b38e3fb85adb1,0x4249de6a836e0efbe6986317304c6f404e15a793579e701c5335cfe6b7d7fdedfc112ea27d21b135eeee27fd68eefddd207b1aba6337e9bd9440f707c294f1de8d68ec3e0b5d75895e72a56a4c1c2de90a22ccafb7086f76476c5f8b141dd8fa49657faea4b0fc2b1e734639b3fca789a48c090820ce70d9ac1e70ba3e9f632a6a304c1b883f9838850c823dfd767dfc6ae515e0e9a6329d48b3f9c0a6b105f2f19f8d3caebce2db7519871c9ac45ef1765ce36c3f94962c562051929cdd05f6d63dc000c77c16d0a7be995260c8c2e57872af7ca3ee36b82992b3e594524b77a7509b717e01ff65a1e4a4ebe2a07be76dd2e413e1f0fa3d7d95bc13bc80fdf51c81c4a419aecb745008892b60f4ec9a3c4f98f56ee52456adb4fed3d0a0b8c07ffc55df3514d754f1857ddba00efe4f3d96d4,0x12cec0d33a1ee3ec97050fd1707a24a9417f4321f34c11fe68af495851266c56f2442ec9e1c6383043cf3be9db49be9222f8e61257a3006ff97449a9bed4159f91b6186adfa478a3081b7489f3d156af567d1252c888c571195a568e38dc451b207fbd59107c3461dc77ce52018ce027cb34e292b39c0ae4729b921cc4759b8c043887d31b68d82307beb849864b81efd4be07188b375b4a381b5fa35cef837f80bb563fe74c2c8d994c37be8a5a51617fd683530f30a1e3fe60d019ec89e4a0a41b22406a48973c5aacaa704d0e259074085ee994f50f8a6004692750468f5b9935e1d90f3212710cf0e02154492c810e66e4d22bec62ea13c1ad8431618564adaaa8f9978138f52f0db0afaa44c4d8617e229cdf1b63b4e4c6b5ac4927d73dc8ae79da6d3764a6e59d7eac999f383b73fc38),
(0xa3f364a9e92f1baed87004702611101331576fa0cb58c30eec9ad1f6283c83dc1102323196f24d5a376861e8e0d887c74cfd01f2c7a111ba82b9697c70cce266efd0b98c887e41b22e8528914bd77da48026a972f0fab34b654e3102aea3fc306d62caab9181910b5eb0b4cc36880b914807c5bfc11e32e31fdba96ac7c19e0fb157351f55ecd833bc6aa3834521ef2f51d87fd4df919a3d3659f278ed22e0337c0d0d73df1e19d7e50846c1635ecbd791064ecef7ac510a7a3ce0a2b7a8183a502648e025f6f3610732435564267148f18dce1efac1ea4e692a36ab044bd253779c8a866844dd13cef3689e2da856dbdbe0e1373b6f426ee61218b1c46d90580bd4772b528217ad17b7597274b133ccb6f8a7fb706c376912f7a3baf0537307d252f183d38882d8733e67e005f63fe77d4839d6fbeccf,0xda2d6cf08d9416caa26d804422668b7b57f736b0d9a43ff6d9715b4f13fd6de05183079c2460416cb544f95cb436698086e60328b2fbe4f061a8957fe86a944c9368a0525c0d30be1882ac2c4833f43005c90d5f26702320a8c9f644471fa5a91224718e5272061fb343f911b2855f145fff5e8af789aec92fe43161fe83595b5f8b08f485aa1abd63cd26c817f572469e3408468ca5d784a5c258168a33daa1f42985b8e1468f1e156a8e0af632748df641281272e0429035d54b2aa400fc3db4433d8f62643d9b325f150f419dde6871ee52b463b30b8fb221d255d2b5346e69e2ffb24a1621b09947359a6c5621c77300a909a5fc9ae4552b4a5c75ab371af5dc27f3c9b215d27c2dbb4895cf560b6832d74896be7805ba3101a3358c839b5ac6aca9ffdcb12fd2a0df08551d3f66301e1a4aa279,0xbca59346cad9b0b5a3688142ecf725524a9317a7cc56ad599ff1a39ce622924f330d1bb9077130fd7447227d71b06ce70e4c179de50db76439e791d46dfa3a7ac858f68a2249cf91d6540d58b1d615d3fdd2b2632cd117d0551949bef9445337a79a05565648024ff330c8f730c292fe3978426dc50ff31549b6980347a4e34bc7b40b9c1c59cc14b54ec8a6548112450867dba87b6c1fc3c9245bb887b8b61627d886bf49c2bb1324a077d2b5a9d1cc96432529fa44baf23e9f1349714da90ae90563a02260e11e17d49900e670696854be14cf822870917c1e05436748087d057820d8c36fb2c10e1197968b40df159cd521a9add2a1da5de473f40767bae8490168215e311a69f0e938b639c4f91517eb633f21db41b05615d1c06c98bf13a8f9522c72db61abeb7210204184bc3df1d10e4b4e73b),
(0x8258d6abe23ba7608018e8c099cc5e7666d354e7ad217a8e12f1997889be7908f5296113cda38a35c5cc74b89f5c0793d5b4e219293f2afd9a6b07927937ed4fb332a51f8fc72152f29f5ae6b69f292f760635c5b9890b92919a9a74e63dfa5e0f6710aad0d51814efc26618b89be81d95434919d1d49e3084e94b19b45f5ffb1775110a67d0b66f1c71978e7215b64601f00a780df29c885a812a606e946a88733cb443826525433e10a168c209210da2b3621fe1abf88c21d2053152064369f04eb6a6e35f6ef04050d263dcfd1a8b0dacbbe04a7a1271b39d60365953997f0360db6d37811fb9ffec46fd3c217ad14015d5b04791c64a7e25471bfea735772d51ac99cd7e66a2d9ad5be21830bd1f97a99e4efaadbc791ea22bd7388b5567b7458c374752e8a00e0fd31d80ce9bbf31a2f5dd883401eb0dbdd11b,0x7cabcb9cebd63d985aa6f57cb4aa8e382d80ac144cc6ff9cbc687302826a834c0c58744d083061030b49deec571d01db35db981fa2419c421771e88f419f054e10e6ddb92dbf5e1315cb23f55c59194e164cbb0ace934438c14bfb7f25869e74e09e21fcd512053d547c5069f84fde0b83a5fc586e54954129514b7b3eb83a798f525ac5cee4c574923ff5be6c75cad84f6401dbeec38efefe27fce5a00046f9be5b30bd9252a738ddbf8daffcdcc309a568ab0497c85a9214cb275668e61730c4e79dce8ed287f024a7b63941f5202ba3e55d39d8bf87edc6b953602300092d6009641ab213b910a7c82c14c7fc94caa6f32908fae053aceba809f8386fffea54d99ee0f5f2ea36ef0cf9f47d8d93131a5cab5d58f57a4257aee3062d3edb0bc7f0721c16b7a4f91c443ef519b9d9e97b6f809a9fbdf18ca18d716,0x41c6cf2af7205fec0aecd6c38c7042de2e0a79b9a1fb99f1292c99717a08453a0fac27c1779cda3881910be77a3218d5938b58dc9a37d9e4551741f220532b312621d4642bba9b0496b984b8809e10f5b66ddaabfd3050c48e2ba2d9d8bd2ea7cb5716d2328174b93c63431b4754d3c3b894ecf766033c42c32837f6c45e136425a7d59e9df9f4ed847d63e8950097d9dcf630bacc1a460c402e28e38bc38c2029204886f6e653053c4b6dc64d1aeda1536a4f29a0dfdde5e40f81ca55b17a730881ca726f3f414cf217934b0e17d69ab4f1be1ca7cf6a7e59df2840a91d066891448e38c528f65f15bb87c74ebcc58855d39436ea7fedc6c4ba6db08e9504c9def89e4e1773d3a0327b7489f183abf7f66c0289b909e2caa24ec9d9a6d8b4a6315838bb42a5a6ba12980cc3833a94ebc941be3abd5e1103e3a76282),
(0x740b3ce99b1763d3a288e1862892be8082d6bdafe386874e2575308a75b14cdf5f68c86cda607283e55d0c5d75ace752b579a87d9fa30098892243a6663a2422a7c9eb9d1019b4ed354ef0302806f0517adacc39283430f0ec93cd30b210c92b372e71599bfaf95510787afbc77fddfb826576558fb7bc79be4158c1dcd0009d97b6d2aff3bc0572a359da1ba54dad9d987dd219681405dfed2891612e6b79e30254ffe695859f4f8f6bffc156ef59080ed21f6f3766ecc83d3ff1bd52226fdec37a642ab1846c5d78d2ac3f86c9eeadb755fd64e8e1c9f0c17efe01c0df9ce07636c703242cd8c84c8d40a8ec1717aea007a21197646a749f2652c361f11461c9c648f29c87dce2d870995864b79fab165c450eabd51d43b821ca971d82ff674be08ad4e5fb392daf1bdbf30531b7b6e3ac952dad493799dff81d5510a17d,0x40f8ab6a71b544d8aac9856f8d4b554a415bee9093c080418e80523ef25f6835927b775a685c525a8007e873e9525f560b0637fca7bb3969f233123ef012c277311af6cfdf5fe17aabfa766c55c07feb551eee69bdadb1beaa2304e28fc3779684c43e5c9478bf394bfec06acea4c6365457ed4c7ad45164a9b518c4478bb85f0a729f7a1d64bf3a3e50babd977e244c7f4d8817a7c2ac07d4592141f079a97ba12f2d4c0d00360d8c4ef4085d37e52e02a73d822879f7e80e6973c167ff6a97dcd91610699600e846fe7f8217488311e8cde04ccf95b2c426613833d085a9415bfbfad43b06823e0a800ca8c5a360930b651de4675ea25c13f190fb48dbd5799601ddba850a4dc50f4e4577e8cce848fac308ebcae154f6c7e5f7a336af09174c3c7b0a13d056441f704bd6bd82b23e2a9f529d190ab4804961ec496225a6,0x39be30d132997538f0267e98d91eb3a26bc831dd545b4685469312514c6fb47f6f64b33b4df71e572da7517257959402cdd953d3cd90411335395534f958d8ce3cbb668230a744623dacf6f046b200a12583154f689f5511b29e304145b48b4388fd6b0a6fd4902256d30b36d3019536ac9bbfa91189bad7631eca22c0bdafce9e1735aed531ae710da08ae550ae330a8b8988dc178655883cbb184046cda93373f61feb28d82602d70a7e5e5a75f61a7d12c90314ff71715f4cb7a69093709884bb1895bafc89166ce89725e7428d724424bb8ac34d50dc0e80b7959b5986307512776af29d508250f3a0ac4231d8598ba42801a840164e53f25c5229d9f3cf468405091dd842be360cf7f69a5f729c7f299770ee3d9014b2f6e856a69d247e9a7848472f819990a5105de4b85df459ca11d34b800baa563168d61fde7704),
(0x13b618acbe340d18e6cfb82ec5cc4d13dc3971e06c69cde3aa24d3eac4d5c9cac138d06b5d67f9f39f69ba25b0090a9af08b563ab6a9b40de8eb2df5b7c5483b52f8306181c81dd77ada14946e0c8dba171a424885703d802c6f6b0e917f11ebb3338788f49ab5720ef83703dc771c38c4ba3405b09579a7bded218f8dfde4dac4d131f19b2aa3fce4f737284a281dc990f2ff3c08c9c6af754cb011bdde898827229ce1ea59ff927eb1ca70867c8adf79ee0ae78900e6806d2922f38bd8ac6abc537bc725276d0d375d1392a2a27cbe9a64802705256e6c80bcc9516f3280ae56a7a054b37d36c139f0dfe8adf0bc2c066b93356c19733b85dd4bc5e671a7e2502dfda4462f7ec33b7ff5cb0883558017172392b4fb82763cbe80d13e43202e94869fb1430bfd5d004d0bc57a0ed29789b3715f16998c9261e108408b72c8816d,0x136176a473237bd9ac8456e85bee603beacb9705347bde0c464ab1fb6d277cea32fd5394b718f5faebfb1461f0daa94aee08c877d72f293549fe448095dcfb92abd52e51fe00f832c5082e83bc535826922a0e088ab280a95708b231121513cb82a98bdd0f0837daaf78b579fb0f8ad3c0dbccf40908a9f71ca84db37f83bfacfaf4eada284ecc71e0514cb11d33f194aa235f3e6cc8654945091a417584043db6da81996b07d38f64eff3edea0374ed53e922d644acd09039d83b58007509514255a1c173bb5c0bc0813df51a2129e014b5f1f76a3e6c8df63cc61c949df909954c68b7831c13de8765a8dfc9a024589ea34778921d58f081e1c8077d70d046dc9f6fcb470026740dd29c46b168d743fca98c9d1ca36358a2f82a62074b8a4fa0d6df5d19b4f8d2801168b1569bc13e3f17654821e191f2a43c84074023c0b1bf,0x102b0f41267b7bbbf692b3365b590bdac6b01d879f7df95ed295b85934b226668c8ef140b1a1c480f5821e49ffd64a795e807d5e5fd837eb18f53f4bb33f1b9eebd47bec223dd23af87ca5c8b4b68c1f5ddce9e6b4efb4fb7484e4caa49a2d832bbba3f0b97ff297cc66f77522bb1439f705a43fd02a2e74d35aa1beb3e57439ce5afed92e04a22f01ce2661f29df2697c73fadfef3cfcd45c2fd321f952728b3557dc116c8db459f8490be550ce2c673ebcafe149427171957fe5b82c8403548cd3afed468b40b461fe4d97bbc595467b1fb3f453c2ec315e5f33809b1848a2cc01ab5ba80599613d066a9aebab807c4c19bc21694b3a312fc397f7adb036e63db0dfa4d58f6070db993732e5346dee93823736beea9f0a93fc18d181d872faf7cecbcc9f550a031a52d52170433c79597be31dae760c9b453f75d0afcb86bc3a),
(0xce63da835dd9f3b075b54de4abf115afbf70033cec8690a199a5b5c8e749c014e8032e296383f01260168f8f3b5043a55317b9581f2d220a5c8807bed9886667f6a65dd9cc0e06f99c6ac41f8bca936e3b3449edfa98eb18cec5e5b1bc79c79a5a8a5f70ef8244c2831a9520a6b0f05bc54112d6f0cd321c9cd4639eed3191f583e8e833034879e2422b92aa48a3b4346d05243ec13c67f0149c008b70860d02c3b5b4cf1573afb25c1bd487dc4e29a7d671531ec95db849abbc797ad4df91b34e2341e12aa3d498b1ad77b5bc1b8ebe3f2ab030ddd5995d7ee12a78aeb6dd16fe17f8aa609fda57677387c0dcad73454d3afba9be4e84f174f1d6cc6607992aac57376c296bf5e1b65bd9a03eac6e346530bd452af4a95dc0afe46b40d79193f318279ff073209da3fb4df836dab1b44176fedf784e3deff935d41c5b9e8e18d19ec365,0xc739065986fbc14c9d5a984ba25fdb442167dd5906357bb0d4bc41b0f6df3da04c7b93e3264c9e7327401d5188277e21d08583d6a535def43de6aea369f5691ab0f87fb7afe00688b2fb8a46c96dc648fc11ddda8a9933bd8ff65ba2e904fc06e5de07d393f566a8ff21001ae037d8fd3da4221d801ce0ea8d050e737dc68cc0c48296ddfa7e0f6f15b1b6abe5a5726891c84adeedd69cd794bf9cbf373479dca8c446d696f38df9927a4817c5451b49e03f9a66c642e6ed53b79ba3092e09b9d51abed6c0d51461f72224883700f45f19f2a3bf17e14126e461ee63d077e7e72ff0a0611df87681b589869d2ad2eb6cdbd61cb374f967c703f5deca2d0774f10d1ca4140b713bf3abbb530871ab8791a07adcdf8cd3d7a0ad5211aaddec4bbc5bc3ab489fb9d54490b9d501d87c09e35084d8fcdf521ee22e9708fbebe9839067548f01,0x88b5ba5d475036b47e22bf478f8f981acbce6451c6d3abff56a573c2448dc099302d0642f8789d7862d7f47f3e8f971419a739d2518caf17ccc7f71c77e16ef9510b3f2fbe02cfdaf437af11600c40d096adae6ddec5ef62582d48e75c5d1ce2066549c3a92f4d8150a6091a26a81fba4329cb0c94831b7670185c3c45b6fb23d41ffd2cd2feae4a1f58469ed65ae36e33bd5de834b50bfd964c50ef1132f0803280200287c3a10f620cc3a3f36afba0fd8f227b7c97199f6e0581f141b20c80736d96ac2fde9b029d544c0b04ff1317b8263ce67c9f95b1bc46df4acf6d0bff1b695938b744262956953735259342e16b497c9f4da834167ed94e57f64dade3ad2483c6ba6960122a46a62590972ee478db6f13799057bcf8f711319aae70f204bc89867ee2dddedf8c38a410c7ab73c039b1613a00ac5620855999d2340860cc6bb07b),
(0x3414504e6ff9942ec1e3acd4b8a70881e5e56ac12a8b0094d6fe417bdee4ab19067f7570ef9d75df1301115f9b6e83e1c2949783cd75ea7bef534f3c57721c1f31cc00e48a2e762092492cd719cd30edabae74bbade1002ab5850db2b65816aee1e2b48f465fb60bb907002b4a2fdbd698292899fea9372a1a4ed3d74548271d9cb6103f874f14c968c470b539ee56e3ce96712259d0971623a3515f2f77c35e779464b023a3d690228a9af48616b3a7bbe44849370cccd6078d18375ba1b4038b3ad1b25f5268690fbf21d54459e7b1dfd85fbb65774a35041edd6e59f07684d77389f172e28d7068011373f17a1d62eed284207cae420786b44c0541fb19062832b5a84f3d0b4e5375b6b679c8a42e95cfdf98b1ea82eb0905211303adfabdd08ab5a2ceceb67e16812ed2213a7b763cf14000f515a07761b588f7c00a5fd6b13c31894a09,0x1752a52c559ca34e3775ebb6b735430a97af39de5f3c3ab61cbef82500dd5921f9ab677e600da16aee846fb19875a3f5901324030cf9b636bc81a64c813bb9b0de73241abd6883eb0477c49997c8cda20fdb08b1ae1850c108132fccff5591634eb1f3fa76f3c78f2af285d5418a66e3dfa00a30fd23323fc89f91f1b5102dfb5eed6355af85bda33ebdc3a191fe1b2f98610336188c103fb7957c60936d6b6267fff3adf617006004b458a467bfe402fd7386faed06ff1070cdf2ec6d67ab040ded22709dc65a6ac4c9bd7d339ace53a701698170f112149d18d94020658212b20986839e96d16a7eda37d7ac4b01cfb5e50ddc3189cf1002e6d59bc869d6ef892161f8931c2781aba2d7322cbbc5cf3dd506dfece7df525d7ba8d5e80747d36c3e43e5ba6f65e99c0b60ad4d96010510d5233365c60d7707a98641d2b66691882df3de07a3,0x1e5fa62b5f0804d8e1c2442f7281b26e597617c312cd54cf5d2315d0f02dc0e3bcd085c1b8359a2e72889b2661740ac7e4e279512a5cab0f2c83443c2da48b0e5a575bf870c8f7b0dbfc4c4c7663a0dd42a321406d435043be0070a78fd1f063443f3468baa43e796ae8ad63acac6dab1236c838af0f15a7daa1a9f77f7cb0dcb4a386d2bdd44a749525ceec2ab137d04871228f0c97ff711e5b4068c9f6a02a909ec0c564b797faae722a592da5ba0ea85d1c2a0850040bcc5d51e89a1fa4b6433e76263fa0d2e3606e2a4d6249ad126ad8e642ef1325304eb4a31499d2a86ffa86655762d762d644560392952c30cf3c4eb9461603940b8e0d24852def8e6e974a5a80ca64a0b04e6907b2bea3aafbbd1643c3d64c12e029fb70623e61d80f4ba1eb5e5e732169a6fc2c9bee2c17ed067351d91f546ca35be7e696981460ea78ac3691c156),
(0x3790f2bb2162311fe78e4af8766c34f066d59ffffd83ff30be177746a1d5f8d2df5e24f20d636fe9f088fc1d32f0c90993857dfd003aed1d07ae4256dee1aba3d337b44d97542098a26e7fadf85b1d31dc549ed3d8ee3437618c68488f0412632b39bc13ac57196627d44978e02b5a41c9390d8e369d63dfeda1de0f936f52de8cf2a38be52e72eae126742c47215550770cc5115565a19cbeca060f53bf8b48c22c59d2491a2a1127424e4fce9db64969da0ff8d63f149358525c064d73fffcf03caa9efa058de9a114d620cf22e965d8945dbbf7180092600d5cd085f68f26f0856cc878f06327cd746ef34c39053fe6893bdd930189e27f9433b5d24dde29d2b9402fa2acb5b7ea94f5f2b65c10ebf126ad6622ff9306ce80bdd4057289b6cd6fffed4cd9a8abd59fd0087c484532393142faf2b736b923faeb4b834e5cfd2dd646868d0181f91,0x0,0x6dfa3138538070f81b7a271d38f6fb6a8334deb720afbc10a9afe88efeeca15266dec3f414ba8383ee12718ecae5560dd47e3eb5729275018632ed59d9542ef8b550bf38147bb3e546a731a450c7c93ee86773cc6e22810ba92c55e62e6daea6fbcb88ecdd1e9d25d70385c8fae500764523ddc623aa51e1dfc190ac9ef235e603d118747939d31d955993a363544841e800fcb4738454d21a302e05ae090a868e59fa9d30ddc3bb202ff8e1d6e4c53f861dca9055dd6f4aee03f3cf176bd4b8803d8ecc3600a63cee4e20a6bebad99c0beed5527ceb82868e995529c00014d0c33e4e592135703adcf4e7fb167b06cf0a561828be19875b9ecca9f3ee0ead9208e8d245239718f2fa122ed5bd6aae44dab9b4ca11397ac3821e1a9827fd4d14fe0dba0d4d1f9984f04b5bf1b18e29f18d44a1898dc7fabf235c7c0b0c36640c1e8f827c18690521),
(0x883bfec47abbc395323836996e33a13f61e9cd946f3a74220af636bb1cdb3dc05fb4a66523e3d99c47359ad5a8e117ac9a1c2f56dd4249109bea31b21eb33f89e5c4b8857d1036499a7c204721b51a2e0c3891fd4d6a3e2e7876f5f81c966823bd4f0ba641ce1d590ca4796b0ff1e9e052f0925698e02ca37be44bd8379c40fda085cc60f0e0c85f8fa3620a58e5a8c8c3ec6a8e1f3c87312d4e34a8d27c821e2ce4953c19cc3bab372bdd8faf5e4f214b6806f78c9aba2ddc3cd96cd923e75aeb7322b9b95e389e281f72b32508428e16eda333830a7de86c8fc98499e3b053ffa01a90edca889f3c3a3cac631782c1b3829e3694593ddef61fa90d4aa2224d5e0d372946e6499aa506e2fecc3447f4467f6cbe21d7bf78cd1ecd61f2b342670991dba075bc580e3dba5f2be842d17ec085a66280ca00a780c4a431151b6759fa712bc68969b1e5d42f471383,0x544e8c79d089b2ab8558eb22f53709ddeffdb89a728ae28cf39baa5bfa707b843fb685b99db14979f32e6191cf9fc7fbdf55b49be897f0820b7f1ed1f885e30147edf57aa022f26fbe0b94965d482da322a47ce9329374ab7b2bc96bad451f703575d3df81bb9665ff73d0808625358c92556433cb15e2deee97a24e59e01210e1d65a11a4222eede81d2b46267f402d2f16e4f7be5f2c1852a8ec6a25e6d0f161fadfc3439bb2078e55149c3fd4d26df1269c61ec27eb5b0cec038b10156d318484b9d9437a32829ed50638639c9a6eacb9ce04c0e52660393be33a7efa50fed6482da6aedc3c7cd565792ad3ecc61c76fa8fe6628bea6ab04b4358fcf276e2f43c205961198b05cbf724f9d53a7b7e44a29b19640df8a73f4fc56b0f6e82bcc492f0b9eab4d542c2600fd549854add48db8ea90d41fb62ffef89fcfd84879d03ed0d8c9723d99d07ef1ea9fc,0x392edaa36b8253111654954828833d280f5d70af1a339ccdb56b605de6d153ccfe24665d58dc7da4084615bb0f21379b964c933f6657d3c45206983d57003d6ea438020d8293e522461d1467c352404e85684e0849ad286c869de50f75619dd902453b0fbdcaed1878aa40d0345ee184574bb7cdd9e9941ed990591798cc67f86d1799b58f321df5f51102dc34124a6ef58a070059040edca35529ae361f092f9cac07b9265cc7e35187219072a6742eb34b9dd20fa0e1ca2f2e0de3667b2bd7e72ce2a0a801d4325ec49e4052fbcba9c4eead3ca71b38b21d3fdfd3eabd3d1434f5b209c9d4f527a1399f307d33b5f9b5843116b0c95674584dc2b41b764a66c584b2e2b377b29c0c50eb0ed4c88b53f410203f92249250d668bb8d70353c7c920adefe3b028db408d79349b8ce9a8b27ee9ca40b511da4ee1e1ca2ad53e3c65fc37b57c0b453e4d32ba7f98a),
(0x14f7743b30e7c9476451e5daa4555d06213f979822ef7fef1c7e011fb35e97909d16ad4eff2a552dc0b74e659788eed8cbba7c12db46af5ec8efd6a092c0ac0486eb22da26c5a48bdb411007747e7740c3d85d8b4ad7dca47ec106663c95cf945696b419e8ff02b5243da8d1f7ace6037aa1b75488f079acb3cd5c426d5c79a24c92317a90184724717b1802d9cb0dc63063a0ace20b8caa23f20a03969f629638fe989de7342611cc9d8f7327d4d56d40475d2f480e52978d3b69a5232cc16cd5cf088a5dafbd1cfad24ea1230034538337b79c746a531142105d03ff93614948c4679e84bec6d94f45119a6479d9b2f9e8d3ad4c5c53a3659192dd8f179e2db3a19c45dbe92575acfa67533539c7472f8ba25919e715a08b8313e240cccc6de3a4ece34bec937e3396f00693bb9e387aa716af3239e3ec7dfff7fa834e4b6f03b7eec294be0d946854e9a1d336165,0xd5e504c0e1e4d6f04315846735fa1fc972938e6bd787d21baf8679a8ab5cf1b44bcaec88f650e793e10add0a6d3e2f521f1a94099f79e9fbc6d3789ec64bf81cb516062994761ad4151964d6fece0f1d252064048898a73b84a86bdb23fc9706e5d2c8e3161fc5ff810698f45000f7c60db0acf3d7409030e0c4d49f1d1cb030f166c96d3b3ddf294b4357f0d3c4ebc588548ed1697f3afcd2ba6fb04fd552cadc79ddda6ff035c6ead3d23533b1ea66571180da8ee13a981d10925b1681554d3e7f999f26cc5ae87176fc409b1a677618e0659cc6057a62d68eaa985c814728e7dce4be03335b110f67db6729634b071761341d5ebdb4dc5eed356121e8b4a14f43117d8dfacc7a7724f82d8c8cd12485b149b985b8885039a8c9204e43eb9728bf2bd3e5f69f29b13ddcf411c49446f9aeadda8f86b199abd3fe447c12bd6f79c18c640f8905b1fdc7f1d59e139d,0xfc20325d95de2c0f83ede9fe980d14cf8b31b1daa24dd8c26bd724bcf3109260e6b7ec385ae4d33cb7e18cdfa9e1065dc333f88561a181a077d368ef3466664448aee65567d31c28820db19804b7e3f5ce3bd6af1fab00994a9956d027d64ac0420514cea08d13bc5f0111f087282a8fb86bab8303ed997f40a767563f07fa3940c5a52b4e7da2540abc1284973d285515c7241d1a539d2e6b990d00ba8fec324e77aa3b6365fe71e16238a16e8b059fa368f5c9c134fa703cf57288aa7c2985c8d3cc55ca88886f003471bbaefb0aec4da342bab6a3a990ed04d953a7233ce3f60770bb45edaaf91299131ba8a47535e430da0101401b93aa2bc1c07f3aaf8630f599bbad5cbd759fdf300697af00aa7e5caf37ab0794ad7a3b059f3672319049ef4d1981627dabfba6c6ecd93ca4b9a56d1b345650dd6cf5f175309cedd8fc3cc9d94cc0dd438802d75880ff20e0),
(0x1411261a76ba9740781ff241d6b0435c51ea6112f7cfc12dd601090b5b285487c49928374f6f802e1e2670e4739c6ab9365ca7a7fc2612f073c8ac2706f4afa3053124075283c1906b04b15b629ada1ad87120e7c4cdc188dfe0b623f1945200352f94b79c63b19366839387955056d4ec6aaefac46048342ec6588103b335da39d11ba311d17c76fd2c93e71a7abb5ae3681a53f70895cd070f335d9734e3d74ee48c0980bc853fa0921076dd0d0c49a25b309a155984036ef63d5ce49018c89691ef6ca0fad7270a9538fce917f990d2bc29ebd38e48e6b28b5d22ab3c94c131c4f89905be406ab80cf27f6518b8aba0f2f134c6428a2615955f1fa175023590b8610ba564596a8b98bbe427277eaebfc7d400185256a734fc5e866c4df9cb48c19405c04cf915becfa04f064a11753b34187f73876b6b851d684420904b586ffec72bc582e7c68f2dcb0f778b81fcb29,0xec2053df08d4a0bef8876165171ef41baa1565ddbaea35520aee08484b5ecb7a7729d39d5182d13ce547b6229f49042fedcfd6264388bc80bcddf5d5ca3af5b382391ff207e0cb196f01e43e81484fad45d620c55169d18ba698358642e08628461863d34ca55b899cd0fded1fefbd4274ac589b8b261843f4616e84238933a09534a0b91cf61fca99001d312f8db172ee0525811bf33b61032d8c5319e8d7f7d40985b2ec4cd8a943356ca7e53d3579c8ca7e46c9e3ed58c76168e953574160d987cde1ad6e19ef54b96e3676b112fd42ba1211dafada1483052e553d91aced03898615c8403af373253f3647b655c7247633ee7fd8b5e00ec5a65881a30671967c614d3eeece0d59c88c59d1b2d3bb1e59794e6488fd03550a1f023cb291ca73fc10ad04c530a5aebb445202b822fd4b155fa9ffa54d2931fc98af0027092921de30a6356ea54cdf10dfae6d2f6b7222,0x11fdd66bed372818d10cbcc7c5959c66cda25c5d7d695475cb1236144f152d18a735edd4faebee0ae0c73402d70c78e0e2cee89270891498899081f5849875e5aaade80bc2ba1c4b6175406c0dbfa983329e57778d48bcd7ee15a0981ff17348d509f86fb7e65b49116233b692b38afdb02b32ba737c8112a5f3884f669e36728a2795ae77f5c198f10d7d58c69a9cb25bcf98673ed8238347906eec6617971991d36f049cf94273138bad16b8f5e6707ba490ccc39120f9f893b137279faa3c04d8dd1cb8b3011376f186d0f76ecac70c31c6d85a9f86b6c072097a9128595a55e99e9c20858ff1467785c2ae17e015f3e3d93803bdef00c073d2dc03902ed6e420868629cc91271cd91dab6256c2f4ca482c67d390db2c7bd461587865e49739ff7c73eae9a866b066af6b176f0a0ef4d2e18f4adb0e12d6f2f3d91f0bcc8e7ee74759a73fc660acd1f70698052f47872),
(0x5cce51fb46fcfc7601af9cf8af4df0786ac857d34d09ccd931540f46138537952896d7acdb8d3a52b5c87b7cc7a9d8993877bc986cb88bb3aad6bf1c66948bfede9eb19fcc08e1563d0bf37d88fc3ba1f7e1cb184ab162ebab791cf4695b003e243311f544efe8c7d688e021cfea645c8be75d8ff91878d4fe44c31b0852efb23dff23fdc46282aaca1b904888e63a548ff0e440a3c51516e8c04a39d226bb385e905f49e4ee99c4bddcec37526fe11378e4a6590d54065e66e986ceee7827d6bd00a80a188ef65754d007e6cbb0878a5daf3d6de905c054965277c0b4335dcf7634feedef041f930ed56b95eb7863f3e183cfc87338956e764403e798ac4523e9ea88d5116a3381368747a8cfe13f65a264a62021a9882ce7199c9b9585349878b029ee42b128b4b70b01f766b74d0c9db7c816fa416422cfa5847c23d5262055bc57048870805a69ee7567cf58f7df995b2047f09,0x1ab509101888e2b243ea68f0a0291bb60850fde1ca445c01d387f9cc0e877acf6f9c9df9c4a9fffc80eb0d2c56607d0c7a511b740b81018096ccd08e20f40be2a63821300919423edfee9f78e0ab05d9fbd6564f792ce7898c77776177cc55cb097297a40a99f52f4e37761adf562c13a1181d4a07311443ac1cfed8cf6900a971f98fd87adcb43b21cb63958c21213105cd1a1f18617e8ff574885df422a1c12db33dbf56d657b17631d3aeb5c3a74c6d0a0862374f9578d1580e1dadfc903b13b3a44d4f41c75e1653d2d03a659379bdc2969a45610ecef3321ef5766b722661423d1eff74e089213c06792d020c84799fd934943f8680fe93e825b08586908c772caf23dd8fe9971e1fb5e048c2b5245d0a8adab9c131918c4a4aa48e5315098b4fd51cf2b978fa4b549a853133ed8a978e575ecd96b62f95f124776ab496488df340bdcb7669860367411d256ea7ad956877809,0x51c439901474c921f4a72eeed1d9328b74b5932e7bd8f1f71f243d969e9ee38f5506c67264f34bec46dcd040a2427ba172107b1de6a6970368183057cc32ef8345f5cb73455a97f5188972994f831b3fab2964889526868627b9a64f14e1589dac4aa19cd7a2b87a50022f86743e8b1099f0b70d720554980ab105173868bc9b03b074f1a8f3710cf76d76532a77782084c99afd3833be8e03cc20fe99db4819121c042849398d107bd6ac59fac351a02a5ccfeace9c83c6dde23e5e51c8a9853a974022dbc778ffdc408ab23c858f193b265889399bb4f65fb22eac5dfbfa1d8a479802c5a01c9892a8914cf5a4f5219ad21daf7cded8199e06efee374ffe6b8e0eb09b648b74b29c9f84c9af611bfbe628b9ac6474dd049cc842f1999859cfd22684e39db4b139e50f53756553e12d34a73d15aa77e88819955d24fbc064cfcd54d8389fccf588292ca6e70a0f51a83d542bc6079),
(0xc23a69554068b583691dd65603a1782f6da62de7375849d299002fbfd8061cd65c994f5a342afdee91282fbec60fb8bf4cc579d25678872efce3b78f34ee113083d38725abdd0bf027647f4ab32f48b246a002484672f2983fdc4e4e08ab177232594596a8c2d45aded370a02a96cd5787058b134b3747d4c6660a86fbe21b8e28f11850768f1eebd5f511e5ba35f015987e94da58fa5335cb6a6bcf0f46862b5ba914960147929a41b2a8fd756678636dd77133889e2f52cba80ea2f36e7535bef95b28e797d3146fffa0c2e182dfa0306e24b75e419f8471827e3c99bfc57888bc99d95237d402aff93a67308bcd25ab4c06fbd910ae4dba7eea6f2eaf5cff108f1e4b31b20cd69e4ac2ad86df597cef7b2be44be48f991ae816f92a33e6b9e6595c731d6175e59759d09910e8af1eef446058da7451a76a8e903ddc5d2bf0640649341d0ffda1d3a20b3ebdb6d630f520959fbc8b8dc73,0x9b8de531085ae50573ec3894143124c638df0236ef78e36e4e56d5d558fe8a656030bf09d58e4e2c8b2b77fc6e4a43e34ac18c04f1cd3ee377c2b9adf7c0cf3c9cb4d9fbe94a9b9452e311b58c7cc3da2f307c8215d12277c596c3407370b26a58fbb2c3fde90fb9f6288d709ef5b8348ea6e93e5997c9cd39209c877a73cba69424fd5a08ecd35b1eb7cf5681e4f5d7944688f7907921b2611f49467da62fd22477b4129465bf8922e42ddeab478a428c4421b2db2e449f1ee37dfbbc6c51b748796fe8e5b9a40a12b9fec3d29e95d1dc926fc68f3ff00c6d23e885126e0aff9431fe95bb9df982aa44f840214b7f3d411272e71736a7a3faa58198e69a925dee3b5bf745a14f3ae87a74e23581535fdf1bbfc022dbdb9174c8ee35b499eaafb5c04acce9e9aaac022bb9a3c9df45083c0002137d4bb65951a8150b5c34beb141f56c649185c64fc34334fff8724aeca7887496f0780c6a,0x79b29f95fa621ef82959338afb5e9c46ccf01be2355f3e2b79da170642c02797dca30f09cff04f1173542c41bb79cc4fe14f0a9bb950b5d9fb435bc7dc852f2d60f0136a8540aee29d5207d8c76140d9f7a714a3bda69e0ec7b59c013f3da04c98f8f02ff06925bb78a0b16848814cc2d1ba221b505c180b56a6c116dd74c4857687131dfd0009f849a345e86abc2dc8a8ed8feb532c5210455dd99a70a019927676088781d1bedc11c41e484c4466d3e628a827a75e28db880314e50fc448dcad33c62daa20aaef367f63c434590709267aaa372b1aa37881d0549722af69a0a5528d4f6ae8cdb316875eacdbf3b842457e26f53b94c506577b87a235d986f4a008f39739ba0aea4bca7de0d87d8a3edbc96cc24840431cc3b17cfa6da2bd0b84b4bed556558fc558fce58a87d71527d01cf6850d8963dafb3b4f7cf6babee901fede5fdf9afefbe725b9ef89acfabef932577508158980f),
(0x904a77d801669b34aa1d8c60b229de7b0e5069d1e72c217b9e57ec94c314830d338c22abdbbaaf3636e5946012dece2c3546ef04c112abb81122e0a645cb727be371294f9a758c6a06155b62d1d130b6fa5e318cb1f355cb184edd5cc8794dce690545d1f912d6c3694725c2a9a449aa9b82721dc4995b678d8759bda1b11c75a07927cd2c9df81acebe446ff051d145ce936ff4a24b4fe3891315d39e8035eccc4c55a04afa3db45a6678aa4a999a1cadacc855d1ef980c10f22c0ee66226750f6bbcd65bec11f7d35a878991eeb55c3a3cb0984371ebfd3f81a84b33d3846fed87fa06b646272a26bc608ee0791f22f8240626c3d0b0ff52cba4b6872106a04d88b8d9ccf5f6156c3016a1258576de796a7f7fa2a05333416fedebb72f1dbd82c749671a66d57af09a104ab2e0755ed0b8fe14abfa5308800008b16f7286a2f0ce5530cfc6cf2b2def0581071e0c3656c605afdef653621821e0750737,0x0,0x7c5dc228a20d4298a1ad0bc9c13367de77bde8def683b1c9e60fb7f936da56c71519610aff2b1b017b4581b234f7b18a4a892c535c0f057d52fdea12c0c8568beefcc389f73969f1c091d4dc1796e9081eda863dbf4cdea98448c62279ff930852278794f3cba2d522e6249abf9655711900595566cf2616021d7d74204a8b7a8a94bcf7e9a1fb74b61178c3a214869ab0a27300a88aa3a950b46565173f8001275c8bf0eb9a0f00dd1fbdbe540787d830e10aebf422b59752f12fffe6c9d075887655add6c388a1eaf53437a9f90ff2884898aa81bf34c1ccb8e86d6b050a6085630ceb54f733b75a56335679c67c743f9283a6935cdcbb687334320fb4ce7b9ae1050ae049d58684a9156da7898ec814d2b6bf3a05e7289a1d980827ad8715b0c0b3dd829bec59c2438c14471d6a753692686a462bfc7bceefb0e82c1d237d7307155fcdaf0fb543de7e4525e8471664dfca692a42bfdbea34c3400e75),
(0x364b8df1c72cd29307a1a2e4aee3cac5b4633d8460c8b80cc9c7d974223384fc84925aa88d3a09b7f5fe9f14acf90fe9c8acd0b3a2abfe9f82af864e5b36d14a17c4df4291918c28737053d648d13dee8f2d7fe7e45126837127715d1773aecdf0fdff3b0d2a24bbf91c00b3ebbaec5986587f4e76627d38f3c5867e613d97db45d63f22eed2510fe8daab929fc4d56ffe5eee011fafc74aea7dd1a2de1a4441796e80e798c6cef53b9c8b567d09b93616040f2b15a59581c94d51503ebf5bd72a0e291a7a527827915979d0e413e796cf6a06a66e8788b4dadc2da25d4ce5f1634a815fe6e2cfcab69dde1c10e20e4951f02768c4ac64dee9d71d0f0ca48b775ccacbaeb6490de73ec5bba50fce98abcece73e4e9cdbb73a4f8c823185b187ba5af55b9775616aa32034143fce053776d58a2b717d8035ea5c04b3bcc913de88e7acb02a797bb30a3d525ee0a6902dfe4ff97a88303ad81d0bbcd1f4b67bded171,0x30b32b59b25c9013eee99d5eb2e72ce2e2451e4d6e2de37d7ae15c435ab9cebb5f83c9b3526653d4fafc3a97d0f6e247dcbf7132c641dd328cdd7f02013b466cbb07ccc388816ccd65d12c458ac7f683544c20d904021d26b680325bc78c5b4e4db5d8d169902ecf3bbc081dbe4827e67465ac568697d5af9b174e9d8f87949c781428ba3366cc241557efb8a307ce732630ae2ea696d8648acde53c1b565c89b30ac051ff038458a92c754cc7b2f36a24acf5c07498f367caaf5559335caaa29903163e80689ce9e1d1e8570647e542d004d674f096c1864fdbd51bae0a164c962561a0457afee64ed9564b7bfc3e87bdcafadffd6d518ae88aea1dbff22bb19f68392079102899e894146dba12aa18b31a8472d55717047f65048c890c93f94436f6d18c8a5ddb7ec0c9cea07ee4e11158aa0f0bf0fd5eb6093a8d6642b5e1008a17b1082173f87c60d0173b84bb433e72b213ead568f949ffcf2f125481ab003,0xc8c6db55eadbd2b60d44c4afd2ee045a70552d7c84e770e2b7f3d90d5b21a3aa8b0b7ff65276cd8048c40715bea38a80f91ed97fa8318f8a648b352563fb751ccc2ac52b5f8d3bd486f2abdb3068316cd144168b05e9756c2cb8b11404575de864825df506840bdfe6d1d01eb1397500dfa64c6380435e764783f8ce0376cd3ea54110f364dd36de52d8b5bd15aa0353ffffa52882db517772718b6f38967edae302ec0be1a8e9fc1bc2ea639db64b28bb2e51bce713e3ef60ccbdf8b21f99c4b09ab61708d9d3d2b990890ddf3464820cc9bc5f8c4101def78e0f8c30cd93faded465211db7606e0b97e7949a29949263d274e660f7ddfd66c82b07db927e165fa52bbb5c1da7e67c31d26a98d4b535ade54f2eba05977ea522625a43993d1b7710131728f32f77100be5a91a31dbafb1af800affea67cd77f17faee4426739037fcf5c70a2bd6cfcb9a0ac785e14292dfd1f3770fc429c26f802bd709e9cdc96),
(0xd20b2b1601e57e806f7e8bd9a388bac2cc8b37a61cf453520e72734304f5ad93c415db84969a89f04f29567365cce94d41e3e9672570395644d22287ea370c7f600a6f330cd7a66eb2417e31d3ea5fffb436bdba5879d08df3d5fdc9f1679c3879a88dd655035fe50d3b06d9cef6406493fd9efe3eded389385f53e443a804986bc55171af7dcad278f287e2a2613c316858e852d3ab149b497c2f1103af3ab8e4d540d09a45ec0ed2335038c0a22d34ffbb82ea342b6c89774d076fe59458896f89a61cc260af9d0c5d258e2b4c1caf292c64b50f3e31ef0f9f2ea4ed553ca66e5ae6b6c84617045cff6ddcdc8209f7d736163944f5a70885626c820e09b9447f0125911249ab3e7963a5b2eb1e56595885432e2755d469b30643d6e8bf84bfc15aecf330c1b0d1d871dbe8dbdd4cfb11d9002f5aba5ecbd44294d26b1557b51f7e44cf7cb1d0f41c7440af6472f06c57f72a56d26326dc8ba42a57b1558e84e2820aca921,0x56ada4bad9642e64b5c4b94dcf1fc1f07ff2b46892d92a0b3049a4740da7551e3b00cf27226651644f617734289da5ac9764d4ea18df179b85ac83dea87319324dace2149c4bac43f7c355783b6f556358f4e5cfc8334c44accc111fbaebb4e5b01c9fc84cb83b74f3820b4d108aa0693e0c86864aae0fcf7bc2352429458feaa012c731379a74b5aba24c784956bbaaeaf039b4852bd5d05a3cf0f72f554d0b5a0866790b04cbe04679d66790d6492fe954f7097ef4e24d99fc3dbc52f3e5b49177f5aefbf6180ed92f5fc4a6494d2105768ed0d92fb8a9ed5122f2f543d32bdcc3faa190ee06fd0c19d1df2f69581c23fabd533a1eddb93d59ee5554339c38940891c106a98023a62a052fa01cfde07db07cf2cfa484d75ae4d5a534f9cc38032ada072ca49801215810b366eae66a46a6fba11ab8716afcc53314bed18a4c48a5945c40e42efa1e4994c89ee95384a75a078b5468930372499e12a32c252056505f85441,0x36a928980a85f3f40e0d80e09a10a05ac6c883d53aba8c05998835c77a6269ffdce45c733dd8e54d4326e2b222d7d6bd517c346b22d3c3eded3b5de0fafb179360ba1500b60be4c88039e13bb62271e340f95b1f2da0759e974413b1e6dbe8ce9205e4d0105fa2699fa28af963e53b63edd9d6bab1b370c5b5481056a155fedc1dd64e3983cb2fe82adacd6fb9116ffb3fb62957904ffd47de49433358739545463f2f61c3a2b4c041ee8fbff10bfc8a60ca03677dd01c4f643bb4f030b75321009cb9d4941fdd606ecfc48f9535fe05d0121283119719440ebffba6bc1a97ada8aeb8ada6c5e31e11d963ce8ce434ec5f2ce16dc938c6128a0060dd8d925fa3dfb6d5148782105a631cf7badb9ce9c0467708542e896c5d070ad78dae3324003e10981a2d9c49fcd6879bfb40b8bc056fe808890d5bddfe8f16fc0d0a3ed8807c54166aecb6530f8e92515d0f9f5c32c348d0b65a4bf55c93b8ba5b1e341f92164239317e7),
(0x1947f81f961a6f49d56b6b3521fee4fa923e81a2ae5c2847505d267f8108d1f45909e17be56079ba3c8729b7c3b0b9d49c7e3e87ba3191e6b2288ac7fbe0c03114bf418254fbb4b832d482005f51a5adf6e0d6b5fdc6296a15e9319bde5e487d8c2499925c1b77fac1a7aac3173903a01b0ff6b2f9f131d5f418f948e964a90d9878afdd7eef53f9752eb0faf72b540eb25f3376781a076af0c8426a3c418741610aeadd1b918a7988accd17d4af8510f107c1b9dde8cd94b93bd982c156c1416329bb1645b4362c07affcbcd56a784b505a7690c1faad4970464f0dabdee85a78b39fc33a1f89626bc65d1b929e3c315a9516ba9b1fbee8636769da85c1936d8af606a70b7054fe85fb9918f9d3b0141a798bc8c5486d1051b110c3f6ea8007e1be15dfe1ca0046085cd1ec77a93ff907b4e7591526188a4947762571fa3d35f94a8fba41779de49b3074e09f7767473636a4d573a4537f13f9709686ca42945e7d54ef392b77,0x7d90d31d97d1c9a6ffa0c97d34aa0c84ef65301a90458cff5e676d6d7574b4021ec95b64eb67878a01fb013d98565511f469e946e935ef4d433438c3530697fe5a73f598241cbc5ca8285f76b2b1c9832be1e92c37d716b31494c9847236c1ce924d23cc5aa6eb302e48395e93d3af423cde96c0fb58645888bf1b9257c32796eb544051781773141f2da473def104950d7663361812e7fd0fa4bfaaca2b9e9642c8a470e7b99a0ddd491a4295fd0af8c9c9aaf9cfef695c4915b2cf250b2a5f48302863a08d5f64560cfa1349ed855eb4a8247d4e82f498dcf9e339bb0cf9570b49dda10a98dc4489b4b22239108666d8c946d8f8c1c2df4ba24d6cc042ab351b79f3622fed6a4d6b28a6764335cb74522eb659885fe09241257b727392419016f6651960aa793c2db3642ad5d48dcea159f46b8074fd52a1407c4aa4897fdc59b2f5fda33b293336f6621bfff2f9d7fc8d23bd938f0ddfb40469eaf6cb1e2ea54fcb70d017c,0x159e9e0940d23e074d44e04ffa574c919f87ef70bdcf7bee806380464c6d2a4e297f94ea8047ba5bc7bdd797e25889638c3252812cb1ef9ba8e7271d0d780319d7dd95f0f2dbb2114b2f0b5444fb3891ed03cdab7fcab63f631867cd1a5d1bbd4b5e3bc74f9265c8c4ae9c8db7c6aee2345c9e378c38a739c5d79f21a92cb1d632a748fe1bcdf985b1a59f723cdab974b729c5cff43f3057786c4f94c7c4696a32e782a5e5f1e0e9e976b1c31310f14904e3ace7aefa3fe4965189597dc6af3ff1c50459bc7a5c62d77a21bf0ded565ec78f8ccdff7a4a49c568653517b30186b6f8ceed02895a9b5f55a57c3860e031257ce23cfcece31d3131c9b23852a607025dea43e1ce5621aa4f7d5bb581c0a9c4409da78032efca4a58d120f90e575d62d1304aaa73bdbf150d23cf45a7003c6db0460f620b45f8241ccec49cf22983e70c28c48d066b1a03247d57999a7765df331410bd3d132524305ac649d0d8f2b7ad11cd0be38),
(0x1a4cd8ef04866a36eb703670c87edd793b0be1e82f09b35395b83deec4804454871b6faeeb1f9ba19bf74ffb062b61a82e3241973382fe1b382f604fa44f7773c21537c86d16418913d5b339f2a80e632d15bc7cc8b7abee57e9c5835b683cd7e6667bda1bdeeacc607f2c71aff758f2a172f6549763fab601bcf35bf147e69dadf53804c1ecfa3e2e37e68120ac3cbab9b73d1dd18f9a539b1335bb5e4319c3d4b9f97ad3474f049212357df075c0bc6f44b590f5e7fa46402fe821475354d2e74f31f91add0d8f0c0d3b93c8cbe2abc2bd8ab3ab0d83db2c86030c046fe40084ff09193dae33a056971f32c04e516378b594ded4b509d4bfb3d5d92ac35ed3d9bcef9de6bbf4342966084003fdd8b27970890412005665304f8b98114e2242f6d0c35cf10863662bad11717a13725c495a384194f60a23ded8dc9c4ed1aaa94b69cda5e363de6894aedb425cfb06f53707c363c8ad1f84e9797aa5a2995169f71950ec0f2bca1779b149,0x3d683f17a196a116887d5d6e9d43b18dc0d1fd7b034accd7dc9874e21d7e8015bce6971976618e79ebb4e24b46a5ba2e0e35dd4a3cffd9910c8d99b8b26d0f2fdca61b029a1eda70aa7e8f170658297e693266428602e02e5379ae7e84f65f69beb80b06501906a60b88ca8125b5d23bdd367bf49f708557459eb9d286482ea5b51c756f7788cde4c8ceacb4b521568628fb922e041af4e1ef96af103ad1d53a1b29da2c770d240d98b7628deb95a530da001725de2d4ef8838c2aad182af0d3eb9da4b079e5cf6c84e6c271b2563da93364c1da31680719b39e319ab3ced6ec1c37ab37e46f3efec391fc0f63a1f5b85446311b08c0c54b5cabff4f0c29dcdea2c397818b5389237dac282e79dc835b45fdcb5e4bb46ea03e7df44710e030044770f18b4f414ff99727bb326bcd4826c2e561320fd096655177c90e3704778fcf0fe40d73f27ff7aef6c889910014b00040815c97ef82db376bc0cec661cd3c6645a27cbcca86373475b,0x19324c0dd869eeed74523a003e65b1871b304e28a997cf222fcab8a74aa2fde6bea049dbcc6c03fd77acae294464bfe3d1d9214cc43fa1d55170e68adefc5a15db2a79b17f50f0de206ec898cc6be2602868dc06346fd3b5c9c4c9444e11ec440aed0c3b34dda92ab6e62c9a0d39505e5fea161f1b7966cde90a181513fed3256a6c734bd8edcd85d25d4ba2e4a31c8497173c2a7d9212f8ad52dcb43cf4382a24588b44072599768a0540eb750af42a7105011aa1cbe3cf3aa14bb9d8d126cdd81684693533be0b0d5815ea33e90ac9dc79aa95526a6fdb72bf3abb5a3e9edf0e8155721cad6e7610c7dcbada03a7ae3489ba8be5830664b8623c58ac6c9db029ee90a51ae03feac63cc7a4bc41fa2d224d32d8f63ffe43f87d89fac6bf350a37eca862fcf6bde5fcd0f0a4a551b66f002153da2566bf301a3e14a64e9bb48c1f04400a8907703e6e0b0c050e948d5538ee0d8dc1cf4073779de8716c26f13e53ac2ec28d986485e022cb),
(0x3499b1de090cd46dd6e06ce190fdbaf27617c3d05e1366a72b707bdd890088a90e36df5dd63f374337ee9ff60c56c3505c64832e6705fc36705ec09f489eeee7842a6f90da2c831227ab6673e5501cc65a2b78f9916f57dcafd38b06b6d079afccccf7b437bdd598c0fe58e35feeb1e542e5eca92ec7f56c0379e6b7e28fcd3b5bea700983d9f47c5c6fcd0241587975736e7a3ba31f34a736266b76bc863387a973f2f5a68e9e0924246afbe0eb8178de896b21ebd0aa61c0cb0d7456eb2feeff01b1fd1ad5ac2fc786c4202014c268bf7d8da47b02ca0dd258238b3d7fb93f15b8e70820d3806929df6141162085ca092e27ed8882efef1132e2c32522e0ebf231cb6093b775432a08835c039ef8d5ac8c117d2d6e6d69c04e52f67fa1ac578626e6940b74414fbc0f01b95ed3a8f245bb205c652dc2f05ba44fe7778f78d4d461a396edb18d94c202c087d514345e0d1dfd081c6aa7b9ab0e0d60400048ce81ae181edae1a2c7484845,0xfff761b45f0a5817a4196ca26a34e3a624c8e4a383ce15ac9e0adb623b6e4414ece500128f1a82e866daf57c5dceaeaff6489f05ebc5d8d5bd68c4265325b6d6b169443c2da1ee98bf3dc89fbcd15f529bab1dbfc387fb27d9ac5b5ac77bfc31c95f6cb0cd2c05afddee0f09e6663a4f4fadc6541f25799e56e80cbf6e503996c8463f85164efd2d7680b621abe2be5eef3359b441d15a051a20392a0d042a921ffc148dc012e2670e5ecbfd1873c211912110040fce2aee79dca34ddfc6bf5e2876d3a56ad2c9821cf7b32d7be5a00aad390f5e3ae2b379a55d6a7b654927ba18515baecd2ebf0fb9b868a9067cae9c70aac49cc82e95e24b54e5187f1e5d4d88856f9164bddb10f169494844c17b8676f0e1e8a5a36870de254d336c626b292e85bdff7b0ca8d7baec3fdca005a0abc6d4aeb8ba48a1eab186e0acee9e6c0e64986489de590cff279ea19a424c3ddac50387237639a7530e3c6ea34904f042e4460df84677dd79acfaa,0x160f44b5e4b5c09f27fb95bfe4d56eb8c7d4ed37a71821adc1c5372fb10c77dd8bfb45903a785e8f53caf5d07326506c56419254a9e779bb9ff572a5416388a208f6862035461a848c657e5e3e3ff54326a38fa1210fc0145e9a538f65b78304245e032316fd41450cdbe1c429d0ed0bafe995e3b0ba65c9a615a4c60071d112ce4f9eaf926a6746c260f71f103ea3402871eb47c9a9cc551111d5ea61a59c7f56bc3d5dc03af14e51042bd6c948ee161b1a11ecacf03734c21c1a66ff957a3bfc4fde43b2a646d4d033ef36aefe0e4fe4aa36b43d0f1735feacdb5d4500aed8022396eb4b6e83da6c257e45b4879bee1b323b3efbc7ff47e9be4f835967a39259adbb76761e2b07d8b1d2e326029e048b7d79e198aca8388ef26261b9545afeb5fffd3c2acd1ac1a11829cb67fb1c0449de6a69dc8a8ca09afe6c7f556e7a348f539225d9b48a2d521d47752c98eb6035c90d018df164d1357e5638035bd19bb80f5f98e3e66c5a30a61c),
(0x4ddf8a53b765fe7e9d1e4131f1a7a3c4f4d52ee57b46b8f97d4f8760f9d3ca52480b3cafec2f96d083ce46d144447327f8c8ce35b285dc64985c472bd0834bb0c0aad32b72ffe60be0bac0ad947d9a99a77e5c197a4fd713b84e2ed2f0a6a427443372b7ce860b3925b88d989f06615e6a0a655e78420856e92578923c6ae4d6e11413de1633acf41cd9848256bdfbd0e1e48ef64a7f32f38d2ae118c91aae49d7dea8b1ad9523f78881ea62e5fca8adf175719b381cdf18f5597b5c36f5c8763b591fdad60f01a1baeca802c5bbdd27a57b02bad596415487bbc6becfe6f77cf3c8476bca950e0cc2c1e55c47976dcf008cae95f095e7b7899c8133c69d1fb288df8741f6f54bd09bb3d43a8b581faa5d3f49f315fda071a1185afa0751bb49054e90bacb80173d24556ac498741c14a0aadbf2d4574f21a7623381f792e33695f7e437949f2c8d210acf3eefb0c8fb9ce251af2c46281d9f9615654b1ac1c28273582f142ed674ace49e81,0x213105ca205480c344b827b74f0039ac755bfd79c50fe11ff1180b5d3e5937041516ee3ef1963193e1c87897cc0df568b4d2387223db7e88df1142dd51a42a0a06f4fc083acef0e00737e07026fd2b1842a1b36c45892ed19b8c77f55c6df8f75a292f0d48bf5a0f8372795be6e488220d1481023805567b51f370b60118bf5afce7271f9e30d0c23a98258d12ef062f54ab62b8280aeed5ddd973322dc221e91f8e7f657aa85f6be9c480aaa46c6de7640c3b43ac408e6ebb3175f2117c4f20123f2a93fac094c1f7887e4556fe47ef356b5c9065a14fb4473a41032fd8282d70145064ec2f5a1c1b36aa46b7f29034292cece38fe9206a378cef2e26b732cd3ec2655d8b0ea3e1ca6e386afefa58d73df4823f151f35ea4ba480c4f807f42e507695dc9eb74ebe06c4d94ae7e4e19113a5408d9ac107d262723d12bbcf6e6abda4e9cb37f512c1da48805f3e38115d919a973eb54fb0657f8d49fae04effc26f97ac1db62c877e1fe27320,0x4151246c9f26f4abe3f3bccdf83d952dfbe5593b75645c9a7a9bda814e485d84ae14c4563131463dca804f7ab8fef63c3eb4b0cbc37162f78f9dd373ee3628a55d83bb618edc4aba24823643e20d5f1ce77a1ae54d423f28caacdc8fd1cad02cd5ac77a11ed1418e121bedfb1b8456dcfed44a6096f99843d8decdf85cb7869487f65a7fb2b6d82796d478fbd54c5dfe336905fc03f1b264b7024e74fd70436e89d10a3ce1f9ad6be4b6d266891bd1f83c9ad3c62d0314caa1d3204755410a4ae5778be0fee02d80477d93d908ad63268f03df80deb70d9e07e399290b7dd061c3e78cc4558362afb8fe522742e9bc790a3c4c236adb951a290124f855d9ed271a5ada90fad7b43fc6529ff083100b058e46cbe6a27a12a37383a8549c5cecdb2a98238637d654c75d473723a52acb0646a4e603cbb81c9add0a537ffeb4a638cfa57c85ee433dc24fd8c709b1c2da73e27ebbb00767a39525bb2ef5b3bc25623ea972af719ed9500f1c8516),
(0x22af5ed685a1b7b858ef27bdc4c850db8ba4abe14a4662076fa65a265b862b0f6202b149c34cba466394f25ed94e14e27fb94088bec1cb47f634a9db2de15ac87bf0960a4c3aa670ae5a6e2dd03169ca0c3031f981106ba5d28922af081bd901554a824a8a468823b623116148649182536f1d6271c43942e5dc2691f25504690d4437515d17883ac2918a1b25aea296eb7d130506f263aba692673e5022983cf7dc365713767b8312970d6b88bbe7096999f557c8a02c2899a4b414c187ffd92eeb8bc7b123d036f4a9ff73eaddbc098fa78c78ff3d0b872b2a44d3bd4ed5b73a889e124923a6370edf0924952735e10d031095fcee23c139dd98d63e361942c158fd9d704917c447d8a077a4d4c64ad6e6af63701d435774b27947b39178a1d3ff031d940cc1270b611c1b7a69fc60a02ca65bd238d43fc2d1f1551ae02f0acde4dcf790fb6aade79e8fcac938a2747fb8e9c63a09821d2107b93b958a785c57030d847d91467f8f21762d9e6d,0x1342d9ad9123887913ad427fb5a95d5b68ac8a7a13c7d8351dd36d875f4e3ac2cbac5eae39f215454eae39e2f54ef8fe5a76a742f924e19059e8a29378ca24ff14912af4d853f87c3cc15d80cf6d42d4e24e66fcac6dd9fee042ac18005fcc5c4661eb4990147450c1d641f71c181bf05f6adb1c3b248d542f7bf17cec036fabdcdd30af022a9fca87f115106733621fbfa2be7046034f623862d89115852fc505ecdf4ce125dd28815eca6821649ce76e24a8d7a185a464f4098e79f34ac6d936d74f8b24da5688a12107638063aa958fee3afb1fd054de468a4c78223f0625f229900d93b2a3345ed8480c815dc0936f5219c9b5b6ac69c535cc331f0600fc935a94126bbf9e2f8227b515dd81b33dbc2596dc4668021d306008b00bda2e2aba4a916f715766096282d70079878622f6404a2a5435fbc24959608aa5e0a2c5d9c108f7374c2b19adc03c794c108e009644fa4bdfa14dc4e94c89536f8f22d9343c4a583024a57e4e9ab730f625,0x19fbe3fe79d8fe5b4a8d29e008713afeb9cf33234d0d086a7a74cc1a694f8164b94aee5bf29cba226fbd9899d9433e7a855263acb5ba60436415949fbfb25e45f98f1dc145223dbece79f1637a36eb1a9a05293ed43898a1fd7f99fbd2b130776d3d85270054fe030a2cbae6ec20c50e2c3e82b786148e0620ac927712228293cbda02e1684b312c5792ad9fc3b1ce1192ca998cb7e1cc4850a7e66a04eab6c064c25dba1f5076dd140c9ec633af04ce6974f8b9dcd2d39e5881d5164a59cc2ce50d615739231584472c618ab4ce0d26cbab4ffb9b00ce19f905a6c7efe0ae14ba5abc196267fad6645f6976f3eb532b8208070b235f7336ab8e6b7d2b7d017b96e4571fae2cd07e6d8fa6003dac157745a08a5b29ad0bde7cb7547ad69131e07c230a24db7043d98a5b07aefd52522698315d0d081d3767aaecbd65e91703418f4ed55b3084d165e29817a2df4ea2ca892bee5621747332c2bbd54365341628abe7c9485f055fcecc0d9519946f),
(0x1d5b7133ef6e62b5208bf961c33670c9f667323768e2e6d81dbcab64dfaea4e19edb59e8b7f428d87428910d0e0a71b6be0d3e924d7e9c2b8a2fce74e24af15bd8c0df2a3ac9932036de4ba9b82ad6b3524569c857007330c39c709267cbbbf1bc1dd69b919d9719c3d899e5982b18d56fd8b7bdb2dd0e5c3277cfc83ebcfbc1df49c917165c1b1e85eef9859eaa999edf5466715d0377a2c87601b0f288ebdcf8648ba13ed9e425ae23c80c9064d41a0c389e735aefaba7f95191355deb580bc6c1f2b1314079f984e67e7e0b10ff238ee49771c81847b26afa9285bf447c7179b137a72acbdee354d1ae15eab66627e10a8340311ca71d8bdaafd90cbedb54f890561ce9362b89f638c44ab4ded0ac77c62c943d04a480046ca85efb65cd8635e8d073903183b6b9b9e5acc64913484df24e6b7becd1e01acd1335e62692b4f22305e66367ab849851ed882950e394c5759f0e8f5a572867ed37f6f41e4904b1a4e9186c43c0669182ca0ddec091b69,0xe3edb26021a2abe400a522c1a4b7f1c5af3ecf4ec495e13495b5ab224689d292adb65a0c20110a4b836720e31f1ae3b3f750cba202d1db46d3ad73f53cd507c3006f5687d7ab0685dc09428c5b96736b8e2ad0fa8dff5d0fc95bdf67793eb09ecd170a529ed1716ba1980d90cb3b0a237c936f5a22084dd20869cb1dd5997aa9299df3ba595b58f14aab0333aa7fd166c760df66df752c68f1449313565817d3a88cb0985751824ebab664b27ac465fa8c4b05c494ce3da826ccc72f7f5c8c5768d815f9e9f5957d95a48638e5fa96e71b964dd919f3d5366164b072171278d4aaf405ee958132507a7e7625a8228595db11a153497607da8493d2ba0b3f1e98ac880f250629e34fd2a12b7fac1ac1bde5600a901fca314f7f9388a09826fa0494883e7555c76e2fc4399dc673ecf5ae6e6dba220eefa2bcc6f5a3fe4ae9a596e4d853bc3c9dd24fe63fafda64ee9377c8bbe671fd04d66b11632ffdeb8d490fb0d66ed18d48b966797cde4d487ecbd0,0xc2efe1e5939ed9a4fc28af3ecbe7ba79c8b24dc493248b249bcfe5fa59ee2f2d6a31154fbf1d0a2a78866230b9b14c796ff440505af297658628849c30a6e9be9ea97d095cb8528a2e97f22c864a7f1ed26f20ccb595411595fa3693b616dd24513812d8a747abc696d30f221848f1df316e1c15778aec5e666c2ebc6cbf9ad65ff5f1643f2d506d12aa8f68beefbf4a3b2556aad45394954bc158db8414283e57fcc632ace97d4229e5e5870610b0b903a297ddf359817279e339bf027b57fe5cd17fd7fc15097ab343ad6bb58b15f794c51195844bdce4b06e83a6360e83f0079c6ca3ee3fc7b2b0ad251c0e7be42866d5c9efcf4c7682d94eb7acf2e146665f3928141c543e9a390e646fec813d33c2ed55ef8e35cb9ad215b83de2d771bf705100056af82fa06a37d031a0be53cd16b99e7e3317c48707036c9b943818f542a356abd46055a5c453388dbee28beeee59a1dbcee08a667a598170e3f6cb70a72ba525a3ad8a8ebf3fbb8621e69a2),
(0x1ab4d3e1eeaefec696df2542e1f5fcfc5e29f35e9449caa09c7c8521ab9cf182daa32a4e10ca8a0b15858c6f19004cf005613dcff7027ad19d290c8c86a907f6c3ff22068cb59ef8e45069c5546d6fb38ed6de05006102095bf06382943cc0fd20fe14ccdaabb6ed4889f99b56dac37d32460809436caf30778e6197397156fbe03edf63359e7cda10b7e612eecb88c3c9cdc31207dd04090d6f086f57291a38187b00c6260e871eb8dc57dc792c5d88f30a32d97f876ac0e8f3292b80d69a66e46720bd9c0464b1cfac9e578bb8d4995efb99a9ab8299bbb5b53b00aaf5ace825a7425e7a6542746d337f8bc53afea0bf8393d9212725b42a7cfba0d98874dc3c8b9e0e99b3a450aa7765433b2462d20633e446e400939fac75ade04811d545138b7c90af3dde8ea5b521bb8c1fa299f38fa05dd051740fa25b4589103e735d8ae93c40de87387feacdda7802dfcd35ae90d0335917f43348e0b0e483296080e84f0f96a008b023288834ca7d7fa1c27886d0acd546444ac57,0x4d3bea5a3cf33e01e0159ff79f8245f86ca3d894a65d862c15228d65a30321fcda8f047fd45fe870d97c15cb9dd3f9d3025f4699dbab0b6b7ee2db4a1dcd8efb45b04a95955f31bd6bed87cdd7bd91c10f71fb96cdcc05f57a583d8e4eb4508fc98c4ea7ed742ad6a19f7ddaf815526fba1205469e3319bdc33bb00a9c49144672cb61c9f36181e18fe242148d8b869dfda9c7791cc6b547e3aee3489c7afbb72afa9daa20b95d90e97a0544bc5dd5b726aa99a609e519dcac63a268077a79c9adbb3f90d00ee757d8bcbd6c65f99a0e4249ef92c2fab273416aed2d5644c40e5959fe1ad4751925095b84dcf9b8ef69baf0a857bd7f7437376c64190750253a49ca3abe2d5c5695588fe8fa3390eb107803a53ea1e3ce473f30262eb74b9d3a7cdc4e72a37b3219323a6bb003fef8c1f803428fbb42402379ad13f25a1181e6e5d5a46e81f70167de15a9a9b8801c623b08cd318a8f2a7b5376eb53c148223e23bc41c3407142c9b11c640eef72cbfd8771563c4072a8e8b8,0x16438e849a15dff089e7e151eb287cf4277acdeb1f5f0daac9838ab4e5244740978d12689062cf4dacf465a28f8b2b34ceb1675d6dd6202a12e1664c943c36e147ae9dc03527a79c579a9658cae1f8c9fcfa776f1ad63ca3587df4632b826c0d4ea069bbb734c7f4d20155726d3fb3cb47e7f197d95667ef565fe4a5586fdd4bc1839be2182f7ad8be92fa447afc0dd9e8ed735dabae7315388be009f89307667d0b4e7419b5100263e1354574a6e2fddef823b1272292c9e9ded9939db9c38cde86ee768213c98e04b7ca179ebfc67a36eb3b3a73a53cd557406c5ddbcbd64748e4fc16dc69c850e693b2dfefbde2a2eeaa2c2b476b2b0b5dd1255fb62bb0c59a96904e0b29e0e033d19c0e35b37df876b3f0780801d8f0e01e47d89a1c6dd37d7f20b9aca3399150f9a12912cfb75a3cfb15d01780c3c3c2e23720b00cb329833eae814dc88385efa48ed6d012b95ed1d4eec223013380769aaba652deef89d9c6199d9554f2c810f7a13cd03a5004b0e0ee78e2c6aedf738),
(0x2afb04ff9c21a2079acf1ff7a3a7e326278b83ac36a6c21a7bd86642303094ae97de9815a305f629d6a2ee02cc3c7bd248a87f7ab187fda958ee103228b808d1236e9ac28a744bd88f716a3993e01fc4f9e1cd500c9c1f470ff6e0262691c6976118e979afec5a65e0be0db5ffc8129d7ce8b4eee882e9f20069250f607267fd5ce52f83aa4b10eef2e7f646784f901b18c725f104a7b27e919eb193304626324765f53ee53f617571829d66d3036688672469d6093defce76e75642038d224a159a6f9f6c851df7cff4e4d98d4e966cd1e3ee546312eaaf2f8893d56bc589aa08fc0acbd041a16cb6fd2fd2567ac19989526caa7cd7614ea279c1f0fd4856a181f7279d151198331238c39b01e840696713444290f95c0a613b30c0302123b12ab6dd3cc1ea8e20d15b3813ad6a3f11365eb56b0a9947db66b7929e2720bf2b16df03d026795ea6773f9fb2983319e1778df16b91aa5a754f3b981eec69d2c95c00b30f046c5a45f2952d0f2244083fa7c08cd11e617f3b25e89,0x1117216b740702a64cbc710ba46e8b5e25e600b601f147b9853fb0b42cd653754727001e827e9d99934304d6f21314040f9030c6d775d2b149cf491306eb182a1c99ef327f15c12f69272e729335470c90c4fc843a7dd978d74e8bf82441ebbdc3ecf2101e6273daa6dbcf17830bdb393b8cd98ca8211a261965c52d8bd30f8fecade081532a6f178b202bdceb50708a17aa80ae571699eb8bc21a2bd2e895ea41d053833fa1e8cea8c1afec8af578b298356f3cad21d69d052847e9b3905813da949306f80a42ad038bd1f4d26af2502c5735817f8eeb51f45433eecc6077de415a3753accdd123cf9ec1291a240723de4fadbbab7fca1824827442e960faf0445b8e93d5e60dab1c30f39b06a51dbd2f110a69a6350b14dd73a36894e3cdff8caf5a0fbed2a8c34d59241521796864a1729e03d25b0ef473c47b1092bf58dd011502b27b35a20eedfc064df9a1d45c6ecf70745bc92ff998527115a34875d593dd97e9dc4276b350d144f709c11d4377a4bb333b9c24254c01d,0x101db30ecba7332d62cad65b90ea3a170049db1bb124247fb9995aac65d3bbbc7c2527a7012eb6da97c92eff343a6ca2a98aca4f0f092117dabbe767f51794ab96bb9c124a6434690365c514bd79e6c806db554ba6456ca450c4688149d741e1ff85ea369017c370c75c016dcf8de1c551c5e5ed399ffbd3d4fe56083dc024950df63c2932a42ed0a501d74f29348eb755d09f9ecb442ce47f8641371eb44eab4a440a12519c57dc9dab224ac9139c051027bfbf8b3a803a9cd66718707a0931f0d17ff92e1bac6b754e666e2f9f2ff6af80977662c9f45fad4aef6ca0f3cc686c6170aa2270879dfd75f592f524473b6f236e5f19d345f70822abdfad8182447de989cd64bcd23449a4ecee0753c8024305965424ee25f5609a3b4525c0e90b32ee3dd8be513aaf43fda66c2f7abae59b26b2d1433d2567b07b97afa1f61e5f2d397a42cfd03c0b31c224c24ffd4fa3bdfd6419b69fa30208d173b8653ef4ab026de80214ca9a70a226de085bc18849468f1b292137fed7f2224),
(0xfb6d618173ca0ee3146ddb34976e3f1a561c75460dc3083f04b02850f7fe7002458fb511b22303bd470022e885d5612461e10d9a2f3d50b201a4bee62b8a7033ca9127783e05c71ed93ca830c936785838f211156183d847a7375fc1ac678a03d193c6e8444951df2eee461cc440d6451d8d194c004cb1a014bf13372f65c0a972c7002eead217128d1b45fcc4130d3142b619c724072e7bbec09f2ed1c89bb8e70242dee8f4ff9110fedddc5c2a486fb5bc56ce7d183d2d7a37cdeb32de10ba357ce471a0aaa68ba8689d0bd25d70c7558c90dd24e350638bd4a673b5aa01360a09bc6b20c2cef4ea8b64b27b7b8368900231898b8141f55ac7ec4200f99c36a02a24ff0b7c9cf15fd1d4a94e572f951431610c6d9dbbd02eff85ee191d743e8c0912cf4019f5f5c92c6efd41761157281810d97bb39a918faf8416f81454331f1235f149ec4541cac8479f978826408fc9f91a036cd9e65aa7d5b2cd2d63b01f70ae6f0deb7d69fc50f4e6946da15dbab3a0ebe23d3033f1dd5832d,0x1a7218985561bf0a07bf4539a142febb8b948e12b558f9ab9e08b76bd09411a9bbe43c30fbcd0504a3655ba7d1f24f6eac1fd012802bc96ed6780de8a471de52736148e25a0c57e85cfe293772c1e5af29cdc694da7b177ee2c893344770a1a9d41f2b2e51ff1865a67d20687012bc3481b1a9c7d9d5a4a00e92a4f056906595658bd84cfe4b22d87ec2a481f1d6ac67f2f46e9330867ccf07957eb4eb7480a4a54be75ce4b37fc9c66bf140d2b78fd64b1a0da3e7e638156ce786d05c35e48975be318f22d93c96ac14d94287dd54f58b4bf38d8af001a69ac7561831c34fe19d02ef653e724cdc1ea7ac6b318f7031906c61acfba5c41eae04c89b4636ee4909d95cf0c53ee971d8ab8f516a19eb2bf991bf19ba5e6ba5c23f7f7f9f0cd805f73a4739d09c1236a1a7e1a5f9a28605033e83f7dc17fc82bb2582e7218c81c4e15c1449b85e9843b64d33b5e0be75cd7a45847cd8fb1171690f0ab8a20f099d1986e3bd4afe54f8aa3223f7bd0a80419b8f8f021f15ac45df7eae773,0xcaf6cc752f50c81317665608dba41794523fbcb8845e4d69a1cd299cea131d6cc2526cb155b0b9de5d622b7c44c5c9e0e2f6938fc48a3a838602fc735eb123b9ad0795b27e8f1520e46dc7d15f01eb87c5c83754fcbff52dc804bcde6c9af215c00c6aee2ec26b54acdbaddc07a6e9135d0a70db760717c835ba45d4b0c59cfbb58debd6dcb0ec57d126affabf1a19151d5b5e852cc6af919d6e805b9ff42693b02a97953b46a4a3e5b69888cebb77ac7067bf3c2576ab0fe36f7d184a7482a962df7b03ae4210184aa2a880d84824d1b08b02cd6698eb6af437adf9a56ed22742fc28d3d362803ae92d5473da2b9c7a55aa82e3cf77041a7cfd1e6415eb0fd4bde01e49498d8e9f924ef18f90387f07d2151a89d495d09a664f81e64f5a90b587f1bed4ed5f17ed4875a899bf12c10222b1494599711f7ed716efd58a3733d339ea9ae5e47a1d5537d53d2bfff87877232961e118ebc35a309a4fef2a5876a6cec60e34b5014b204b4aeaf80eb6ef4e12829870716128a104651f45f),
(0x9a6f59004b82a6902622b0e96e75353c1b304383adebb54913f776c4f026158b6bdfba387bd968a7b7c8378af2e5ef5c13f6a66aa320c2327ff6fca66fca69ea10d1888cb06d2d65f87ebc763378ee0deb79d3ee474dc041e68fa856a18e126a6a4492f0c06755f03146ede9759f380cd4c175ff37d9a1292e85d55df28843e1ac427375d51d2afffc8508f069da97563ed0dc23aa304b718682ab6cac22d743f40929a47996fe29d01d603f923fa0165d4913ace144fbfa8800f7850655b124b52350407add8a2a7156e170e89e9478f5f0e76c929df904223588cd1f2e1068ae4be7c553b89758fc76c7206e70ebeb0b92690aefd2e07a767ae27624d55f7dddd67a7f87d8dc69b180f6e8cf403ab9e24b5e07613903c5c2d0f09aa737179f031ffecc740fd1e95dba27c960c57d3792c6bdbc4bb21ece011dbbf8ac22afd14dcf71c9ca6b850115ae1b93a83a02282828744f25d96ace98dc518daba488329bf9ed374f42bb6cf41ab39b3a5baccabcbec345bc7a175416342e18f189cf85bdeb,0x36ddbe537724539ffce3376ccbdd9d02ffb63ed5afc3d4bcbd42220bfe38a5e0cd37bfab06a3fb1dac524da848f3cc57300312b7dddb4dda788d3c8b3d3208b94d5fbe59d44e11a70fe1089e1a7184e4cb55ec3305ec4deb5c266e74aaba916b8b25bc964878d9ac5637131a3f6fbed7ca7d95c4944a6bdb5acf5a5032a015dcfbf24f78d39ba079777de2342d184d16ac77a240d5d88512e260b0239e0c8a1b6ce1965ec159b9a73dfaae913ada9bce824af8f75d2b930b7ee45924e57013e31e418f64b83739b7a06646cfa8aa03cd8d475abeb4dda738ed5da9651d35b9ded578b1dc372e3692cd30dceb13cb914b1f718f7fbe50b9940cc1de3496ab9432295aa38292b85560a6f7c471c285acbe23a923d3f2f5a825de6ab3e5e702cf59e97bc9a8c4475375dc36b6c759efc879fb988206438885e0a0ca194a7eb1af9d31c6585ce55bf594b7ad257083e173318b637a775b56eacd76f13db2a14cf52c04c0ebed3c639d7893a3bb1ee57f6e9d9555a90865ef07a1c1c35e0794b9aad0071,0x7c320fd4d9e7630656719f6abbbb0c9aec1c213c657f5d105ffb826bca5ecaedb7b2c3b7b6b315f6272cb379b0ed72cfba0f4e6ccd36f15216fdd52f32068029418de2ed705181a393b51bbaaa36e27d1a4174cfc0561976309fdf41bb34acac556cd942d0aa421bdfeeb2a1b55091643feb80e46c19d282d97699a8515cc787262a99e2e7f78c69e8c9806eb98f8a2eee4d32c4c52300a9981c536999d60aab0c7de4584b8dc31d4a0a570bbd7d0d7c18056bcf3566535a31efeb53644591aa4fe2a204a2944c8e0d74d3d1472cb62a733d12cec4460c70ebc224e4c544b07d99f68297127bb3a210dfa20999d2f0c9a29b09d54449b23d1262a1093a57c993051453e19cb68b4ff71fdac949ac4a6d0aa85da22107bc16075987f3486662572a61bcaca1b91f25b4e323c26384673aa28e3409814496fc49b51b196473cf244cae9fcde3da370d4f0cc55ac7ba12ac7facd3521b669be4cf15f7a121bf3688f350709ee8f6fcffd1ce475f6aa866304185a304c6ac223ee184e04b2db30ea5ec),
(0x1037c0120005cb53bc960431c48ad2cfc399deebc499358a535bf8cb9ffed6a0c5a4a6884c5d517f7ea81c64fd730678164f4cda6063ac012d316b7a62e4ceacffcd74e21b11b148552df599d192eeb870e909e5d21806e210ef8a2426b68c21f84cd2fb2ac3a642261cd84f551a7b6ce8533159d3b825d950ca1aaf7210c63c0ef8d28526476f919223dfc01619c3ab02d6c87d7de012b19df11b5cddb7c02ab8a9517f4d91f56892eb528b82b2936e3c9da588a3b7bd3c25d9f7a8b0ec824cd2072805fb6b7793dc0d0592f1b180db0b294559acd96c9e32cf5effef48877e6bc742a94c22cfd734ee9d6314efda7771111eb4438a73b14bd610cc099759f67aa53aefb02e5e5e1273e3306c977b1f79a52c97c22b932373ebacd5caf0d5fd7833492176b17a238663927f21e9cfc307daea4c0ac6f8405002a6017681c91fe92d32af31c2041e8eaf7f26f34bdc6ccecc56d0541eef1e0ea53e991e357029f6d6632093b391e2d4e584722211c308eaa2f875eb811a08100a7031a1299bc0959aaf1cc7b,0x60851a64de378cbe715da86704d0ed3503f0e28b6fa06bdfab9f60653552e25ce282155416c6cb55601a725fda9a4566faba81eff982832e8fdbaa8dc8144446dc718de790771da5781c5025f1d3eac4d54c06f9144851c14458311784c6fa7e2781da8ea8adbfbcfb4b21ceda803abf6dfdd312f8c9d0d4d89a1d27c877eed9e8d91076a510a0feb6fade2751c332a88310d3908330fea61ef0e1ec2ccb48b509804ef6ea2ad1eeea1416b709dda38bbe54b53e48912b32a49289ba4a7d7301ccb0a9964e5f773fa30c4240bfb041d99f7560392a7ed252ee86fda1a3bd0c240b54340a0c501550f6c8cd993108152c66868a95989b4062a5448d48b08ad0cdb1ea9155fc5f977b0d57d33a37c22a619c48ecb5c3e148ee6a443af69b7455e23b26c5dc0ae6bdc3db962d955690165006a1d904e2bcc96e4411a787b7d90082445ecbfcc0d6a9fc5aeb1326e8586f6b2acdfd21465285d998319f7603156d90ba690fed811f6f229fd1c7bd1225ef00344ff773cda1ef1e51f2330b45e4230fa00bbc2076,0xaaf2941b1b53dfa167c63ced95d23a1f247fbef7394a0f7c076c9e85471fc3ae1ac8565986d5de1dd978e6c2339c0f78837046c9e72c8df41d17648704959152aa213579123d935be2f2e9be5f39fc934d5f2d4e8e2aead698888f57d73c8a444b1c562403afea0cb55170aec5fbb410a83676b23e3925b6efbd49e1257914fae0d7cd65c509ca16223f71e24874d5975ebf4b99bacb12cf50a0c0d23464467786693bea52e6827b6d91b357b3b48730d47d560b6d9b6a132f64950a47886809326f7e57a331411bc5170d7c0a91ef2c09835697bfc6349ecd2d11a479d922eaee83889c66ad50faaa64ed641f405d70c40100f48f160fdeff53d487abf06ebb8d1ee64634f1d083cf5452cbe36e9b3bfc28910a1cc88e49b9c3ff33b4dbba56a31c2ed75dc4fff8cacc0aaeb77e7474c72fe02d5087d08e46ad51c3dae112bdf43e9696a0df1f864ee8d989bb9a670396744c6be185700fd3ca175e65c989ee57b4971faadd66ed4bca1b856b962ca7103bc4f2f10965a104fb2ca12ec6d4dad76384abd7),
(0x3fb87c1ddf8039c6378a14aa7610ecbc19fbea403b8154acb5655a089219e376f8d20427cf0e6adc6c9ef9bf7f42fa9327f70c6736b12173c4c62759d0aa76c344af4c7cd80ea685c47f8aafa15b6f4ddce52de698f45e02240443730db21f5e04c4a88013bb30896b8af1cebcf3afd465150c273a7f652a0db10f95201d44466aa745774bf61da19184385e56ce32ddcb365c3a6a97b8878b9575204a88b752bc6dd9db84a425c7490507b734307a3c2553779b456440bc80eed54b1797f3c3b4b95ebd7ee2c63abb0d17b3594c4937110017417a6d27fca1344cb0dc79daca9a09102441088d28a1b42b68e8b6201d89012e20fd348d9f891bd75b63726def54c9bf9235f34efb66d2c1a4ac867f8268692faebcfd4f491400a0669992e3b48e27d03b08d9c6546f711d56874b0e8a3755658de3e3410ee61558280df2dbe157bcddf8e9a061cdde3584788d158bd29ca8fb5690b29115ed01090aa85bffaf8627ebc172caaba6059bc1e0549b8a4bf9adf6ec3aa4784879ed915269e96f49b28c68d92b72ee23447aab,0x578ad18eec861e80e262ead3b8aa9e328920209848369574c67ecb84abdf15ba4b7e16b06a3032b0b250451709a13e215c9bb33647b3a3d859616c0dcc0a0a2d4758742b84d32d3ec4eaece3225a57835f738b7c51ca08e1198558f1f88721ee78bb6af0353c6b8a5074955d8199c5214f25480007c02182f2b0ffb081c24f11517aa2af86dc4dd185ce6d59e9972de58bb1d527113a50006033298dd5d659568b0fbc203a59afc3c07e102ff132c63a7e186dff6f48c97ffeb8a069c860b808aa2270a23915e5005b5a6942a9059b70647a5f47311b9de2a122d19dc1976c1b70814c16b481dbaa7a9f664d07e36ad6eb0ebbf00554a02640843d41cc321d0616940088e7fa183e374f60c5d48c047ecfd90c231b8b1369500ae198135832a2643878e72d2f12bb4f3e61e07b031b740881f26c3d140287daf6a25be9538ffe4fcf374db192ba5644ddb75fc155a5a8098813b4f973b3c85f4c6e8eabcde7512d689e47202c88a58f7eb588bd0905fa71b36df7c2ee438e330d634290a9726a07888e7c2ee2f8bdc4a4f,0x34f46516040caffe9f0c1ed4c195d054ce5c35a59bd8e3c3aba1af31ce4383ddaaeff892b2c5d8aeec08d049bdf27fdeba0efd294894786a8ea2fa8ee7763809adab58bcd33dbab485da9c06b31e9a2654b0b54a9afd6af4de67cf6c1a334e598e64ab3f0cadfcf5fed7d6418801959991ea4662e102ec07e13d87d5c61e188acd52885497b36caa96a8b0c7f3f1003b90f32e0135f67f27dada8ca780fd15ffdd39314107faf5df52548949acb4298e333c9fa6be2a29ecc65071771531abca79ecd1ea05b43357bb17e2f43fa45b579e4ba8dec287a48412be2325f9264ed2f71b88f3879c00e42d0904bea40ed813d9e877e3b3111656ae6a5ba78f23cb1623b72f99389200a241377552ba4617633b28186b39be3c37eb9f63cb9e23f6fc3ba7e09f5e626cde097701063db78577b3b70f45cd5fe12c0703c933a945a947aaaede816ee337b5fae5f453e41167d183674e4acd51f08ed3e1f0bf011ef86978e089c271779f95d9e2246a799caa6e7baefa3a01ed8c651b94dd1c5dc3f0e1020ba3fe8772fe5efad91e),
(0xde2befb73e7257a298b072293b3f0969425989d43fbc39cfbf51e57b46c3d4aea6943ba9e571906753da4fb445dda76188732d8a5afeb1dbe2dce5434f34b9ce2ed2aac9cdd47ad50f472f2a06cc9a1b6597eb03e65c40c2ab465552b3115bc4a7ac1c49cddbc6ef4415172120539a152a8d32d1e0af3c811376c8fff931bdd1c7212fe3fdc6557c029f917c82bfd47d937346a37a0fbbb799b785dea64922d2c5edb145c0f0169a9958d5fb8d1aafa64fec16f0f2bc85339842c735d898f328f61fa7649fee0996ffb40ab3e904b97cbf7157aaab94e618de7a105e02a6717121f22eaa849b85d93ea9475a18d16ba89a74c72259c4a6bb73b6a119e2b85564a804d379a6829bd8369fc55994b28689fde79749affaa905c173966390ed9e9f7c51d2d1a5d87ac24337653d283e105ba3b9743de542acbf409f6f96e7f4f133b9ce79a3a26b36ec8d05e867c4145a4a5c11cd0f610c9fbaf15505182a55827a4a78d387b4f90ede8b7167fa4a953ba04d3eecb9661dc109c738884a1693c10b29c1af607b66e5fc81dd6e5600dd46321,0xdb5cc473cff5442766417b9289279687752c1ab4fbf6e37955f5b7c8cfc398a159785e2f439211dce20d6213c241543824827e4f424bd3857ebcdfefbceb805a64b51bb4d40d2b94f5bafe240d1c484384543c9aa39ffc5f9423010cd1a56d893c52f57b6d9e2d04e2977e25f867a5bff972d17dd4cf95effbdaf700923f18afb39e085ff8468bdc809b99c1ece47469a9128dc72645d0ec0a03a2270d8911ad5d4d4997643b93a13643de183a950a098c2e817607cde6a0c50779e8634e309cd672badd6628effab30af14f2a173010beb81d6e7db2510a05b28fbebcc00d35a9c557302e5320a8e0a0eef735eb9557d2fa9372b82d3d8e8284a953921d296f6bdc1def2c8200cdf19f42c883f806ca2c4551216d00ce99875471567368e019a70b799581625492e934efff5e39d23d754f89796f7c830b411d4a5733db10334010bfa5525714fe1d5ee1f17f75f23055df1655c31973caaa87ec7d589539381653305169ab7a62a6e325d85549590a8b7986a48be34a866ba4898a6a763eb40ee4f3efe59cf8e376f2d7a46b119ba7b,0x3552da864d1500026dfa2a6304bc770cc9a3585f22194cb64509b7f0942e5289582e29526cc75aa90e030c21883ef8b3120ae239670439c05470b6624d94daf55aa9fe60f134e273cc241885e1eb9dcaf97e4e3384a91b97fbc9d9f5a235ae3c35cb70cbed3dc30c2fd0385f2f306f3db087f80e0ddc8bd1b41c30d87d311a6556ef2d312e2a74cdc2ae98c4082d656cf7962956e2c5bceefcbc4ab477607bb7a140eb9ef3417a5fed6f0648375c152a78769f310201e7659391c57f45426e9f0818096640de9155ea6ff2e05179a9e8e73ff14d0362e56ebf6b1bfdd2d29db2fb8dab67f4f04ec8581a8a77de4b989472b32d2f9df7ebf33cb5d7edf57bc398d578f115fc7e9cbddb33f0957213c5f9edbb6e41b543e7b591f7f6f64346f4b116491a702cae7e57170f20e910b454f5e1a2dfcf5a04034408527d2779eea8ca9b7d410ea136f736d1fb58287dea45ffad5a180b0eff20efbc35efb6538c74d05e98e1ddd931db03877d84c9af98364f89e94a0f26f93ae223bb183701a1ca881bbbff9930719b6e99d924ef1bab5b444),
(0x8c12d23b90c0cdba2a3fed993289faa074e8bf6a4db71a6688959a2dfc37383d4703fec5b0e794a0e90738a32119f658997adb88ca65e75c262785c6aa0e83d04694cf611447ef4d7205cfc80050b9ac14661a82ff47cdc1391d477c2139e76d996c616521a40917dd3c83574753f31709c40af6e6093cc6223ac9b77a628cf5d6e3a494014b4b12acd7d41810cb8daf4248e1d2aa4254415e47f39a974e9600b6418b81698c8b58fd6eeff9d2a294af1db24dff5a50b1ad97d15e0f9ff8ed8b583a7e49567cdbf1f65583120d476738536807541ccc96f2c8f760483ec87a63be404b183209b387f14c54c98cda1d3817a37513a18e9f1a7464d2158c5a13ccdca64174bb7ce35a6b90cc74aaf766573787f48ad9f8a808031c567234dc36513265d52fd07b91540113a5175816961129a5f99c4272d6ef7b48dea0c901fd45eb4d5473fde73b89596cd785e9316c14019114e990954f332b6020b8a4856aab3569edc1b24920c501bfe6e4fb022ff803f8702181be8849352c0c63290bd1aa62a7b153eab65b043990fc448f9ca6e94a1c30b,0x69e316bb3264bafad5dcf06e56fee7d992a4c734ab037b3cd07524ce6c11c7316d7cdb4a8e73ed8dd9c165fa460c2f41370f45f4ae9d3a856f058091bb12b24d70057c9d50b277774e9ad44dd0f97a4c228cb91353f103f88b6eaa91cb6aad53313013e96cc2432392ce25c183d8d155e15dfd8730329f9bc614ec23a5ef9b7e06dfdd00551d757c0d1de19bf056905630cf5a7936e8d6c01b57c91d78b3e01c01b879756f1c32bc18998e9097248bab2ee949ee534854aecf003dfbf592aa56a6b9c7444e9f59c5e30fde2045090434df4a0e3e66a4a0b4bf101064fa7118354a7144f702dbb4dd319bf6ed529e88ff645bbea132f4ab3aa7e3d5a58547f1e0263f5b4ad3a1e55d8fab5f26d0375c3a37335a611de4c543748be0579a0648f459701b14668cf5ea4149cb2ae3bd8b70509f22c1564e809f61da1375b2211149819e4a2d9b740ecb3191807d76f845e33b9b9bc8423318b27b539fff60a5491119df8c653bedcd0f92acf5e6147481d63c62995fbebceb8a34be8ab9ecc42c99b453681ae94a49427ffbb714f5eb2a0e04bb4fd,0x2b949113fda82509b6a16cf2330c86d985427c5110a0568bf204bba84990d2cdc9ef06a3f5ad1487b7273b71ff598070627aba447bb78a4d0b3aa9413334b8ad16ca2a132c50654d9b71c0e06cce8b7812cdc531d3bcb84e765f571e9a222d42adc4a93f385693e6bae87d2482291651e6ab3062768b4dd7c8a8c83141166d61ae1f2d20e33f6d90dbf529966afdf721e4b645f2fc9409d4c882feccd21b8471eae44809f8becca8b4f9c3bac76d2f2bc82193e23920465d8c62e208a2d7a4174450932f157e9660155eeeb8eacfba0b8f5b1565d899ad070a49f878aa860dc43be38c96da7c10aa3addc66ceb1156437be03cf6733b95cb4ce10bed68f8d10726af4b85b663d6c8e6dace7c1e926adda48cd878c755ccd8a3e932b6cc5919ed27d7b1251b5128ee71fb182199c578687decec99ea864b9ebf3515696290d44a524f360e7d9cd6a933af2764a85dcd8cc8c4386d2414dd1d7cf037da771a922e009d2e7755330b998729a6d3fb924af58d0cdce0ee98b3c77ccbe43e315dabbb3ffd5e32eb17342e69b21d89067a5e3961a0bdb),
(0x23b944d1e4f8cbf7bc8a71ce941da4853010e3e15275f4a1aa5177643e54ed3dd0be8ad7d70fefadd1ae3177ca8f290db4948f4130ee6133465310641c9ad7a9fc202fab9836208dd6566f6fd7e4967a5cebd23eecaf05ff895af19d2e514e7fb9a2de0ed4c65fb9b01250d72056eefd1e239973dbc6d719dff6d235e51c66472a9fea97271c7dd37148c33d6b3889d0747daa67c4200e90f3d585a6ab1ab0cd8a7b535e2f353201e0126cffccb22abf7128db5861be98706fba0b67282272450bae5af92028b3f0037ce88d9fb2c54f9382182bc2bffb3f014ee05d9c2fb7c6d41d5e0c51d7cd21bd0e6843bb3affa6c4f77aaeb68aca8b66d54bc3170291b9d79232be34cc254fcb37cc23b030b2c234e8d74925698330810808aec3967c7a33716afdab5e98657f7164297b685f986c835edffb5b47aa77c6234fbae077fe5a4455c8b902025501932ed40db6a3ae8c0b4486224793219f79fc70e86c759abd1fb5963365cd0dbe8a8c46e773e28b541b4af6d6c3ea5185e6deb6d830bb4f21e9c32c2c4fc9ebb11140c2e9a263c819ea920ae83,0x1d77eba466f8869ce93c1d202e5195d484ce11f0861f34928bdad897b0a9e53f927496b68e62cab777c78f2b6046534fccbcc41aef6e0deb08ee6da976eb01565178b6b09afab756c71dfa7af9260498c5f6478f35e1ccb4414c3900dcf490c3aad3e60080e7e358fa0c7348f92db98a7e1e0c0c6281d162da4b19ac50739874e226ac70b3afda216c18eb52b69f2949e72e1629749e451f34cbf25ede9fcd5cfd9dc321381338f472b7b5d00463d465f0614dc775b6ee1b7ffcf461ee288c1a8a67d6009324ced336c5ab35d3e61b654506c15dd9b311218b72afa87447ff69a4d2c10f0955abff41456bfc6945a442aacc827e5221c150e10c57022aaa6dc28981e7ec3aa0694a29de1f8c0d28f272d98a68ad8e301b9db147ececc7d0534558744e38ca50889047fa4a945fdac4d9424363f7b0ac89ceea4ba9e4a8a6d7cd36fc03376dc00a08d235aebaa4a217b971b70a22fa958691c95b6a1ba3188171f85e2c94e0427457438d5b0a76ce8969d056108b4ee50d4c3c9b8ca64faaadb7f35be0dbecae1315389adf7d2c72d4033c9e6b4ebc1,0x508f028ac13a0acf42323ff46c425346ff941316beef2eaf84eb8bc3562d34af8a25cf0485b08e3ec9a1530242bf12dbe6979d1c17fa534f944f10181b2ee8e1c1b603b3701cce1fbf275b75908bcd3b4f221e46857ea2671b5a36b56e1be116fdf228efae37f8a759bbef2505484b609fa215808668d8a8ef8f35c60b248a8c4ed662620395d42b3e8b0e96f610cf346cf0cd02923131e1e50bd62b2ae9a840f6c9acae8baf070f76493987fe65d316a9cf6e5ede60e1a3ba35e98f05990b2e296e2c3faafed65fda65a3a4b87bbe97755b77402566cafa373f4465abc458402b557d52f129f8f761aa9fcd028432a391d2fb7e8c14b8dfb6ec51feaf99cf53f973a1d28f4161ccfb9f73f3a59a1347d760d378e521f3f906137d5900d132b06d62ab52da751277fb163cc2c683075867068756f851ad9dab31d2942f1780ecffa2f9591d675ebda08b3ebfa8df3f5eea41de7bebbb91f52938828fc5c7e200cddf265980dd4e42bbcce097187d3c422d2481fbc7be6390e7bc2176e070c6559e74e69800608462a45237615cdf5d5000b81226ee),
(0x3a289f54d4c441dfaa80098e77a6f54383f66d269599408d4cfdedcbc768892e058afb4dcb6b6108d11355e22bb8b5f63c8a55318d33bc0ac9774123020e727c800afe17cf2a98eb773f7ab76e6cd48d913d9d36484e8d269b9d2b041f2bb2d555b8e4a014bdee12e339acf7cdd4ccb0cb508dfdf109e44e3a97f1f7c5eadf8e48f15665e08ca8e156432234bb98028b926075123121d323b7482239f41a6c1f6c863b2d022376af388651cc0175bedbf97b874925138780134e9a3f1580b17f0313edba026fd8845b990caa81f64162f16ad747cbed609e641e59f8bc99e2663a3ae7193f9a5d4c07591b9553702cae14ad332c91923c316e94e36c8f3dc173295def937ecf3f5dd907c1613d082035fe424ade5f7c23b5b8f5cdf6fe8313e5fe4ea1f852395a1927f856d475fd617d8d1a6979248dae7b9bff0a7551cb56eb4c4bf6ebbafabd3d1c25e70e83892c9d99d418a229c3b5d1e892b0d4db0135cc3f5e0a1dd15ac9d74ad40433650c38f990130635c9e1f101a20453aec39ec62251888c53a019c1814a927f2f6f3df000c54fc8929614f0ce1da69e61d,0xda17abc09da340bfe36be7a023aef2b74d30d604d3ca88d4d4f15a68231b1aaa1abe9bdcb3a476b8935ca6bd91d8fbc54481247f243aea90c5e9cea04347a3106091018a4f06d6f12fe6e2be17265cf6986e98b5a202ad274afa651cb031ccaa0da597f64d640bcd41e7344b9ea0b06860908850200a8aab0c81665de37bd9ef5d75cc6fda0f3d51c74d9cbc4b1b10d757e451ef97e8741ec9afbc744b15c04d49cb1458625a48ce44397a68bb35673b916aac2bffad85478275559271ebf42c41c1a51cc3ee92d1cf47fc65bd1fe54a48586b8cac0f686f16b3ed5a60a8706948f27b0587f52371f73f0ae27ff45c4f46bb77820ee71f82001e0b95be98b9c17da9b3e65c42b92669a89cce2ce328d445e596b9669bc23ccd153d5df3f338afbca58463190c4fa5ce183d4229d968d2e840bb24e6e6c945eb7dc9148549b581423eaef839457e08d4fa428bb72f17314b161b51ba42013ad681e31769f9b3c3e4446bd3a1d9eff7d541eaa85b154527e7b2d22e593841c3a981483a867f402f40d9da8bcd2b0f82c12da7d7e00d942e6a5c59b633025aacb0507454,0x1c5cf71dfcd05b7f7155679e4dbafb40949b2e8a8bb5892952c691f637fca80ece0e2efd8734a3bdc583805e0eaf51930372b733c3844ef7f84f7ceb8c696db16b1eb4624059fe7fe167de5c5956b5b9f7b093324907de016217d02df9395b5b828a1bdbad26a186062ba362de02fecf6c8377a0d0e67bf38377b575bfac039f715695aa598cae12ea2bf63f8fd12b80242268f05f3ca52a899d5e6828a18628d9bb7afab6fd287183ea31c8acbefd763576803f2ebfb25d437ae64f2d0d16fefd7a8b2f29548f49aebd41841438303ed60ddc1894970a260a43c0200c51a97cb3ab7e521d4a4a50434ad8c95604d877d761726ce56941c5fd3456ae3060df3fe0577461d24f6dc09df16fb7e16f57f06b3e97a31cd95628c5530ac59f29406a2ced9c14f446a35102ec0257b856f92b4183a220ff291cf53e23ba61d8e71c269aa27ed18568af1cdd8a8aa941996a360da7b7b59cd10ea36276948016ebc2568f084151f167a14482192ac82430b4191a3dd43d029dd719a7ac31f6432e6ee8b4f685b2402b425cadd95aaab9ed62d5fc8bab636f21444d0932701a),
(0x6d5121ca21ed3610793d4a6e814dfd83604bb58f5fae4b779163d1f9adde31c048de00f8f3f90f708dada52f37900fecdd1bbfeea8a29a659e60eed0996213cd0f514a67a6afd403c1f64eedd6e744e76a8cab13a89d9c785982d81d76cf0981b1e1b804d1d7febf0f744049c1b26f1c67627303ccf594282c5e25fda26ce197c0489098c1d6926082e35a602b4f27107aacf6e8317bc7f7b0aa554d3e6f49d276be58fdaef262986010a50fb41e9d2aee852df2e6e6e6e58b60a31c9728ca015923b5c90b1e3f974523f4ce9abde41a2389e529c08ea7f9e07e542097846d23af52d9d4253dc9c652368c13642a9dc065e0a8f68331477f04b7e74299a6ae0de2a8d2461bd99f1e0b14bfc7ac99b7f6b6fd7ab37a8183865f94428399ce1a830ccf816a428dd0bc53025318e256a40208a0c96115617d42749c6f05c2f505d3901fff5c4f31dc2868a9ad6ea1548e775c8fa7b857230386c089c3195ca7c791dfe346b7a713a94721337afa5c461d4e96bf41c607793945abdf098210405fae246900752c99289e51ec605ed197be94624da72a2d54dbcd7e37e76975d5e5d313fd7c7,0x28efdb6e9fa323c36c9a1c87e442ffbfdf2c9df9067debd16069b7a694ebcb4c0774b69cc47e04789f2a44d3f85dac56eda5f971d3221d27391924c539d8a3ed5c883168922f49fa3b8adc3a91db45563453afc3907bbbb8eba26e3f5f5f8c5021269e27a13745a53e07a473646d5e4a098310e6caa0596ea844e4b58b0c65e62f956c83bd5fbfb89599f70c2f970904a7712a31a125d958a9bf507a12fc98a1cf813be9880447d9d6803264580e2484bc1a1c0c0e43f28e7d39162783789689ca1bb6050009c57f95ad87d5e64c60ffa668819f859a47e107e2ea72f6b24fb49d8e92163dd87ab74881048566b5afeec3c53a9a0bdb35e6338fca1ce892f0ef6a87aa399d8df10ab2fe84d833737fce4a963684ec647d65bfff6e1b0af16535fb1e9937664ad50d4478017baecb36b3856c5ed72bde13fb7bd294cb18faa3881f10958d17b50ffd043cdfee492f659e04d04ce7d1879aa8ccf7b7096b0b6a7063f92109fbe41096b2fbee3b29d85e6a94ed13890b3e58b05335efbe1c142715d8a94da12b49844d7ddde5cb439c2b2f8b4940f2b9d8c4e087b7918feb12ebe142af2f4,0x50ef81ae94921ee5cf5b40a3d89a264740973ac55baa3819ba3dab2ee754732aa862d29a5a8268e107d1f87324bf4735cb9a1b0e2316651e0b2c0b7efa1d48fb16b9d38908239a34928644ed0ce5cbfb55cd583d3d4ba3ba8b0fc66f6ee8ca307e50ab579a605aeb4f24970cac8f1e93bb1d362541f080c12fa8946774b19bd7a05ca5dfb2d78ad61490fbcf90c78d1e70cb3122075243d117499a28f1b52b7c1557da99598741c94559568b7eae303e864cc1d538ecd517119c456adc2ca9c3833a5fe3c51ad38f1d73c927fdfbaefd0b7d0c2e2e624222838dfc74c1048bcf7a87d82900fda5455bca8f8e19a9023e8991bc0dbe9760f4da07e4a3c73c04e3cace9f1578dec71bd3c5ad86a3ecec43a2099619f69f19a27b03f9eeb64c5c4d97f5be1037359b0ca21ece4eda2bd0b9fc63411790e0f34a79d55fb913b4d19ecc089afeb75d93cf89a1300212399da89509c286871474a5e8ee8a302d3cd80434a578ea1d4ce0eec57b6f3bc4c7adc6ce0715bcdc3c58673dac60978c902fcd6b0cd6b1631fdeac88737cc2eea75e83e4c1e66c3d6d4583bd907e6224ef34303a9e065),
(0x9c26def29a9942ef9f2a576c0930fcf3b66539e655d734677f0d91d0ffc9aa2da78f407d7431deef931aadb177823e3c414f3794782ad4cc187fe7435d6a22f2518e642824af41a73e2a631a884fba4412aafae197c622eb60d9a767773b432b5332685dcbf0084b63d652bbf85db24eb194924c1e57af9eaf8e2058df83eaa6a75bac88082991d6688f0d182e2ceb069647d80eca8dc1293753e4f0bfb2f215c4ab7bbaa3226b7485acf5a357379abbc0519d6175ddcd3f6441bd672e0e2d19c707e94105482bcfb15a3e75e255a89b11ddc01976980f21c62cc2ca5daae155af62a279e3e3389167070e89eff7aa61c7b8bf45248f7583ce400c06fd8a3ace24d57f443a9c552e6fa7cd5cf6fec477ffbc2412bdaa47b1c65daaed4bb1193f09db15c3ffdaa4b4b4aaf0c3c338f6a62e769841817c7f813686b350f14bb6c2c175d12eb88714835c71965b2c86b500e63b5ab56ac9215eb7d267010d7237dd04ea77cc832126288a53710d614e9b85a8007667428eb89b43b79f01409836c1c465694920a47c5835f0ab9edc3b1bc7789562ebb7a1917aa6355b44bd2f9ae5dcc5fa7e2ca02949e5ace3,0x71401c716ce9fcefcb585caee74232c915ecae4c759c49330bffecf80eba3cfc15db1971f3b094bf0620abb682c01c476aa9e28b8a9147e203cc6197328c37ff5c0d2e709d33d2e81ce3cf53973136a8283461b2d17892139a8f0fc8bd793bf1d8a33fe68caa95338ee74380fc5551be4e5ce8a5df26d31f07c7f8b9aab06d3247ec8f5572808e9d1ea9e0a5ce454a3caf624346bad69015e739190e0f6ed2aa639e854449d502388f3b5540ab1a38ebb9b5335137e6fbf2c90a0ba22c0bd8d2f438841e4ddab3442e8b91668a3d52536c3c13daa0a9981fd3cbceb7d8f521c3e75881d0985f20401b82e1d9f499b587be36226e2edd15c32bda1de5df171b500cd2596f90cda6d4e7a5d59999fd95891d8ed088b5f18487984950af56b41f09a0c8889877431db4273175167bee89255c945803fa7d7aa944caf652361fde58cf3a95f921a5f8bfa729b0171788f81640442d08863cc06dedbfc250dce087bae0db444a7144969578fef3a9bca430a7c8addea3499e7be4e09b596b1f63d9c1380564a6c58807e46f7bc2925ec7a9e91085532713844e880d0ade7d52763389ddf9a27aa39a0994e1cb25,0x82564cb91af23633724a666e0751c4aa3de765bf8257ebd52638e5b553c11432ac2ebf0cabce913f694ef2da93a2bd39a9f2b918db863d5f00f241c56f824f5234df525d2ad961252ff8372ba7395e36164b905798ed9ecfaabcb7bd4af54f6990b20f5fab81ea7e7b3ccff4797e6b8e83d2c0eb1b7893f5093cc63044f5b1c4a5807e3330a4cd7a6b61e4133e9e00dfd2627956358c1e67ddfe8754acb4408178b3c79ea9255db22cdd645053bfb6820ff78d062e9818ede2d8eed81134da76d5cf6589b7aad4ee169552f6210e8aa2c41b41aa9a0750f2efb6407b79dbf61accb6e2477acba15c5a6237302a94dbb8998acf41164b5892ad4b2277f7779cfe8ed5c62769af857940f9a76e0f86af5ba659e844acad45b3315051d31598e6310780772b93b5d887bc94198e2ffc003f74cc4def3402ba3f276486bb48709cce130a1e5308f271ef8eaa04cb8f5ca70a9e20e6ed23d7a85c23e41ad73fd4785350ae7e45bd61f883eb50d3d831592a22a3b3cd60bf5b90357a7d857f07d7ac285c064b68a65bd85681e51270f56bf5e00493f940eb17872571598b55bf397db320f4a194a5e7af8186f272),
(0x135e0291240cfabc7d1e8c5166fef2b8ca4d1e9bf3f93b9d6fe185da80cf702a50abec1399c8154d2cfe1747282d4da5fb2581e499c2f8a697c4a507432a6cec56334af580daaec454f0fcb0eee23d5da9b18fe73e1c8543c056b9aa91514e2c9f850f5d63271a22e63434d763f4a6ff4faf5374619fb9f05e59b431b7002aa7b2230ac9eba1d55e3b0f988b1a6971773e8293e45c3caac29060cf2c7ee296f64ef3c473113883287fa5746982baaa9ba6b41606248a5a204232aef36e101fff97ab1943e45a3c7242d476dc79efecb68a9e553d49e540e3ef049c805c32673ba452060ecbb10e511b81a8b921a335006dcbca5f0e0da2309e96619abf92f99253561f87b7b960207d41bd7cf67433e52f42a7b6b5c4662c890bdb23303667f1a6c00dd29669278a03aef9cfa0abdd99db05786a71b925f220f18f878e6db5c231136cd202dfed0dd4ea23db8f91874f68dd259facb4af34f77f80a1d549403e0fd03e807e96b327f3f5c643696c2ce36d308804232ed34c49148b1c2b0904176cfbd51c87526b59c7bae34fe2509a820384981f325fc28449ae4aa9b66b998ffd5994cdb3e5bc6c94a3d1602ed2b,0xb49144af918d4cbe13415a67cb56eb7e8b65ab68a22212dd3e9792830cc80ff5b19348bd920d86772f106b28f2cb8f95021f9334fa4eb0a476bcd10ec3d9113949d55650e267eb280989444d024b2b8865a501cbaf8aca13a7bb123b96c265d22fb7d35e203b89ed5df51e731ddbeebee7c3b00b93a001ace16085780ac441af74799274d11db1ae7ab03f2bf3a4b8485535c21e6c7867420dbf66011b4164a61acbc7c03b42d05b726fecd80538fdad9283b8c32aa933a8e5170a315d2bb733fd20e0e1bf66bf27e9deae5280f4a89656f5b707d9de575a24b8010c6424f47b8c4c4b61d5756905a22cbc83ae6ce17fbc884a9040c0c7174a2d5058e5d6f550005c78f90a8c90c39d7e4fd42d22693a2db3b316605fa59261ecb3e29d17e09d13bb69d9103cc53494a96e9d22b7c96f809ebeeeb5ebd6cf03cfbfb57c322974796b3d363c309088aaf7ef25cd69e1d51baf34f40f1c9c91a4c86fe33c9ee8ea70a94b34e156174b70dfe9d4d834c053986cfafc102bcf04e6ea78866fa35696cc35a17796f7ff47951503e093c26c910e42bbdd5f2a5325629a0e53d9bf5930c314a9ac46a952641dc6b2312786,0x10580ec2827370704c13924cd6458f701c33dd71e54cf528e125222b1da9e46a4a5e5a899bfb6ac9a7c3af1113ae5492346febdbacda6b0b3409a32f6492b3c3f8b910799b0369131966ce2463cc4643f8220650bc3304f62cdcb509e0112db635bc3a699e8c5e9164954e89b2b6b52a5e12a53d553000ce0709b761a952a4df8dbc5496c0aa4c20e62a690129ba0c45dd04bb2905df1268c1e03c1669034075014a6b1cbc693a697d3ca05dcf73e7ea298bdb267f6af170abcdc6852d010d280db49dcb2e0d73506d33bf82d5f15e0d54440a05d7a64d2d94cb42fbb98b84165900852138a39a025a7cd330fd4f932b47406038594aabc8a72f20dfc578a9a721fa7743cb7bc5abc99835eb2b0c07dec56c4c64035a406f3f75713f005272ad1e0299b991217f4cf77382b73663274c013c0b7860563a3a5f5f4f22fdd2f022d31d9d0b551c162aed8d0cb16f676fe0f49aa3e3318f07f6663f3b935f9409799d0270c272dc537467cbf7ffd783176b67d157e36ea31ae35e24715751d9baf7c0c361354f31ade3d3a81f48ebc563cc186c9ce1e2bd9e09e01bcf7442bcac055bc47f6eb5b0e878da8ed7b22a579),
(0x8648d3cc58f5fe80e786cee86921b4ef42acb73b509d14589abcaf16031e4ab5655809dbe7424bb21af5c3665f921d61d8590fa0061eda0b164c743d5ab3293aa9ada4bc386c41c348f2e80ec852a77c6b9624c457a7c000c2995155a592bd07660b9588827c1e37fa23fa616e0d51e43980a3a3f0e27a399e2ff864b3da27c0bc20f7ce08c716685b8122ac7c2119b9ca6b5f6c5b88a3fb070f3c7583c514b5cd6c2f19d466d565cd0c3227916c44ed38daa4b4975b46e5aafd6b09d821cddd2c9b542dbc4da91c3d5f2422b1768a45ab1fd103f35c8ce87686c9e4da32b3bb7a40804cf57863277c7d057abe15c008fec225654651575f205c4c16d4713384a38042c6d5ce26b7267704e3e0e6d16b62412ed91419e23a2efe9169bcc0b4fbe02ad2342e9a6ed44add9dc9bd5ea985e63ce9e64682520b24c5b3ce1d752cfc9454cdd0cf848322b467a3d23a0fe85fbec65f785e9bdea1bf2556a80549c5a38dbfccf6cbb5d852c7a4e16e815927bad9446e8b78e09df5f6554e9379d22013eaa77b6158077e41adb44419ddfc5204194a81af6eaa4566b152e8d3997dd36a76c9ad132b58c3494ba933c22bdbde9,0x3b5baef5d90ea6a513eabf16ba854858a676b688a66a94f65105fdf38f8d61c45625397413ad225ebc8dfe3165667de11228804808954d9119e04421e731ef411ae1ba577195b011a04d3d8f59beae6d45ac5db3991b5f9117d4b648add85ead80818e3087534129b2b572793794240effb1de6812d8476d89beac3d99344f840e14a2626a19d1256f3de103c848eece959c43853c1e2362f2508e8667414c04420a3dfc64580f89c81f67d4bc1bb45d44ce042273300012c91ee85dad7df99d755d8bf48e1c0cb571220451dfe8003103ae1dd8f3ce511299d6f034d6ab20d64c2c6810a1375de8cd808edb6b7a1ac12118afff295cb919598118b7ed569d995ae3310bdce83b29f30de433b87520e00de8c2dfab18da9a165e3ce84f5fc644ced9cb73b6293eb88cd12ff5de01a8027abd502ab8778823a125c03f16baab97f77e628589adf491e14b877690090202240c961cbf28cf1540a2ca5b8c3c977aa6c8ee8c93964988306c23d54b95c73663e034e67b39d21a9d48470e1571ab19552b34ef6497bbb34f8838f7bb1698106604f2cbf845242540337791b9d7635ee3bfa2fe04357d7ae39de1d38d79967,0x3ecafe53a2f439a3cd6a75050ba34435ca95f2596b8810a0a7eaeed7fe20f3b859a16e0d1e4c4791e470c32587e6e03602c11157717263379b30e0d2f1f5f9386dbcf8fb7c6e966842da4516332f0c3e89b6bcf9b72c7491f8b2f81ad019b807f87b7f9d578477f0f1023db75226ddb25464281dd2a784e9474ab23d73dd6e7c1d8de72a72d167efb9a7ab391e111185ef8c5f822b77b14b7d0161f18c41918cda47f712057bf7f620cabe22eb3e1fba572924088544ac5080c8c6915c8d4eab2b5f6b6b3fb8b0e1ecaa8750d0e2ef6279409b2beea237090be9612dab31dee1de2e1b6f9900b7b3a64a583e8af73845f2fff081b65b14671f93b6b38f9841c99c63022c9beddf9e32ea0e095262a5b4eab4dfb5f24669ce0171fac7cd4b4ecfdeab42747893a7e6da18ee08bb132a4e6db23d049070dccafac4a38a512205a9c7fbcca9c8784f8a115995cffa2cc64a98d2274deb4e826e4279c43059f725a2fb7ac3669e9abd3b9a5090d5835874262a45fd4300142ebc3a5532f07bee3043baa163f1cef4f1f1a25798be8cd4e4e34e2b0aa872e4deafd2d76fd8cf3659572fc9b2ff835f01798953a580b2679eb),
(0x219234f3163d7fa039e1b3ba1a486d3bd0ab2dced427451626af2bc580c792ad59560276f9d092ec86bd70d997e48758761643e80187b682c5931d0f56acca4eaa6b692f0e1b1070d23cba03b214a9df1ae5893115e9f00030a654556964af41d982e562209f078dfe88fe985b8354790e6028e8fc389e8e678bfe192cf689f02f083df38231c59a16e048ab1f08466e729ad7db16e228fec1c3cf1d60f1452d735b0bc67519b55973430c89e45b113b4e36a92d25d6d1b96abf5ac2760873774b26d50b6f136a470f57c908ac5da2916ac7f440fcd7233a1346f1f616badf0ea3e2864e4d8ccb7c506865f6aae571dc3f85bdd884638c15679b3abf20dfb3f5b91eb6e37a2fbb184e3002b937c9bc3ba4da223fd7f4e15fa0dbd60f2df31e29b9b19c669c5bf7ba480e733837a095614cb3f05ccfd4085ceeb92a3f1fbb228ebedc558974a1343e5f71fbc1f3ed90956f66567570c6827754fb1077594941db6f2a0598382aeda4996c34cbd5547749d1eaafce0c3a9dfab5dd4e07459a98cd04e7c2727ccdbc120e191976a4a841e51420a9e0f4724e238f699ea9becaf1baa9a987fa4870d8c93cb1a1e18d14f24f,0x11ebf0a71b50e51a9c4dc06c7f0a076571a3f5d276abaa57ee23ceb9accbdc7748b50a85f590cecafcb583ea52a5dfd3336530c9dac92d181a68da5b0c18e9b2db69c800ae9fb50d27b225748dfb9cd7af84ce6c6014aa324613ce3b52fd0bb20af4ff2e8eb6df9170d1d45a77553030407e93d1c71c9a34dc114f51c8ed34205f2ab350738e923f2ad030e885952687886643637abc187d39b61f3f0f029ed3f5f96aa4bacbb22356c3e636f957b8d09ed498ec4ba30484402eba1b42a1f9762dc8e9de069177283a9f3411221a296de299f53ae4bce0259b52102493797007a2798461084ba017256973553dda8c9ef70d8b615f90376bb4cb7a7832e9db1f69ef8a58c9f1788862263788d3b8dfaf518c82457ab23e0234d5572fff7b0fa0c6805ca985dfa290bac45d6d6493a45192de74030a5edd2851094fc5a0be98407126e6c1a49808435b3463b7b0378323cd09c3ff06a0cc89be6a5b45f5932b7edb3cc0d3524e4d93651deb280bc48002ec0fa0458819afad22dbcc84c30115f9ab3fff5006d43e52f983d8214ab3d209dca95d4872105a9f7ad9428a744a7846b9a51e02536a3d3a91eba218c95872d4,0x135759efe381068a997596315aff99b912e4c2a9f11974263cb32d4e11834231204f348882ae7e3964b2eb3eeb0cc84cc8d58e8a9735a62735272991af9868ec03d33314dd7d2302dbced977ce82544fc7cfd2df590afaed0c61a8193382f570504f03abce8da8a13d5a5d1b655c85242bff4ec4d8738acb0d81508c85718d817b4ef52e866fb23e997009ff2417cb4313a68e8d20df25c33617ba0f913080bac3c56dd4fe7f40026e399804d8cfe6777a91118913ae31ff48cf8fe30ec6ba3dd5135bf261e328c483b1014d7e654a68645fb9e4aadabadce161711a971d03cc3b4034c8f5e0f78ecbb1e01a03b01e75ecb516fd84df9965989a15b71a4503a78833474f594124000cfe832ae01ac099e9deb364d9b71a4430b959529d6b429eb95b51b33ca96e0e7d4cff4e16a7f68dda23b6eaceaf3bcfcd25435e6a36f1b728d7f89e6869b22f74debf55c1b7deed5243ef9faa141b690a4f53a03f07d7e4b83a0282d343c50b05b6f07f15a2c48d8eb15bba1ddd1666d0dbd043f93efa8197c69458c24436971e31659dd70ccd93b34cc42a3aa343fb06370cd886331039727b48b15e8270c9f2840e4a0f81ce7f),
(0x2e80088ddc995ed0854a6d0db94561cba621bfe7f70cf840b48840ad3a4e12de61e6c208cd9dcb44574162ff2b44120105b08e0082a321d8902a60504863aee36ec86e34fbb3ebc027d05ff04b46c4b06fba13dbbc3d2b99f287b6e1a8b33e820c7b69bf0d2ce4d58a7a059467f0acca6a015e42e74586ced3aeb48468fc546fdc241af95673b1a735db88107548d67f51c7fe5ba55f2f78436589e46d2aae63a675568061feeeb070515d858da46516f5a4f133329601380008bb16f38b7e8381149f4cf8ce9bafecb3e2bb24d5d8a7d5bacb37bb539c621563e2a016174d2b1bf6cbdaabcfe933af1621ae8464917ccea5ea799db240c770953303998ccb4883ce9c0e2f048355ebc12d026ea4084e865bde68449f3f16f3ee2c58dd08e02dda9e2d117e56f2c7a2a169e463fa1d9975f5c87ab340fdafff5e71451d3382f66e40743a35eb1e41124e413fbf06d79837f048eaaf3ec81f261c335ccdf24f286106cc45539ce9101b1f5af69e9b0fac067599759ea247c30980efb30737a418f52a507db14c28c0fb9794928de60d962ffb67eb5f27bbe46f0247d71a6a135d6b19451eefff84bd93bf9424b581b8b321d093c0f6141,0x128d607d73eaf895f816e8717271cbda9cb5b2ceb3c7748dc6ba5cff0b405a17fd82e5e0b5db33793df15939eeee65f97751c5db042f2feef6fc7ae0c18692f3c5ab057fcea1cf17255cf9f7e98fb98db0168e1fb85430170bf9eb05ea2320ac5d30da039e4f027b29ee895f0165f6d2af9d548900679a2df989f0f4a75724ebc11087da69f7f920040f4040021749ff94fa4842493368e46c04e1fd94b6a25d5c4cd118340fa99ae333b6c533280a59d9fa76cb1713fbb66939313909c38b4e0e3c5b726042b046ed153cdaf248507d154590a84d3a535de9a97f8bcc45c4973672c131a57c9b3c593160b218524bb070147ff3e59524987d1d0e8fd50cd314e6417431a160013cca74f360cc95edeecc234203d4f187b5c48f373e68eac948b83a7720759be5d0b5357288e1f5893866d2acaa7b3b4e1e2b5deb39f433ab3a595a6bf40a789a74142dd4d10add85abd418b3318fa9d769a00c1182c2af6b353a9a6b72e0bccc48b151a452364c1500de0f9af30e192a38790e8de3c8d42cef34d232ab03bf2a8dad7b3be14129eb8fb7bb3797baaa6bf25e106bc636859c316bdfec9756a19b6458c9f7dc3cd784c1eee14c58bf828,0x11e8bc114d601d8de2580f08de35965a555d178556b09019a21414c7a89c63fe115ca982e9cb658b39737a9247a29cfd6c6b8c5860f295252f364a5398d30d5b010a274941e4795f0302a1b8b4979bae7fe33d3412e4527736c9bf40926afc54e390c4222c905d02cf1172c9113a02ffdbd9dfadf79c8d5fce25b260cb9c8e3891d1d8aed2080b70568de5add9be9ea880f237faf37476b46661143ff0f610fab8ceb3a0dd01872b4aaf93b7d9a739e8a3bfba6e0ef0062d3ef43876e9b1ac4a9b89c0a7a37e21ad6c6a0e60472c1022c374841ac4950a1f3dd6dff8c78c7dceda33faabedec8de67cdf26563f5b4892b55381a473ad3bba1976cf97c1a2f5a0e28f954a54a6b1ecd73016564c48c3e90c9fb2d7e883fdae52bdcf7aed0a00a98330bd54cbc14a57c9021be37d4c9d1f58e11115a2c63aaab228695a39a09c721a2e293bf7b8a535a1f9bb3e3d8ea5efddbc1d47013b52a788655d9400702e8deb8e185cb83c5cf830c91f6df4258b82a4d5ef2e456ca6bdd741318fa49eab41ce51cf4afe549bb88e2ac4f2706eb0459550fd4498e572075d73a0563516df7c47354a38982f3d8e122c25d364134f7caf2056227a0d),
(0xc20168234baf63c4093b174c5cff7c3725d0a7dffc8a038a8f57a30349df826f1d1a4ebf3909d46152e4f92ca8fb8d6b363451b9d82ac11f5989327c2306a0f3679c25918b75cf5c448592ac617d57356cb92a6afefc2844faf7e63f29bf9277e92f051e97d242f3f7763fba39b470591efcb6fbff63383a63a191a09a0a2c1df467d38ef09cde80ad4b7091c3242406440f10c70057b69221b944641a4e3638a6e7ecab73b6e40b6e38e25cd758f0effc72912afb03473d2ccaba28cd273af2515e1ee589cfef69b6c6919540d990e29e65b987177930229f5c90c6dfa27f78a0a6f30d4571207cfb8ee7a90025d9f166072059f5cda985a71b85dbe4f5bbdb8e8e57c6cc91be7842140e0b02261aa736d22e7ed3e67e4ccec07a02ea5c6baf7884a55b77daed247f468bce4a7967cec59a97dbdfe1e5ea3017822987ce9f5b642431b491c09f0157350913449ec3f3872a2e2dcb874b9f40a5623beff9c91d2799550a1b731656e4b130b13a18dd40a16332dd85a9f21aa08d4a226098c28809b906f436a34a75db38d13abaea548c710ee7d096ce8b1bc418e862807f3f0a0ae4858014d3ecb53737c4390c2bd28e0e1af719bfeacb4efc367,0x7027b95fae096bcbab30592dbb661267f4f0c575a26db4931057eb07c45d735247e9dfb526c93bfab342f5237a3d6d8147d31dce49fe8c9b3242bb0bc83bfcc215f48a2aa3e3f9aa53bf2ad7f6edb4d5b6ee16481ad7e5cf064affa7fde1287b99aa82a1d62913da79bbaf6f7770b6fd7511363078508acdf2a877af5c8b90f6a18996baca8867a0884bb1122e797c9019301ad0cd033cfd6d689dc25e47db35deabb817fbc8e348c2ce9262793e491d1fa782f130a01355bb8a407c29a0a2910f143b2ebd7c492bf88fbfc9ca9fabfe4c1d888bfaac78a7bd439b86b1bd6bbd6f542586aea038f646ca5f8f65fbaf8813c5fd399c1d7f4c30f754c976ae54d20740d6e8c9e17204cf1e1113bd2b7ef728436ca866a833478c52f10ed4970266146e801fb452da91b7393ac2afc86eb04c7f02c8e9945075e25485d17ac0320a9ac23112dbd1775235b9f62e7a3dd1d53ac517f38f252204f6c01477220cc46782e740b9d1c5cc10cae9f1168043a997c41937daf13df7ea0b3ad11c49216f5ed453b18419f564ab21175e79f59c2a14d99b3401378e6b020a8332bfeac424b0df47b36e40bff5a0c69e5ff961933f60e514c1e521ebf1d888654,0x1b56801ce23e68518bed0dda498fa3b3bd19cc11a0369c34cc53905d094d4f86ea17681885a31ac9159ee0391c55b47b59638bf97075542e1844d969b7a62a1666a9a85117ecdb3f0a0f3573d55ca21d6d546b641f609250c9c0d01ca8c6537399cf47b574a2bd3cb52dfdb0ff8487ec3db7e1512d84a2bc9ae41e5adf659dc56f7bb7b6ba6fc53e184957540d134d358ab28fb55cb48c94f676887f601a422e332c5c754489b2bbf2627c4da52f2fdab09541d8113872b0b3bb122053daf38328dd4511dcba14cfff1438bc6212da911d96e98a1ddd12fcb632bb8fee90d0ff3e675b7a3b18f3a40f14ac51ff95c3b792acc000841dca13ecc96386297e7406b5b6ae677367c997dde05bcbc98da363c788aa4e1f0745e7db46cf628bebbabf39564e9fcd4bb30c30ca613071e15cfc11a936d631dccd32ce3b6f6fcda8c4c2e2ff978b9f6cada5d2dfbad58f18d21e800fa6bc57cd8156b68d924dcd7cbb2e54fe8d98369b09502c2513ee91663128a8388d09668c52c89bef484a73b7e25ce59685d226c59dd5182c02e72e3015d1a79539dc80a876cb4eb06914327be0703fd2876345ea7f98fc0f6a2ed3f31b25cc9be82130dfed4acaffd),
(0x5cfb87b0d59755e1af3d5c340e9ffe90c1201f3b332ba2e6b5ea6d513477362d5b058124fc58d31bc0ac954b1596810919978f7a1f1104e53edac9e72493f82cc7ee876b1a049249f9bede4470f34b80dc25118d7a3392e93c81d331b7c92d0291a0233670580584ac0885f45171badf1f16103269cf0f7b108911b1149579333c890e4b976485870a4e3b3cfec87f36cb684051695aa51369c4fa934b501c9dc9b567e78ff4a77819633d83d72dee74dbecf940f69c8918c7fc74d620d2e8c38c304ecde58066385eba1b3ff6f2a4ef627bbd51ee563f0bac66c4c9a618225640aefa5f1f71280bc7b9c0eec011b077e61c8208591ed146a92c5e55e0f8fdca76fb37fa724edab3d6b95af7cbd4271e9324d3fcdca843042b14df47c48d954fbae120cbeed19f676a9be8167d7f1a1492887945b2a7e58d4f18f1d55b0a6e0eaa592623052e09c90b86dc9af04e8b4731e28ffd216badb06b6c3e3bd58402fa66f73ff7ecdba1960d1e1a69044923bdc467c3780356e769a51bbd8cc113697e73b8e2b8585bcac29d72d36e97f4b082b1bc5379904977c33e62d0ce6cd531418aca1502ecb390631b49bef9caa90511f0456260d0a808448edc64367b4c68d,0xe06a93165affd38bbc6a1e9bace3513409959ccae99960e00845c05511db1675a336a9af3aa3686c31d8acf160f20a1790c86e398ee8ba0ee2123ef465ffbebd373268c75b04f305c2f6c9cf977db11bef1a442464be6c56cd8765f673734e49afb6df8fb32bd4486384255aa5a5f3a35ffbf88293e99d21d930c9b339425bfdb6df48197d421619323f678ebf828957198a8d054c64761fd18581ce3bdf16cffbdb16f169203df6ffdacb9ce189aca885d402d19071818f40a2a363c3871f7c8687bcfc1ed8ee1512797a707a4f73a0f9b10a64240667ff342860cf5a384a1c5183cf085ebe600c0280637e13c4dd6a4a61464f72f6c42c8338d4819e27d0f73af84cec35bab45527630089475fceea858793b638e3bb8a150c746d9f1284b62e0b069433d74bab0d718547a5b5d53481902f9870514d0c569754caec018004b7c6f8ad74432583d876c3827db8d91805652403f2132fbca206b9e53016ca47bd5b7e4ba4b6a0dac4d8b2f5672dd31067d6b92a2af0607d783c2661ff8d5f82021bcd30ec7be328001576951ec6b7d97e191ac7b77f2ebe0db6a711ac6317fe3f9a11fa2466fdc003148d32e4c9f33795e698981edf1806e67bf4783ba215,0x3fd80723940f6e7ce35889c6d9a5f8a2bfbd2e3208829d07c20d835137374cc3a7a3ba9482bff151392c67b5b630aa4a161d33163806c6abe116aa71cd4a0164e67960c8b218f23f8d6798c38c6050fc4016bedcac68159dded846536c5b9a799d3da4f58ffb39ccc9edcc2fda89c3d6a4a47e89143306f776986767d7b087854666041270ecd18df2bf005e90f127e90160202330b133628872b01b3f39d27ee415ccefbd04b401309f54fba5d0e9a883afb0df940e44b720775a08f3ec5f351ed9f66a2f0cd2459c71ed49529a056c8d97616f376d191176680ea42fbfc4af5e208b5289eaad1a95f8c42bd5046e6e4f52739cfe69d7688126c9cef2ecb4195410301eea2348914a1dc870d5e81c1fe57606232e405a2335565b3068028fdf64dcb64d13ef086415ac69b1a91a2ef09063462e251ebbf119cdc7a207c49415a111cdf0800455f4130978a40ad23265cd49969ceb573aa02553240982cc4887b57733f3e418132540a02809b8103e27de8a86bcc62d1cb01b6b04fd4b74abe68b416d0c082ec7238210b99519dbf62d8097ecf01b0ca149cd02f98039af8e49884bb40478f7d4747766535d65c89367fff3d895dd9ac53cc1fb40e57708b83),
(0x73dd6e155a279404395d75e4de395e3660a706eac4c35ffd7caf1e3830608c82846bdbed1672af0f95170e088fe68aca56e3dbc92cb63519a952a1970694623fcd223abe756bb24a2e34d6f748bf2b15925230df4b464410a265c62af403af1633768be0d5fdaee0525e9eeb717cb7dc07bc7e2ed1d9044a599acd0ba8a64206d86ec8d031a6426345d77bd1017bd6854776e8257247f3b330cc743d8ad8d3a89e590c798c61dcaea7a2a9a749223c239e0c4a97f34d0ed5e1339596d2e6d00babb0323290faff603e09e7f4b4b85b864bb830e917fd788f8bd40f3745f812c9656a6c08c8eb49c129aa1c37f83c39990c2dc7458ef200c9c9c843a6f4382432bb1da5d32b709cf56669da69fa9c5172c73ab424c1064b0bfdb198bd81f4f575fcfe434bb65cbd0936fa1753077b791cad58d9f5053024b2d756a4a15914b62a09523303b7715189cf17d8c45b363571b7b5ea84414ac36d974de5ee99e6cdf61e338aff25a9358358932f89742dd87c0641dd187f025637b43391055591664ea6420486ae3eb662a71563a66ba6a11aa825cfed5606bb31ee3d177632db749407468ef6829ca40f62a6ab29ad21b8d9380a08637100704b2d34a9e9bf4e7f6fdd,0x1e106ac3703a37753b95e4e705ba409c1997c92c3e9f8e4e13dcaf828084f9b70e1dd7c93c1b0d7482ac1b1827ce52c934fa2510b896b192f03d4b0bf111626a61e7a6eea294da73382961e591f9742f252036430f64416f17d99ae453c0f91e5b999880baea22f9053ac409db6ca07eb59158e4991dab9bec76ec37f2b42c4ec60ca3aa590d5209734115cc350b0ee190909d144694479ed7e07d50f19dee055246a4d4f2c46e53d60fd86f293e15661c70355fbb00da925de4d633ffe58ac2dc88f4aeaea07b12feb6b3c741bdb29b560da962362fac6b47b4c88f09e4b578430561a688bee93b2605f7499402f4e753c991c2c232bc946d0402464e8974d246bd02ba091c05a542c49b2dcfd6e6f5191e1784142b7d8edf62babb94195358d815014c6d40a913dee8bc88d57267b55af69f2dac6d329d092b78f36fb5b0521d9064433e9c7b0254fa0928191c2f7a6f5d7d631642b7e41d7e5fa886c8b7ca7b53ecdee5a7aae193b6a8dd7d66e490d191f180ca8e49e493cd76751f8967a69df06f5beddc415166558375d82ce3ce5a3c9f034206e1a54e63e5d13c4298b936455655c3869e2c4c9a7c3a3af2576d3360f8ef48ca3b7faa42b3a976dfa4b54f,0x3a9b018413a4d2e6c89a4ba21ef53bba438d4e5d233297156226a6837d3cdd31246b4ede373b0dddf0b8257ec8d4e38045ec8dcb3398770ded028ff6fac6e6aa7aa5812d82bc47bca461fb56ac58e7945ceedfcba95c66cc222873e56e7b30350701c111db34fad20b3a87a03475567d6cb0df3c6c38cf7c2b4b6bab01d38964f7f34799925f3fe2aba5309a79a840e7ab868ae48517b8cfd580d1c16769614a0694e7795dfab28bc89ec9f9b7ddbb38de528db2f600e8f6f66559381b37e9576ec220b5539a06002143703b8faad6263eea34d7ab4d0c01d5d713635f8730e00216720d78bcdf286792604275d89ff33d5fbee78c352a83b772ace8f37d97c85cd5917db13dd018b5f230288c77cddd8aa63c0fb8865dbf49f856d2a15c86f9870d3ff536998142811ad6cc8f66784f2dfe952ce5d0afcd0890c872c19ae925a87e33d7e9a3e6a26232c7cf213b08b185bc1ae62ed60df97a6617cbf41f5c0b178a4eb05b0b76f78d96b161050ef3308c753c97eff581d7dfdb10779796fe91c79dc1c37b7ee8ff9258c339929ea9525d155ec92a94b1cc4a5aa852f1f996276f96d798bc18d3d6946c723bd647562df119827af5a1415d39c45c1a5cc0a4aae),
(0xe7badc2ab44f280872baebc9bc72bc6cc14e0dd58986bffaf95e3c7060c1190508d7b7da2ce55e1f2a2e1c111fcd1594adc7b792596c6a3352a5432e0d28c47f9a44757cead764945c69adee917e562b24a461be968c882144cb8c55e8075e2c66ed17c1abfb5dc0a4bd3dd6e2f96fb80f78fc5da3b20894b3359a17514c840db0dd91a0634c84c68baef7a202f7ad0a8eedd04ae48fe7666198e87b15b1a7513cb218f318c3b95d4f45534e924478473c18952fe69a1dabc2672b2da5cda0175760646521f5fec07c13cfe96970b70c977061d22ffaf11f17a81e6e8bf02592bc279afd83188c5339a4a55d2e2f8bee559c8367f8b56d3cfbe818c834400bfa9e5f5ad052e2ca208bda8c056593df9a603ce75b1ce19d1f8ac156155241ede3ab2660a0c61e4773999eccfe87e6ba62f11a48ca341d6f4f40dcdbd744cfe040e76f5ab8607beae8a1c8a8d4f5871daac496ada68ddb9fd25f038cb6aacfce4f3461c79f4c8efbeb77f07b9e90ba9640aa2a53f86408b3277d686f3e650bd0d358a3db5309037425f4cdf9c4a749a9c1e9b9cfab04dd1a326ffc2c58df2bab6c8c99ac6361434b25870fac0d4a5d57af2bb989f987ec77eacb62735f09a7d910d7,0x56f60e986672150980f4e2271582ea0c6ca8729d7f4942ea749842d61476edb8968bd00eef771db25b91c9cbe6e06a3c3e9eff94195c5cffc6a6313ed34f3697caad37b3329175d04fca1b3edc940e9e5ff28e67839a5f06209ab20046ee7192cd317fa38d22ba52095d6ff83ef88de6c522fd15a79680466f90418587da2513b21d6aee9ef1cd51882dac401baf5b8969cac034042086e593f8b7abd680d9452a971a06753d460030447e83af2e7b21979aca75f6c769a9f4160f5b32fe263d2406bd39dee4c9b9dc73ce73ea287bbf6e7b849823fc54b04db77188c72824571507faf86dc7ae46f2d38b4f3cadea773df4abd02565433838519a024c1d445cb029a60e317777aff31de90f72ac063ac6e61fe169210417c0991e891eec5638e2269729a1de8fd2efe7286467bc64d471c9fed8316d9f7e7a29eac07ce5185feb690806f94be95bfae05427b00005b25f809e91dce5a7cbfe72b20d4dec599beda42c24823c89de5460efec864f33587f588fc95caf7ba0fa560d3f377d452c373004814070b5008100a967a65abce8bb2f4325d24eaa668c2faaa7bb3037adf443e55d061c50b6f7df8b165746f2f931c22636915a446d65154b0f34c9fc2c44,0xb74bd9e35ef2dc867049e87e202699d48e94d3bb3ca2601daf08696b80d39dfe6447cf7fbf8c480d7a1d5627f2475f60a9b7dfd506195039ba74c7b90f4cb2754d876cf6dbd6e73f1ffa40450cbeb053125b698c40b1efe77c618d28f5221df95229727a579ce9bbd5e81a720bfcb51bd5e2876bbf69b0bc0522b8dfc4cec7b96573aa0a87e44e548e153d741408f5ca78534d4ebc3ead838778543b71e871524b1ba9f26e5481898bf6362cc2f2e65f24a351bbcaf06792a201d0601eb0356f23ff2160b278a27a10269ff9377f5d5e1d0b9e5a80c27b8d3593de197640be3599b9670737df0a7405cca25c00d186ba77c6e7d1b6b31df9dee4ab23287f9c33156b61083f8020ab15cc70c0d2509db453352d0d8725b614428eb56fa3468242f59c27ec1ef0e6655b743ad0c40eebfaed94cc3ab92a2b66e9fb4bd9b872d5a6a38028911cdc4e47d4786de5e03050106f58ce92c36f9111d61be03d0f2aa668acc39038224acc7bd353817b45a0d698a64d2acbdc500f282f1adc3738e20f8d96037db1d6b75455fe6e4444b74c053bb5fb282d9bec70161889caf6269813b758c81974355e02bcdf3102719924726e3cc5245e51983386017e504fd8d333429e),
(0x5edc9258cb47d75755575cbdd950c7fa5531bfd1c608555ef14cffa5d0db8c09fb9aae972418f503a9f858255290a83199139db9bcf34d897a78fefc3e0b0c506c5abe485ef2a4806bc492df853743ae3143fab351090f49fe758336bab7e421153256959c332a64f87027ec93723427ccf57aef251ec55b3f4c9550439bde9ecac2f3b9342636ea76f66407264efbaa2e7a8220688898adfd3be44b42e5758a5564b80ea3c73f459e8f55164e085f6cc92de03257da5edd6bd8d3c0f3bba8e50e18c9991662ff8533caec4080d5d02efb8e554b56fc2decc663265528f112a18d4fbb724d4fc9a3b02149265c26908525d135b84a028928068f30903d7d37b5f0612b4bdb840ce269c196ce1fcd07a895f5b609f7c604030c9c079184626ed2eb02142e3ce45cf9cf2347fe3f4a283f93ada4028868a8fc07f17f216d070f96860d6c9422689e752cf66ba78b783f20969c1994ee5c4dcf661ad7a447126c7c02311373ccbbe8d9be3b3103230f3e2dad096f15e6bc2bdffbcedd5f6d59185a51521b7ba6d08477ad44ad34c9b487763c2f36d04b90e05c7b6044d82a8f8b21c62cdea62ed238930ba562def873def793ed5a4ba759b4a51142ac816733611f7a4bdd,0x313ce23f8e55ddfafebc95f91340265b929cf0bcea02abde444d0212759536eb879ab9cf5ac93e0344da89db80c507a481268d2c503ba4c1a272ddf2521c4e65a1feedad028281beb7040a965392f6f33fda2809d4547f5f819e79ed7274adbcb7fc35cbaefe842efdd3317df47ee7208332f962b09e4cb399c94e7a65b76a7761ef3734f3bd0a29bb660cd0f5aea971ddab596bd4643347da6e362d19e349b1580b66d794897affdba1d9ab1c5031a47f26e7c635f835ad6773df651802637c50b439b0603eb5ba4384b648ef1e3fbd67b3c23383f47f02a57be4ea8b50ead52e99ecb79db85185ab5c9916cead9da4be035a328e74a3056524873ae74310c227f6ebc6341a88d527b93ec868eb02af9470f88438e64c89f9bd7212af91f05d1cbc3b2e3d52db47abfd2a408c36d859a51eee1164641040c72d4500da0468cef02a46f9712d8460a79ee03d4e5418e01f5c12c8584dd8783236c927c50e92dbd0cafeb647ffc2c3ccf4ea1b95eb0207c326b0440de21cd7eecfa3069978eb69c5303f3813efa7a5704e741e934fc3a84df87b8c5037d5b1e76e5bac82ee139fd6212e532ba3d8db13072da1384bce59aa52c3c7851c24c06b39a2f823f4f9fa1370e2,0xeb846c20d539f316f1ce92ae6ada0680e94b1c8129e32d2f862377244d7ac9215ec2819d53ee89d781b7c3380976d7f7449c81f91b162863ff99022b88f7ecfa079c27fe99b2a72b19524666558a8487f8e5156fdbb9be6525df913a3a8cd0c9842a309581c335e3e8d64df92a0b1159ff1eaeec36c8733a91ebde037ba290ea432c3faa011f1a18c81f21df7f0520a96413e35edfdb53bdb893ff4c92d7a14a0028cf4f2e95e0b319fee19851655588627d13011b4b96c38137c5d4e18f835cdeec9c52be559ebde4756f62cc29bc726f6669a92f1f141fab4b37e78b66b5d9b9940e69b9de53ad94530a1ad653fe92fd92deda63f2fac34daa293d62deec44dbd96b73372a3837fab73f643658552cfcc5e733fff8b167cf22de2c4fe52192558422c9fc8692bd10ac2bf93f947666d886c037ca9cd880d541e72497a3a27283cacbbaf3461a3d101b943927472f24f3076dd204bb4468221a8a507125f8d78dc4790e1f8c1ca4f0c3e7f3bfedd6fc795a99acfd792ece262221087dd6a406b53d855e1221ff8b94c7f1c5768c5fc4402fcd6997c8f1c791eedcf1e769784155020c490529dd5c1861eca4fcc3e9f04c54cc84d5baa045fa0101b3a06b4948cc21),
(0x95f0395b24f2e59d0ec7feec00c8dfcb40ac5c422ea82dc902cf5b4d9aef8bd86c2cf97155c33c650bbb148de5c11dd2a5e38ed28d83deb2a692a006e6db11083ff94716cc4aefdccedcbc0caa8c9c0b999578b039d9057ea8ad4264507445764db4d2e72cc22f1780dd952c0b2a54a77057cb9fb8bc874573ca89347ca1574d16fbb1c17dddb4cdc2d3ddcd68f0fc4ac91b67b1bf81b06408cad31d5c69d32139931eb74879a676dba4bf0dd7cfa2816aae9982f491e39021635256c960c9c1e56dc54c3446e14e3dedc6fb9bda80081a9f14ac5000a6c619c8dba012447c1f9ab64f6d90842b5501a1046db44812e11828fc8cc742aa8021add3aaa515e10bc852194908ecb6a5a53f7d3c16613bf73e36e666ba620509dec84c762553b6e5eef0accf101694c142acc0af706ccfe793630ce31ab13f008de1516f3c9ab657c97265b0aca4e70597d4fe3b68b165e566543c8ee8ea46569262262232cecccd77c30a659f291ef086fa9e38013cecdfdb9aab96e3e56cd9f9139360472d8e3172d8ea2e154771c20d906df287b0769db41fb242163e4d13110d7651624f9e6c6e1d385c196a19c298fbcf89dbf0b565b2f1c0e314af6634ba7a337f6c6e44fcc349ef195645514c5,0x918ab19edbd05aee9c9ef6a9a527364c4ba38ed75a3c754e38f9a983e1ef04e0656d7d569dd123ec96b35ead9c468104613e000dc5ecfe1dcba89ac0beac19249f95e25291067ea55ec6c29539dd8f2bdc51bad632af71280ad2b0801fb9247c88ae2e92e3d9d1a279c232e6c072e09d9f0ecbc35204ddb4deddcfdc77c104c8f44025939e9df56f00409238dac0de643222ab8311df2b835637364b67d8d5e5a6c457b209c9530e2f70549838e994eefd6d4be01faa648b3cb3d190ce7e4a9ce016bc6e8f30a9148fbfea2a4d190e52dec636999a1f44238449b5b90528736f278df65ca551d3a82b246ede7ba520339962ce2e68e5fec7c1695aeaea8648b785f9f046335c5b3053bb2c91017cc6b146e7ab68df69befba4bcd9042dfca8dcdee1e7a814819740d2a921f72ed9ab2686692303ffcacb01e6118e8c4c2b032bb5ee1b3dc2759dc47439aefa4a0e246e8f83a6f754255abcb4c294d9741c461c3ce22bdb5cc81101dfb814dbf00ad8e17e9649946c5d18859d96f90d453ad66b03904378107326af4a0719beba8d154ae145ff1a47d93d93250629a93b2c3b70bd77080786dab5791f8d017a0fec3e48dc0d22ced0c232a2811df3294f41af8295d67c89982d17edc,0x6850fec0a6035eb65fe90368409dd0eb040d10cd203efc34381470091242e9ffca2948be21948a09f887a587b047e1c1f7cd01e003c3d7a2601c594bb779af17b0918abe1ba9cb6002ba4c5cf13da777334314e5ad110f8ee83572674ef4d5cfcddeea87efa0024246903327b70c38498f99df551264a461b65d867fe54f8ca5fb7e1169487626ee7b4d071fa5d1a164c0055490fc1d0c9b3e7e1660ae18e6f3e65e6ae2bfbc8b30652411c0f54aa84ef41afcf63edc3a80fa55f39a272c6537e7b4a7b83eba9a570a548854bc4bc097138bfc9529b12b1cf909bad29959f2cf7214625acd9198931cb8894e6d6ea3de03d7423d7f5f16e3462da19fb7e70ff9d73e5676017b686307e6055dbe92fb5a10f4b9783bf27a2de6ef57d7493a2f40eb418d388bc86c658f2011aba5e75dd2b4c2c0c6fd30d60b677d4cf7300e0803b4d3eb2dec1ff6321f03e80b66cf3456ee51f2013964bdf37e0f878fd4066c68b56605be7c79a4d6f46dc10efd397b0e95da1c2a39d75d94dca804f82050375928d6e7ac38d2f37f842809ad711dcdff009ab677e44da598f7d50279b50ef884fdc40d84cb5ad263bb1d8dfd7de999243b0c5cfa183c7a74656120f5baa110aeab157077c2654f456),
(0xa43b067e9dfe93319e004633a54a89e29accea2446bcc7b57a7bf37182fbcf676edb6f5b6412b76c725dbea9dc58dc296905347e0d2ffb94fb2fad64d8de8e1fb275af022010051ee058c719f5f9b37e0ef330bfed4b0405d0ba9e807deb0dc2fd26863bb9233937af75d938e605fe5b3c9bdff783006e8e5b8884d3c3e6a50a05fc99fefb89f4b1fc43f6f1d93fb353013be42bad8561552de6ed8550ae7b927d4a58c64a4f4fee9064e25116cd8ac07f6360ac1379c23cfe72c0387423c43cc52b1d271ca0fa147d0e9948bf2b93fac5fea022403e8ddab09cd5f3a54125f353a62ca0f75fd0fbd0bccadcb78a9208eee71efffaa4730aa28a41a9c7fa4e1e3e51f47dfb5759f22035efc461c634d38dc1958cfe7e5baa01e5d418d085266b7bd2b7cb1216dd8260b19496a870bb10ea6e747f983e08ef9e84a0df933249a52179ff1ef37bbae42acf9f9305e49199fe59cd25d7b10ca7bde971dcaa0308c6bfaa4460b439d9c65f62164ff74eeba2aab26e7921848edd4f2c9bfb889eca46435d273db96ac200bf0d9a92636cb38ca513b5a84fef562d9ee653a47527d104da5311f61358fac0dadf65184d4ea6344fb0ce4c0666302b86cd55923134467f35c289ffdf13f4350e614296011b8b,0x7a83eda66ff81cabe6a4a4c39cfbae2fc26f771c66263f4c42dc533f1589490854daec5f7be48960434056e70c029cc08b57c958d79120fbee6325e5666d700b1e90e2425f601eb2dbd89c781d62ba37fd331927a17425743e0b811aa3ece4f4fbc8747d94a9bdf03d81f244742c13a79c24e15c57648b2ad2f97be7d928c777dd1c68f12f2e2a7bc4f4be83d803309ff0b538e499f511f4eb416924d78fc1d621b8fc1176ecebd8017ba42be2cddff2089bf97b873910e1a7974533311844a42c36033cc54b7fcd28e7e182339dc296ac3f6fc03643416b6fb6b48c7347d9f470ef1d345d8b73e26cb6d2af3b9408cff6c010e19d1f8ed32948ea500bda1c6f1fe63378ad3c77e1b157c71261ee083097f8ba9c1fce8425747c23a6bd62f6aa126fc79b9031a257d308c383f6d9756027ff23dd6b2cba1dbf678554adfa7514ccd0bc1afc8f1c6b006be306656475144c5cd5edc8347316772456c8cee72c464ea237efe6f7d0895874199eedb730de67b81c17108fc8efdd95ef698e359d1da6e8f0714599bf6f4b4539068a8febfb0717d0e9736cf9de8e3f9790cf3a1f2aeff2278416008b4da5465eae5d685b2ff726edda870ce62a056bccb885b98ada1435dc829d8622ff123f4069a8a358,0x91268e89ce0216c39dab3e1dfb93546e08fe8768dcb41328b0025e9aec438ef416e4a35bc7bc6e88417b9dd33ced32e7317dfa60041205fd3678a38dbb3464a8ea4f93edcd0ec0d862d79d05bbbfda2af11f94a46438a07c9c1eeade49056c818874e3eacb7457916f90849044b23429be498fd7aa8b2b637f0ef7b465038f04838b3a31bb49f57d12c45efe0b699b4ed8c2283e7b31928c0061fe423ce3dbfb76ec2f40907a294977d8d46048389920d6bbdbad12c257ae08d898251047247a0a2d5174eb7ce09038f918254ce4bec7c6b1ce27677f5009b3b2f8d80a8c6e260cc97fb4f4754870454d2cdeceb5a098c8c88ef8c118eaa3ed39dd350071b8480b0088c33eb74dc41da7b78cafc78407bc4f044e3e3f66b36dcbde73e40245faf0dd2ee68be43daf4c68790fe5b52a5621856a7d4958e2d1835758cbec4647f6430b0033c0418d9f48336c947d2afa32d41c46569021cd4ced30a6da4946f48d6e0fb54eaffae618a65a7ea26ea0d4b827d225e470f182ed18f1f09c3441bfbbb143f433aa1d81c695b55b0e4ae9a31db762e50fc89c3987501bb600b099faa4c45be267e77828b7213dd19b42193f8127a353c001fa2243ce84f3e08846974115ba225367e70d6057c27ef34c4e7c),
(0x31a4469640d042709f78a3509d987d672bddaf71897b3c9d8a16784354e7def85572902501fc62c7305aa2f21151ab875ae9e6a05a4fa6ac68eae2d9aa1b395e108cf9f1d6cda74294ffdc4717e422c052420f6d0090f45f2cfd63937fc3fcfbfa289ba0d95d145836f9460e83c9b8eb95968bca8f2fcd182e0d9a61ae0fa8ae4775f654970da8844323c83764babf0bf7704ed28bb1dcb6eec6e532ffbc8fa9dde0211f76e72bac53c936ddbad9517889c061e085c6c67b8bbeb39f355da4f0cbfafa8f1a5b04d04e1467c77a453f978dd50e63e87eb82bf1d71e395e047e2cf7dd05c78d82297f60c853cba34aa5f509159dd8f4fee9d2a38cad6bfcdcf1cc5ba9a4b76473cce86d97217dca578b6f63235e7e6d08833c143e3e91981849c79f039e59ea0c184ce48d0d8c376117ef33e94ab07df1081bf770483e18170e8ff92b03fd6cc40d937d3afe749c3fd58adff7dbfc1b312727c029885136b13778fbe346f6695ab91e0560a458198595fd9874461436c3ad2eafb6c41aff3b62dd1e247a3fc8a80cf041135d5ae1eef946599745583dbc295987f5f3363c19a26e27956b71d7e4c7892c3392e5e93974e921dbb1a7cfc2c95726eaca5c70094d12005a0f76c642213c2440cc533e991bbf5277bcf9f139af,0x2cdddf4157b2b72c20e14d242ba1d99ddee5df67308d151d64a188890c1379c87e1893735f254918db98cf64c1558a83aa871074c14506bf8acb11db2f1b8b221b57ed7f6fff8241091478a0283fb6412dd9ef11b47865e6ee03e29db60516fd78fc60665022794a1c72d169cdd92b2c601276d16961e2e09387d113699bf76d6973df41e735bc8c8bb72e623656c9e7d935c8095854a6116d77b9ff942c156b14f14ed887a4441ca817ebfbfe6c31fe4e21bdf6791e5836f0870a9dad0e421446c98021c30a8c943422353edf42c0cffcb9d2ac88742491a1c9e2de70e6503cd7f608d34b2cd944788439fcb4cef1f6d92a963d0406c69a4b0704a9d1a95d96b5261cca5ccb5a5d9898f010bf8cfec6be126fc61d714f8612f93585b856e073c95d16fd075099d4587257f9eee0f9a9eda63d4a25fdebaa97c43a4470163547b8f3792c04e21dc2e52dbafdb636b772829e655f9141096cbf3817177565d24151cb7057d3182ab48338694d059ebfd05bccd3e349e312799aaa5bb6765f38392d9b867079fc753f45985fb044a732ad428ede7ffa1b1be347ed020b642be719047bc3765914ff6d49aba3c1707b9e543e58c2760ff43cdd88122c4ae39e71fc21b3cd9a8446ad55ed278318490c04da22c50e7586a51b,0x4d9c270b12111f49bf02f4d6b58e69c8d681dd04b3e8dfe5d23a30aebef356bcf65d8edbe9ce586b40c28dea0f73b8827e3e9a0c6fe4492a3beb4d5dfba68134deaa19c78ef9e008ff707e3496199be6e20e6045ec2687b55176ee2828962c425e2e39165b986385b325c8a52633ca7cbf3d7184e8cc5c000340c99b42f84ced33e83da2cd8cbe3733b78fd709473231597e5bf5ed879570410437978a26244c22b619220f909d64dbe1510cbfa9b33fbb39acb5ba9dd2cbbae47c715a843f9090f60ad2204aee57ac2eb90dc0b8b5683f5b6fa25e6f831c2baec4c986fbeb9fd8a7034ae5040ad1e8ce43f6515487e5a1b1948147cd385d8c6ffe2f9e9dba26c1a7c8e2e4eb9bf12612e0324476e20ab14563a9a6f34d115e20473bf8fe63c4df4699347033cad19281e2914a7ae657b9abe96dddca6a0b642562fe061bbaba125c5b7dd2c3c163751567df180869f571e6f0fc283f0bdc2c750103210767cf5889a07ae470144edcbd926fb72a4e4c53ad49b3cdc9efef32623021a73c338cf081fe22536ce00a22c4f6b84dab8547cb5363a604c8fde1a6345a189f64db38ba671fa7e9e670ad2d4bd7a68edafd5847128529bf4293984337b37c45a66a916b6db0d8a19f8640348ee279a847dcd4bdbfdfe2a7c29),
(0xa5a8c03e30d1fb776d6bc89f69a97b9b66f68d14d655eccb896bf3dc513ab6a69ec58ade3f9c8871ce70b67be5a39674757744cb64e085a8a12eb67d76155174d32333a6f65dd105c4d1c4ca8ece23a7e380cb12343fba3e0c56a5679c01bc1faf51bb38c8dd09805193e1b537f20ec4caf49f0739cbf85f8ccf0d0bafa7e95b7620bac3510468373f3d4c883a78e0c2a2fe1c49c484cf17c6da63a42c42f33b50978d08cbfe7851d6aa1cc3f7246e4c4b50aba00cecd12310dba7d26f4a3c083ff3ce5bc4677514524f4042411b4eb27422d9418f3fc00145cf6ab058aae63f7834e6e5694e39133ead03022a749f3d9060bbe707cc5326c1897a28bd8c17adb53550f8c556416efedb96c57bc1a7a68dc360f3ab7134848c5dc64def9846dbc3b5458863fdbdf94da1256b49fb6cf09ef4f6bac6fed5022a331018d22350363427d9a450a67ff4e0c18909d05276d052aa4038171ed17f48e83fdb1390b83b9ba76abbe9bf3b24824cee2b68a91e7e5c31cd521a335f20c2221372717201812cc331da080866af5a8ecdc7927d9c69751131def30b9b07485f01f1a8e18668f43a5f6260063d293792490b3b9905383d206625f4588d7cf4dd78e118eb605a7cfe4bb2e7f435b080c09a3bade468e8485c1414ccbfed8bef,0x5d6e6592c809ee0770640bf275e2e3a29375e7777916813dbfe2b8cb7264d159e520d8812f6bb105ffe4aa0c64dd3325e29eaf9a7a9b4fee794b2e53e4778498d07b8e986eda2891a0f26f006069fd31cd2cdad13d240056f53b2211668815fd53678abb23141d18f79ba582ff8f244570a30c04f83726fbdd41dbb3951754df38b1fa65bb3c3906cacb9ba78c6c5b9ccc47d97716282fddcab98af5447132b532cbd4b1cb4cd2603665e24039bce49f1bc06e8f864dc70c149b5249ab252ddc9e43776981b376fdb466dc2205e75ee6203d093e77b9e7da16d9de551567d5fef842114a32308e9d032082f50669b44079f105876d6e6e2827de9b45b759f88554c16e9015b4821dd93f04aee64a4c7f8613a2d9aac970a026abe01c2497398153b0195a7b7402cbd2740f8c8b45f67c1c8435e65e8e63c09bd8041fadb47d8e413b7c25c8aba174015b1a217ca09462827d6b36a7837bad8622db4d68bf6925f8363e89f1f7a03cbbdc2cc3728d38c475d7f589319c4933481cf2c0909bbc99c14cd3affd81ec75a0335485a80d85e25c904ac7d38b6008187b7e84e905eec1353b0a70a1bd0e2829e6c617c3885708dc3bb41c56ab5251980cb26a21f2c435fd17e2fd8e2fe6c8b10c8de7cb3dcc2366f7aefb793fda5f51,0x96ddeae140e560871878c0630de1f9f81f2af7e63d8ceb8959d5dea593154a1f55b5cabd32906dbdba42578b5afdd7242b59c91a11744262f443cadbf1f5bfffbc75762d85ebf1578f76707bc2c630916ca327d27c50ac5a56c73418f6069deb71700bfea05f8156c9d562a7ad73240cdbdb1c1f9146f275700692af8778c55d28c68ce60e3ce85cb238285bddadfa5d2123e7e1a00b0b40513d0aee79a984f62e629681b15d4c449c9ac46ad875bc34fb6382d5633ece5d0e4ee072dce692ef34950fffc2a698b1a1c5c4a9f08ae768f1b4b8ce7a453c16324d0952944561f7ac99123d2d5039edaea037e2fc7b01b01debf31c8aa2666623bae746518c159ca938e9f77b938c4b7ec44c338521f9239af11896b2f5738c7ff026225c53dbbf2e5b78d97c88a77a5e347ef308ece2786af1331325262e09a280ff5fab875c1c3fca01046f64fe6e38743c6819a51509be60dcbe7797fcca99ece8a057b5549c87ee6f4e83991a25f3417256b1293bd139f8782d0de36542daab40daa6270a8a3f7dc1c087a2ef169631f082c6886d1e4c4f12f0603b30b51330796e77bd106aa0bc435eddcdb23fa6afdca35f2bf7fad02046439963e8d4fd14b4aad66bda48cf1913ec951757b15ef8b4c8665f58ecaacc015d81f5ea6a38),
(0x2995db76d7d4d31ba32fd1cb10437af65521ae26f920a8dc6ade699ede897252e282884e12ff3f45a5f4ad44b6520c362f4e7003c7a05b823c5d2c9552b7ed8f7a0215ee39985169fc2a634190a1e96a79acd1d765057705048ba79935add9f49eb462a279222c1766226ed7fa5285d2e7c566ef9b3a1db5acd961535d072d8bea3a6f75a4da00ff63ac0b28a84f3ef170a9b321449d4381f072106787a3c5d892f72694d38900763b41e3d4b17b1bcc1ed528bca3e7f0c730930fbc7927b03b872d4ac824c4facb5f106faacfb762a1f0d42ad3457cac13d3cb9c9ffce78ce2437a081a8b0adbecacfd8b81af03d28096bb6031bae7929d6e14ad8c7ce6666f2456496f8cfc9209e3510fbc9b76398dc3f69326374473c6752ff973f177ba9667893d18997ba031bf9f937b606a8970bfd47ef1c4c0bada513bf69078d60f7a5f9827e2c12d20eb9f34d8503a355ce40758e0640c5ab6e33f9587996e31fbf239441193ee4e70b4d9ff05f3932effce1ab876e1b6b5026b87c3057c3eb59b82d8a7ef861e7dbaacb8af6df6375d4bc9c2a1697ea5d941379e3f8bc8cfcf81e5d33e4f2a869fc6d661ec03d07a8683e75a9631acae3eafb53a8108c4ed8e555e4cbb812941c06b258dd10e7221b185e3d2d36711ef16693c1eda135c600bf,0x27495d94d3975adb46f3e032f0a9e5a2fa3e1d09b5ca44d1ba05784109a9d9deb87efc8972677e0cd74cda51c92ae7c120ef67ab65a9ec5dd6457654f9eb9dc3d25406f4858390fa1a54b47876ca090b79ab191b31a87153f573c788b6e8f4646109967a4bfca303020ff6143b83483a05ee57f8283f257feb7798d1b16de82207e62b1615fe1fe61573067ccf7b94b3a817b01ae4b3dd683154fe648284c7a0e9a96572102146dd7826bbaf7201ee9bb83b183ea3b48f687ce43269462067df3cb3118cdf44ef46a35c5f6e4cd99d282db7395d69aa7624a2220a58458fcff783f739ecfeb06189aecd8e2d83a278f8a0ea73e7fe125729e49e0da6e8a77a0244a7f214bf1efa3a708a345ad417908dd5b6a0399cfc407dac773332b11bd5332d3f772f738cbee05543a90d9f3cb826d0282f28fe14c43843aa40c65f7fcc1f2d7a4fdc23453288240e24f35df5e22efcfd6e0174aff105b542363ccaa3f653bfec948c7d5b20473a4bde246a1b3c4df8de921118f83c0a42b44c0f44080779d9c611c16b7988b190231c02fd045163a5d55e5ee80f5dadcb7bae5667297bc13a81f44e5c74fbf3268d903e5c0f545a8e053135db2d4c97df3176620859d42b81a519566f3be3efb843a883929adef3794a1f9a897a77ce96395fceb910c,0xe1cab84d884fb6c5dadab7ff283a13569afe0c8e0a79316208d3c15a966e6be8ba7bd3b0c46eae1cdb04a8366c8d193081f7510adf4e42b93830b1e1cffcf45329bcab5efd0dc12c39a762993e57c4d8d1e298c7d42eb09bc54ea7f72fd7d274615af1168c3c839d7c838fe0429be9ef6c0d29e34555541c9cd0131cee7b024ef56e67e2f1690d210809a34e44db74b99e7a8f2d74b9af50f4edf079939c89255fdb36384616e29ebdef210e6c1648126f3786c10de627f9388dbcc7e0bf3f9b155dfe7f3f9fa0b3dfa9996152b334644de13ce8a71dad4e70cbb0c45f6fd64313b92139d88e373e05968362096ac16ddc6c7f0195cd2f77d4c5c19562da6d499beb8710869131be2d223400f32c14e378ae00cdf4e9e19af0c9477a08fe765080f2325f93a989bf8ec978cd0be1f16dac1be869a1174cfd6d98688c8796e56e1e1f6bbca37df7397d570fb382606bce9db2f34849f8817078c2959b79e7d296a27ad31888923d7b26402ca229755a703a6bafc7686771a77559860b9657b3028436f34b706fc34043af9b6a5359ea2fe4a9dd59f8d5cd52ff59519b2243981863b0116a5bc11adcda0394ed656218069a2006784cc37c4134f0579d5fcfce32d80fd3d4185f0d4d0c2e9b8a330cb849f989d9f943d0d4d41a777e7a0f84),
(0x3e9bb6adfc4cc6c8eca262bc3b0675e6ca31ca37b02014bded9da40fa8ef035a257b74334d040b995f942501dc2223e5e9da9c22cf0e12ec6792c0d2e422ac47c73ff664c3cd951257406b322f6d67af255f4bc7e59ef8373a08f72e57e2639faa2f8bf9872836bb5770fe9dbb3b02b13054eee496e722c6e9f359ec92bd20f3db20fc4e4fa68e3e940aeeb6aaecc8d40888f15abf75f4eaab3a31fb4d5f22d7fa323ed9389e8956b0ca73ce3cfb22c0f19f203350692be78e8af7d6660ea9e7d654a1bdfd5556efdd5ff0c9d5780a74736b3e0863d74e043ac952c2d4fdddd20871aa2a96193bdd62cae853dbf161f6ebf6d7b095f64582acaaa0f11ecbeb6057aeb465b5f780c545f02ccd1ed87d340eb71338e7e823a96d6cd2e44f07e160f96d2402364c5cdcf72cb20418dcdfb1a53324791d0e61b41bfbe3149d2d2863e6adf330b064a085dff5b95e7d01894ff63d453b9d07700998f33954b98b07d000c7f3bf02356b781e34e3343bd5ef70560d1655433e70b51b1bdd9ecf26c6a1bcadb0c74d8b9bb9dde02818866e38025269a47ac49f05816dfc6b4c40a9c2f97605002558a3756c1726338685bb37622d6144e113e01c7af3e12196ea75a7fee8afe3aa867688f642a95541b3c72ca23c9eacc3317590b903d7b531662acf85baba2c1,0x2351ab9c3b3bff696b2183bf34c31e7f76b9f55eb5c2023a9cf08d6a1e0d4845d0c9a11daa7fa3454f33faba00aca781d6f98a2ff49bd1e0c96f3ace7ac115b127e0b9feb1da375a1e1daa5f49be95a854cb57cd2295f5d936a0e813e660da0940ffbd88092ebce495d26e9dee3bf1dc1707f9379341ab97883260fced6aa5d5191cec785587b905577005145ec217660c3c0923f5b65575baf5015e9b96a35607c5db6efa1af28ec1f389dc6f880217e353fe6525a5771137030fb0f3a5e95edc6199ddacf1f659b1e8103cf67856119b2b35589c9069e348213edf2465ba5af6e4c40cda7ace04f5e5996327a6f59457336ffcef250785aae897dab61e84df40e2f5bc72f3e04076ae7b4a48580b53d03c9a91222ce9213089090f0b9017fd864c259e6058958c36fa72e1550e8b3b5ca0810caa677994449af0c472dc726ac4a4ac2c0434286ed280634ead24f38b77814e680c69c8a485be3e30b25093fae5ab266eb35dc545119442292bb504adbbe752f236f9d6a2c95130d53deaab324077d04ea04236f8e78e45a9bfd3e72bfe58a3c26a057d55f46e272999cd4cc847c6cc4514acb23834782209701ec4ddd22cce710a4e00a8527717d65b2055739e572ad9512cae700360383ea43455bf2110def520653468dfba9190fa32aa0d4df6d1f,0x1bfe8002b7450d50dd5b32e4305c99548b518619a9284c385bf7c918079e6c4b9883b89539c4101d8e4d42d3d9d69266e1b1d67d1e17f86805659af4944269d5640b83b3221629af8a8f0f4b4e43d9f095b43a9e38afb15e5299bf5197413a7058c97ac20014b1664dcf3d3601899e80e118b25a3b6144853b7f701b90d6c253023650f8b65028c7ca30ba9c43706e9ac4fe330cf2ee30ceadf97e1854fcdc92d676874c0d04ff09a10d694e2d63136141bb5f83f257a9521940488b9623157ff8b7ac7f036b570fde1cf3e398ed2fae6362e40e1aa1f71aa644500d3f72be7b3b2f6f03c5adb79072bfeadecc7efe3b5b985f976e7d6d9ec185df93586a7c84d6d407ad597a6ff313d071a5f102c362dfc4c93229569d0749c08c95cb69d6453e8668ae1b47d0c4e98e916670026e82be94e5f8a20dbf875d50cf5995cc3c887e07f5ceba021245098031d4de22d9a9e84e787eee548f70d74a8122d3d7e12971762f7ddc20933bf1963a31a0b732cc989a7535a890b67604cba17d63af2c24e0d4e027a794a56e60c20c329a3f6ffe5b27643440b8ae78b61267b29026cd2a7cc9e9122292b36e75498594f53b86fe649d37a4eeef2ddbd0d04264e7dc4c87562f3f6862a2e8b54a0dcc66561ba083a56a6aa95892a2ca1415836efcd58d3b09e0a87),
(0xad947be1fa7da63f11c4c79737fd6c1fd0fc3b129f52c8530cf6425d56422a1181b32f312ad6226354c289fb1a665418394750a93a0cb0f20830e50bdf2f95c6b1ac873155f7548dbf88265435fe0fe6d69174e156f80fc779fbb2c85f3369353f4c739895ba4f0960bf079f905359d3193c4c6537131f9c2091ca249625dbeea12fa91e7cc1c0d53b1184d68eb352a5f2997373da95431b0a3e0013515c4a273a234881c23292dc95ba1deff146ade5b5ed966adfd3c6820f22a655f9bdfcedca34ce96555a13a781cccb6e4299a541ffe9e1c13d12b07ab54b9b9a5ccee64f4a58ab78fddf6dec70c19d7fb451cef03d45431ba3e2e2bb8708f11a85a0e01428bff148d626dab10f25e736582e9f986ea743704a37c4f70036469872e5474bccb8fb357285ab3c0a0e0ac5110b84a6a51ad27147e6b51a4e0efeec2bbf1d18ae03a9f96d41ba3598968a933231a97a49d735f1927d80a246fb58e7adf2ae4a5d6280a5e9827c1c70addf4d443c9f4215973cac82c05d6ec011e6a64b438fab719d6ec4e329764b8c52cc4b6a1559c65fabd192c2b5d534e3b87840dbff8aba0fb653fdd0e6db2be7fc9799936c8d8e5f8331454149958ec64214a8330b32ce1d4a3e4d776895043e1a4bf1af4ae3083dbf3d836ee9409eaa8bb54418ecabbaa9e749d94858c93f,0xeacf9c7ffdbfd32a70cbc3cde3dabfd3c0886ced492ac1b07e6861fcbb78959ffaaf2cd0d70b26eb2cb1830269154e0e1405c9cd91cb58225c32cd95502e1718d4a32f9f4ce8103db053729e432c505e4fc242bc3872345fab20dd047f15f21d0a477693af0bda5586f298bc96fb72caa06da60b30a38e83cf3eb9a4daf7f576cee92db48ea7382175aae65511dc6a3b406ee51e861e4c3742a9e6d5d89507620d4e0132f62a579611c858d6a9dede58f486a932e303e4740518e728866e5b13979b02128cfa69c7100a36e0bc6bfa7b30118669f3d1aff07820c18ceb0e8d6a406c9665500c18a58e8482bc62f24babda0493b59a969839e77b3153bbb123edd92e869f9858962c3e982b72eb495bc83f4dbb32f0c10048c9cf4c5dee2f8a65c3d9a93ef9d35d2c903d71f6a9a8c9dcd8c5fa62248072fd16e56d1bb927728a744a0ed8f7326593442a1b906b200867151a11343aabf3391c039fb79db1aee2154aa3c66d45525b5ff6e05302b3bbdbfba7cd1eabc067b892357455a955705d4bf7a5a5418525f6770365f227255a86b8d93c13ec2c7971055dc7bee08bfa13048f020772c0d6833c08c3513df2c949420b7210e0fd53c821d89edfc971da7f61d8856557041e98a96bb226e58edf0687d2bc8aaad73b0404d9a0bccfac9e0bebdb4ec15924bf,0xa0585cf0c5e8cdc849bbfd6829bae21f61dd8c0bed625757fcd05bd43d9ac1c802561a07095e208275213029fbd93a13a81aa383ecdc1a0ff9e541cbbeb87c229711c458dc4ad55643e7df5fc06039b817354c5cb1ccc712b75c3dff03eefc7ef7522831c89b07d8468911db4c53f1df07ea9ea84cd4e81282224e919e03ce764d70beaf8188c9361422badadb70d1f583e8fe15c50e08f566580e75412b89db042214ea983c293e7a74bbe2c7c90ada9fda6876022303d17b687b25347d3154d22e314b7b167a82a11ff0f091d2efe83d479489fa0ab5a5abe187f81715e7b7bef5a72d0d0c8ab744e89711ecb7fabe137a87d085f47894a9cd7942ba8473e85cb926906e12ee13791e3199abcabcc83f0b842629715b22a263cc1ec2cdd2b4d8e9d0d39563fa8482ebc485316e9ba05c5949a3b0631f497caa0615eb529e7aa7f834f09940598cbd42504004011c6c620012eec1260ef5a7dcfe405489801c38dad4b0ec57c2f98441e23de80eb938ca02708dc59bbc14193d7de9dae994f670b7126e15296fd01601ece5412904102ee32359892a1139f63354dfd042c7eb10511851a741e8bf3df094ff52a5c82d43f031b075f072f092e081494c856afb5d3e11b2691702918493b97b8b946196b5974e8f982dc1e851afb54f717d5b0fea560736c20aa82b),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095d238ad,0x1734b71ec8c13578e536cb2de3e1aba39322d0e180c765fbd8508f1b4f0c16f368d117fc56d527eda7b953832f169406ec6a25df3b4d768f851d743aa0325c27683c6b97fad29fc8c23067c163162f8ca62eaddc530b64823f7889271c41f91a51c37bbba8b1fa92d7128188a38db4ce063fc9b8db3bd6eac3bbda66e46bb2344e49e8cfee7eaeee784cfa51bfa693d6ff038e30c36cd4b00b4991e8d8437fb9a3a8099c6806b24ecc7a49c52df9421d175c62567d8ed7448c2bcd93291b07485f9e3ee0d12c2b3800002fbc063b4fd563a5f4369ef8abbd0eea7cfaed5074eaa109fe1694cb45bbd197f97c88477638526be0561aa9d78fb4fd864e165b849e544663eace5a43f7d24a8e2cfcad12b9f798d365fad01ac7ee88500126320010e88faf9b9ba6137a6116aaaf58a4a31052ff6bf4ca849e7229eb875899de25a0c5616c00016c7f09becbbe132dc296b4a71d8ea0505875f153950c3b6f2c644a20c8616ca66fb516f3aa00b645eca17518fdd93d72cd34399b75ec674fc253fb35a92d6897176208ffc74062ee521713af6113a2ed8727775d8c6d874eac6d49ee9d5755b5387b25dc0d16da2319d505fcee55083a5c77aa97917b98c67c5e79dfbb939f5bad14743e44d1db511d0c4e94cb9b51e7a2da3c2864bc58184c06a658b4492c3d8166736b9fba686cb,0x7e5860be0c5f34792dd03a5fa91a6747f6a80f8d821a76e203cf6253f83e1b53f0b6cd8d7b9232bdd31f4e80901e26175ef0c27897f8a282d05c4849491b689c3a04cb6480e758950c7725fb72a61b8ea0b8f77ce5d30966200ea229c21706d24f5702aa5904cff9d3bca7ad4c4a23ab75b4fe1ba92dbe0954752ea15e8f5915dfaa9d78c085a4735002e9448a6d7de2c5bee4ba54998090a18e5cc8f35b4e140a8ac63e04e1ebd383c1349c3b7b4a0c58b4684fa69bb27705321bd0fd5404102d6d34c19d8c638ad0e7bc3755489a83c2377d758223fddc3e3d8dd9a9d763e1b2122a2451f30369c33e9c07221cda20d154f3c3eaf68c5ae16531cc21d3ad4f0b5b0dcfba53f1051ae012fa2eab7fdb629742cf30bc03a8f90bfff6a7b43c050d8319cea8bd275fbe9c2c57858874d332bc96b9d2945d77adfb77f1097da60bef94d6d4439e19d42af7f77e25d952ff70bf257003671625b190ab88f7ab3691c3154eab29c0a1aa45c8255c676698095c84e790ecba8dd142d8c3786040f3b0a23d45e7bae17f29dfd2039ea6bd08106c11125e7e10b5aa790c0cd4770f7f5e0894190f439dcf6fd1c155c4a91fdd4f4102064b127c967e4759975bb01cfa32cd3410c510283d6dee206cd6374756434e8e47d18f1aedf639a6f536a8d740b3448bf3826da0f9b0c50a96fbe3)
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

-- Link batches can exceed Lean's default elaboration budget while
-- abstracting nested proofs. Keep the larger limit local to the batches.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e0 : PLift (validTo 13) := more beginTable 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e1 : PLift (validTo 19) := more e0 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e2 : PLift (validTo 24) := more e1 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e3 : PLift (validTo 29) := more e2 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e4 : PLift (validTo 33) := more e3 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e5 : PLift (validTo 37) := more e4 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e6 : PLift (validTo 40) := more e5 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e7 : PLift (validTo 43) := more e6 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e8 : PLift (validTo 46) := more e7 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e9 : PLift (validTo 49) := more e8 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e10 : PLift (validTo 51) := more e9 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e11 : PLift (validTo 53) := more e10 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e12 : PLift (validTo 55) := more e11 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e13 : PLift (validTo 57) := more e12 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e14 : PLift (validTo 59) := more e13 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e15 : PLift (validTo 61) := more e14 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e16 : PLift (validTo 63) := more e15 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e17 : PLift (validTo 65) := more e16 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e18 : PLift (validTo 67) := more e17 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e19 : PLift (validTo 69) := more e18 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e20 : PLift (validTo 71) := more e19 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e21 : PLift (validTo 73) := more e20 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e22 : PLift (validTo 75) := more e21 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e23 : PLift (validTo 77) := more e22 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e24 : PLift (validTo 78) := more e23 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e25 : PLift (validTo 79) := more e24 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e26 : PLift (validTo 80) := more e25 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e27 : PLift (validTo 81) := more e26 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e28 : PLift (validTo 82) := more e27 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e29 : PLift (validTo 83) := more e28 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e30 : PLift (validTo 84) := more e29 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e31 : PLift (validTo 85) := more e30 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e32 : PLift (validTo 86) := more e31 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e33 : PLift (validTo 87) := more e32 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e34 : PLift (validTo 88) := more e33 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e35 : PLift (validTo 89) := more e34 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e36 : PLift (validTo 90) := more e35 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e37 : PLift (validTo 91) := more e36 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e38 : PLift (validTo 92) := more e37 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e39 : PLift (validTo 93) := more e38 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e40 : PLift (validTo 94) := more e39 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e41 : PLift (validTo 95) := more e40 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e42 : PLift (validTo 96) := more e41 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e43 : PLift (validTo 97) := more e42 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e44 : PLift (validTo 98) := more e43 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e45 : PLift (validTo 99) := more e44 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e46 : PLift (validTo 100) := more e45 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e47 : PLift (validTo 101) := more e46 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e48 : PLift (validTo 102) := more e47 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e49 : PLift (validTo 103) := more e48 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e50 : PLift (validTo 104) := more e49 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e51 : PLift (validTo 105) := more e50 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e52 : PLift (validTo 106) := more e51 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e53 : PLift (validTo 107) := more e52 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e54 : PLift (validTo 108) := more e53 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e55 : PLift (validTo 109) := more e54 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e56 : PLift (validTo 110) := more e55 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e57 : PLift (validTo 111) := more e56 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e58 : PLift (validTo 112) := more e57 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e59 : PLift (validTo 113) := more e58 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e60 : PLift (validTo 114) := more e59 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e61 : PLift (validTo 115) := more e60 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e62 : PLift (validTo 116) := more e61 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e63 : PLift (validTo 117) := more e62 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e64 : PLift (validTo 118) := more e63 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e65 : PLift (validTo 119) := more e64 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e66 : PLift (validTo 120) := more e65 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e67 : PLift (validTo 121) := more e66 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e68 : PLift (validTo 122) := more e67 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e69 : PLift (validTo 123) := more e68 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e70 : PLift (validTo 124) := more e69 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e71 : PLift (validTo 125) := more e70 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e72 : PLift (validTo 126) := more e71 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e73 : PLift (validTo 127) := more e72 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e74 : PLift (validTo 128) := more e73 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e75 : PLift (validTo 129) := more e74 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e76 : PLift (validTo 130) := more e75 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e77 : PLift (validTo 131) := more e76 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e78 : PLift (validTo 132) := more e77 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e79 : PLift (validTo 133) := more e78 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e80 : PLift (validTo 134) := more e79 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e81 : PLift (validTo 135) := more e80 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e82 : PLift (validTo 136) := more e81 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e83 : PLift (validTo 137) := more e82 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e84 : PLift (validTo 138) := more e83 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e85 : PLift (validTo 139) := more e84 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e86 : PLift (validTo 140) := more e85 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e87 : PLift (validTo 141) := more e86 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e88 : PLift (validTo 142) := more e87 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e89 : PLift (validTo 143) := more e88 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e90 : PLift (validTo 144) := more e89 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e91 : PLift (validTo 145) := more e90 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e92 : PLift (validTo 146) := more e91 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e93 : PLift (validTo 147) := more e92 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e94 : PLift (validTo 148) := more e93 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e95 : PLift (validTo 149) := more e94 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e96 : PLift (validTo 150) := more e95 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e97 : PLift (validTo 151) := more e96 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e98 : PLift (validTo 152) := more e97 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e99 : PLift (validTo 153) := more e98 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e100 : PLift (validTo 154) := more e99 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e101 : PLift (validTo 155) := more e100 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e102 : PLift (validTo 156) := more e101 1 ⟨by decide +kernel⟩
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
  ⟨join u.down (fun _ hl hh => scan_sound e102.down v.down hl hh)⟩

private def init74848 : PLift (Valid 74848 74848) := ⟨fun _ h h' => by omega⟩

set_option maxRecDepth 24000 in
private def w0 : PLift (Valid 74848 75001) := extend init74848 153
  0xc18b5da493cb83952f4850c1708410a854c8e6eb0ac617141f081e0855314610821550c1e083419ff1543c30590d31595578b644254a15c688308160857608b223424cce01840f041aac437785c237d538445058215058fcb4960480c20c8938dd6134c280b1061082156102c106dc684a45555da19bacf1f14160846f18970c4ca10c3d60420ade5e7883ece1c31840f042aa638e18c2058215c062903027444c309aa2680b0922b481842085622430811470d10436c240c5c204fff33a6d8e0920b041a9238820db5070358c302143b101ad8b63d209aa888a0b840f042aa5258e3204108826fe09e3ac626111454d15511b1cf1431840b042ae409a0b041bbac206b069e31dbb707c507c210423320834110c1e4a040431858c1109be29128265173eb025359e2b2960b04229f8ce16471a8c0b841704320a9f9e6a820e10304e557698aeda78ce384e10821504092a19fac3a6cc05b104108a860b041a3c106a8e268820d06dfc910f1880cb1412ef32a7b626648820d06f2c2d217141e861b0422fe3729882ca1af24410c836fe41058c610f8489858269e1ad34f484a1982cc81c3078215a9980b0d50585855e88e90d0a58f8a38620856541b7d524c19a14f0817df894266489461a20a18c20b821d91c2c5aa0135ac8e16f8aa34c807a18c207821904907c95612b14f16471c305c2058219416244c5d1deada435181e863081e08866c01bdabf ⟨by decide +kernel⟩

end TriangularPrimeCheck

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n hn hu
  exact TriangularPrimeCheck.w0.down n (by omega) (by omega)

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
