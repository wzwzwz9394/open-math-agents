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
(0x278d31c4c3be3f743f5e4c320864502c99e591e49792e45f,0x0,0x0),
(0x26d31be7bc0e8f2a76e68575afec97ed1e8372e303ac4fd0c469c854b,0x11904a551d0d6447fb56e2d8472163ed608bd748b254e843381c8e491,0x19a64a68ab22e63df425f49e4c4e60338b47583f3a5fa4367a6924518),
(0x800000000000000000000000000000000000000000000000000a6c50b97,0x56e18b7c2b4c84fff2c7bd07df2c9f1759e78d1a9af2ec0a8d98f1b4ebe,0x6a1515f7221ea9ab9a47b7e1173f5387c393f9b96195886a68b2df030e5),
(0xa61d15d73bc1bd1707bdc2ee8bf4c9fc69c27defddc6d,0x0,0x0),
(0x40000000000000000000000000000000000000000000a7b75fad,0x0,0x2314e9af9583be3328391c24ee6a0aa3c879a0903b1926cd7787),
(0xf00b68370a9d8e9675124b5b0f094a619ef80d4d0c74d5cd,0x0,0x0),
(0x20000000000000000000000000000000000000000000000000a7c6417d,0x183b40909908f0534c0288eb5d6ebf080cc97dd8e54c1e7742974fb2ed,0x16a9a0a71ce7f7fedd3498735f934f0699ac2333a2950f44a8b8a326c4),
(0x24a05faa1df0fe104d18307156046925ab3ff397f0f,0x0,0x0),
(0x1f27b6cd1da32e5f742313fac929dfc1d1a1dfe3fd75a4b933b9,0x0,0x1067e6af8f6a87a336d48e3076e84a624bd19a45e47d8f46b52d),
(0x7bf573427b3b9231a984d12e80fda09c53f185f889a45b4a8d5d851,0x0,0x4eedd60e525e383de0a007472cee798aae6872805a4d018f8fdba9),
(0x93ccf7ceaba9565f00cca1de3fc2e3144155c1f7b811af8c64d1d520839,0x0,0x73fc66e4e0aa92075f0b606b646f3267ef8fb48751c3619334f90a38d9f),
(0x3dc6ab9361bfc719b55587a7e4a67526ec5d4380a8fcee574f7e4a3e0dae1,0x331fb059a692077ce7bab9accc802517bb805e2cb2c42f721998b71001af3,0x2c87c2a9e25abd4d6e451a5afdd2df36ccd1a5da21a5e11f30dc2ab313af8),
(0x2000000000000000000000000000000000000000000000000000000000000a8e2a769,0xe900ac6610fc9c470dd1274b45bae764220157cb76b6c5084ec5117b643236257cfa,0xe47b5c25d516ecc3311e51ec557beb0972f0076b8b8593501d045556f52cf3bd723d),
(0xa4ad7e4db28e3753aff32378778b839fb6de7cae8f4fe4619,0x0,0x0),
(0x1e1aaefe8341d5635882831a48f760c96e8e573b68a6b5cfe86b83,0x1678aeb54e632d1d608a8ce905365bded4d3c02f5370c5641aa3b1,0xff55d10707067463601aeaeb1cc3d3b009f444ce6721bb8a9c046),
(0xe3a9cb64c0a1ddbf4d5aff76c7c9883762481a1e54c898bcc9e87d3,0x540fa162d56c2ed4917de1d8dafbe96b9874ccdc07ff34e25fcfcd4,0x54bef50e3dce6b934f1067ddd30c576bd3479c662bdb2993dd03984),
(0x33c56fca23005b0e197c31437bc000c0820622cc8e2e8ee49fec9afc1385,0x0,0x23bb09941ab24d12028fd254053081b5526e1c33d3f8fe7f83bc43b80892),
(0x589132b5d89819258b44f42a7b75a80186351faf8b572733513f8711ffb5d1369,0x508b167ca634e519d33b0bc79a9d57b213e876e22b9e4fd9182b23ed413072dbc,0x5461bdf184009b4eda800830df0e1479c4f85db37e96e8a39f7e5c8f2cb9e94a3),
(0x43522fee6ab88e9f426603e2f9935cd9d6a234e6c01b2e60f3640f498150fbdbf81d95,0x94c43b032518177e8074d73e8e09248ad064de24a669c5ed6eed940c7cbf204e6e8ce,0x307174eaf698499f77ed47c1c1d6dbb4e6e3d0badb79448e5046f63806888d58b8d7e6),
(0x79cd81ed02b8837cb6965b053e7a87f6fb18cdfbdbe86af3a1418abc32acc6364d1bed8f7f59d,0x6589b1af7c68a8ceb5eb15510111c8d59656979994418ed4bbe1610d59b7114a5d9fe40428276,0x6841f2df79b341cd9300413afa4831828ede0b95837ab9c501fa9f73c15e4970dbf51dac91a34),
(0xf39b03da057106f96d2cb60a7cf50fedf6319c6554c7842c4db6a9d0f352cee70095b143c0801,0xa3e82976d1bfe2094c12be6894e3cdfe07389abffb957bbc35f573b1916a4f76b17733c9d3ad,0x5c8d25f473e6456a38aad667b383ea64a858b2e2bd99b9552b3199e89c140d6d2e218afff9ee),
(0x3ce6c0f6815c41be5b4b2d829f3d43fb7d8c6726c2dde34ff2ddf1a4e208dca347c8bdbca86b3f,0x2d19e79c7dc6a584e52b3da085450a9655352a73111e7d3e684990c8631061daf55ff5cddbe36,0x325494ce8c7dc9aa68b2a16458fa958baa93d56f53365e7d09f9782ca42eaab933604db571c7d),
(0x345179b0a5c7e012e488be56f7bbbe08b867b0f7e00f7d48d2ca620fdc735a2ca8b4b66f454bb0874971d,0x1945fae78f70ae5e73b9eb0190890f3eec81285b50eb23d0dde35342f32d59cee1cfe30013aa761808b7d,0x1e3e586f89ca91a9deab4f752c66ae0535bef509c326c61692f88c51a6619666f1416235937f1aec3bece),
(0x6cb950e318835da742ec2b8cbad226ea1f377bc31da166bc75feedd4a1ff5cebe0263162287a5010a5c42cd1,0x0,0x3ed3baf1266120b95f468f60367101048fc433dce211f910d48523777879bb46f8b0cd41ce3606b7742204db),
(0x157d63c3cd96a14059980fa371b62a11b3c8622f403f508e895ed37c739fee078ea98511a4266e339b848137a7ee23,0x4501bfe07f36e474bf79d59b9ed64fc6b073cece119c76f9ea5275d01299a77d1c9792727363d4c06a9c2878e04d3,0x4309bba80b02bf7dc69de4647f8a4b4fcc8ddd046fa7b9222c59b9435921ba90f5eb5d60590665a8141691344448d),
(0x349fe9da37533f5a745533791cacb577d262e1701aeaec80f0d9f64b241adb9218a70f543611b64ebab3421c4ed69ce1444cfc839d,0x2de3db75cadac3f7c6c71c70cad23a94c777b0678473ed87b64c8a956bacb2f28ca67d17a20fd144360a6d8d6727b320f8056e32dc,0xd3697c97e483a4ecfc6514804265fcd247ea0808ebb59bed464cdc37bd15cac36cd370adc111cba38b9815c9fdc37864b566f3a06),
(0x1071f914314a03cc445aa015d8f5f8b571bee673086969e84b441d05da5ce52a72c6720c10319c49baedc50e650150fd5606915f74ff5,0xc7f509570e991239bc0d262461fd736e1ea05f9c6f786c5e4534322fde117833ffd2ee59996c2d18750a835efb52cbcd8b9ec1e48c52,0xe622312b240843e9e3f66c37a892bb07c490600d2ee8dcb6ca549db92f5a7d629d843e6eff720870919e0ae25afc04f91be9661d2bf0),
(0x153b75c5d81ed18be47db68a3a5c1a3edbbef658ef7941d5a4cf06edc9f2a88a065d4cffa21af8760fb665b2a8e8baf426fda972b8eb05adb26b,0x25e52e28faccc69bc996c46edfa22e4b7d57196be46f1568b0576baa551c1217ce7b18fa69bca848c63400ee5964ad94f32e9112f354d1f7514,0xbd6367ef1018dac2e4b0f541df6b39eccc7dac845e7621c2cf110d13e514c4ebda7e44af6ba34001076ca3fc1b985bf0359233b413d62d7fbd),
(0x7f64c2a310b8e9475af2473d5e289d792679c6159cd78b01dcda2992ba59035005192a8b15dd0cb30479ccaef801c12dec6fdd95a67af7aef55b,0x681b55340797d542bcf8a26caf3b288355baaa04761fe44c58d593f61448bc4b7202ebce8ec041d924d75241536719d3a416352051016510bb41,0x4e93e40133558254b9c435aa57b98e4678af834052343099603c541f6dbfccf2cdac9d36d9f6daaa3b8beb6147dc9043c286b4f44d0ccbc31791),
(0x40649a3bc6a944270abc18996e57f848286b4176275549090afe4147971d8ba5acf777b2a629be5c7a69ea3fe5f778ab77e9e6b6c091b3dc69c9f0a42a7,0x348b1f87f714a0831e2ee6b7715eb81bc58e469665ea3cc0e12d8ef6f87d475419ca6ec80757f6c8334dcef6ad4d2e646eb63f594142c11146ef6a8ce31,0x26afea497c08996866a60c24b066b785a2d820996193a56158808280a3f1e97f83057b9ac19fbd8ea0ed7b01cc08ebdb7ca6d7be227149f2748cc994be2),
(0x2efe6b5f27d77fb0ce218da3d93b4b3e091f66620e6c89b10d79d5fc13149bebe388dcb10c49afcbc645887c04eae780d0834171df2cc9829f4b9e7d352c7a5,0x1412ea4b3f5ff7121136664d313ced21156e0582efa627d50011d69f70c01b54fee8a6b1f31f87a92c70cee8b3c281801f05668b110450d71486eb8fb8a5343,0xcf5f9ded625b2941ece13a1dfc1c8d49c8c2fe0d71340cbaa34d23855e69a78328ef4c3a95f3d2e6d8a4f43c66b36454c678414715702a0e15a6b14a1fdc5f),
(0xa2ad574f75bb4c55da8ec67fa08bf186cf34623a904e58e495d6316e894ce77fa753f707e593943d7322cd0898af79bad6fea81baf81639215a48501d02c16d5a5,0x634fa99f37e13a0c6be23a72200875312e8a8fc0b42d68276c7789494f71caa5bfa2832dd6bab3563cf54d6525412cba98f78eed45d08e44c2a8b2b328af33b331,0x728058e840a6c39c514a6c87d5db8d8e6f55b61ad63614399ed95e31a20c619ad213c91b40bd0416212b0f344c464e902b51cbaa765e944b482d83e0478c2acd43),
(0x1cc8716f818797ede84533d8d8db38c51a2ba5212673d64d28aded34c216d92fe41a73eda906adb66bcf1b2cd72371c4956c14c237ce5ce9a4171b1c3658f4a2de216ea57068496a1,0x83e9ea1e58f63050bb7bde4221d0e2e92059cb9e34f6e5f75a69bb1a79cd6187cb1a61bc3150a1cbcf5eb610af84cb59eb9e79897beb43888d613b1063de0787c036f0691b49bc76,0xee9848f24a3575db0752adb4a99b8b0a7f7c37753152f98f96793886bc46543e03a58828465c9685b3f278fc49df8cb24bd89ea0861637ac53a23127e3371e0fb120b2ef09a1ba4a),
(0x2bb35d105da7087a147c30e00fae6dd22b6818c1d7f8bcbc38cbab009f7032c4eb0ea0cfd3564b53baa95bf598e9764d7cfaf3f7a7dd6a88dae70bb6889a51bd21a9baf6432b7d2d045ae9d,0x10dd6be1a78b659918ea5aa1213ce1766ad46a78e6ef65e2281608a1f5dc400c8e9134ad81ea3b69f3f5041f788b5750bf1f1070fcbe2cf27e585869a6b9a4630f35ec3231d606880f4dd6,0x1de737d5b1cccaeb6b27d28d7fd1973c883b8ed87de8c753f7b6430c02c5ca1a4a91bfb7e597ce1a66649466a692d3725b056fe9ae17ba7aac4d2a76bdcfd21eff76821d39b7eaaa5f24e51),
(0x5d4417a7bc6b332ffd01dc47be43645e8823247464454cc7ca002c077421fea9e283aa617a9a96ece5498686adf07bc42a27c07f61c2fd6da42ebc90664fc53d18a0f83eff03f51f5f1a06cdf65ef4eac3,0x0,0x8dce8eafb8b8d9f7f4bf97d760f1548dfd89f68b07e637e7bc15bc03df8f51b234f85efc3e3752fbe9610ef2250dee9bc4a85534bbdc4290caf2200ca3543c4670a424cc818af7a19bf38ab91cf9e5579),
(0x939e3630cc88ec14844361d6cd744a6c5f191f42f8746f76780825b00c1f8e428334c53c293d8dc1133d5a6dcfe98d64a2e30c8846a43deea2de523cea9966c7bfad8c5e3eb459a7e97248acb769c10339825,0x0,0x175540d507838a5cff7ad7bf8687ebf46b26bf937586b8832162da9cc20e45981e774e8b92b259c932b307b38676716ef249138d2b54c3d9447e4d3aefc4e263865593898c8bb0a6c255c95dfe7b2db2449af),
(0x4c8310b66b0337dce24dacc6059d36530b8a55640626d985b756b908af489b0c196169fa9ea0176902a8d6dcbf768dfbddcd6eea86d872e4b1ac8d337c941f1441dc2f26d367764f93d4ac09207096cb22d56ff087,0x17fd58078796b02c581efb54b1353aa632fad6ba06c74428e0d65badacb1e0a069be239996b013a781f65cab473a79fa89aee9c03e852401ba91579bed4c493b8e9caba70fb4070a3d419cb723bd11524d30dcce26,0x440d3d00ac98d2918d34ac84868945b8827c93349ddeaa24cafb98218c84c22f07859f3f631c4a1c36a790d55257bc2ac447172d24e0f584895dd4152b26c347edfb445990f8479599404604a70b4c661f6b7688f0),
(0x270aa935b8a9d52eec815e6043eca513dec30d1481d7fd7532c01d2d984a98ee61cf00aa8ed60e23a490396c751aa3f1cbeea93f822fa021414709b3aa61d51012c5d42aaa10d730a2969586de3de4b1ebc94809cd736aeab6b,0xc8590ded4db525880dedca9aaa1107dc5ca032b3b5c4c5a6c297e89069a4fafea37bd28948cf858fc612aee3f3d9ccd8e67ae3b478c577dd95149e9e7186c3605f005635e1d0504c66d3b232e672e427971cf4fa1ec15b4671,0x85c089fb7202ed460765f88f8c7a930e2f82ac8ca13ad761c14ebecfddb13ac80b1524c23de2160620fc85dc06e5e06ee717981403c66fb15f999beb5a847bc78596de5d50e81099f6f59f5373e348713b466e72acfdb37037),
(0x181d9ccef7e59f77710454ec9454cf638b0c193757c80b46016e1cc5e6deac00d7185e185a248651d2293a0857405cf3f45996986bfbd04d8210e1b3c0f81b4e6c6e3d98b9abcb84ae5654eee445f46d96a1946db08d7db707877e7,0x11a5347d08dd5b5b4e47d69ba0b8bf13a3eb23eade9ebee1d129897b0b9cfb9d419bd87849edef41f77f951d286a267d12588054e6fee759f9b41e5b2513bfd7bf1bebe58b4b1470203c56ef488ea86f7d9abf6a028c5193e693cc5,0x107d590de75f05257e799a836c7908d09da7399c0cfd3c1e46f8155a166473717eb0ae7fb8839a0b2870abdd44c1d9d1a6f3b7b1e39c417699296272e34f8326807f0dbdd11ee8b05891eaf1a19424bf720e5df8f3d906bee025b5),
(0x181d9ccef7e59f77710454ec9454cf638b0c193757c80b46016e1cc5e6deac00d7185e185a248651d2293a0857402c41b92c86bc6e320e0278105cfda5ada279bdb78f70750518722d99b01d37c1fafbfe325a43b5e7deb511c9fbf1,0x10ed869f6b3667b855355937944e9d0ec507a92410e70c0237fbc33ed9db054e34f402262ad7d63f05835b707091b9027457419b8cba7c262b4be7d436cfaad82a07214f14aa75a737494a88b98b3ab5ba7467d066ba9f312124c11a,0x17da27c7a565ec9706c5a8f1301a8b5f588ef7f2ad220b566e3fd85916275cbede32918a9e32b9b2056a9b5c906a827ff12a740cc6a7ebc6786ae55f3d884c3f8973d35d668e19214f6452bd4f59040fa430fbd9c41e9e798b5c506e),
(0xddd687d81423dacf138a020f149379cf9a73148cf1aa46517844ae460aee7fe0fe76cd6cd87058c6a4e4695bbd0118f92d4f3d6d2aa5cb1a0a8f9a00a1c2d0749022b2b5ac805292cc88082eda9e5a4d2533664ecbc5a945dee218aaa3b2815d,0x79b1c9873628920f4c1034856295dee6184fb96de3ab8cebc7dab4b5155a4ba8f981940bd27a72b3ba07821e795c3569ed610654791585e928ab4644755aa1d393db470a5c1db46cd891e589e1e131949d16550ed02554ebe3ee0faf401f284b,0x4cd0e86dc10f083afe75a3963ca3446a06b946bc746a79fe320e958386abf388bcd49b8e9fe95ef92b58ce5a847a16017ff5ba0dc00b56f74a4a0196faee26433e703dc44052f2e1cbf2de2e5ee2626219731ce816bf2bdfebf547d062bc1343),
(0x2ba438f47c1a260a9c477990e23c7f1300c6e82ed3de4534cebe91c847820bde1e1138b151ff248ed9f3aa416673fb37969539aeb29face972765bb0b909c5c1f7bbd4c53af7942686bfc2309be3168f4c6ef44af71f2ccdf6bf97198e34aa516a9b5a7,0x0,0x1e28bc08454fbce49086f005f029c16bc405ee405c05be3dc4a84adafc53212b33baff37f08208fa68aa0fbfca7e1dc6af0b052b43cefb98e42f9f9d0b87c052ce28a2fc408de1459e80c7ff3194852601cc4b18e918b18855eb38df8ff91fc3fb0a836),
(0x4966640ab1f9ba9b3877f665bd80df7965fe89e142368545a0f8641068c4a915c371d6e9bb78aeec8271e1099ee07134ae335f16dbcf270e45fb99c083ec139a43fde71a878735be7a3f2e6a860ff24647fad5081fcc5e3e6a9bbdd747f564423acdbdf9e3,0x414496c4c6d9488c297998e4d478621c5194c24c4513955e55b539f24f05280cfaddf6ff2311ea9b49f10a56b2070f90a9ef8af5a101abd2236ff8534f9e8e1a0d467b00163f893e4ff91df3490c9fb43a779d1f243a1069e4cf9db1f4b68b9a95a5180a36,0x2d0d92028c848e9a83d0107232a28674e45c9a71e0bc4ad849f9e4442c78e4dd96e179ec0f89cfa4785e6862db68d2857d810fd5ee9dcb2a9d931efe221b84bb0980264b9f8534b8037e6399c79395faee9448eb31a1505b00e22bc3b2241021c54940c7b),
(0x3ba33148b09ae79e1de17832a9f8b592a2ded00705cc4c4892c9d14d551fc961aecc7e9de8520e2029fc86d7d1165bfacd89bb678dd71820ea3cc1d560456d95dab83a5ce0831078685453d785d508651995a242f94766deb66da5fec4f1803b3d2070268a7,0xb077d29c1ea3c8eebf1fc00086ebb568cfb250fbbd30a0f81448d8f886c9068281605e6ba097fe5cfa629377474177ed81d27a56361a14a138edcb38cb9ae6638072dc0178e39a2bfefd67efaf0a951b808a58e6e3e6b7930e4fd8ebbb1d081075e463ff1,0x23f75aa80008b5b2cbf393a0f7f30dfa72fd982ac64af9127ba45e1e13158f496f05144a1aa76cbe72764398f16f053b10530469c7c617dee5dec8698fb99156cd02632460ace1405dbfe43d92f8a0b3c977fdd343256d3be907e9f957fe59c79d92aebe664),
(0x19b00e03625e96784cae78820f882f32d20bff1c6ea58915c9f6e465d4b3c450f41c7b8023be9a9420af7a80996f3c6788803673f670ef85bda33e42aa1b4aef38815767d8d900ec895fd2f70c0c370646f2c6d70256dd6b711b72e0145d9e547d4ef29362d8be832defa9,0x21a16b47b8077b17a726aeb97f1b587a04dc8a6aaf1abe48609bda7d4c06bf583f1335b7fa45d33352c18e23a429012de45667c6e212d9aaf6a290ed2c3b2bd0aa5e2a3dd8ba5bb56e896c1722dfaa2ae9b3faab030a4a800a6a665479e4ca72c2fc7e920679398138c3c,0x11e7d806025ae9d63421ce7bfc41ba50feb76cb73b5b7316ca3637e39786e839df54b97eea2475c110808e1dfae4a4bf8df5d74809fd3431faa70be7afc4a06181138280803d2c5b16ca64f7539c2eecaa92487069690105f6f97acf8e182357b5758a0d236b2e72b415a1),
(0x4d102a0a271bc368e60b69862e988d987623fd554bf09b415de4ad317e1b4cf2dc5572806b3bcfbc620e6f81cc4db5369980a35be3414fd088c23c056de134abfd3d8455490421d70ec5dceeec7aa628566524fe4a9c7bc4148aed16dda04eb2aa76f971dcb201ad97ad77,0x5c07980824a985930c9f9b5225e81fd76f67ea388677e0afe6916448db7ef980f2bc1a02637495b1fce5095c28c3b7c738dc4c841b664b49f685b5b9bb46ee4519b1b325121e7e207711bb49893838f7f3ba9e67b15139ed6738df50701587e154152e63b444af543b64c,0x14a68e32578b49a3c8e694ab4fc25a3418ab9b701816b49bfd02fa4799ebf4f9d55382d6beba22ffca07e46ed11b3861a7f65285be32cfdbe91047269153ea40901f38c4c582be7e11a6a1e33449623fa47a5dbcfb9e67c865e887bed0b97f60693c4d3920f1722c4e79fa),
(0x1599de47198f3bc46e665d9344f2bc4e8621837790937280c242ced76311fe0681d67a009c59ace32a7a7f7eb1e552750e991e2ea7f6d01d7148b28632c125d8e4d78f4c73c10b7b43bc6311297498f0aa1369691e45140d7c3bd1075bb3cb9ae8f008655476e63ddbec3d5aab8ef,0xfae604bb2d242323390d5c1d4dacc795e4c952fa0fb15942b5e043f9669bd2d2246f82d296fbab87a9b60fdb8ba8848bfcb117e6bf6db7178f3d9f87c3df1884b101fba4f9da2c5081a6d1e6bae2c6cf480dd8e1361eeace06ff0a3a055970bd8de10266e24ab877ee83dedbed54,0x3d8394912f8c2396694417775f190455bd792276c283f35e4a06a728855f51ac43aa08d800ac8b7d035520e9e146e5d5844f8fefb43ba718012ad080aeafa4ac628dc4f93f18cbfc1abab833b827ca42fcee9f96f8019643b141851a400c6d0342a3f240f59624f7a4bebc522432),
(0x120e9fcf6f5dbbf6344992391ba2e969a42003e5f2db41b7a263d8e80cd10a59708949fc82b2f685e5826693e8b5b2edda33ff3b006851f7b591a3a194683bfd6178712bae87743d39c578ad9a6a71727755aa6fb4a88446c2709bee850e713205e85aab45074678be359feaf865dd7,0x50eefaa9cd0b5dbe37eac98a9809bdbca21039bf1d1a9c8a8dc3a8b3cf83db1325d7a3334904b767275336ab8a9773a49275ce04166295db34fc196ef66cff86baf35a6b8b7995329ca813bba66d9100c1794691be57c6039b25e070af9660754a376209b8f854a322b4b38096a73,0x4ae697c71adf8ec8a5b96673559898e9795df4e053e195542c70413fc8c36328d0084feb356ad7c5b231d23cef2ab23d6f4e732990efc88ae90810d7eb4a066d34a71af1e7dea8c70568af8443baa9d1f559c4df3e52c574238d2cfa8ee1b81893bbdee4545645cabe0781471d3708),
(0x993413e3f4df46bce3a0349c867a345c4c7fa112f87c419205c72450ccbd93ced6cccfba64e66398073e5e4eea659a1a075129789775177199de254d0e970fb63093b560410b7b0f9514a6bcfa28a1970cd791870fc4e1828a3c39672063254fdf11597756688beb9e9b20f3b4650abbb,0x0,0x5a3dec9b8c06188779977394713c3363158659de9b3e1b819f08d9f9c37b557d2921dd17ef7f341ae88f4b4a487ff23525396da6e2e1e251e726b697c5c88bb074c27709e2b1dd6efd03791414e5e17e77b7a38a8348c9b259964fac849ace4c5d2ce857df5979db9146d328e25c46738),
(0x6aa6cd09da58114cefeeecdd00445a5297420c9c33d20ad5c95fe4488c79bb625b224eb2360f76ec95cad0f25e6e6a34ec1274c9c8d3e24a54d1802c2c0e5a4c5ceac7c46521875fb4cf7fc21d7d6d2e08338b16f514e99f16a5036fca677e0b45f243129f8b319c7eddc22edad621dce01dff923e7,0x59a95d889bb27861b849467402cf873286b0cf302b7672b88d8893b34e6a28fe1f50f765768296f5cf9e62d1476a791415673a997a338a6db2c0e24e9aa9f69f3f7580c231ee8b3375fcb0176c46d4db2236d145969724d3e6d06996aac0a39cc214bb394898640d2cfb42c477379648860e3ca929d,0x63ff45332bf5829262163f4303a878dc082126de878fbe27671139945ccef04fe9110b6afbc19ec25ebf7b2e6c073f64f5d74c8426b0e6896672db1f0fa9a631c21ccf02e9bba4aca57cd4ec21b9c35089b81d9fe96b4254263343e5449b9add1e067f09d072907b8bba78718c7f680e2100a2c50e),
(0xcc628d223198c400f0d73aca74e971547d51d2107ccc81765a559424380e91a6d9f6c70eb73f4cb86bd8f91648e12c86cb6cb2979df357d28f4e0033efb3b3f952a40f90c0dd6f21e93e090053eae670ff017d5d560ceb54df0198c2202986684d2e8bafa78d30499415bb04d58af4597dc4e5e2e4b456454856ab,0x115753b4471182aa469858669d780531c4a7bbb18f6baaf47f785eefd38d6810a5fbcea5fdc6289f0da06f06f0cb4913237ce64ad92d9de36dd35582642a9951cb2929ea7e57d814cc31589f648e87ffe3a1eee940fb9e449f6723d5d46df4b604c0c493542cd9f608cb484b0577036fc4a8dfc0129734a55fb2da,0x924eb0966759fc5d7394ed7ccecabb8fd17b774064b245943f9c18c2026ae9a1e31ab25e00c77237b6d7a37ed64f44437580cfc0a798374d1cbb1e911b8149a39e41190464c324ec7fcf61388912acea8a1013a9d2e50be3a4da1d48caa7451c765c4ea1037ddab3660c10477fe3a953b8986d0d5950ec96d573c6),
(0x2b10039c64531fcbf2be58f30801ef50bd276d32594b5686dfa867e6618f91d0178c6e90a9bbe63a1b3906fb21faf151a67c36e0d1d77550ed117f2af150ca89b63696b5e0489561aa0a7e2e38500f31cfc7591e3f5c9fbfa4f12f667608145088f9cb6cd0def1dbc1d645cd9a8974a4a78109b51dcf899349b60e85d,0x291474e37ca6b708cb976f53b820f04f1087b12afd7cc3aea1cb0196d9ca794b7909f66d9f14e06763063f3718b8b03806b90408b9cc076782811f04ffbb6d0aab315b7e94fa7b36a9e8a0f2432782477b353cfc45d4704b64e1a54856ac5e2f6c82d91379082a3f2d574c633a3fcd537f7b3a1a99431a2fb55e61ee7,0x21317c49b8231fac5923cd59b9e83b44aab3846b517f270e44a16923ae4e2e991cee0f8d418c0a11eb1d58933c0f00db49f83179a6e94266a83d40c7d9748a13e27211a95db36f75862c45685364bacee1647c1f3de90dc1a65ca503a5c4cb806f3a0a96911f8cab2cf423fa707a7b075d073dcb5b074a74943a66b85),
(0x11162ff4496e5becdbb5913590c36b48e7e94b51d5467abd76b1ab67a5720c48f6cf81210d52a7f0aa5c2878348068f9842e7f730430310f15fc503eba29ace7d9e88879c91c1539186b79cb53ca7129d47f2defff7174787d23658a5dca2a07eaf453a893a07f82338ba1070b87eb226d1a4fd2836b0179083db4e789a392d,0x1090cc88313a3d9fb740384141d9618f79f67eb31599fa0b7deaae4cba3279d67d55a8935796e1a28ce670099f212c62ea118d077001e6614ea2ff50521f14372f0231cf714727e2cc5e9e0489c42d84768146b117e95d292ba58e14f574ee785e8a6ed124bedecf4d288515b82712a05fad68da0bd84abf2a8e7b2faa06760,0x5a93aba77b3d68763268d0e03e23ab2294f39a1a481ef42e60fee950038dd986cc0e47a9a96ca4bbc92b1427fcb6f49bddd947bd10b8f4ab87ad0ba65442c753999627a57e413a491e8de7502d70b433998165f91cc7a2ff20e7a99b3e963572f02d3c3be56d9953e06856eb59e8e84a25a27d77541de27d8b07b2018c1941),
(0x3a1a7c0650e3307af952583fa834002943d4731e6edde5655122eab47b0a2b9df471b964536b6ea23d468f22d94934dd438ec2a408cb89a2e85f456187f12f90e1b26bb87a4997c6d78d8df617b90d216dac59600806047d3407980110a372ddb03149b25a5124e21de0291f5677a46ff4aae4a1d4839a76b2c07d372e2944b863c59,0x1b42deace667716aead109809a65bddd0b655ffdcd17c5311c578448b23181c0ec57c83103893584e15a3291f0c9c3637aa57b6424acadb04c14126b025d5320656a59011f6c3d013ac6abc722c77667fcdffb86088ced320f18a3a6ffd7c38e7b21eb217099affc15f60d58289cb87178f9de6a226137bff44e45276d572c0238dca,0x20f3955e6152df691c6e2d28d0af790e4b93bd3c1600dcaf4e2555e06e21ce85f7d788815227892b3bff0cf0a46304be59586b8c3839f8625263049d259845935f35fe6e3a6ebbbbe9b46e473f14138d010cd69f13bb22680166fc4bb24c4f7af340c540251112c91a8bffad7ba3eb1c280475c37c4e3552cd7221ac5a4e8e73aff8a),
(0x17ca97b02b0f62ba1e86346402bcd8dfe586e5ea2257ea5dc21ebad80a106c5793972ff0213b51a33cf49bfc7e361e7e28995cd9601ced79bd43809dfd44a520c4364669f4898cad8dd85f55fae5fae24812dfa24a6b57fe87e51a9198357b435306a808fdbe7c540e0636114725261c8fea5667a8590b61bb956fb6d66e909f929d0361e7,0x10ab01f8845a44557585f8fc3d6750158cac001b9b63f4f51f5f93fd0e9d27070d623d3e9711699904707c1b3ca2d482ad100d2d98df4b25a6417d4ccf1194ca81198d0408ca396fd7bb145dc6c386755dedd893151bf1d8f87d1df209fe4bf7ead154ad57978a52b0cb1f74e571eb21eda9b2cd990f4d0a0c96d1bff346cbd7c5f94e4b3a,0x501adc68d872e5bc9104f7d8199400a182c2aaf7a9f2614ad27cc1366efb27bc28bb8a790cff4eef81fd546066668a6cffe4893df05e57a401e8fa2b110d0f290949471f9936c754b4d27a7deae0b1bd20c0ee79fabbe60caab5b7c2c1d35b4bfa6c91599ed6cc51fd3f7578e43a1d1262c61ba9c7ea5f6d740082ea7ed9decbf12716fe5),
(0x13bb0d1f039909788fac8a35bc1cbf78d681df16a11e54789961bd967ad0fded38db71150f01baa1f2b1eb572e91c0051fb971ae9601179c268bb7c406eaa081b721339e973c6f6dd193917f62df30b480c01629cd096e85454fd989c0789a2f55bf6bc5cb6d0884a6b4597a91c3b42ae90359093256d62dfbc34dacd0a1b0d7fb58405b27f84bde27f,0xbf8a26fa4a4c256496a8600a1270772d1471ff593e0a3a0e3e0d9ed7e5f51bdbe7cab3f1c7983926bcde0878f395a0cb9fe2ae8bb949998f4103655f6e46a168343acd5d7775cdd93fb4e2a99b777cf54d99b7a32361739cebf43a9773a4fed6b9b9846b94f933c518c52b4af6fc7a9c09a245b9a92ef7c5f9dea78ddbb74659c1f3a0f38a1d9c7623,0x37b27aa66f3c76333bcdea556688a1a970d37fc99185a56da47675ea80fdd55a994fa79fb778d43748905017c39f78fc910e8ca9693ac8d49d1826b4e987d7a13df3d2c3fe237022b113824102a12d9f96e7dc4909f427675a87a8bec2e6207d53a7d3f2261abebba551919091d404d79c696438cdb96ba364588cdc792132893253ead8054095c510),
(0x276c5f3ecea68cb833a439944f3979c43fabf4a0fd53b3bc0a49d6b9362bea49377997f19960cea99b05e6700d64c8a94cebfe28dba8b52e68556d20ad68d7cdc649d71d79832b3c4aa44aea045305e9bdd9bb5151e7786f89f191d63c35cc779149bc33fccb887ba5534ef6d8323d58ee987d4d060ec6caee879897696389017b6dcaf682901aa1173b7099,0x7886bb2d0c7747581f0f9992ed83ed598c379b91f87f3d98395391ec048d44c121864de217bf7b50f27a26b092b7aaf46fa1d378d5781d90534cf437ba328af58a216645d218b284fbbc4195be87faefea678ba4f0797b030b14dbf133a26dc0653a4eab50ce1959f73bce5f79aa66f246328a0aedbaf0f959e1144ab2300af81faba7f60b7a2892f2df283,0x1b0a49d5c841af7e8c58292316a01b5fe2b3e8be5b08b69e341918b25085d8e13e46891132eae0d14b2eb448e71117d50a6da52d8fd075972752c039aac15f196c190b73042559fd755bc168fa23eeadbcbfc3f11a42383a61dcab7c6c86cf6b134aaf5be66ab10a31df9a1592e37792c0d4dc006688b935e91f808d946500de3bc13d24123796b19d428362),
(0x2579ce3849dc25739823243622219066d450bb7ecb6001b287bdb9ec36e555e9d28a87b68b7f9ce40d1be75253536699a3ddb3ae21f2cb1f19f0f8c918a7d2689d76b04b8642f6f23db656340a365445853f88302434a758ff5f984bebd9783ea6ba0ce1c8970ab5be30021ee348c2cea5295b6b0f322b7afbb1bb3b8a78aeeaf5572bb15e724c61cc3b22440dc901,0x1bd7ca86fbb58e9391d8daeb6d463d0b291aed9371fb79cfe664b74be7694f553a23c17882a02fd1cbf5e43b435612bc5813d2b396c04085e7da41b222fe39ee5a5ceee89e68b1ac55f46c13be1e022ed7b25097f9eefa025d87723f343c2bb34cd9ba7bdc0c5a1f0d2d2d8953b14c6c75af614b0ed9c9ee63eec1ffceabb4d960f8751fbffa03992a6edca78e0bd1,0x1f06aa1a9f99b77084aa3441c3bd0883f4ef2d971598e881a731a00b5cc35e261fa0066751d08392a9d4ef8650cb6944aecde12d690eeaffc003fa46a4be3ceb74c1050054970c39d8a9419300234716670e6f439dcea9f394b46cb8e803e09e81ff8bb30ef2161c340162510f07c646c4943e05d734878d643c348b45aea9403564321f2fd53811035a54cc88ef87),
(0xdce1ad1561b63763842c0d36495115870c619aaab72705cc548e2b3b8b3c12ff4faa978c2599e6ccac979bfc4768e385e8b3d2eaa4370147e9e6ec2b094c3018b0100ef7d690f8dc2a2a5de1492cfcd2c923fee9caf7006f64d7f6925fe0799eac92271de975e05f7a14374e0a9a545091e70e92a4c30b4e7478d751aca583d25ab4488e92c143c746569150717dd0df2c5a7,0x9bf7baaf28736abba5f1d8c949d15dfdcb39f4bed08bbd881a54d95df65cf85b69c12a63402fdd47a2f07e22be7238506d8d9cf9469cdb421e268182b7fac21b35c71787494e538efe3ee397d96f175645018a2dd7e45c891e8587806f2e6cb64ffec7d7e2fd66d6c00555076d2060ee6419591202db33c6cfbf0839759ad20fec9278ac84d352a6393e245b33b922654bbc5,0xb820f60f46a31165d843555182891a4d9445d8c37aafd7658512e6f995b1bddb075cd4f0c2cc357ed44eb6d441d7edb4768f72be601cfea7022824ca4cf4d5039d086d49179bfced138063530115364375506fe3dbf11f88ed386864689ffb050d9efe33d82ce01ad0bc1d51584621f61f71d9a36a90968bce6d954a2dc07133ee45883ee28ef9e5cbceafafdb47d155ec2a),
(0x1b9c35a2ac36c6ec708581a6c92a22b0e18c335556e4e0b98a91c5677167825fe9f552f184b33cd99592f37f88ed1c70bd167a5d5486e028fd3cdd8561298603160201defad21f1b853be07da61ead5ac59bb20049d1f7d0218dc27f80de930afa7da94e3da50c91ea40d0bcf46b26a5f75fac0320e2b10a15de533c766b1fd74c966db97a07219a68d6086a433fb51a004c9b,0x172981aafaa43cc0626395684d61e65c55557e3c7608898a7cd9d25b7613e1a40aca1c1d66c8c0c2bcf6c30ba5c7d7a67d43b747b59bc64f90fe8bf7577b1837e47a43060d1652862346b014013bc3d9cd2559959f4b2df84c0101e426aecf4075fe074661dc37edb22251faebb0e5f5dd9d4a313ae2f2cbcaac2fae597e0da873e7c0f86f74a6eac817a147685d2859b135b6,0xbe6876ac1a718ab5445c251be01e2b71b106d2e66d2854566d2e5f099ae0f6ad5e476746d2d2c82221f4f55bc8ed83fdab40b93a1ed44310e45114b2d4cbff3d7bd32939170d996e8b0d1fc574175aba61f2b7a838acb4794726f59e315973e50898eb6d75d5a34d3dddb7dee218884cdbfee93ebf9439b5dafb2aac0e6f5265754f1d801c90fdf79c985cb6d087cffab8fef),
(0x2c8b02876fd45eeb7187622a1288f9f75bdf2ed0ad2f3e8b548d2b77e1f3fd54bc70c6cfa315292b064e12d4bfe686e1e10d4368915d97a2208b31602dbffd32fa813d04baa4fc2f65f1a0aeb211e08b09ee650bdfde58a2cb76718de6a514a77e7dfdd22acabdae894c539bd0f63ff15bac6bec4474baeabaa9f746611618b53cb1043d1a248f85d34015c5c2843fab85c8ef901,0x1f06009756b47da13d6095f9c7848ef68e66261749c750d185caf5eb90121afa2093fc4cb1dea1a35ac068c042578d46d9374bcbd8122942dde4c4b1206988c05297c9c0536dc59c24306ae2758bff529197087f4103cc448aeff7dd76670bc8122edaaed206c241c20c0c890c5246470eb54c50a4e5863a628cc801e5a99c5725d8b6fa088605e627eaf1119bc8f084ed23ddffd,0x1e279e1ce78ebe9fd0eabae71986a5a25715db56a340466e4f61d88104279daac773dbebb32eddddccb2c01b66c9e1042302d770a75e84472e23ab96eb60c0dddf04432b0a17347c41b686a6e8a4a8895880a61b77e89435a090561d28459985daf46db203b45081ffded8906adcd3201e40b3035fce1a88b1d8907e581c479cc73b360e9f93f6fbeae680beff6ff75e1cfb8db77),
(0x228284e080d267abf9af61b5563f531a3984ff84980b1bfd5dce10b2b8c261016299b9e643834da03687207d4ab716ce2b6632fd50c77814902f0beaeb46aed44c3b8f9950b3244ebda502182d4ee81d4ad0c9754ec06f38a60e8cd1dd8eff8572388c1e6411eaf86c289eaf1119925819ffd20c1da49ddd3ffd36669a1f1a5020b658ffe2f4f1163e9a5e0d3350e3c4fd7659ce238aea84d,0x1aed5541bf698a296c7ddab8208aafe69b67115d35e7212f8494efd21e2b832c4efeae691ff2dbfbe1987c0d122303f13ec8ce510bd030518068fab776edf34e56235a7bc5610a886a9935563e4224f286f84763c71c15dc646ef32928c61745cf2cce71704d44061284b01d5a4587f34ff99904a68500dee813bb6a4fc4657cdee5cdadde56bfab0635c6c7e1ef1a8ffd5a5bff042935f96,0x17755673f18af4ea0c04c1de6aabb5d50c169530dda6c73e92e72778506e3b66119ad05eef72b869389df9a846a8ae394310b18fc4001425e8e26883319b1c72d81a9d51303344dc715c82332294f2c42b1dff21df6ecb103f433e7bf51a72fa37910ab0e5fec4f2f7aa27b73eacf08c22516422a591fcc6657e33ea581d7db7750628f8f07f38769ff55b0071097767760a8faf97d41cc96),
(0x39ae2adbc510acab5f49f4cdb8f1c3841b179d9bbca8c17e512385c4d7f35366f2af74c92fe39c64c263867baa3b58ac0465c745895e05624ea5c2695bd29a027292a5197ef40bb563d5a62a2d0db37246534f30642f1bf248c7b132c9d9db98b2cbf598159c38de6fff79d09e1e4d8ee60208b46d66b7659ac91ffdccd734549762201fe2ed269238311edf413c01fca0838f5409b428b6631d9,0x1797249b2df17d895bbe1e1433249321d97b550b0cf68121e87991eeede093f94a22cde85a503c9765ada96adc54fab05a1ae0f2f08ecf711ff21f61f2f8398b82703cacb8289a9db0b4bac989a3167a53862548348a0eb75e0b4ac2eafc69730f871b96f863deb175fb19fc4f6b3618ffe96ac97916b9edc80ff55e3302b2d5fe2f8c156064d18a42168dcaf2e81a18505719b1ee6a869b4f577,0x1494ae1c176d0b6e38292ba29085c5d6e7f744e6bf544163b4594ec1e607d25ce0fccd389f6b7bbaef36e28195b8db726153b33a4d0be846c1f4a5ee4c142e4747fbb2217b69a1c8cbdb049e5d3a145f833e23654c30b135aada92286a44a7405d43cf1605d7640735d102dc943e75aebafc2dc77e523dcf7e2b3f3671c6f458a18067b1f2c6ac71fad8ba569b9a2fc25e7a6ff1284b774bcaee),
(0x27a7bd77177b76b5d182d84d6f26366ad2a03c5b11b40506d7c86bf754774956c6d8a04a50ec7b8545a46c750508ccf64305f8ffce70a3b39611f5a86f20c9e1aec4d1818747c80cb4a2e23cfef520e152c79d4d85290aa6f9918a1af25dda0554a0b17e0e463487ae80536a96989a444b4b8a6c3a418e1ac52eada665bb74b84107c3df7a4b4313ffe71f57eeb185c438ddf29c3cf61033a6284d,0x260605cede8a6e25471b41dc268a9f63dcb106bef3c5f950798112380db820a4399f2f901ca9442cfca29c1983193fd339e2e329f9002ca4d1399891ed198003a1a0238aaee36db9f78ec1ddad257747bc3bff1cf8359a5ba3e0347434e2a6ba2355846a484661ce9b636b7772b29724e7bfd6eba82cfeeac45bd4da0dfd8df9b3ea738fcd041c8ea354bab6336218642dd8710f658cb1e1ffbfd4,0x27582bcd3dc7e1e95ecbd66a6ab8cc8146e72956405d41e837e89542c45007a5c6a156d43604a5f9aee6c5e9ee71b72e6dac003eb392329bc29a55e5cc5c3071d051f678cb0795846ecad98a226fdac490c1471484809ca97ccd05b2ae6a164dc8592ac62d5f7c4b13fd10461c24dd7b89e1c7b1c36bac065592c945a20c28378063b98e38814f7938ad3a9cca90ec74cd9e6f0c9c5a542e1c9b00),
(0x4ad17a77b14df0f90a49de1a18b518ab8b6451dfd266a57be91f23b3a45d0f5eb92ab66c36ae2d0c726538a0c87f9ab4a07444caa27e84dbd423e27cc9aadce4ccbd5747623c6e6ff8cf50d915085bb0548dab5a710bec5c66bbfd8c48c27c7abe790ad3566c1438d16775e6e552b908b086bd88ef6663198c3ee5e7271f0a8338ee39f6479154f5bc48c5185409e5a375c2c9bbce2c428eca3bf5ae9,0x36ae70594bf683d59310c8052286d48ae52da8db834e48f22d4c6afb7bd3ed8d187994a8ca1213205ba1ac541c4c2188322fe02317632d4f89e5d8370ef02e84cc8dd1f030f189bc0c43112c470c286618050a09b80ddd6029d5638ee88c897e7cf90cacf50a3476d1bcefd0c491ef9de8f015f695e11ff028579ea36d1b5fb4c9e6e1c4c98d25d86a8e9152f28a0412b524b81adcee8a001a594b184,0x37254f50c0f447c6ad5dba56cf21788ea6152ac505074612d752cf7eb7e158db339d7a6723d4faa4565be05dd7d5d62dd9c922498f2c6f55d8ddb4761f185357775bbdcbadc423b40d30d49dd811767b36293dd3b023f0cb5c827e5a8e1a238d77180d19d283400771a203fe4f4c2ef4ff71fb77a8e92201d7dd45bba88fe31e8b0fab73c7dc4276c3ee8fa3178d97cbf715cfa7911e563b82284b648),
(0x1d98222d2d0cd0ad5b0d10a9c36f8e3720fd1ce8995cdec251659b903e6d30c595ebf8d6c1765dd7e8f5e330d50b5135e106022cb51b897af9ac43cc03ad384559e6ff685b7bafebb9180b75663744a19c809d6292dd977c72b444f6a9005cf344809a6876f0f94ac05c502a383ac9fe9c690e8fe37b798505e3d4cd17e6801e40a5ba45fc633cbdd923dc929abc36ee4e11ecd036517b97cc6337b0bd87b0b,0x13643e46031886b33511771d6f741d1d939297393534bff9a2d09370d56c9a2ecc76fbd1cff3b69d55f5590c3f25fb5e605d455e5e863fe7c141aaaf832501d3693e481d62d7bc8aeeddf07d2b44e02760f698dea964526024a0c782624c9931e62ba42284c2ec2c607b0ecd733c6e0fc797aa798f090de02cbcaca5b2a22483e65d8d314640de538f1640dbd933a4cd7034b3d387692151a72f66696c62e32,0xdfd32f5da5201171c355c7fd4389db2a7dcdb30f672d563a993367a6199a480f6419c2b3b93b54deb728f47206dd9de810babb7a5098c2ec1d99645db01036d33ab2b973cdb9e925e6794f4af29c6830d677eb0589196cb56752fbcd83dee33fc201aa021d47be6b424d56b55b99de85ba5007dbe03545b4b79e026c6d958a0c0f54873e6231b20d7d15b0e5b827d369863be54561a176d945152a4adad6f2),
(0x9e953e2bd9d6853717d776017c0b26c79331f8e1853154d7695e4a864727dd7394574fe0ccf7d686402100eb9f26100d06d2253816b7595c822686fb3cb0f6ac553c8ce1572aaba6a1707e50f3bbedec4f97b93141182cb41539afe94af8d70bdaa5e70a8341377b770d1f60430f2c7d274938e48b57375b376dd6d542541a110b793a1abbc2a54d8ca3fe42b53755921a8f0c2066edcc5a7791c50424ad280c58884b86d069,0x80d7fb367ddaeb0120d79582717071a6aa2f5e3500e91729f363d1af362116a3deec4ec9eca9c27f6f3fb42cade2d661d6a0e06ed57604e20393261049aee4281a74e25274f2ddf806ff4e428112bd7335318c6932d8280cb97a5b1cf6f9b2217acc6a1b786f947ca7e9b1e64071f928bce74dc53282b107f50fedf1518b06ad7bcbd16b220d7077a602e03cff2fd45e1e246c48c2d3e06af1e3f7ddaa515694e4d42d453267,0x1731954c7b1f71a4cf9bcb20081bfac0a64e035426cab4d505e6639f2d39510127d61e0c4d3112ec7af7d9e90b9d167bcf3e2c1c54d94ffb3571682f32040a4db7ffd4c01bf1646b1efafab277d03c2881970d10b2facce755b9e159d7c2b0b79c0ab0ddf0fd30d996f2335d6a8098af7139a8e42d2fb48c91a286cfa64d2f062562ded2dbf1ff1fcff33fe434a08b7a386863ce17476ad1dc11af2ede295c35bde71b3c2a87),
(0x14801338dc5a4aad40e75065b568e88a19d4b2d9ccae77135fcf19a457fa6708cae066d9e69926ef5f94665e3a814af572f9ba5849a149c477990645ebbaf4bd043d31532e41bd15747ab5dca34f943259391d77b7e2cf7e0d302d0b2a476964f839d2256eebcd3988bf69276a49d30f0d4512904cca11a0b7b5c1ef46737b0f544474175db9c1b56c4d29b778c3b40d9e1e9f47866af26c03308009ba9f777a8c148ef15034c6c12410adb3,0x7d7ed4a4c93c406364192fbd8a491f57e01d6686c7dee583548da835be2a636ada24fed6f06ffb031248625524940dbd12229a8bdf770d043ed3bf6f25c5c3235219a9e8bc1b001db595acbbaa26d841d3c51ee59998874c5bba791c262a55c83995eac28cfb436e69f1627000f3a37691e9a0c8cb8d62d95d3bd0e0919613ca7cc57a2fd80b5370c2f77c568976f87d1344874edf50681bc484ec9fe3b28b685bed08269fc70959b02c6ef,0xd7dd7a863262fca4d5553aca43b857570358a2cba55a8eb34237a05bb33dd9d91339ed695a61b69f39125e6020ddea51e78d9d5feb514da63f078b6601f1d244992422e48531d8d160676c40c290f5129a3a6d72d7c5773068d5be89c09be8f90d682c585db771d7fc14f1220ec10c90ac087f45d8cf6c0ec99f7681b7a6e198caa77c9e46f0a0ba509403ce384b369f1333569ca8d9b2129d08aaf5ae8ad6f0b80d1c0b9457441776ccf4c),
(0x29002671b8b4955a81cea0cb6ad1d11433a965b3995cee26bf9e3348aff4ce1195c0cdb3cd324ddebf28ccbc750295eae5f374b093429388ef320c8bd775e97a087a62a65c837a2ae8f56bb9469f2864b2723aef6fc4ed32abd81b99964757fb24a01a0ba02f5c4839750da380418d945c3f962d84bae0c0fecd5dc5043102bcc8123bb60e9d7c56c52a82e8356d1fd07edbd12a66b9663ac7f4a2616e6be69943349c79352699ab190123a7,0x20d3ea442b4f60b8160ff7236b580c340ce5b1fd7f8294194d5bdf861ff633b2d29d22022bab1523626a2943ef0e6f8a2ffc55add58ddfc01555d11d9695d9fa2b705f2920fa309cd5e803ac097a1540bda2aa3e22f314952dc2485def4b5868e390d9fc5ab25f5d30624f114614631f0f0335b9f7d15b2f8bf1c23eb4de589e7c13345c5528cdb3f237aa08645e4fcc574151e3046d5e098a0bdd670ecc96eb0017ad8979ec953e672ee8a5,0x1e71214a70f5ecb6d1a0e1caec92b4e38e9c257ee98bb48ae7787734e4ddc83e01188fcbba51a385944c3897e16750f9df56d889ba0dc9258fb70e85046892cdbae1765d79cdd0759980d5733137aeef6425e3475b88f3928263947fabd61b0f8957ca6f2d2418cfda60d0ff9aac8314b4e23f81fabae2c9df68d96c60079a8de4ff390c9ef29ead97dc55b3afd12643f1cf47728a904e616d2d97a50f72f9614dd9eb43e6fa8d6fe1749001),
(0x511ef28023fbe6a8ddd82ad42d96d44f2c399826a646bcf6c962d41ba035feab4bfa7360fe5497705e370c491d724b4fac8265f398c0c2f4d790e611998de46e7ca88c20e28617f12871cc08273797a070ed68e5d1e39819cb4538edea2a22da35639bfd9f2d66e1f491bbeeebc2e32a353eae3b9fa34e9d6e9f921d1c53099c9729b188c7806c01cff190975ea751919e9a41077635c99c5e5ecc2a66ad73a3d24b4082d78a19d048130b593b44e9,0x24c0ff37da17551ed7b957a1d87aa14952bf465024bbf7ffabbbd7ccf3bcd412bf3a315db77f64cfc44bbfe25e3b5c4f9aa74e8840a36ed35119cd8df9d77bb3c60def16b4fc1e4e2d7a46cb0ae49f134c664de1c669e964a6f77d3787c9ae121beeefb582f738fbd3814b10093fc9411ce8da5c9c20e5e88d8bac2cd88e0bc99a1319077b501d9cbdb267b193b2a8edade717492d2a3a9ab662007f9184aeb5538fd6fd15d16a02a601472771cb53,0x50385a5804400a1b3a83bc309f9cd4b91489d67b97bfe774a31608e020bd24c9d3a467b3713a50f805e82114bd0f87fe14a7875cf869585594fc3ec5c4d8c3ba9d1b733d9b0d9246d0fa0b4465ad5ce876dac3193d0e1c080300ab7456575152114fb25014004b37df1c18833fb4aa2a66b1d9ce4f5a31ddb1ab9261f58277a6267295a3df325d77bac480f941e804d87c9434d74818433f1dc977bdab914cbc5d5b6899b2884677e3929ab3f4cfda),
(0x702ccb5531c254f582c4eb39670a91957b27a46571edd14d427aa94e338aaa28df10538c1fb0f96962481efd1ab80c242c8c50fad93a8d9692165e24565635e0c86111c5793d6d1b79ed5c23463adfabdc284b0dcc3cb8547e35a679ace4cbdfbfaad1a24d57dc7d725bfa7220d6cf2842caffc6158341780a21fe19be6d08265fcee50ce6b3a331ec58d2d9c79f6cb651767dac53fb8a4b59a2f6256287c67a7f6e472d44b7c05c53c40ad17fe44c9b,0x196388a67e312b32b2af245aeb5a136c652b5a4dd29b66c40cb6d6ebf3e23dcd4496d851b04acf8fae4e611c9a890ae57de8c409ff6c788b34ef05f7606b449089b5f507c0cf3974470199c3f000b0d9ba2158082fa9e78e442b24a85b5939327bf041d6cf37928fde1dce142168141bcf393733557adb967ab5e3ecffbac36db9002b026ca548958d2656e67741bfb3e40d4b17c0e85e4a4d499c1b4ee6c759566b92e44d038ef8aece81a58c56751b,0x51e6c1ff8b0b525aa897fb71847e9b5547692e50cc1b0f29f68c6da448a7b5a69ee3a057fe798a5e19cce4ad64209f638418a5003c4e768b0cfeb3dab0be3c99c73c075cf09fe84480cb3224881e3dde8502eb01afa56d6ef7c24f52169505f9e0daf6c5b683c638545a43b3bbe3deac7b3fc69f8bc1a6cda40a55674c8d4a26f1d51447f7617275faef397df5792d6b738befdf117779b4b12d753fcc0f2fb2f558548bb12bc743687a574c3ab97361),
(0x32419d8fb8e53da2a7387b976d614ce5dd972c67bff9091d9258e6d28c58ef888421b7423ee1c0599dfb6a3c2aa4b55683e25436c66afad7958e9be8dd1b2b2ee71df71f7df78c5e0791de9fc0b297dde5c820521c40b32040bc0ed0690257c3b021448667d395565fbc0aac8da0f41ffb35bdec30fc5d782b389b5c785b6852a691f55441e93d0c71693bcea2c793cc72b52d527a67cc1dc502dd9870ac79e88fba5bcf1f342172f24f620b0a99ab58c4ea5,0x29475a90e3014c22fa2c28bdb3bb5146e948fe9231e75e8228a45314694ded3cde12fdbc3d79707f5b44b32ab47d3e5f4e200d7b6247ae65a1b02cc42d933e45652d71df8d456c3cdbe32f8e58b5ebbba3bcf1f44925e0c66087d2d8ebbaca611b97518af5d830341816a77119905b684cfccb9d4dfe6ab54c450577a7c817a7ffe0fd63099658643790f9ff68201710b07c4f1af0e8b5c5e67c4d10510a5b4555376c55546dd47943bb13981ae313ee2f2c9,0x20358ecea9ba25a67a6f60dcfc9faed5ec99be203e5cf2b66fc55219925482781e34a1c276fd8de1c9c37769f919f2f01e104d2b553ece0f8c2ef17ab0adb3b0e8851ed98b4b593fdd5d6809b42c91afec29486e485b4e17953c2f0e6d1afcd7dd6af5b08abf0d6a4b83d102c0411671b5d8234ae5d34dda224388abbd16a6319b4d3ceaa197374489b14884be956a30d6ea81a89b955c2e13bead7ed3b1822c90f1534fb76d0b08a81c26b9cfa0fca95a849),
(0x3a1bde2e2dc90f4411594ee7167880e9c836cb57f5f7f28a3136cae37246d4f5d8c6fbe498b506679eaab2d5914e71ac087db15f556bb20944ece4453fa769ee3b3aa5bc69a63a4cb8c0a968b6ce7f9891af655ef0aacf1d4ad967cb4292cc641e9c196c06aa69b92310596b95e00b2fa7a0f33a04154f4e3c301eb57c55a0bdab40d4fd7b7ab7f1b8d2b0f60d91db01ed4736b25da7e4d22eb047c806202412ba32a189951f4f43855c771bd5f5239617df08b,0x3189e44b6d1ad494e6901a163fe6b90735c9a32fadaf757d6f43a44fe047edf9a109c7b814a5e30bc81135ea78215f8f57d2ce2eed288a345dd726a43f3eae927dcc008caaea829e94d592dd004742c2c5a4db201731535af7eda8607f5d48de73504eeee069d7984d91d1549e2719e1a7ff98abedd24023df40d8f217288b1fdcef646b70ded84f89f37cc8e5886a19a246e79d4886bd3063e20b9c21ca603c2c40ce040a9b3958f9b2f9e1ac667c3e6311c5e,0x2d4f8c782b7fc259dac959af39c16a268d1298fc05f840d7090b84eabe57c54ed96d0d8f48180a464343a230a2ffcc1a019aa204754506f84f6aa72bbf6ffcb9047290b909dcc34cb3d84fc881c0ebceea8a1923fe53c9ba19ccc8712744110de459baeb03b47b92b6327870891ce6542f6c29df5cd4648f8ebb47d8eb1b012778c65d25149ac1edd37050f26cc3dfb57a53346de261a45a3673cbd8e6230430ad350e85786fa77c7ad15356615167a21686288),
(0x11e05a0e9539fb4221b75e0bde5ee6a50a1e6a83fa4d9120e6450ef4515b8c1dae084e2b31439408417ffcedada8df3dc78cba0eb741062a6f58bf9e90428d403ff051cc024c454b34e7f8f26b29830c8390523aaaf612f50f038e67143112373d84187cd3b5295224e67ac50e79260bba9c69f33fb6813c2160edb9ad976f9ab76cd082d393ad1903ed60e0b6934d4d9d5318ad516b67162a785be6943c61a77cdf9625b3a51165b2bae0df963b5c18729fe494f368583b,0x1dc1aca9712c807a07f24e141a890590091832eade8df699e40e07c998c4744f101251922921b3f06a23c72242dc8c17a67bd49b838488604a4cb8621e92a53a908036f2071f66353bc669dceb174e11db691a036cb8a7ac125f81dac7df32aa097066d2ac93af4a68518eeab287d1c1b20715695b678a92e322627a19229e5257f4cf9c2580cfea3d52fd70136b4958bafb5a1d207edcff45b28a572688763c2c3c7dee522aa4b7eaee96cde9971883d3f73e12d37574c,0x45076cfccfb82bfd66ff7b9aaa2aec6965bf7a16d721278ae84a7312aaaccd188852bd0e8f7dbfe75b4ceead4871095e595790229ddeaf9fdc3ea17d1b155ecda0c748f8a29f27df601ebfe87201d01515faffa09ff80c6f1b615675670f13029f2e40f82b4b69b2a572528c95acc9a2b013d14403088862c15f8f60ad0064a66db3c2a149502ca10d68ef4d53e27663f3e9cce2fc7125e1f81c42d059934ce469317a8aa121915247100232070e081ab643b584ce32239),
(0x2443476099d674b4d9bfda7b93f36a380900b0643532df6f7251140873a64eebfe7b753b6068070f769c399646b6ba71d1a17216532bc480c6bd13a237fcb72a743df9798b481af40ea4c67c448f9f870ded4fb593f89c6f9cdde2ccb5b1e38af84013615f15e82c63afba42e0adbb7378cb4fa016d43afd49a79ca491aef3efc92d10ab110694dfdf0e0c62b4683a64719e99856aa54de3192ee858b6bc66e12d4d3bb9ce4470480959d7350888efac7223b56753d4e3c80c3d958089,0x13b776296bb6f3adbf182686cd95b37b483fa7fd27c65e00b9f7a67a0955cd8acf4c93c3f6c6d314c324145605e946c7fb44d55ad0c38d60fefbe9439120d3ea885e76f146f6e9b6dea1b6beddd59bb1823f59cf22c6081f0c08f5144199f2e5f545f49e103d3444b58225af4c5e48679835d2f0ad337e9431cafaa10b0c4a6a84f7f55232b56972abbb3cf9ab3d0770166935c00ff68be65a49620effedbdeae0c9e98271202586e40fe346e91324d859f66927a39f9417c49e5da3e2,0xce15033884d5535d69285f820420a3c78b304f732e4a258f0451e3ebe15d732f481c0deffb0c2a559e13ace7e6c406d031688fdab962ea834f1fdd35f862627d9153bd60eb96e99e990470d828f75277b8172e420702e8958be1befd013a04b4e87beebbb6a33579e465854513fbe239b9e64294ff27707cadcde41e61aeb7997e2f58d17ddd0c3761fcacfcbb84d65c459d91c5487adf8c3aa1ce5bff7e026a8a4129ba5198c47437706682025152228b1e27cbfcfc1cd3791fc86ec),
(0x4a70a9ff91583b212f63e50b80472b03e7699a94cab108e8bae379fbc7c2b5ff4a502ba969c087bc68d0488033b6fcc95d316d9cc2ef1e0d09de5f673f36fd7db2503baedaee1edf695546ad06d70acb84b5c3a8cb67656d7a500c3095168d7bf3ee4a1beb2b17b9cefb569dee4c67c8d2d117d815537eb7cfe89553e7295eb55c2873fe7038161adec4903fb3e3dac61ac9f6055773d1050e372a5ad187436e4951f0641e97521da2ad79e09c2278c556c931641dafeed974708b38e8e2f139b,0x535e2262bb75bfa905be14964909b8898820a8017c77df71608a5b0846977ab178b6c3e446d0d4a3656159a7c8bf658bed286d63c5daa93a7451102f755e7c8be225f1be53052aaf8baa6aa43cbe55b44f541e1b8a99e80547888c16b00004dc5630df1b9a6868ab0ecc13ef30ec2fdf74ecceee7c5e84443c3c23613c76883ba050e943eee5b8f928e0e110c309832e50cc2682d8d9d633e68e3f85d81124a78082db80e39fb30589644447db5d5da55c3c43215a213cad980f4698530ee428,0x1008999a8578a87cf454bbe3e2c89b455419d6e89dbd3364b3008e89a601f62da34e322785155d48d39050c4eda48aa64b3859b2fa74745a3b1ac25724328b9f11f577cb44e90f93903f595c97181231639880bed6af93752822465841d12589f74a13bf47773b6d1abe6c95e4b6c31059b8469db74750340f20f8580c15e2b8201326f89964c642a017032bcb6f96a1478ee1da72b64167bfa2a3ff5dcfcee1a90d00dad197efe96af5321f15e04b00ed3c7531abf86bba53e205b18eed90208),
(0x3c7b8a1fa617b00af6812a195839d2f32c05cd98e4afd73d17d8d31c924e33df6c612379a5ec6e4915293ae82a04ad639bb8290f5e62486a9804ad83e35cadf620e1307e11e179158595496c958eb8c55bd3aef925440268f36109e7792252f4b386adb8d9928582a1c5a525e1926c1dab926d7342e7c8d1234c1ef2d00f0ecddf3fd1efe2928899ba76145443e56d682c44c872f733ea923868909b5560cfb376d2d1d96f834d069728fafdd98a0089f7f7683108aa3634091a6d3f1e5dffbe861,0x0,0x75c45835e3591685ed40300c556187011c15460a0cdd54ce5bce5497289dd700773c9d71c6d492088fddd5628f3cb3b6c34fd52f5e815c1d7eec3a55e0971899b9561aae3db2f61eec973155e28a60d5708100bfa206b745f6d1180c6b579885d0feb91aafc31303222027b2cdab6d061f6a6a5f2e9e49158eff06b5b319472e2fab9224e6c9e4ba8c591dff6073fd26e4a2fe164b352af6b0ec503bf611948cd8d9a1c7f7f0848257adbdabd0ae11d88bf10fbee25bfc9e1b7b116582262eddc),
(0x4c21d4a2a6a719822292fa19a76d1c5eda3ff16fef6cb4806e31902cee193d56ddd969846ec1003ec33f5771e2134ade28e0ecdfc6a064531d54952ab632ea1d39f058437354382b5c287926d8ea385a7f086d049112676c3b1f30f8012e351a80d3a44c38183d2abb4fe02f2727316adbcf4a2fe4f9d84c9f86763ad52ebed2da3f178243e9f1b489031d53f220991b417f0aa6037ce1b160c7b83276285dbb9aca00822969914cbfb9e3fe83a3e6982caeebd8f537ecd8639e45488adb12dba91e6a999d1f,0x8bee8e25d4db035ae3da7565b3c646285a5e5af98537fd515a76ab69a95c07241f380e97942032b9d18e4576b795186fc9b4df74d08a909da0f705a75c29d1a36c1a23677dac4aae72b81ac28ad3580e9a04713dff12b5494e49d08efd7c86a397fc345dacca13ee64d7dc81c621cfc288194438f3bb5fbe655f890aa72dfb1f128aa723802d1fb2b0fe1fec7a9c7ab9b8a67069982c1eeaecd8371df9df6ddc5265abc91ad604a386bc100f5b7efe26d92a2a3e80c9927081b974fa06b4f92d467266dbe8a,0x31ff5327c6d8333c27e37d4bc782ce9f94b2869ac545292ed4ecc69b3ccf701421ffa35b35427086a1ec5f805be6be631125e99cb677540b8e2278a8520ac85d426e0170f9f47a9ed01254ae3d1a4ae03f1723cd2f9453582b046c94e7c39673e264bb7d3697c4c48078045e9b0458b1f25da60da0f494f4d1764b062bfffdb64ef3c8b9f689fe4555b48187ae71db630697ef3ccb60c8e831f95e15bf4449f16e0418d4ff226431ebc1d332cbb167325e5414e60886105cd3e5fa08e484a2bf3ea1fd1330c1),
(0x2631ecfc85d9cf3520b67ac744d6267eba409a71a73f2a627ac88f93fa87db9d0796e606f7cc85ce7cd6542fdb6aabcc8ac42ff6985751b50eb40242089e75221fa44b57fee91d9a08e1321ff44d29bbaec14b298d841ab0f57d3b023c1f9d9646e7adea6e4ee2c1440c88e83ef19641c08047674dcb64e0c5e22c9f4312a3af84886dbe804c0fbece1fd4db28797e412b9ab79eb6650b3d3d913522313b71ae58b067e20913cf7632dc779dc2dd4afd9bd8f88d4eb0edb61d168bc29c90c677ca088c6de5bac0b7,0x54e01cb8f2e7d4a188cc4f95b83e73b522d1c4392913de01401bde267e06ddbb4353f3153362666d8e9fae9dc82def42c18c842952fbc59546f061b7ee720e71507304eeef028a2f8afc2affbaa573c155c5a14cad004dc4a2965d0279b0e20ad71571dcb4fb0ff6a67f8881bc7f15d3c1b19279ba0e1d7a51232f4a9c0a4587bb58125aa838de379d8e60a2ff2937bbc23a6e609e42fe59705de40b43adbfd41f71f5cd667cb9db85e47bcda0a10433fe755bead10e3041990a7a7ea924c071434f41824f661aa,0x106cc48d98b4f68b1ba722a77431f6b6318a8ca22455be20d9c0779a6e00e85ee2fd67b6ce8f91590c7f9e67c41614d9692367ee3fdcf6c6124e6c28814a0f0ddae45aa2318ac43a4bdde63cc1dac8a19b452524f40707bc44cd4160272167542bae67f61a9bde203deb8ef28efa0e5a458033a7a03f261d69b1b414e5855e968ef0b51eb63937dd024a4a6f8bc46e8902c046d4019297acc5e629cdb1ca30e21a0610e5330a999e2fb3c80b0acb4562a57f1b94b259bc7966ac3f3db6f4c51a2a60521ab665c27c),
(0x64dbd5cad17327284a61dc3631c57da6a3d297d41da2cbec0c399b22c18ebfeaa80a776a6658115541a5f64e5f65ada81e6e0ea72a4693c21ad355f65ec26d4e1b8dd6f45d1f922abf72a85c611bc23399766a79b9b0d67b483eafd1e6c37c20d33bc73f04130b3df64004c950db26818ae354bdb31fc3a798ab87b14360da60b314c4e3766219f8eeac78983ae32cfd4c0b586063db2b9a9770d135132a8c10a564cd0489cb0e3a360d720b7e260f3aaa3c601cec92aecbd341f0f5631ecfa0769e2d26544370a9eb,0x180d466f868ce27b62188f654869381feeb2360180b4ec04cfcc4c8994573d2b7d13363e91995664a9066d9e2ab86dc6e7439e2c1327330799e5d1cedb13151e6bde8d624731453ff6e57975bcded0c8b80400c3dc1c405221d2bdf6110d9ca0e391352565b25e93e5d2cf06d4e074fa60e11a70a8e99934251eaff654b077a6e88cbcaefd7aef46f3d391aa15d5c07ec2a5ff7f96e14686241b99b8eaaf627b178fa536feff3ce0e6671e85aaefd9dccb2dbb0bd966b10b3ef41b8437d894e9b8b5bf71bc5908fff0,0x174c8655585c64b55b2e1422f65fc7478c66e378fee6bf3bf23b59dbcbaab79a4956890de2bd6ee0443d310ad551881dbb0df9cf05e7124905db246fe10488e127c5bd913217fefe454f6bb4bac8da835d9c02e351ce58e7134d5c4d0fc90aa5f7443f70a01a7b7770e921e0cd1a5cbff5dabcc3e93e62aff4317f182748f24c0e3ee801a7dc0408bcb69a65ef95d09c440a1a4297fc13a51577eebe74837b75ec1963478a62e620e4d058947134fbcba5742f2b2db77db7386753c0d4f393c80572095e8ca395060b),
(0x12e93816074597578df2594a2955078f3eb77c77c58e863c424acd16844ac3fbff81f663f330833ffc4f1e2eb1e3108f85b4a2bf57ed3bb46507a01e31c4747ea52a984dd175eb6803e57f9152353469acc633f6d2d128371d8bc0f75b44a746279b355bd0da8dea5ac783a79a1f29473f5112b67dd71924e24f3451b51e4cad0f4b0cb3952a6bd9cedeed6c84bfb73c404a91d7c1de902a0974eaac99da48c34161a85837e77bbb292201ac9475d7783b01bde6da6d98bf6027b860aac23b5cc21c921a5f672d9a5851,0xbfebcf7e4be90d128cdb587f742d54e12cf83fba2c7befb0b6012b900540b75ac31b3cc1c36496b9ef6bcca006b16763da519e38d8076e004584e1d655f9acfc30b08f4df0f9cf81c807c4a4c2b45ba205c44cfcf4ca79ce29c0f8435546a472dd1e7c045eb9ae17189b9d98619b395446bac6b4288e4ee5cb38268dcea38829d115b80ecfe1e9b1006e4b0f0acfa5fd0819549c2eca4c1e45351c78f7b99efd1c33e7ce0b73ed90250a4166eb5c47aa920c0dbbcd72f18f416453c33d3e587f69d3cff9a4b608771f8,0xf13b44a4add57f561793d8a8907927cb6a40b27bdc1239eefc75be67dca2029bebcafea4a007dc25c81ae37ea9d7650a3f63f1611409ce3b9f9ccda35799062c4f981874d18e543731040ea8323ceecbc9221520de34ec439d84f3ca35b09474faa7337ed63723d5a81ef723025c8450f97a11e21f400b1bfe83048d544498c878419ab759ea6a4b2e96e0a8ccb8e782b348a275812802fab4e98b13dfe4244bce693610ac63d7091aafddfa8f88016830a45c9ca2c5fd2165617fa3c63d9817d7b2ca3a85087490081),
(0x4ba4e0581d165d5e37c96528a5541e3cfaddf1df163a18f1092b345a112b0feffe07d98fccc20cfff13c78bac78c423e16d28afd5fb4eed1941e8078c711d1fa94aa613745d7ada00f95fe4548d4d1a6b318cfdb4b44a0dc762f03dd6d129d189e6cd56f42a0dbdd2f541e093b5808cf23ac089b744a2fddf4bdf9b23f97ca9ee7d16981160cd228a7d98e0129ebe07629bb50fe81a2655d432f6b59390cb5a402a81687192cd8626d8cb8e92b06fb32f3b9501e6c49cb5787bf6aa4e4dea0b2e9040802941aff17479b,0x20ddd6c48f3a1d651d2bbd8b7bc33d65a58402ce87c5eb242d7845c82a4997fed5f995cade98f5f5425b837edeaed9ffdfaf3001b4e65558e43f09b8078ec5ccdae11a049d2ec1943da3b09706bff4ba84564aedf7470323a5a76f8bd8f47898988f3458ae3448cf9b09fd341b5b369d450a1b7d4b9e76b9d8460e9452268df1bd0c24bb6c54cff15c1dba3ae8ca8fde3c4343c82fa92a6237eba7a49b3cf1b7746b05473036fcb794645a3df20c8ebedf11a6855b7fb22458d1c9fe3c42a554bc655a289fecd84e1cbf,0x3e306b39b17a40609b176581c90cd603f3da84e31bf02297883d71c9cd6a045f5c76cfc0b75ff5f813072ecf07f4c1e90457142d23365046faaa56429035f3d017396523ae50a15b7ba1bf2a0f19336359880ca8e0af331f0c57a494d64ba444f5105254cf06d91f23fc535492b4fb1c6ceb67e3d2133270ed7272c26c6283875873d1599bd839ac006075b744facd3a9c95d59b2f16b7b336a0da42b440a207b4246e207b7ed854e570c10ba25bd6b300f5ac30a2d5f6247d441f9dc4f8beb4b2cc7481bca637c05814),
(0x1e79eb49fee918241def80ec2d00602bee698140c14d917754726d403721f149115520c1d36ce75c6ac647d7a2a3e78d96737419cb869b61756c7694835f8e198f12e0c693f4d468d51317faba16be0956d14a8fcd16516455c0c43b0cf89cac0733b965bfefe6f6526f21e5863323b54fb1233d73df833bfa3db076b095cb76cca6cfb9140ad238ac989e8dd0b0036f38dcbc43d740779b1de0e5b28ff03e62b7193174138f765bc3c54c4b09b3331294b2ac5695cc5d7bf2468a764e85b47d9332ecd958588fe368055d64c299,0xd34b94f787fd9917efbba19424dc6fb346d81bd37645e40283290a34573a12124ae09e3e86de728c0f433f4591d23cde93b01b7facde95ced424f068ee439748d74bb05a5f191f574dc7921fddf30f898ce90a036b97905c3e87750e65d1fdbfea46a9c724e700101933c1fcec1a07bc3644c5694520cb444a407f7100e2b5ee01c28162ffa775f41cbf686455f6619b226cc1fcfb2352bbccd5a4fea8fa2ee2606911b0dae0f080b287ad40326022b7d18ee822967939b8c409e24d4eaf7d59cfb6254f50eca7d3ac719618016,0x1d2fbdff5c19b85985bf6eaf2f4467969e2ee1bbb4f174b9852d5d862eb937022b2ef84a118e008f1dcdaab7b86a6bb78926ac73dd8b4a0cb9f914a29d1f8e7e1fab1cbe9007492f74a0859a7213a1e55340a3c8d0c7bc62273c2a00e4ad0edcad6c6573d4b744e0496477ef750ab8170eb68e006f87debb441a941d851707d4fd88add7d5895218ede42313e41f283e73849502f8f1e5f7bc1d75d31cfe152d32f44f0a5ba3b8af14450132282b60a17f6f2839fd2a3106318df7fc770724d70b96d057909895591e2f2bdb4412),
(0x648930ad9967f02324c094cb1a73bd40ebfb0ae21dac625e2613796655df787589ad528f65f4c1385e3b17fed805b15a92cfdc7f17e58b92ffdc4d2ceb60b8435079c67f131526b3d2e57c9a9ae005e5cee56a77600c1f7f7ce26754cc4a20d57dc2211827aae565f131f510eba3e2dc87ed52050e1c86c2912d0d279fe122af47f94c3fcaa38451ae27f4a6d4b396a216a45a662ee94a9678179c2e50e35617953efcddfb6c0eb5a00f312948feed5fe1e5f80b7e4ada14963f31e3a5584abea80fc1615968fd6668b664bdc3c1103,0x5c85878a1964793de5f327097f08048767a0b373760a25007ebcd764083a9d7780d2530e0a158dce13d6b653168beb341b7286d5a5dfb17a78c62041a107519145a37ef8b1c7b5109e7ad24c6a9b4b374ae1a4f3fd0beb4c177a06f6138be9521ddf0fd0718e8856c6039f6948b99932b409f64c6b9752ef7d40c7c60d0004a59a58612925cdee025c37ed553cd38f441b7386acc3370d5fd0c365139c2e75ec80550f50df9273ab4b02fcd41d8eaf19363b4edd29b908c0811a1767e0ed49e453ffdd00c6a493148bba67cdbc7879a,0x3c782c0fa7c1e8618f697cce546fc405e7507a42ed488c6e2ae34b3a9c79ac820fb28c692031808d0c6f783610fd9ad7ec94e62ea5610ca2f5e2a11e27dab0d2008066ca775e4608ccd739805b05c12f1e4cdc7ada931688f99192612cae96cc6e3d2c8f418c7528f980e73881ec617c9ff9171b46d4252e2f0844fe11d15aeea26b096cc88252674c2aa6959ff2130f8e6a74620af974c247b0f85162d0d8db9967baf59b919c8cd781c0255799e09889242cda189b6477c14f074d5d6b6becdfc06857a0d6cb8b8f9cf13e7e7d627),
(0x12802ef13226dc74b7976061901224679e6ce674b42de4ea0b49bd6b10f56b8ec121e11d5b67163e7b7727de6988ac2f06dc38377349c1bb410d6e43b0208068832328c30a66f86b3f6332fa03581195d61ebfa38fb0bb1bd9df39bbdec7f422c970654f0decb6cecef80f74ea9f4f1b7d9ba2755e34df1797cb42220d6bc5630acb0c98267afc719d901b4f4f0878b81e101d6d1a2a28f451cbb95f52a387123b2837c0a4a38276b21ef8550dcb4951727490672b89bf78b94ab2e036c22e167cb086e978c2acf8587a8d5b128c9a182031,0x7cc8ac0af759ee1cc63484c3b1972879f870790340c142723887f3299c0ba4cef9596920ffa5849d4432f49924945cc73c9fed468b41e4d82ee7ada825935661326a68c800ffa93889c8afa4ea56315ce48ca14d034414914ab13d0a4566ec9d5fb12e54d29f6911920e174747c89d23f2200f4edfe9ed4878d7abf95121083dabeff1a97ceac03774f25acf22e3df8d0a4d6ab6f9419340431b9f966124463892b1aee396d4cc491d91475f3c779677bba845d0de703a363a3bd9fa6baabb6fb61675d86f197ad473d398e40dc25bca3e2,0x455e033d7a7c8878b6ad334b84a3ac725344d4f84235f79352f48c666b5e9b40c29b59c7e0b6d8242a7700978c010a3ddf57108f2ae76f5bb607712919349894e2139ff19e0ada1f417f7d8a2615d5e0e751ba2e7647b3febf9fb0934074bfdf6451ba5e364bd7d5a0ea3267cf8411aea2021cef9d6fb83bb55edfb76c4958f1ffc6d48e03de9d5c1dba06b90bfcd79c0172eac47adc7b41f369012c01801758fe5395e14cbc03b9be3177d8ae5d2f97d9b7f53dac24677160356a44872b6c58800e31d6ef1f526809ec3e3ff873662d9a3),
(0xf034560788f5fb15871d41581828b1b0b5a950f5db7ca5ad08b0910be89c490dfc81993411b7ece45a93aac47a1e55f49b3db9c71ae30706c9aaa387e8723550c56197e4460f6651ce90b9837901dedbdb456917d17ff933864f2c5d0c797fb244723ee5359842feef920197e24402011c6cd0867954381132b7e7ea203dbabcc25ba8f912b7409433298198193452778112b0d7b852e7e4f3acefbc043908f88d503aa9cbc8f1731b6da7c4eef3c56f46e70ab6c9cfe33a1444ab54286db85545530d0e439b3827a066ef43c0a039ff7e2c8903762dd,0x3b82a1b14a29ec0bd2834986d700bf7b6135dc404bf586d17ac90a3deb910556e0255ca40ab983fddd491e5d0bddc534b5a7027d92f9903ee3248cce0602ae10742ae2cd9c13cf46b94ecd9f0213779d4dd58889a2e7ad5615af670cd0bb3eb3a325b5fcb58d1c731c0d75aa2c10e2aa6d0d8611491080d05af5f2ddc4c59a0005b0e2ebc8116399186e4d4b5fd27e2788067b5a88ce1011d7167b0e6d9f131f1675d0126c1b10785a74bdcc13ddcd366a4b036add18324a3dd3a0c471b4befc443a18a70cb15358804995e7bb3df534d50d825d7227,0x96e55cae3f2e18b59c30059f74b29e02d83550a7e2e45a62950bccc8a826a7ca1a0d42e3b4b0e9dd13e77d9bc9d1aeb45486a7fcfeac6a9e6915fc688eb03edd72ddc01036fe46a7b7e730888052d97ad233223555126bf0d70460f61501a6a7da2261b922abd2dbf4964137ff01d0adbd6baa7673df4666448cd003790716c25e1acfc5f301458bc6b594876416aeabc68d37ab3b3ac57020728d59a625b241dfc87bb5edafaf3aa7d9bb9760726bd216145a18bf1daed914f93a2d3bf1ff6b1f14ad1e38091527c5786688b2715f7e634bb2266337c),
(0x1d16566ae995c9679b5c8ae9aaeced8465ff80cdc594180ff40d6190712aecd8b193b18d4e2545afa6f7e1adcac9ac689ecc797f1c417dd9d26ba9cd7525d474c7e6d164a47bdd63e8038676eba739fc9f8d67b9e25e7f2d3d43965f4482b6769649d59dc17d701cdf02ae340bf090e257d7a1a544ff0984f468afc0e7620be47498dbdf252eab25004fd668e189018ee728a575aa76142375840dc213689f63133e22456e755688ee9b5da4be962814f1e286468499244c46aa402aeb9dfa856d189e2fd31e666b09d4f1001110330f42a7c6d6919ac07,0xb998be30b9c7295edd784c9e8d7a31e4d32076594b1198a3be605c84d1e21d17a858a02912daedeba4cd038248e48c7fa8d31a0ddeab6019b93a5b1ab83f32f2ab8af8c31f507f82f11db4dd86084d249bf8678db7b0d57eb6980727508ab1005c876696daf233c44deebf9ca3508e03382efa2be2cb57dc955e8f03d5ce1185ce8037cf8e3c553182681f327cce7d913b9a4c15fc384e60ce72ae04242f3c8a9213bf1ad9f7a6123accd72151c6b3edf9ccdf860b34a4c932ba858aa8ff8551851141796ecafbe75cb9777ca1b4acf4773c7b2964c66f,0x2537f1a5ac680266af04e9c2dd46ce62f001a5cc43d3116af6e268c97802039d4a5c49723d611f34382cd4b5ff59ed55e51e928013b21b1f9e3d440cb90528f456b5982ffca86118a5fbb37f737834a069dcd85621c892d4411a6493953aa25a0ddf75bcb5e314ad8b39d66dd5d604a87b14fb925f0235d67b6eb41bf7a9b86d3256c08543e652913f956b18b1c175c98625ce7771bd639e7fe538dc9f98df623ac3c3c1db0aeb4aa60d3e4b6e510d57866a64f2a0b3196aebffd16025a38b8175a33fe4619049a49db1ec5c79f98ddd8474123c90474a),
(0xa34d56dce8db8007a689e9f0182d7bc135a05704a73ef4670d3f419a8cf3ffeed8d4fd232f9d55b39429262bcc07f4db28a33a7dcbad3056f6a65341f060c98e3dc42cdd1b895a14c7acce213c56238737ae21daa66a3ad6f68477ac4476ea35a6147fdc45c1cd7d4bb8994e2a10c5a59bb78b9c1c28753d68c5f1726bfe35c4c6aca227ee9f0a59663ff5f1a3a650613d7e9811173b1c0d97e092c96549a07fc050e29e254b9eef2adb3c27babf85b50139d96ecd2e9000aeb77050de50dbfa962f1ffa786ef809b290d3472c1779e4b84c3d140c9e91d60d4f,0x16e4560344674750d70e78df5d5557ab60c6b089534960de01c1b94952b7d9a0977317238b0857a56820b9a7f676a0229bb9dc28e60a5246cf72253a7034722c7318ca5f70cde06dd082129ca5175fc0f939923cbd5f1dda046014f9807e0157d51968edbaffcc3ba7c185a6b335bfd234986fcfcd0f26cc9ff19b5535b6b39df5f22445da2165d7e0ba22aa981845f508893a025e7dca43bdb58757bbc64395b4570bc291dba8a0c0f356e89ce7fdc35aca787ef8c664337440fa731c5a3631491bffb6bbc11efca2407f0774a1ec1ecbd55df5b8de6e66dbdf,0x8071534fe024d1341e7ce74cb897b4e64a80637c5bbfaa05bc8a1d411e7f0e50515c423af016d61fd40e82be53bef102b74f9c29507624f13814e1e048adbcc3c322e45511b863c60cff8886b84336bd061c890c0e095f009571bc3bedd593293becbf3a57fbf1356938d4c7b060fd384eeaad8cdf73a2c7d80f8318df658f40a869ad672e82a463577d9e952618298fec0fd9c3a2e05758a0d945091574a685808384a6256ebb9e8afc74ff743098547b4df06eabcfc8b777a073f7a3e4939e422d12eaba01d3081810e4fad7d9ba7a8e0d89f9c0c25d66b92f),
(0xee3045e67a26ea5b88ad8fe6996fd54db54d14743245dfc0500f27dae1bfc367fb259711628ad2d8cc264de4291a09e8e9e3a6c82c0425ae13c56497811157f3f780c334e792445327a6c16ef38e9ed5915b7cf27833193efab4024254a357484cb3cde78381f74e15222a218574ba211030f4b90538b7a8378aac58045efcf5a50f29c6c5ac588329bd841850adc0a425ea7a05dd94de21a321293aea831831833054e6a94cfba36fca710619f95ec0783f6f7021b99961f9c6df7df9f52621765bc8c8bc54775952e4273126c18d1ab4eb1dcdc8deba63489207ee9,0xc24a44493c32dce88bc764903ce1ab7872e44e5b0540515cef97151f9e01e76e13fa3d32472d29b9d61409f159617c85b8f8d4edb959c5b52416d35ee83ad62e0b5943dbe1f607ddfebeed2ad4e3edf9492eadb3ae9bdfdeb1114ffc1f7487c287f2c153942c77750f3bb6dc8da239a70a407c5ca3099e7c5e8d882419f824877bef0c095716b9ef801ae3052d11de9c8a20b09a75215844f31f2987878c883c343b67b7d09bb944eef5b8310bc545545792c6429dd621ed546b9c2b87f88491dae7598c2a93b55923757efe7c22062ee1713d38edc8230e7bde741cb,0x25170a89b0fc76009d5fb9cd96a1fd85e3826e9b1e58ab61a0ccd256aaca29f916ad8de6dd3f8c00e0cd3ea722b6daee060a90ce50df1bad8bd21a038be628cfc5a2560bad392ae9c825dc1afbfb17a2b19f351568ca5f433e360f7685c28f2e5e97a1f2c10b0614f12ef6d1e3fadb5af88b45897a4b2712e38d85baa8240da6e9062245538e0af4c6fe37ff24ab92e2a51c554079bf5455cafbff5b36edce45875461a7e566b14533796e6b9589eaeb77ca2857dff1700ead46b5b8e5cb5d0f11f266f973d0cd962ef112614b2ca67e34f9c0dd193fa0e0ea84b5c22),
(0x1a0d47a5355c41a202f2fbbd38c83b547fd46e3cb57fa47908c1a85bf0b0f95f5f781c85e6c72f0fb6543084f47ed9157994e63de4d0741f0a299700921de59eaf121559c953ff7918563d2822a3995f5be601aa852596c2e36bb03f4141dd8be863aa855262370c8a4fbc9baa98c2e3da637c2a46350808cb51492b2bb20c348eb30cf23c27abb87b72303e904c08afc8745b04c1125c684a4835396d3df47dcd837bc859e4829f3d902a43f8d2e0fd39499f7499634c88694eadb55e01d4237e54081f557c17f913ddfccd67cf5976b815fffd36301d4922b273a10f1,0x2ebfd1cc3a36e7ca87e516d2503783d535bfe68cefd63ed08a5fcd9f2d92b9cc4c1461b3a1277ab8b57316d0072c683448fa565c087a4f055832eb5b7f4b1b13a929108e7d07d146314ba6cd50b0bc0bfe75816eb243743d7e1e3a068dae1d1f5678321413f35548e2f09f3a8ee463d94ec2e602e46573a9253c375c3cabdfbdf798048f71cab8245f04fd81ab88635055cb2a6a07d7f83e40cc2d3a35bb08fce46d86c34f7a0bb979050ded12d9eade6f3a74c6679ec2836a4857b13dccd336ae92868be00bfa130ec0cb4844cfff55dee9ec2dfde55b1875884a6bbb,0x10c355a892952ad7fd46136be534b0708e43a6f35b5d94e5e0bbb0c4f05bfa27db2b2d250fd6f7c70530cf59091fe2611814730618503ba8334d99fb62a2803481f5eef9012c1b3288e65e586f62fd71dac3bf8879f0dbc837847c7c88b7523dbfb0597e4157fdac388a600519907b6a6fdb7a42329c404fab4b056361910ced008f1e259ab532dd1ac750e5a53a2d12cebadf98b6cd36f40d099f0a4a43c09f038841e8f2e06cdcba87519384a56c6f4ba0b4a4ee22286ca4194ffcb89059d015a856935738cbf2add9468e17a3ab26ca018b5aa1737d130aeb96816b0),
(0x18571c6a42e45886e060019ad2ae451d1f10b308decdc034705231b69ad733d42732180bab6d44d85ec04567274fe7ddb23491b3afb1115efc5a5a9fa9b45867bfb6ede44fc3a7843550ba3268a98068b5dc0b9a5f774e1cc8734df6605dfc10025486ba412828c94a9536a2232deab52dc1182a9d44de4a31b1d455047dc6a39d5a2493dedc607803b79d1dbbed758e81412380cda71bc9cf91c521c5c9032aee8a44f99038c979b0f576c77cf8e730137e72889f17b9cf1d8146ce10aed6c857dc429b7fc0f4a6aada040ecf78c1f4cc1bfa311066e588345ff4c258fa2b8f,0xe33b648c0b0f3d7248464f97009e050fce68c21cae081e78704ca4e3d2807b57b7b8187b9461238ce8906ea237a56a3ac2f5dda9ea61c29c521c07a2f2042cb370c19143b1f273276ed8d9551a0455fa3b61cbbfdd04e71612eb204312ed67743c07e3c33552f5695c9e1233b47f74cfabbf211429e9e7acb371ad0d9cc1b0f5afe898503648a0e53b922811f4db9c4bff83f6c460933ea3aac94c402bbac58d0b02225887d9c6f8c4e11be840cbbbc1a7cd700b8d9cb68433c00b38ec0cb27d52eca6d549794f06a7fb2b544bddc0e5b4890b399e215d6187dab8dc7431648,0xb8d23c4897e6eb7064122d459cc58bdae3b999a415679c384a3de0354bdd5d213b6e3e951b114b34923a0501dc27a6e463f7d3033a406be0b5b8e0943dde6411658cddb7ffeed2e842d995e88cd32e5e29d9f7030407dfba6d3455e910ca0a5b07ad5b0d1a8ee293c8c436250a796751a2f406c36354fd89d735a32a722cf2f7b45d199be823f5f6b30f214a1571e4edaa66c83e541fba621721c17b375e4684f5523dc9ab8f453c5fe9fcc581f21d8c3a0f5a0d213c927a1fbf7ba83e2ff2ed7ab13331492b41be0a28ac0c2d0750533bd13171d66429e748d0163cbd52340),
(0x500a6cd3ba29ced0bf541526f3efcc0c2c48b50d1a534d9d309f79b43f9bce5214482dac57df9915174c79f99ef9363339e3f86486ade0647f0ccae3eb59a97a632276b6f9001f1bb4268fda85c5ebdfd48f3233cb105de08c75930e4092ef4350f99eedf9052467357f3ea11a791d417c1bdf720fe8fe81a8c043173c512e99abd5f4d3b9201db8f0abd33e15ba9a523f93a576818b532a878671535bbfab471e647b2ca0ff4544358034776bb5d92bde9b03bab7a6dbc10913462ec4805aebdda71f4910fc3f1e5b024990fd613a90d725d42c31bff4060f9e4610b11bfee2e367,0x1a1b219f5a665706f07ab092b851717334d36285e19cf776be6013655a5c8d87646aeda5de38ba36740e2e4fe3853324934c6e3f3031ab340c863c7cec94d3a7311d0d03f675229a3c62ac24a92fc54df188e48e05bc81ef19de9504134cd4d71a61e3d0509e40200c586419263163fa41933a8ea13e870fa28d892ded453d8db4b6c963c9676eafd30ea011aab01bc2ccd5cfdc60c2d662377d4aedba681ecd5a1115a78ef11ccbc83a726edf242e45b6600cacd91f1a78f78b51c2ce9ecd037dc79d4cc8db3bad87be8211819bd79c5acfcd693e058b1e8ccbb7a7c002f2e777e1,0x45e0d50b326e337e01168b76a9821bcedcaee406c1d2fc925097a46445362c5dd9438704c180f8786f6cbc0167c1e63d029f4d11bd2788f88bf9072219bcfa4b758a5ff9ff9fc7871913055d903f2873c37d81ee95179a88adc25163292585f8e07738fdbc87db57570abcbef4be72c8113dab8f9871974cc87a11530df7e6b5db97f1867282f70f5c3f0f5e6b623b50340baffc2600fa73778c577ae5a327cc55e2c5869bb44bf3dcb0d9fb5f65ef80c45b8ed9b1c83318e095f0237ce37b89ea3c2611833ec318eae7673d5786321e8d93a92f60c94394decfb37573393f0686c1),
(0x9103a32d0fcd3f3947ed03de1aa721a4acc996284ae11f00b1524c159133196d9896faea81066560f317fe8498fbf1ae526c4c4ec76df6ccd7d73c24636acffcc85d4b3d6c623362cd689f2fd96efc120bb8f151048363a13716fc59aee1e258b1a4976a9fef44f1a4144028642de6294140a23824dbf47cb9187a1def981f36e31311c21f7124a7e1dd42cd1a87a681fe953f1bce2429617086982a13f4e7bb953aa6b50cba7118b59250b9e8bbcaff32bacdc15501afe7687a9b6e6598f63ddda6303aa77dff6f3c571ba9489736ec63b266ef487850f92906eb7b2ec4b73ad324e769a4df,0x35797b9f6ae29d050d2440c800517165ca7465f12733544e221afbb0c32392ba1629d4b280680cb744214b942ca6e1b4ad3b3a39b812677fd8d5e8f40563d352afba77b5d6cc079b6d694660394f0725add464d09aac8e8cf17df967dfecb2d551873987b6d3666b31b1e465f72b26a9eb1400b68cdb5eb23a3065072c7400cd41b8ecdf7c2f6f63edab43cadbe798c2db6a8d83422f6844f3d95d6a944efd7bdbd9f1322bb71de1ff4fe8ac25b78a6ed73e896484bd0a9e91de4f126a29000ea90acec9ffec435b4d20243ce3a34f6079a69e80a269b9905f7d8a17d062ec5b87dcedf127f5,0x8b569a85be3e067dc74e88c8d741a8c247377147a131758ab04534776e6a01a5822bb3f92db148b54d0c910da25698d44aec02c6b67db6bf2dc731c79eb17774149fb8592bdc6f421e33c0a2b8f2975df837d42001fb6995c463ec4848b5503150439918b83da939588a28738e230cf5c3736acfb10d08052684ce9b176a7f289d60569e5ec09403ab5b3eb81307c0e32b8a4946462d3740672422ba3b4e42d963b35f46907caafcd7b47db34f003282d589d9a451ad11cc5a683921c2b7abe0e8eba32b7dd1862be019ecb2183dd87c39b6dee6c76a2b958a24bad4d9bdaa45c86f633c6c22),
(0xb16c094683d347985f05f5b95f6ff7636ffeeb1cf00d0a6462f306626b141ade5caec8a1a538094cebab9d3fcf044fa31d8bcc246a7383f2831bafef2d3a90d3f04c54abf878ed8aa3fc3eb314f08f9b3c23980ef59b9887205cb962e1bd11642fe7b5d94e0947c3fc955eb6eb014016fd7bc9f7425cb85861bf191ddabc637a9aecab034dd2cb5007cf5921e04186527ff1bdf5fb7dc1b5ac1123ab26e57f0cceb0db02017abf09acc1aa78a569948029f470626a6b7a56b5a774c9b7d41aec36fe6f7b78f48f67c0ed1f78810db1983bc95c742a24feb8f229cd460079aff8b2ab8cf2c2a620c1,0x24ce4fba901861e17fdcc29121cf9172f1ac1d625e6a502df5ea03342fcb28b535747c0fbef6da4754cf15530692200b3a2cfe726c2761a610da7a9a682ebecfda4ad5b1ad23325d584b0062ffa76fa61bfdb7e0ece03856343a047549d203d0b81b94a56940b503ff4448c4247fd3e1c7690e0306c9de0a0048851080d68dc2cd1443f7db56ce5d57537cbbcf39634b7c53089b3a562b04532107648fa84865a56b17533723d4f8c41a66537c1351b64fd6565449132d98f271bc8f7a8553548bf1f86613721d8082c537e083fcc520d31690eec800a3b37e230521ea9387a29e5e3eb74c208073,0x790d4333aeeb702b72e9ed2516fbf4afa6133403fb37dbb0cadbe84365b4ca40fbc76b23089fb00e51f976a0713beb9b1b2e92155af8eae99fbc519b9bf744276fd7d62589f45e114d7fcbd2bdf22479639f484ce8d6afec6f3f55ec136069b3e94d3fc5823f3c8d14e3801a1e11e93c6b80c1173180783f321e1c97901810028cb42b3543d215462f9322a283c1368ff08bde24a3da1a5b81b60d08a19dd7c841cf9d556995098b30122b15e000e0530ca5cd3f4b85f753ebbd4c0c229137980f6dcd5950f5fe343dbe3c332648e9479c3a3215ed499396ca39892dd4c00f1ef20a5da1e4579e73),
(0xc4d3da4a3a3e636d096a9c99a5e03672503eccd41a4e77875dc59b152eca4dceaed1e693534a2a5155726272c9a8c858f4c71678661826610972b72d562cf8ab1e94adeec7a62785cdebd58eab3adf5036b77cb098789d35e7e6dda9b26dbf4b25250dbd12924b9d6c35b512ecb563198135540e31e56a799cc59195ff3a61c8578ae0973418a2f69cf7f5e3572efeaa031c528ca215e1aef608c3071e908e3f3eb86acba911086d8419a8fd904cd6c11f7b2eb9367585eb90711ac6e25e57e1c58ed6b1166c49f0fd64f7b5570aa259d106ba78fe4d48d2ed2a0303ae3a2d0279bc42506b3f1c2263,0x69395217cce427e94808837c1de2349bd08a10a3a6c239d5d343f9502174cd2876974978869088fa6247eae286cfb68b176d1c4ea1fbce80ebbdd7b0c924ef968f41cc5d35a418389e1ba41a3aee5ba13c4e95405a63ce7a75ff85e8960a08fe1d886439632996ce599abe00d2de5f6ed6600d3ced4de79f8c54dbfa7147146313137ef091809dc2d163c116827a889e642acb297768383aa1086d1eefcc89c453b5d44816db06dd0fe6422ff5351fcadab542af5ddda7d23d6000df1456c84cc646f98afb384e1ae632eb8ed67584ecdd24cd9ceea295e22f5ffb90f5786a1d48542927410f7dd7ea,0xbf7fa2dec158e938fb22a24202098b5f683d15234abe2ddb16eac5700fe82788d2220ac41fe2b073dbff1126f3884dfa3c0d36dc334c08c0a17617b675b11feccd148e09858c0bc15c5411da86d212d92ff9cfb8641437e8dd7bd4202091a4f50bfc60493346ca4dad42c2953352b31ce76f889cffadc7c87fd64e7a982dc944bb1b5492a10a18b33069b385e6071dc140ec8f769f7bff1dafbcc053e24dce7d8c76b1fb16fdda3af661ff3a93394063156315fe9b8644c6e0d35750d613b4d7f3cae0669b7dc653cdff0b1b9a27933db331923788c7883832a987ffa2eaa8aebf8ea2cc6db8cca8d2),
(0x18694652b4b93cd4c5eaf8ec0e528ec0ad73c9e74e433b5309e141fbe08d9726622e8858c59472bf9658efb5bc82aed9085bb1096ea97ec288ebfa37df7013d7390af0925d42db66d849ffbc71bc8d3232c941b6e6e8f57f6f82e1fdcbe11c7991db5874330da4e0c62ba93518db7f0a69c65d2cc2a5cec990c4a6958c0d2bf269f18b58a7580f2401b037cd1c14803a5f78242a8682c5dd466d7d85a75547c276976c7d82ebfbefe243fc9f42ca00581f4a7c704b22716b7b1e6e1d2d81cee15829dd134b0d122192c3f85982b07e2d7556063de3b82b5019e6715c920e7b08d3314749b33e19c59865b,0x0,0xde46357931b608eea4cfd3f2df319d39a112f5996af31edfbc7d2378dd2e12a04a62551a8748bff79448805b0af5063bd6c29ef4e93a5dfa1ddc16806d954bea385c4e97d29c2e706c385f0179fc59fcc91f21a90a39a73bd9a6169476313da7eabdfcc188146c5b00124c5e06b6f9b6482e7046071e4c56175248dfec510ea2e57b70d86e0e598b67cd86ba42ecd5e247f696f485c33243eca153902ef8727032cb281faf27a26237a8bca995e5ea69cf68e080d91506d828fa6ff031748d300e5a7fd1ec899f53cbc7242db63f186d19d2263488827ea4d0f4202fae675f21d9f4f6c63c2b11e89f93),
(0x36669b374fbece102b1023ba0deafb20628a8971f7e8d3b48d847d8bcfeb895709ccb2d9d44f51b7f48d323280993aa6a9205607851cb8fc8621e11d836f4437209ee11e2cd57df0b100e8697376b0a85e2d80f2199627187e012ca016d929f4eb8b509ef3c5e7eee9a04c94d3e5269cb4b88ea43fc596a8e08e2612d020e505ce49a7178455cd2df1debe15b7582f765d03b88980050ff223af3465f1036018105db166d2ad315e77d4f1c6eafb904efbc324851380afc48a3315324df709a0884b3b5c72c80efaad552a3c378074c4c71d3606c4870fb02da09c3d6e2871178ca0895c672eeeab0ec964b3,0x24073ce43abcf4d0fbc5d3ed56cf928f28239bf421650e4c0801091b33c33dfa66454e841ca34d467c4d8445706c1322754589a4cd2c1af1fcd2f91d2c31c9f2f21b2043c22258df026a6f0a22d7cb910135c76536b479e10162dfd8fe7954e9da7b2f505f74bbc4a4f151f5d837c39ab037fe83ef592853060d81596aeaa9de513b88cfdf1d991062a11805e0e2070e089d824d4d952ce0ec156722787aa6c9cf9d75bd37425efbdd2950df039bb37c9290968ec85842d4d929584e3ac9494193faf6712c160bcf56bfff62d279422394493387f06238c038d75a2b2e271e62512b4e1068dabe98840e2117,0x13c535e30a82b210b36b65f9e39ce6dbcaa9385ea231b6da3f31fc3dabb3b5f0287dcf0fe2eba61ca9a75c3a2b7df1b94d79cae799ce821eb96cdcd81b796b52a70b99615fdca6da4fced5d418d7cff212495a8089a92e83d4b50377204fc9520a609d422be8797e779717abe828b661454d50e81428cb35e6003fb7deafcf5ddbccb237b610fd85b966b1d6b38011b5c8a843bdb61becd05a658840b56234686a05e7066e92b96200bc014a1e487a22cf37932eee38f19ca33a4372720799d3370b6c7058a8dcec7528275be0079bfbd0179859b639540e431629003d06d3c5d3d138b69b6f7cae4f3bc65),
(0x107edcd0a58e3b3ba70ec4d54a786065b1e141ed2ecbf9319f694c9184ebcb850458b1bb4d008d2767875058903e7668c9086e1607bcd597922c05e292fa9d0f37442d02c6583c501babe678f9a2dd510d8e8c396902279acd351b280aed9958e3ec1e5232aae273d1973b38a0c05bd5444c76408dd6499b7375876ebcb1fb7c3ee8151b8e8a3b0f709410a96e7684541fdef17e507a4519c622e087eecfdb943d095ccec910ff5bf1d0707523fb8d3848a068ce514878a8d41916ea70c018067e898e4b2b55a994e37976343c529fd46595f6cf2e96faf033f1e612d5226d016b695931dc1fb8b08e87d637f0d,0x9797a3b0c2aeb1a039b703e9051e677d9fd1e4a6d04e2fc31d27c05db5db44e127ad0e69fae6b1532a9223fe355a8e57604f3d84c0d9d6b850ec567f866c62022c9951ebcf94ed749855bbb8d2fcaa4dbf4c15c9c8093b3e61d6a32e50cd8366f5701ea46f4dd33041f0047654ab65d13bde6a73d3ccec67766cdf9581a3a289c3c30197321fd179c3258343a5cfc6e2becd79e4d447485a1323dd7b207c43fa7e79f2b4098291b5a3c8b706c274e60c4b10e2406c59cb59fcd9dc7ae19794c840ed7a6bc04a9ac7e88c4a45a08f9c1fef2fcc1a7d042e392d871f6e0978913de41f08bd59c211823a0c80bbb9,0xfbabb772f95ac579f9177c89a0db90f6fffbcfe2f711086a66db2c202fb68d75933b1802c0dc0aab0ee5274daa1e10ddd50002226f87025b68d58a7a0c0b43044bafe050551d904ea420ec4aecb9c59cf4b3619788fe2837e91297e3690d529982f75c0e3750046cad52299ee0bb29470562acce26c45c9272670014cf99664cf91efd3329d6502635362761adec1701637d034a239dde8fc2fe636cf28f4b23b4262724e0b0a35d9ba1c8264597d20a3d993e71771975a8bee5ee54cb7678dfb489f98e5ddcfb8ea1c2c2a592fa0653cb01b0d274e4cf496cfc6e927b2fac0fb3c98a1dfb9659d9f0a7745a57),
(0x5b2c0d99bc6985668e30e2ed17a0205b530d918f5afc2409c2a1d0d0f377f957ebabf025c772a22ae077a595df0f1c18dbcf75e407383551c4490d6ef078e4800f67f1ff2c1fc32a8b5134d07751a7d7723bf50b776186c1db5e1b5e6b9685e58b8e14fe3446f9aa3f562bb3d68bee115783d43e7f7177cc4c38484e514eeed451496dd23074230deb272391431c4ceb89b032e2a5703350c5678224adf7cd93ea2dff9bf6348f0240fac21c4882a410fe1d29b8ba9e3cfa1bba72167812f3b00f75c8ca754b2f24f07529a0ef2c3334641b2327b6e515723e9f97b38e34755d2439553e0e09008da0674f9606a8d03,0xa0a90ea5b12d65b90635af1fc39875e547f7814c6ae1a3fd2e3cbee507f281d99528b55345720dc6a39ae13b7db294b58d9897f0d92109aa44c6ba83237d6cb4351f5ab2e5581068014849b86b1fe279a44724c390af7b68e216627c55ce0af38e30fdbba2e93ccdd2f2bf0eb46450da1c110360d3c34fe8e880cfba9a5819c2cc1ce4f1c931a19f78c36a70429523aec2c68d6be4509ff4bc696b1595990b466249fd318e46347e07a73a9e66e13e6a240505b194a27f7e70955163d1f2b5de42a3a9cfa3a74a8a2b63567aecfed638f4c3c2fba581437a92b7f190c2abf5a969991d5644e05e786db7c7d1aa132b,0x4f8cd83dd105d66d5a93069da3349eb2175bacdd0427c0136b5b7973119fe7510eb449043f5523f23138abcdffc062fa84e0a5acaef7570c78dc68b10c8b0d3b09aeee2962f0ed23e3f594886ba41524c5c0f82a67a1261c63a1e8e3b3fff5a0a593972531eaeaaab95589175a7900492231812297234be47286c134819af5ece5219b8ddd0bafc60db4b4234f0ea6d2914d42093f29fe631a6f54a1bbe01f2adcd095af4098d793e2689210ec9fed395ffd8057cb08bd3120a5a0fa8c0aca7b0448732a0716aa98ee16b074b7d4a0356eb7b4bcb43304282a1f86d8f1d1ec7d749e35bc2e3c5af99833f7ecce92651),
(0xc95c2846f36987674656c13a45b8c6a1b123f8f5099a8ae92de84f0d527b869a25659f44bd55bd5bc3a0d0f549bce36dc031694dd370f77769779c2dd7c5a187607219ac823cee25858ce72a5b06e8094d539f6a5cd11902ac2907b680073f0b8cbe7b53ac951f6a8590699bc7f745e4714dc8b861ac39d53040b449f27858cd87fd5b77cde010a4a9e07b25d8f3984d0147e2ab21ac359f556e167e54d60f3ea7255e1f017ac743ee0b1a05c89a390ce3a7ef70bbbd2d2d1150a1483d2853ae3d16c65615061530da25da434ee05ff5a0c3e2be63a8a00301aefadf01ca8c2fd7451a3d5dbdfe6dbc6034ecff557000de99bf77f65,0x2da1cb8c9dce744062e2aa644df082b3f19d6556f701dbaa3f767d3676868c935a32afeb235c31e750d48e0c01b6acf9058177b3efd94aff17fc6340a7b0aaac6c914c4f163bc384df99f43753ea8d4eae5e54983c50f4ae83542e80892fbbc289f9133862342fa15afd38d5f7d8043e68642b48f8a5a24475eebd26e5ea233bb973b2effc356d76b510ae17ba87d25399592cb6aa541a2eecce0b5f1c423e560362c9bb86462455891569ac097b89f921e9aa067624535e4ea60832c6ad29396780bb40b80a0456fbfd5dc26318d07bfddce3d979e7b6667ebf505d16a635c4e02d5a1fd2b366269d057a79398ceb9b1fc62b814ec,0x9d437a72e2d8d720d48c8876c850546d8da3820934ced9a44699bf3eadd4870c0c33f63ff544c0144937de3ef0ed07db4a51c39217c3a6c122ae8f884c3d7ca559eacbb2bfc2e9113e9587421bf798e74ad38385bb54582b331143f8d8564a461f582fae9f107a685a9b9b851216a64cc6a1c52d303bfffe31c308d07a4ab6674e11c8f0714c47d68fcfac9c8acc6c0a7f80748ba708e7d5d983790bf6a3bc9deb47f742587f70a87e48ed9923f1bd9fc10c121d5dffb0051da3dcafed4fd2f6c5a439b145fcc4013f97c5575563bd08ebcb60bdc3f35f7c886ec388c56ca477dde523ff3c6e9df6dca658bbd9f9992cd6c7a6f597f),
(0x993b71667e1bbe5a4736e4eb282eaca7eb9d2fe3f85eead5923f58a85354a05e2d9565437f54cf2964ced103a92d0dd1f4d199f2897767518ef25589a2c314fbd514d42996dbfdf9edb149a9eb653173942832c020c1ded858a2f92e914d83a9fa0ab4399cc53af83fc3f55ddc1bdbdfe779014ecfd3dfc28bc83d2d5685bd0f350e8ec52fbd76241b3fcbbc0cf2fa66bd71d81532d2228b0e1961bf7a7df29b421bcc69859b8b0aa9af94d240e51ac45074c134033f12260de27ed414c815b1d02ed44ab878ae18169e4a73d6196ed51010b83fc7c56dec0a1a1f03e3d17ee6ec6d8d2a102e57c1523cd65df7d7c02397ad6ae40106509,0x2e9a60062d8f1d78fc1974a924cb494544bfeedb08d84af80d92e9c6459335ab6e034ac7b4f60af267a5e5a0d87d12d32af644480268850daaf6f443babe803f05c5bbe8760fb99a8990cc634ac7422e055f110c7d3f294264df3e7094a5860412e9f69cf9fb8dc7723a6cdeb0dc021ae203eeb5791d9b5826bd032420d66c877c8eb95a846d8834014605b55b291cd624ad8f1d06023920d8eb50845740a4fccf973e03881d6b1e459464813cb5a55b7420c629696d266257d237ad1cb9be69628dadadfd82b940e80d5622fa4ad77bf44c51228bdeb5db71cd3e5c96a6dc224c46891f796453b4adfbbbd27b81980faea87050d4da587,0x6b17b4b2478705f44a15278d2a9610321b28311ae94a184f55cd357db58ccdcef2f1bec1631cd39054297db65f589cf241dcb7edc62cc588d40b5881fc68113f647c60320fe84becfd9595cba0c53a033f73c06ce9a6460252fc53acbfa9c4247e2efadb81661bfcd220307ee62dd14bbf6332d4bcdad965590178f85f457b93fbedfd4a63901382139b8e2c2fa19d87fed3d7257091006876473a501938dd6dda6e4827edde2e3894bcdb0b195b57b1626f317c4aa65d41119a9a19ea8a1f0053b80b4e92201a2971ff622627ab4478092bd3d96aa0d937df24a1763311e8d527a737ca789761911070858df2d488b1db6544f983aa160),
(0x1fb5a6d0e5614d2d43a15d3e8a366feac5820affdc1568459cb0d73108477b9da2509db15bc2b0ae7228691978f71579d6336998e54c8ffe11032c1c0ad989968b74f28c313f4cf010cdd6a6a4e8227bf5d118915cd9404f837d7be78bda842d8d74a27dd1cd2a3c51dac076c4f9c8565834ec7688a55594819b48d78da205ac874bc94575c15aba9d2608e5282cd418008d29a227f25149273a7eb2f54772208881adf3be50303180fac66355028a888a0276d33a9e0af6527d28a7a9ad1c2ecc0ec79841aacbcb7058f620220f2abc199979f4d66bdcab52610d710fef6dc6331df912806a4bf5982b7f45f3e1fe2c4ac6845cd45ec34c97465f247,0x1e290904175ace7e00bd0b8183b2cbd9ce6b6bfb446d6488aa0fffdc6f85a46d6dcfc1e6121675bbb699bf5e76604c916254258e94d1ccecda86a06d6041e749635ea1b93828750a11f94e3514369dcc8dc7b8bc2b58a7274eb1b89dc1581caabd925c34d359d771bd45db21f25e2f13636a7373e9cdb570aef56dc103d04239f563d493291d5309c0d0a78fa430b7c48539c9f519abf9c139888fe7b5a45ab278df84e0394e9c0cdd295fffeebcf3748c6d4f3229130c05e7b8c93311a4eacdfe1be3f3855c5c8fb7cffcaef3d8c2bc0a19dade08c016ef9ecaa3a46e66138082681150c9678a3836a3330b834cbf9365600f97acbdbbf8d451d2aa2,0x1bc543c7ff189ac77e971645bafbe9ea1f46e0cd0cdbb8d61ad617e6172c547d279d9bee8c5b952b1349ecc4e3a9da08563a67d8460224fb0e0caa90fc30a8a2234be7aace5e2e947282b3cdf25b267a70b7afb50c1186ea6e61240047656260513c1d48ad236988f0e8257e2996201b227c7578fa953146ab0ab36dde18a6cf0f367985fa6005897b15ce7ebc1ca8ee0aace80a69687e5a37d8d2a84c7a6388260c16e31139ba7c49b843d8ba7ab3ed31619765c0abefeda270fed90f8099f2be397fb4a7df0667af51716cc7a7049e6a6df018791d4029ee71cf964e0542b65c33e2ac8f307d90087d0fb4adc9dd7b014a505019ab216605a6691ae),
(0x38f2e22c71ec191625a26002eb980951f9c15c07de17789c29abacee819e9c948c59c79e47a5ca701862d7047bd2e8803e0ca2b100a7c99bfabaac7c2f1b2f56984ac8d4484c82fdbb01695a4f84d967258fa8030a62ec05d85556b4ebf5ad8929fc550bd5468689e476dbab3421f197fe581114c04b9410f862d6b8f968a0f05a6d273631648182413ac12900f1647d563737490119ab5cd4172bfe7d5c44307ad53ba3aea0142abe49c7850921aedaa52e2cef3b53bd9e762fc158bedaa062288ef5b5e9b704c7e9f699e65dea98956f294a2afef5df827c7453483f8f7d9cdb2650313d78393ba96f25eeb4875b99c41942cc7237bae0efb1367aaf5af63c6a8a1e7,0x173f86255e603db52b70749d87aaeeacf9b2f713b2e85e85e8d946a16506e87f3e0c90ced7e1d04c8bdba3f473f86feb829cd91482e3889feabcf980ac12215d1ba74a0ce0e4c1e1c92a69269582d41abe3cfbbbe64a41df8d65b1b2ca7a6d21a0bc9213cb2808ff4c5846ee85535b08e89959c5e6dae1afc92d151e0c8eed5a323b3824c7a362c3c150778e5348a65837c1634aa8628e728f448f029ba918f90dd9b3044bce56310ba20eb9428d0854408e68458cc94edcf89409e8706fd34d2ba1a3e5f798a975d3bba5b1bf16ec52be9f1b8c8b4d660c8b0714229894b9cfac950e92f15c62c5a10aff9ed9891d4da1322c3f137e4613098b026725f6a0d1e02ee03,0x7c1497e92b75ecc8a71d161079c46173b26d0b3c560e7e145a9ed7edfa15c592c6f94ee60e8f98186dc10200510df1a1053c5d1488124a98c868113f475419e25d6c60072df170efc6cb22a77480126f8fad417c183b0403f0eb5c1030c92f69d0a65e5a4334411e0075b5b42d18fded078ebf7aa71626d7d0fc6999f2a24a093af87a9a6fb67e9394bfbf853cdfeb2d5f36297b9416c2531cb9ee95b2f2f16f3d78a553659e0695f0d06ce02d989b7c0ccf709ea088babaaf0954307bb193c130c73c73114cd783930a5c1659b001ee510658c2ca1255a22a2f1cece83cf808907ccedffc065ef56611babf2169624867a69c534d34f2d550d77fd4b17d6f3b09f323),
(0x153c828ed0ca5442b7c1a56c0436745ccb6740d82bdd86ea4517afb21e2cea9b0af8bc3b259d5e5dbbd8d26181eec197eb1b863289f8c954f213f84c7906c832ac240b9597acdc7042afdbf904debcd2e777a0ca1dbee0ccc512c4f1b350cd95ce31bd44b92c3ec9932d784ac61e9d352015b6ed72269a4c0ab951377cff35f897e1858117045cb039a5916126e9ff83dc9fa046199f8a7d45bc30b61820202cc4e88de3189d9744d7d0f92b5c5972e32b7f067b5776a7f32eadfc4ef269e757cc2f87e96e8201d6d859a34a23ceb2611189847a917ce78617771bcd95ebb891a2c0217431c673c3836b093161cb4139ef92f4ea7e3ae8ad3c4843239de7d0b20810ea8acc9636de42fd,0xb2d4b12c878963145d1453172993736bb32d9010f35d756eac89cb14f964e028a9c806990aae180b0917cd0cf219d1c3bccfec3cb27d8bf435b7a3346dae757bef7aa3bc2c3d2dc6ebf5ef2f1acbcb3fe9682ed20fcfc86a01f1865d0f604419eec4c9ff98e89ec6739786c12fd2873149d2f359deee9fdae061630bb93c0afff81a26d03a89926976b4dc4f8cd9b070903258d007b29ec89c5e7b18c959a288c998d4ee627954afa45f5efac319cc0ad940fee70276319c36c50509fb8fac52b8311655ce47e533025edb8ce64e34a7fd9398395ea66d2da133b679a81b67b7bcffdb6c726ccf5cf78c17f8b61b775f5c7632b7b8add5967c9c0d3bf8705661a6e7a6582ed67d4c2be,0xdfda8e5dd7f7eb09f3f0ff98c8fea9e5ccdddef6b362abef67a8e2611bb69ef26f9bd5d256398d554e665222f128fd8abb1c5ddaf853f52b81f70d5239a15c120718625cd0d96d57841631aaa3dc2b4fd2f3237a07e4f97ddadc1d217920b26db44cb05025c60d3f8b6671e53ec57b73d7a1ed80d8df90633943719b47f43cdf3277787deffd8950c165717f03d847b8ad914bbad7d0a69ee758a4537f8d44ab8ba735bf9d6ae07731c368dbdbd192b4dbcbba576d5eba24876e4a6cf4958c1d4d9bff4d43b582707943130f435be9e2e47f2a9d5a789c32ca3df842f8a66e6e816cf180d5500ab340ffaddc7d346712980432c172876fcfc906211034c8c56694e08d301df1a4ab71b),
(0x43282a9ec224d6163c3a50af6612745ab2fbb5ff9c37bbf6381eb78cb58ceaa7ece236c0cb2377bb4b59dacc7a749815fb6e3a913270d02eb0c946e5557a8278be7ebce2407695dac1e34111ac76a000b41b3e6929b0efc58df72aee979f37220cdf2b18a3d4fb4e537d7ab7f62630055046ab4b434c335118a9a9e60938d11cf3cd1dc00a5d56b14c21e3761674cacb2d9a63f7bf55197830f2e0c7b4c5d9ac58502453010d922013a58959d4c00f39b1ab580fe7a8c8f5283273a66050420585a9fd5bf87d37ebd244cc3421d9079271adcf8a2304520ca1543a0516a19f8a59693aca72854227a3ef98347b3df92e5760046e0dd4bebcbfaf196a6fbed74bd7a339bc3751e1fed009261,0x164207588f41db837f95541e9d27bbd93bcf7f7b34fd565070bc29f41c617cb603970131503156e70e6f00e041ef33d152e76ea9ded30021416c64b88a888c72d21acb7ff078be433dfe5af529cb68e90ee8a0cd16f970038e3b6c4377b336f8856a3b440c2b493b04d1acad926edde2f1aff3e64f1f852eb9cb368af601c15d4ac54b8d2fb5981c5cd49af0bac3999d276c068a143108b1b08f4d220af73d829739913fb24daad73c8ea1bdd3c0162be9302068b0b53b3db2355504d49d01f4e107b2274086db1d5aee8852b20030ebc5e3b65c5c429449fdeeeb93849261bcff8ad50013ba0511226a96f5ee7ed1107615bfb6a263c7ef71fbf5db9fb50536a20e70170e6a58dae19a5c1,0x1851674e68c32619b7864d1dd24c592bf70ddec9550fff66e9e0ec12fafd537023fd4dd253a063c5128699d19a62a39083fd53b3bd9f550e53f1d7cdf24e2dcd84214c7babce4b28f8bd22405accafb8d07a6b4dafe31a75eaf6c7ce5ea6ece9e908b78dbfe615b9b5be8919b588c6dc0e88e905076cb4d03dae3756a8c2d39fd1d4837c0255aa358903e987e2649d3c0dfc687624e96a5bac3530a4690e96f71f270e58d667310ced34aacd77bf29cd779eebd4a1c3072a4398eef281a18bec77912800d625e89bd73f9dc5325d9c460319febe1c8c77a71d0e86ab3995195b745bf65be84d79221be036eb4c8428cfe5947799dc39ec6b442c35f470ac5b09b744b0b00bfc07e85a62e56),
(0x10ca0aa7b08935858f0e942bd9849d16acbeed7fe70deefd8e07ade32d633aa9fb388db032c8ddeed2d676b31e9d26057edb8ea44c9c340bac3251b9555ea09e2f9faf38901da576b078d0446b1da8002d06cf9a4a6c3bf1637dcabba5e7cdc88337cac628f53ed394df5eadfd898c015411aad2d0d30cd4462a6a79824e34473cf347700297cbb0f9c0c4602fb7834254a6ea6052eecf12bac29eb4149ffe5c7706453a1c170087f04b30ce30f70b9b189dffc19cb5779f1f0990a884cba24d9927512a3e9d772527515dcea10e575b554ccb790342edab1fc8bba7b0c7fdef75a0c426273a4296074ae095f627badc1eccc7f02588b717ad4fca105b3f9197efe6a24a2dea7594109bd179,0xad9c58b2f50187e6a66c2f0ecc0c7e5a26f7e841c6a26375a18b915909e69cc6f2f3b995d9960461c2b76abfb849ba286a1574df4d50005c3e3071d48483ec002c63df6e29bf46da936e1ac042d251ca11d9540c026472287cf1904e5185e49cc4743fc213e7cd58ff6db047002ad95dc429271def628812dddba2c7cf1e898665265d0f607ffbb6a913baf79ec41e6605332e6bad6171f7c5b4aca83ee89ffb84a9e59b3b04be9854604d3d0893a497d115299dd72bab4eb511e5ba4ee5b99f4afd2a29917dc3b264ec5a5e74f4701875b4748383a9a8e53e006634eca010337c3ca4214bc199e3f0ee8f725e1b96763d765cb2fa5c6e2a1a047a318cdf77887d026f8646dc324e7b3049,0xc10fb326cdeb7bcf170d3620f92e87287aed9f4a2f660bf03103cf6c8614d1781f3c9435126722ec40bc3f26c16b5c2fdad0e6620586f035005a78c6bc4d69330f4bb2293c57b659b26c350bd2de2fb74c62df238a55204323d5f61b59bd55ce32ca8f290fb0c2ea51b7d4079cd6b5903fd853a593bd4426750e79067678cd9f19d1c7142f548663c48baa6b248725bb7cfd1541681092ae469a16e10328d2ad0bd9e91a03e8f40a8e9042cda209f4b3bcb462300384cbcded63f6a973aeca7976ce0808deaf29e17a391fdf7770cc4c651ff628eaa7b8660ee5d005c5aa9f7e907318633b4f7ae5c5ec3c257401650c43f9a241d4d6428b60be39d1da116eca7847aff6d663afde2fd28e5),
(0x1a638a338e1ac74c58a8747ef4735ed6c8dc17c44fba8fde8e7e3cad1141a64fb63d457e9cb064c8ed6a47c15cbb1527f50248c1286c6793454336a0cee91bb125df4b2ca5cf62e74f93622c3bc314c427c583ab94e002cef246523784ddd9db1c13a0224a962943d78f3e9cf5dfd25b0202c5587aeaaafb00f950cad4421a8e24d22a8d734955c9e8f13eec2a8761bbc725a97504b1b828d08cde66c9c491401269c78f0f03cf04346fa9ea0c6e6ec610ee96ecca3979d25fbce2e1ede385ca5d1bef86b9a06e56f0d36576528361285bfe9ecc00aaf58eda74ee03addafa30f3358de7be8f71074aef308efe56346a05ed261abf7c1c36db3731db8e7c5ab3de3accb069da7dde37b2694539bef7,0x16a5eedae4b8a3f0dbd8753dedfd23324b188160bcaa29fc9e9a13edb871618307d8ba153b7ddf77de3dd9de4edf762a1111d8be2d9092cb8163a8b8a86d607818c33935b60ceecde0e5dc749fc22235d5464c15b143331dda5f9fa7693d17c9a06db8601bee4b9d0475968b1c140449958f1951c6d4df6a770802cc3ff19ae00a1cc2fa7aa233e8108d1aa5056ea5769e1046d5d133caaefa9d34d8d05bce9003b4f6162ac8c3229adf21ada3521b6463f3b6d84e03a691c60af3be8fea14675bdb82ad99054d786ecf7d2e0b1937f35cd0b78956a85a4d3c945c9c66b81d2e19d7d728e9ce9af69d23e3a5be6c2c02c7f751a2485caff741b85f9d010513e66bb393d2c625bcdaf4f796a8bf3c4f,0x50daaf3c311d7afd5747f48c082a5429d5a8dba2f96b0fdb7bc6556e27219ff09ecc9fe53b0bb620bf77214ba0b5ec0646be8d70cb3178192efd4d5e86d70aad1a730afa3596e50e815b48a4b79d67ae20a226d4920e79fbcee9702617e42f95094b16561836e5941813bf5b13ba224db55e19088b574288e486a7892c125f15107dcbad9a16dd7d936f3d223f5d33f9b6e3909dfea587003a60e13eb05372b5f3f6c851e5a5d6f483903cbcf84c79c6b5839b1273fd0a18bc4d6312efda7e1044ac90bea2fb7101b8eb8d6998b9d3f818e5fad30b86b5dcc4d7d4b70080714c4e18cf64720f48a36226cf19aa2cdde7535a53e11d500036155e1ece56b4fe897986e8cc85086661843789c6c4da0),
(0x13387c036c849b51aa6dc388f7b1d7ed51552568ff6ac60332cd471ad0ec00ea0a3d90a091ec047e4453592c096accfbc7c06082ef0ef0581a056b3413151f8c62beacffc11140fdb049748d4b4aacf202be3f22d8809e9238f0e77397936d92744993fc6f5852527e585e9d8ef72e6cd735541270101ebb371a9643c79046fc817863c4ba6b185ee072a0d550a283a3fe718f6e889cc9e7ebd04bf4d391294646a7ca4779ad1b691ac95c7ee434039438e1920363121070049a392c2a4bcbc51845066cf4222c1fbb131dd1a8abd08fa604761fd1704082f1740dab34790056b826173b990a43fa3d00208ad5fb354b6cad36a6cd7c3a7edec623e93dcdc26610a6f8a3dbeb99e7a4bea7152b03c0e3343f91491a5,0x2b63fc7c023837465eef1748059c4eaee59d93c3b11dc6239cc583e0579e52f95e058230a02505779e4b0c2986bbba38d11c29a8a461b9d436584e5da2499eda0c442e9c9f5f5d4676d9ff9dc9463522548e242a05f3b31091abc978db23753f4c4a29ef4c829e2e1a1f007b35c987a74d6cbe2d13a4c9d02700aad83f235a6ac4f9e55b0d31d0c5e84325d16b2b0d37bf322b26b7d2fc600741b4b54788a17b279ea66d4a4f767d386918ce8e865eb8d1a352e83b2b5d632755d5efc1915a863019aa4cb5bd36c40c5393e47baf1641973bba1eb677edbdbf5c848ab83d5946384cf71614584e6ec1c795bfc29f4e99c25cfc977c75cb57d6c986861636d732701ec7e8ad0d025ab000408dc550edf7790243f282,0x11de57921fd36c840b074d1d85f5b6068b8776d8750e9c14acc8673a086a867c705e9c09b1b99c747c6a293df32c01db7c9f842afa9a1cbb240eaf8439bce818c643244150f3750d978d3c72903b7bf77dbe290e21fa2e6c29700b2a70cedb6c281f8a969d9382615367f43dd76c39f9856b0787a49f42a37bf0e658ac14c14160c02fbcb3f194fea28322d774aff3b75f558b472d9e0fbb3611295534f493c67a2f4b52bf20488dd8867ca05e4cc6c3b9665179deb4b2ba7cd412fd2622006e18fc12ccd347475070331e423bd92ea5087ff990130309128bf7f539a4848f5e6f39f2a5baa41a5f394998ff2aae8aa7bc4ef81eb6f78d0817bf1bc353a59ec5cbda7d00e4513cfac69e23f9da34a5da2a5a0529d5),
(0x9c00ef695c5b078e96133ea62aa139b2949c915a241586983e11e47a7c7b83d9b9a3aba849c2369fae133db9c47c2df1fee23ad9a854536e06e526559972ffe009d6d7a2f305ff3aef2f73202944718cab0b45d367b919e78ed6b1617fbbc7ab605bc7b55029a4a273eb232151658fe31340cef2ad30494493c44e583530c88dd4a7e8d37e8428244ff57583ac15a247ad29c7859619d8a3f2e8200e3a79b3ef7aa5528568fc287bfcace6b696423c818e6b89bf8a6f4e9f6f7a05a69d388062ad6c61bede29170a52cc971bbdc21e10ee890a21f964204d381f0103dde40b3200a0111aef014331b2fabd07926205c7a948390def7b44cd6fca3a2ef3784f5a7e9d0eff57fbb665b7b29fd313b4bddc85f929594a36961ccad1,0x335b63f3ee1750c6611351e84a9999f3c13e1f819e061647f6c5a21445afb7cf71d215b5d47d79ef4c6cc78bbfc10d3d04bc1eb7f48f5fc95fd9ecf89ffd3f1038c3dd0fe3f815b54942e78ae67170a12fc66135adc966ac2e0e4ec039be4863001388d128e7fd9aa9bf48ad5cb133a27df9c23500f73e3d86e33622bbc38092a41f122ac923f2c56caac706766d43f6555e13b88a7f0f43218b400dd41e8cd5a887c80ef3fc36de8cf998f218e61d4be47768b8012ddb0273c74e2f1d0ec0c2b5a12296794184a1919957e2867c641ae0a9c1e2db43ad7b1f693a6d7e1be7310b47b6671aafea8ca6955ae3e580c04b16838af654b89f0a4d8640b866b878a9e8bce298cda6e6b9955c44341df5f5c4c48097fbed1f91eae239,0x60029f4b72067a59c8c8374c00b5dcf4b329cef0b700025794a748294df866c22cc96c49e27bdb3c8183ca3ebd1ead4a48cba93b7af5f902d22e3180d705178716f786c0ab674352e16269936f8682015f87c60b1312f274d800551938adc77fd1f5e1dabd9e4cf72d14e71aca67718cb76c107b54ad8a06263bf1913b7c7c7603e4b62532460c10f761e0c6928d8160866a0ef3f67ecda834adada4962c9802dfa6a4bebcaa9118ce95e59c4680f7430e3450a75ff9155da77a76fca5e55a99d544d8c9d1b1bcb7ef7c97ad66b60ec70dd77fd48887d149b3a39a4ec184de205e32c1086196e1503789372d07815eeaa75972640eed1fb531fe3d79208e63cb78a912ecd2af6bea65bc4e13005bec5e53dfd7297173003c58fa),
(0x14b4ce7fa6e32f061d3a7dac2c8829751df065dfda3b6f8e480f6dee3bfcd3f13d495bf920370e34b45e1e344bfe383b5878a984aa98607e08f75fedbb3f23277fec8912d534df7b1dd52544a369f06ae1caffd825133cb33bc1b41e84297570283763606bdaa203ddec123840ff0a4a8ec9139b585ba2804bbf8b32f1cca48fd168a9443976a880b955698ddfa899ad5a4370b75e7f09f6678a2b7a4959f8bd117cc3ba00f74fafb072e2bba5056e5fb2ae9f829cf74fcd30039e90ca2630159f95018986db9a7a3899237872ae5673ef965ff04f228c196905ac5046ba1115d186ada7b0b5aa49b3d33582f9b7cfe774be0b9eb765c7da632145b77c2d043f2c42f204e2ad0c4b02e34326f7fde83cef259a172e58c15041174afadd23,0x31b5d0664a06035d902fc5dc403e07758a8909c5ac60c267145a68aea7cba745ec45c61a142abb77924798fcaa7f92c2fa274ded7ef6ffb0eacf7b7299284fa768797942a9538d69397aeccafc013693579a92307ab016043142d58aacac00b5149968b130b3c5fb37631b6fb069c0b3e84681d72d848b9b61cefd8c2a5974d3f8dc71127e958b947a3998e78d5f2b65aae119720597e24ba3160c9a89ed1829a54bfdbf1ed7c0f6091c158e66d005671889f2103881e60afb6592d2e0aeb095490fee7bc8cf2394dd52dd07b35c6b7ce68d1b150267d8acd161ee4b414a4273ad9cf37a956baa425da6722b2df5999a50b5a2d18ca4b3beb12d62a59e653dc5c223392dd9c29ab93f5b35bd092881764be235216da3c25b0b31e43bdaf,0xb2c82495e41d6d56013587c123a8427baf4c23b71889409059981e35a5aa91a6402f7e49b67f3a02ff044a1fb962b2a250e06ff9894efb843cfa96f5da8ccaf1acfcdfe41dc9896093e671907780de26f622a7a434a26086ebba28432a4aef26c2a82081543a423c5b95a3537f6f788df0597306ac83aa922e589d1bcfb83c947c38e6c4417cf9574c085adf883a189a67fd6adb76ed7374643486c6ba3934b33318faee95c86658e7fb4a21bfb2751c7f9a0b116be21e7c5f2a12cb7f26b34f94092c8bec3f5981c6bd5d2d26ae2454fb9560f72d6e9b291f6fe868dd19604e1e67d5cc258a21acb8a9f5bc28c512a0df173c50857ffbd5fe91e1af128e61257c27f6bb48f19f3d12c3e9d612273e4396b595e40693af435400fc1d295),
(0xa09aa71c02136462b9d8c9a9bc69a52d24df173004e578a9711a98b8ec615d7e5adf311746ad07a1676db92d559482a7ff441d6e3063860aae206a99745653aa7f2bcf27c601248ffc1647debc3a6116b48c456ecacaf0d8845d2bbbf9b18235d41235b4a54e86ee0792a52d9787e7e5449ac4fff1d740a6cb225b55a1d4cbef00682112e4d4ef3a74be18367fda0f088719a049ac9f340500ef72de31c80e691be74a81f13af20854d7f684a94567a2056278981b4ddb4d088126ec52693980528bed32faa020dfabd28405ebfc8ec54a76a8e5ab508053b0586d12c14f87f9033db91eac1a0a1a9588a39acb01061bf2fbf845223155377b5442376af828a8c4daed0fe0c057c55c4bc2a299b24b55d58c43cfd34d194c983959c3bb316f00a2110021,0x2e6e89705b246eb7e94c70f67d05cbedb16d31ec6242591dd46d4dc1afc0f08b0fa4b8cf2ba5aa89afad5d5c1e2cf25b41d1c6ff20c01e3a59e1cdefe5ddf1105e7848697fd0448a49520c2db87113004e4f59291cc66c00e0efbbe0b5125aba35963e638c7c5510865cf4176affd61f0ab83801150d401f7cba7e1f46bc1c623832bd96c5c6407cd41853cc29e3803a4b954b8407efae58cfdea14c616f23131a3542cd308c007fed2aec6d61abf37e9ff2db6af0bd7c806dda58ed5d23c624ee2617c097004b90fc300e08aa8a421a89a1ae41f83c838155fbc0ef6a8ec4434026195237f6540017354e2d999cd3df28757c86b7a135fae681fab1a32a82d7d89a857ae9386208359725c9eeaf3a6888b540ecc6cf552cb5c19e1be7e96782bd5cac13,0x7a1d27f38d2e78af4b57a289116236b20eaf45e4b705422f34df8f2f3350c8a3b8681609d0d5414ed4ee4df926b00367e1083b94d0c3ac378360a0b6fde3fa90f2df718ce509753c16626752a4023fc5295ad7769860e9c140a94d564d73dc7bf535d771bb991ac5e8413a5de5a7fab8801187a84a930b6473797b10ff1f266d54a1b243737357338d9b0b6acc1b2e248f3eeac551bdaa72619fa99ee5f2c8027a18a3134a6329f489901dec0bb351269eacd65fed7de23a9a3743de5020f4ea97e2d29b3f73b4f96dee29fe985ed9085450ff021e6fbfd1fe23ce6bbd72c71b4221e2e9408ede9d05f4d764390338e1136fea01d7cd55ffdaeb68e629c3703c1fbeb4248ba9dffa8ed70646f7b0aa7f325350231b501d6a839086b379adb16c4c3384fa),
(0x32305438c0a60f5eda13bf050ae1039e1b85b73f0187b5b4f3584fb9c9de6d377c65bf5746161262705249de2abe68d47fc549326f1f19e3566a214ff45afa2547bdb0bc6de05b6cfec6f6759ad23e57186bd5b29f5f6b43a95d1daabe0778b0d245b0c873a88a2a625dd39e3f5a7877a5705d8ffb9344341f7abc8ac2927fbab0208a55e7828ac2447b679107f424b2aa3834039bfc735c05a002e10f5b9db02bb06eb1f832f76014789d6ad46b7d19459a494c4eaa686fa08518a3e7889622761b50b6d099b6627fdeb865b1fd7bef68d4a9b23a0124deae3bac67999f4e27443cbb776186358eac7d44380049b4d2924415ae7f11a697c4cb3b1f8698716d3c31661704f8b8692889bd40201ac6b92f4c1103324101f9d083d7307f476b3b5cc7157df,0x1e7eaa31a0be4e9ad959c900172bb17e57e808a77df8baf9341a875242aa66b04884384786bdb52a5f088bb3c7421d894cfbf786f1896459e1dfe47a1d746ed56cb6e85fb1cc9299304fe7e55b9c6b7bb43ab0ad72aeba4c7adfe6deada622b67687bb71b05d9bb5fc95cd3ed326d164f502009a494822b4c4ed490cff957ef3e3fd51894ab7652bf1f4c31f2b23d01d2d765ad77348ee18b5cabfce102b0beda437b40295c66d69e38cfefce48d969776f6dbef71d996e2c18bf407e3b476e5b29af6de0a18e4498908eb84e6695c26eec07b02494ee11589d933c4e1bcb02fcaee49c7a259ccad34d9fbc0834883eab1c44cf39146dc9fa053d223e14fb4e2377cfb4cb53e28648e299a351db00a8b8369e8d50386a207bcdbebf71d33d3b106f921a4a,0x76dd505997df6a2651be98585de9123917873ae6b88213a5904ac2c07fd0a71339cb41d5244d2d7375eac07bba1170ec4d61f1a6141bca1e8208a7b8e7fc3743af33b70b606d321cab9e846a86adb42bb6e8103c4312e020c3626b518f2e6bb9f806c13a872eda12c539883da142e5291a1e7f12fdd7e9ee4bbb752b7c13d8e75afaf604fb142f4c19355589e9f873a14c4011652c8469b6ec99e3298e95af5275df1632294471a886cdf7eacc3bae5c730429c3ed0189ba2592e9ee22a7f342300ad77f2ac7cb2f27f0d432d5a1ad533c053cb60c513742d1a9beb357f13b2ff01647c4ad3dd0daa63a1a0698081278f3baef44f2a96a512202d006531cc1b36d07e24c60e6720ae601aa1256ff5f4ec34e07f92c70a5675f9e7c38f4642e864bbfd91f),
(0x3aa5151ab2a71a0467d3b1b85c92ab81d36710f2652ac034841fd3d880bf588393516da38538ea5ce95295a2b2bf5f8f17c85d629d57acfb6358f236700b490716937fb233ddca82aa0d79080297fe18f22c3bdd0017552eda90d4876ba563fdc849c18b8eb5868d7dde49b1322e4b6514cd659074a1efe554afcdf181f274fb3594020eb9a13107082b9d7e81a2b1e1dd2c26c852017eebf3e53f1ab561673f98882ec90e8785311f14977de6fb9787561fe9ddde1e95b702289681c9ebf145cb589023b9f96b0ef8f928413a003cb5b85bfcb2923015b5185217010931c535c27a804afbdd34d9895ef38c55258cdda0fb3b4a37159014fe5592f3c63f9160fbedc457398e10d86331c83669ddae3e81b3e609b5e06a0364a2a5e7c6bc670ef5d7718c410a8c57,0x35bc9cc2c6dbbdf5df55ac2d41c66061a1d6c0ffbf08eff05eb4b42d9ed16b1bf218a9579f5c1910717cfc18a6a338558e4930462b4e9ed1445ba40d84748b39aa0ce723ce24f3cd80215278588091dd200ed8ec40c51d7d7cd1041131205aa997b8ccddb395a1bf4447586bb6497f83ce9f2da1f31a163aa721f6e1d52f624b9638ff41bd5c8fb86772e851f6fbf340767e089a5d08783e8a79a640f93984e94e79df8c1d8402f9a1e4267c08d1a1a76827fde5194b441a516e5e24cd8c84d0547b7ca77c548c3939bd03d4c2d12940173ba36b469a3f7ac540b656753d4844d00db23d4d05fc57630797d851ba26cdf8d593cfe2bd4f30a44bb8687cda871bd05a6016c9270cd5dd7d48a919be325870f14f1670ecdd3290d187902d1ab09acac5d5cf57dc2088,0x2fbcfc3b0b898b308fd35ac861df4238ff9e16381af5e79109385c3013146c441e5a594d058b8aa84554c6c19bba8700a393c7669f1f7bb0a12e30b85f5a48f8fc199bce5a3cb84f4e43ddd985b70569a27a1cee3bad1f19374cf510bfb9e75b0da6dd383414ce631c60f3f282ca8392c3dfd9ddf139d319eb478ed135697c87094686fb9dce077a375677d1933cd2a4ff089166dc5f413c9b353f0100fc5960df94934f02d98307d2c8c9c1e3a9a648b3bf0dd99bf3558e204986b58c6833a99f2440b4db41133cf41c9ba130de433b86e5021fa257632e546047c38d57d1bbfc4b7b215208e9030ba2219949a51ab37d49861ee229a360e3fe6b25d8e3cc910e30640fce65469238bb9806a4180b8a314b02a4322190b7159c40a5d95e5b87585f660c2d21a3c7),
(0x2124ca7527d061813a0d61e0e7c7bb544637a55bd723c06df2028c0773534f7c8f29c241bfc4391cf46fdc37c1e386c7db8bde65e269a2bf3dd82cc7944e801ca82cfe8a0ed0c61ebb961bcc385901d2262ab39b715bc36b9745e304345b9eb2042884987d20c722451d0248ad3b0668e9f8a55730a61fbabbbddf66b920954cd4393fd91edf68a4a1d6336b8c3c620753a0199d3b31f5a03a6c0d839e7fe02a45f83ae1c5c89b06c300ed4ac613ce8b9922f352af55148783f2ec82c34d66a9b8c1a3c8d639a7fc20dae77f2d7b4e9901a707badbf38acd797d7fa392159ae68e06731ba341d67e3a19193ca0359b835c6c7054f034ca791c9f4214a5de9a008cfcc8a885c5f982d9728c9e853347638c317663b593d50b7e1c00b94a4bd987eedcf8edba5ab4b61eba322a48db44ac1c1,0xdd05de78ed223284eb5835f37cc9ec8cadc76ec793e3d0b59cf010604d88216535e45a49df9ca80542738f903112090405ffc4c7d7a28fec36f0c90659975451af6a112c79b05744a8dd6e8e7788cfae72bb6dd19ce3af687b737e66cf702afa9b5eb10c98d82d819f7929ed2839e7d1a03d54e3f38b525498cc9f707482370a3ea39896031a249ce66b9ccb0bb9fe6bfbb9f45276a8a8f387af0e3452d3b3f1ea76f567ad4c61512eb72b6a0807292365ecef647d363dd8444cb0609d2a69bd0d58e93895549e935d1dbdaf498cba99ac7569bbd23a6acaf46e3096fa6ac9035b0faa0e9216533d3440ce96824d7600a7e2892649f452892e8600c68e1363708f44a238a865fdeb25b52c1aba128cf63479d72cf6c426131c08db59ae4038231d6e0d82dc6ce69804c556e19368cac537,0x1136f3d2378af32b45f44eaaf8e42e6858a0a193fd52ebfadef76d887be6fd4d721da8f7ddea70dbbffc9448c55165a6a0d4e52cd8e0eb56e43c8790ee21622640272807edd117b96e9d9fab3d6fe78cd62b3c7eeee5118a01866c2255e90b2621231bdf30df79c639bb9870ffc57aca53b9b91488727674ffab771ca113a031ffc69af96739d863bdb1dafccb5cbeaf0ceac56fbf0eb6d54bc8c98b9c0892a9aae448dbc03ad6f66e0733597eb9e7113dee4f9707920c69faa836621b71c15e924e5f957f45b1a06ba4a0ebd53cd7b16f8040cf6bdf3372d18f968fe14a33726a4db3fb02c07353fb92a3e1d9b99b6460a6633560ef953d74de52ef1b2e62753fe0682172c655c06b8ee24e4be7714ada655054464563fca9c8198bf5dd3d8bdc4ac6eb0bb9c3a2e9dc81c4daf3f0827c),
(0x22596023a88e1b78129b4a7d562db9761f6009287a3141a397452feffcd60c5cadc5c057e2c5b8553454d385ff5f169590093b31c1946db651e0f4924c61db8ff86e0d7e28a6ea6a3ee2c7e1513dd084dce499616db4be651b0f5ed7185bbade736b43d4ac50c6ca2457cd9dd410a5e8b03108dab2b52f40c5420f029010efe40abe8a9a5da0ce31e3f95ad62ff4d0fc91d72589bab71f249432315f49f52af80fc26f3d889e69e1af41b34e46eb54e3e087ee766b598e780675fbc757673ab449b29d5ed8fe9ac42a9c5c909cef46262d38bcb6cd840a10194f70f31613b59ccd62b6ce7835ebfc841c549f2de2776f3059cc5e93ea01b9323f384e939a018a8a7c81331d8c58b4cbf39cadad008d656fbb606c0c4ba953e51988e573c207251e3234d8749a21c58d7db5b7618acfb90a14dfdb34ccd,0xf9321045e2c5be8bae43b6c789fd12748891d88d1a05a2bbd3662f1a9ab7622655f96c5702e6cd4a375ca3e31801234a9ec793214aca3f541d4e11a05585c3040d555dae8a78d1e7d397f748bc779a1a5f9a8d86623a772415af29b9348f9a69545e2371782ab8e2244ef551ca22618bd555501b0901344ddda6062b8e9a7bfdff463c9c943debe7d62d25e19b29001e4d02780c73a39ea6246175587ea4ee8858dc7c8a765c067bd20babaec71321bb597bf45c887880bff5f3ab3333d58ea8ea67bffd1a30f6125bcd2e2d12e73068a96de48f072204dc866b3cb11a5c5285ca43ad8cd1435eb6f4a4699e994f2fecf0e100192d4ed1eac4223971a41799e524c10a4b21a054a8df485109f4b4b1c95d56f143f0d163c8d578cf261c897bbe3dc393b791f81f828391bdfcc67630fe32fdd148ec51,0x12e834650abc1ea117470b5c8da41ec8f439773ed3c7a73a7ae0b55fb71509c65193d678ea66386ee9755f13ed2727a974f3ce7e6124d73cd6577fb50aa1109bdb3b05cc700224abac9c617d67bce0f90c74dacab54c67081508e19824225d58bd0b43097bca55117708cb8d06bd81176f2376a7b7395206ec07d2d93e38fea2ed20e38b6d99c91f0ed40893b2d70b5dd8be2a82069b3239649402b074904b4bd39c312ec4a56900a65dcd33ad8e2fc783dafdf23c0d0ea32e26c287ecc9c9ef3e77a7f499121f6038dbf578ef2df3953ab6e47a53ae16a4bca3fabf7545f6a2583cf86d3d464d8548fe0b201d430c79bac4e38a83a85dc5670582dd404c86425d8fb4d2c7e5da5c97dd052e7191ff02743c4cba7c4b9870cef9a12bc7a20793ff8e30fe425c0ccecb1d7a4305889e176b579de4c8a56),
(0x25850150943f2f045c41997b694a95327adc16c3ff72bd209b7657cd588b9a26996dfe98e2a962cfed04b1da68749e6d5898b981461b8922ccc1196bdc79d45714015e10d46203a7f4c6a13bd6570f8abb39769d2dd71307665bcb7fc3f816df2b0a252158394015beda99999b5c6e249c1eb40bf52194f4c4cac90cf15403481170f6adae6a1f05e8ce285db031c9cae9b4435e82604f75dfe8307ae881aa543f23ade3892a2c3e13a59d09b2a6abb24a2d7b24a1ebd2fdb241950262cc0b57350b17d2a32d15161827fa1b729c3440d569a8e8ea4fd0b21cf7947bc7f8477d7d4aa0a4326ec88f4ea4cb6fa4a45e362f7df1f6ef3a9c3e203c078e47e76616dda0b92cb7580a16d1c219c9ca702bfd2fb1ee221f32a88532bdc42bb797df40d9ef7c71b0a793c8ddbb38b8cfd499e81b2c8765070be07f7cd,0xb92244565ce747b950e6dcfed6a06d47790000377a25ed66fc6cb1a3ff7204d85625eb37f831a732d1d9fb96ab5577106493434354501609e4738587e37276b0c501c74b7d715afad1172c98c601213b97d3b33045810a2a8403e46705c38c5e08ed19d2b2517b635162247c9e9fb8f81e5f72b1c84df1c866dd49a3eb659d457430ad98d8d87c6ddfc29f099e7013b39dcf2c62e3f70196f1126c73366cbf2e40166ece8eaada83a993591f4fcc9205b4e9837b3be23880185db756b06cd468bf92f5cce9854058175675db56aaba4911444ae722ff8412e2445d59b6dcdcebb6b9660ee286bf1c9ec1f679381dff52691fdc83976ec344d0cf57a56f48259a296f983db397abfb2fe7b758c37e68901c6096f5cbe30bc0323e360c44e85c2fa1a587e1f60198d222bf04880f47d949c91e0a1849b36c828e,0x3e6a93b7871b8aa4b4f1d71910a0816ec9ab856be018208997304468d5efb196124362f8e071bd15cd4dbedaf2c57047c0e17339faa9068b41a184675183346927f21a34debe0ae956363d9416b14a5708a219d9ccef00e5ee56681fe3292400200609a2db5293810d7457dfa3e82c9e307727c528d5960c104facdb56ef542d4e5e9047107dcf7fa932a1b989f9ef4744341cec18957686402436b54c88e5c2a219bd3f2dc2472e86cb88b5b854edec4f0b2c39d29bee09b8749f7f8501c78e10dbcf24256ecc031541b89441b244005862ef29c631463cf4118919d26916acb59941867626527fdc829d3aa7fd1312e47b391366ca70d786d3b8462524f370042b6cee3f06977432f04c539d994ab99d58527b2ffb3c16b4824c62850161bdabfa348f9e583a5209380b0cc12c81bf65f0b53488b2276c1),
(0xe57ca699913ba8e4d214a5193de46ae7f969b40910fda0a821d1db67fc56bff55053d697287635632159fc3ac27503b890d5df523a1ff3ca41116f8795b296042b70b81d7344d905f04d9ad1ed5fa7d29425b9dd2ca09953dd41e8fc76d79166af1a4decde7e17ccb3ab927c06f249418602ddec347a8a53e6c1371b8953155aca357aee3d63b3151138d5b4ac52371aa309e109eebae60fd2a1f44fa8d8d0bd7b030d37a5a286935f24efdb5211914756bebfba2902c5cd9a626b29147482a2eb4e3ee9848c2c939366f2066fa2e6dc6c684ab33e4d15ace66fe5420b9dc33aa0e2c4b41c6cd325e588408fb95e7ee89f0c962596c64814bd9c89e2590136655dd17c8688721b92f55fd4177be019a79ea439aeedefd5abc5269c0298038fdedc5af1232e24c363fae1cf33ebc77edd98e6b78ab67c49d57ba58aa2a5,0xae7289546592574b881c75931df01a6f46bdefdca40a189781ecd20a8ee4099c6bc332d3c04d94ad49dfdb9ce2610b5c9c8622220da39a4afcf41676bd15fd4ab466e49bc88721474b5ce91f535c445ade5b2ca465bf0b7e149fa9a535ee5f942cf697c829a6f017127962436ecea61abe23365b9ac088a16635d3c2de0b7a4ad1ef121a36c065831e9c5ea4ddf34612272228f227f2809c7b7192e7815f59f86fe6d94c6f1a289ac5db87ba428a8f718b0eec7e0d8e00231e99b4eac24965c6f562e2b74f3ee52e8f1d30b91afe1cecef477bfc0a1d2cfe8093280de2118712fcf7b116b8259708799cc097cb49d5b4d2b5dac471d9d648bfe61f9a14415f3834c0ed0f5d39f856cf656e2df4f71ebd292e09ea9e220d7c7cfea4620fa971173dd691c82f9cf744f30e364c8901c34e5b7bf11f510222bb0b2487a01d,0x37c2eac593fd11dbe8192a7d73add792398380f8ef2fc4f4e9e8ffdc726d36e315521e0cf882891d0191ed19057508006e68895375f191f37477c11e878bf67605e45f61d27233415c9b1a03edd3810698117ec03972ba35eb78fe77e1344710bd40252dd9885938f533bb192a5f7d44c9956d458de00d8f83ea10c493b240eae3f2262db4d2690ce54ac9127b015639a1d9f3ffa51310bd618f5127c9b7800da346c1be683187d51dd8f680363130d035d031c3b3019fb13483d64567f06613506c23075361d8783a7f418fa75c8ad45bbc98de80618f75901a631cef2d2f149f2e9abc1ce9e576f38a237b0437948354e9919eec17ecb036e7e9a5e49ca56f8fce8a05a4623b4398065ae406a2195b1fb7b8818794b0babf576fcad5c733188180def9010cac2a7ea3d60d4b933b7c239ae4a925b4b00d3a42a2200f),
(0x1a26904c07d8b862f32072403c59835ea71fd78ff87ba6caa8ba95ec7d7532a7c8434db80190585d67d0ed0a0220ad888c211f0eb2b79c1bd02228a18742f5b041a33c3afb1e9c6af93e17e063f8a273b2f9bc8a0011dcf8da7a7eb8a4dad8859f7c135939ea865e478951153a1aa3f103715ba1e68ae6bb478f8c73974a03b2f482d01e1de6d86c2a9265fa3292ee5f7d0c2430cdc0342f55948c8303d194ec1ef5e9d0bdcd707e57d47ebaed515da8e89d2769318638f7f7b153a48bef07bd5c1d18390935ed19b3b71c50dfc043587a3144962f362d60a4a9edd8a77c73c61112d6d6c51f91bc2bff37dcb9fd70831cc792374b0461ec6efbbe221f4db3b364565663140c89d69fd547d6bf272adce6a2f98fbb5bdad51120d754f53e63eace782b00d957dea6bb68579a027f86d0d03dc7644018bd08a0d4ea19f31719,0xe52444b677eee94c1cd6497d69162246b08d9258132a25c68ff5f5c6511842aa8d646bbc92c91c132e6199cece550cb89294557c13c9a89912c792583274d291a23495c88c6640d34450ffcb8b4a9fdf186515eab91f1a3a747b35edbfcab44c554dc8c10a914ba06cae8158a3ca87e46c63a738e76a7c8788a90ead73b7e1cd8b2f411786f30c11967ecbabaa3090a8655733045b7e384f70e6bacca4297399be27d371a17458e6c67a16917d476edc1db99a30d4f8f8743a34174e54ab1ee26f851e4c91349c4bb2c4bdc7a47c4fd72924beb8823530562597e4a1ae4246f0d0af0604151b8b5034f93df32bfaf443e24d6aaa7910937ec866ea42bda45b379ecab1b89467f2c46378da6299b938b6e54b051052fb3c79a07f1a1e764d50b29582bf1794e00d8982a4312e1b813b984f390713728fc263a5611eb8239d4,0x302ca8c5be0ec4d6e719dfa2d1ca1891e9673d809ff17dcb9c4d1252ff67364162b7c796cff1daf0b871f16a5a95f42a5628bf5e97a662d4eff4e2ea63c07ea73bbc3aed5d8c32326ab0713e2db2a4b1fc463dc0eed85683ef5df11f0e84af3983ca8e8339d7b6b96acaa626615c57e401a64c1a66d9497366631b2c352e3b382c86581bd7a9a8d3afbb04ece3a2a53d10abc4df97e954ee566dc5b4bc2d7a19b995966beb80f8bbe3115137302d9d486933392562650bf15d82ad86bd63423fb66c3974fa5d970dc04db4b8455b6d1fc2c01114d051b13598ed9d90411484faabf530574938f6d05c07b6de1311836a7b4cb993f81f565e0888ae783490d79bea017bda4520d071d544e6055a926651d115ee7dfbec97b34ad97880868b34a7d35f97f44e0f1a2e0479cac44835960c5638226d9373b567284b23151790c),
(0x9dfeddee5ba82e8454491846789e10e3ee5931afa59592468a4acdad403c047c12c0219ea7f2c8e0d52b172167bace71ec205c541d63b2fb4a0d60db69e75dc35590e9f5991381a98ebc56e186003ffe6663384b034becbec27df57e3282f60bd100f226251a20b1bcd47211ef7cd45e347cf14eb99154e59eea18e29f1cfd3943a616c4f548a5b20375607f116e18908ad14ae79c182f49bb5deeafcf224d7095a98fe7da919425861e29c2cf795ec1a5485b889d649bec1408d2f131dfca04609a09ade1a9b1e134cb81b541333fce4adc29dcd22eb504513c139e2889b187304f4b3f9256454035fd89ecd3fa3544a0c16d86039ade37d6f96f62125fd8906d41ccd9161b2d2d852609ab485641245c94899c3a602d0c0fc63de6c45731eddef6fe01bb741d7cbf2d08b44b8328de13caeb342dc4d0712ecc1659a4872430f,0x21674ac4a4c7d8a499498c4057422d02c44673d05b91f87a32ec58406696e32660e3f3edb1f003df4d2b595de3f05e75d6d0200bcf2065943ca3971a9d9e77ff95c1c8a36a05336f63ff49390cb30119cbe5f1c5e06d8ce608b4a4da168d6b8436e8ca6c22c6a4fb3a2a889679f1c39cf3776948577261dc153d7234b3b26f6e405ec126f9b9ff91053ec34f2bd492ef2504251c911466c505e53203c5a97b419dfd722a130ed4acd4ed2eee94cd3d4adce3b2410bc2c0fa8388f12448487488b9bb35c157bab7154cf4518a9f83054727a9775616e6392bf75261c99f1a4024d75de8490ea2303345cede40aef62049be89d84e5e38e57098f719f7a2e4bd7ea1001c860d7556157708a14a6e153db41b0d95eef8f2963dfbef6f478353c95a9cd2ffd76607ac829fa5de523b5398593768a43f2f29d012b60a71152a70c75da,0x3c3d49a3f3e97e04e728ad60bf738a37f5fe8e0c07783c454f5389c2dfc34c5c8fb9ea843df010d0b114cb3f934130d7055087fc47cfb83491d4e3fe8120e955e46e2a9649fc7e0fe03a87aa9ec692edfcaa097f7fe8bb6659c41bc8e66346af0b85f4a2dcfb294018f3bcc464175389329d8f08cb7fc152da1da814743af446a814f9589b8faeedc4e2bd4487b4dad1f50682847d51c09a3d97597c8ab482ecdc69b71b79422d82d4ea5ab1f68ebb09e0f41999e5941ae8570e325c5fbecf9647e591028363008bba980539cbcf55a66f4e21040a44afae181be151d9f66ba09c92a75dd129e3a398bc59e55a1d9d3d630548f95949818532f0d9b0d899d1b8a78a3e7e06b49d34aa3869c5a2207dfe12dcc179c2c65d97b86c530148e64ad08febf3c46375cd7fbc8c0c8ccefd0a80032a6b9c5f4c249c87290c726f2538b86),
(0xa18c6be87a9855f61e955011f84ef0d9aa8293a96e8110155fe16dcecc5c8dfee4051330330e22ccc17e43f1d049b61be475739fa29fe3aee82eef5fc10849735cd2c0f476b17db54099cb9eaecd6beecd2d25fc55222714e9aa1e1e35c23f77c3876558283237db740942159e3d453dc5cf9b94e4861d4c1bcdb10b61bc7a5c080f482a89a3b4a9e500c97754f0b01e74ec714492ef0b83f61452b0a3bcfd29e47255c961bda06db5d31bebdd730d970b79936fb956c83f095a9e03e4aa9a466b7f01a569fef5c4353a71bc45fcac987a98e882f7f7f2c2980399d818c7f1c0c9173d9e593137514a4f6f130f4f118d351e78a797ccef481d9ec005d3d65735dfd84e1ac639ab253076ddcffa6e3c768b123b247c563f23789b68a82d9cf48f7d157237bd1fcd8bee6d59220c03d012bb734b3fec9f1d16d35d4a54f48c0a4771d3a9,0x5450a34759b0d1f3c31ac5f1ec3c0632e67030c81ccca7192cbd6f283d483b9fd1631f9cc7c69ce679c58450fb725d56a0933def92c1d9b3fb9d3f8baa1ea4891a5d6bec9b64ae0c693de0d05805b0893ef96707f811546a40b30e9ea310dccc5a7dd9e219e0caa372c2912443f47d8a9cdce6311ca67b2b8ea575bddfd0100b8c7a39a53ad78774d3cc02e88c047ff43951d7c0f00bddeb03e0d139611904ec45e0e27b2aeae9587cd62488fb1f27f6c9a93a37780b7219f2e53ce9db68a83327585506ad619d0180b1eb06c13f18f5a37f778d16e2c11737880e02d9f59713ef39b32dcd0eaebb7edf92eda2ace71ff677c1ef3f8c48cf859abfb0c959624409fecbeaaca768d27f9600d8a587e4c9da512ba98e1f337ba0ff5b00d9be62da4f601e8f56e12e11c0ab0d46f7e3ddd6905a6987e555a5a96d4c499b35ccb3ba0e66a8,0x2b8fdad88f2c7998e813d6efdf8c023e80dde7e654ae88ca2ff1f3086d86b7bf5d422f27b9164b415c42d411870be0dc70450d60f5640908de09b15031c823a4aaa70b8eb5a33408f6027ebc0c83e06e8bbee6f54712d691bdd673e8b9677717791b1acd21df78ce094549cce5b6bd03c6dd3db095ad419ce7b69fe25c7c7b3b1fa9f5d8ba3eee7d248463b35e8b715fbbcfacf97b14ba33f4b2bb7fdad544214c48223a08eb85a789e0cd26c594c33d86d740376f72efde6570475b651b2900cc91b5aeb8ce506ce989a48f40b7a021afd62f3008398e8126e46e5a6085eeff59c0a3cd70725f261fa1663a83d83d96f491db4278d7978eae72550f027349e276eb09c9b95fd365636fe8c568e8fcb9d407432ec26c3ca2f845cbc28b09cf6aa4300643cc83065d17d94c4cd862cf4eb13ff564f9eab5996de75ccbd585ecb5c22a6e),
(0x14318d7d0f530abec3d2aa023f09de1b355052752dd02202abfc2db9d98b91bfdc80a2660661c459982fc87e3a0936c37c8eae73f453fc75dd05ddebf821092e6b9a581e8ed62fb6a8133973d5d9ad7dd9a5a4bf8aa444e29d3543c3c6b847eef870ecab050646fb6e812842b3c7a8a7b8b9f3729c90c3a98379b6216c378f4b8101e905513476953ca0192eea9e1603ce9d8e28925de1707ec28a5614779fa53c908912e569283f8e25d00b7c4e1fc46d2c33b3326881bfa55bf0fb62afa142bde3483f2a11e43fb9d82042e0ce94b02668fce8da24be355eec105f23ac7f52246b64aca7842d86f9a693f20597d504b22012b0c89c4c949dd04bbe3b601115b84ef785a46faf23253ef3ec577eb420e20b8779c7db59dbae2860162e4e6788b202d42a59d27620158f734dc915d3b3fc37f2811ff28c3978c22e9db4870059bc09d6b,0xcbab3c07a3ee097ef953dc8a5faa7403b2f09d2224d630f62720dfe0d4e67139fbcab2c67d4c23eb96f7670bbc3a6ff42385e7ddc0b77c0841818045d796314546776c70d37ca347a8fe4ef0029708546966d21342ea706fa1a02df79a33741c5ff51c051bfe61c0cb01bdf16a47d674b64cfd00fdd5c299cfb40549b798dc0d59d24fccf25406975e91878a139f7438842b636252997688e36c4c8dcee28af469dddcbf00caab00e0db671190d8484eb65b94e9f2f1f3165640861d8cca44ec37dbe9d3fdd918f9b2f45776bf69df4fa7001a01d0938c9a1f779fccf7bab053f0a83f534bd5712cedbe8d3b607e0c566fe2fd8dc9aaf6d2b4e00ced3fdf59c3bce777c2714b371771deaf5a79df7a1568a96b6c652adaad56f10d3594d0fbbc707d80a05ae84cff5f51ec41196a043cfd6c5ca8d6e8482eea45376614446bb73fd3b8,0xcd76f0c00b35b44f4b09e7c523c80944e442947e17f2085d1f660d0ea7705c9905337bfd90cda79e903cf615c86d703ea5526184b437648c80623262f3de2445129b0683e8356a2da2fec55e71b6ee03cdd7001a01290c6912d6a2ba389f7a9d76671d9bcc844dc7519be4252b43a3c829ace01ddfa5f7125a5c470ad65ed390a04071bd1bd34cda4352b19c32f5b221b758b78ab95881850e42a30196bac767a8cedf498921c58e4aa38dacaddf822ba9a34d1628dfe79896f65f844e516f2a830819fedfc75c2a2796f199dc1a914c780ecb3bb83be94b7c31a27c527059b7b344c0b6a097642b1b6291cdb88ce3a7451110c8ad9a6545e2de898da177bc43016bb81d41da8ade1321774b981f4ab83e4572402cdd12217da35119ddae13c48a2427b1211d3c7c94dfafee2bc6141e925eb6456810d0b4dc8a87ed24814e0ced43bb),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e98cfb7,0x19ffcea1579885bab3ef73d7c8ca5a86c419e22958e8f1b9b755a9878f038f2d83492a0d481526d99c5d1ff2603e995e0f3c6682e82f67173d0070f22d537fa69faff27efffd1406de5103ad395ae267fff1a9af83fb09127b537817dbc21cb51fe10145e4f4d82681cfa011d21a7ea5589fdce0b2298068d2f78e8c2adfb8fd5a6cfdf69a554d5359322d1ab54a98e631dce0c8b70784e7329e2a9b71c6d166b5cf7baec7827c5c5ad429615e1a41ed37930dd6853a8f11170f3d9cb89acba45f007bc58c7f95d24f2f4a1c745ff23de8a382fef3a76597ba6793560fe5b728d2dca9fca04ffdb0e21328ca01a840e6d254284c593c161a949b0a12974b8d72691d018e0958010030937b6f8c6460d76043ad77d18a76417745404304e9bb83fed432f9393a5cbd898cd3e759ed02b058683a28c746d952f23821c903cf2fab3f8325e2faa2c8,0x25844b8ba6a3fcd8a2845be3e485bf39824d39a9e02fa8ceafac7f38ba226e7ffa772d04fbe49d22d77b547908b07a6f248b8bdcb0db3a773647f03486a8e16e09846432583d3013305f0e34fcbb6183d789d94eac21dabf51e38633517faf5dd07252af336d0e48efee8357bd28969596764138cf94a9e072b95d2d2d837a90a27130468f3cb9dcf13c348b32af85ebf1a2249b8a0f716508fbac26ab7d47bb97a528c3745182d420a8039d0f2bc2053edd8ce65494e17ec5a68e294ec0c71a4b4263a6c119efb4f21751eb95e414b738c72876fb0eb32843163e682b490aaa75b0913d88dd668831a532ff52fcd0151c44fcb93ac1215d965ccbedc335266d5cd7d715479a0307821a311b85b34388c2cdc6620fdbb4a20bb8eff0a77715665c62abc18088a2887050094af38088c7581511173013015291fe3bed12899143155c547743de2),
(0xd3795a7c8feecc4a9c2aabee354ee11bed60d4fe67975f,0x0,0x0),
(0xb7833f16772bde8e1fb8248e1646360181e4c48d04468184261,0x422b1cc5932e3db932f2be7f85802323ad5e83e56f896c8c701,0x4ae4bd3b502f0aa35430545a34d593cf723e1255d3f0a4b2c82),
(0x2c4ae5b75259deda82106014aa48e5163115866569d98f7fd02a39b7,0x0,0x207fc253c87b4b1b4d399f8c5ce03bbca108502363faed2404f9e969),
(0xb12b96dd49677b6a08418052a923cd1e4f39e4a17acb8624c30fbc15,0x0,0x48db0b96f2dd5253a491c42ba15ae7e06c38b25cb3b487d28d7edeca),
(0x68b0aa1f1472813a11fe5d3d5783ae360fe2fbe51d223ee9967ec8774dc5b11,0x0,0x409223e5cc4f18e49af77ea565b71953fba1dfc487184f4f16a5f7437a499d9),
(0x4000000000000000000000000000000000000000000000000000000000aa3ac8f5,0x3be95dd891375ed32b5e2218d5a7314d19b7895333ad54b7c2810a8c63dfdb0c19,0xbf4f4b8409f6a95b131874ff64e2eb8a9c770c7cb54746c847cba6172cdf08495),
(0xcfaf166bea8608131850fd17550c339c4da70c3ebfb6e51163,0x0,0x0),
(0xcfaf166bea8608131850fd1756544bc6023dd276de759b2fc901,0x0,0x85507552983961a38d351ca4e6d751dbe2881e4d4c8f8dae3fea),
(0x2efe737d1190bbcacf80c9315e6f7333a41dde89ba250f8259bff31a40453ccd,0x0,0x781713a8fa1dbf19c73aba170c7d75f583865d32bd42b96c2b4d175d404ce02),
(0x2000000000000000000000000000000000000000000000000000000000000aaf0075d,0x1d3141e239bdc62be9094f45b7fa6ff04eae2b1d06b7c0b093deeebc2907ac584ed2f,0x115e37e167b6890a47ad8c1e6d81ec86e99bb457510b50bd69cbcf979dd94edc7ad2d),
(0x102af2ab7a5f68cf1f6142913adb89b558b6bb906a1,0x0,0x0),
(0x48e754d11babd65ce87a12e7ff61ef16a556a4b838d51a5aeb9,0x0,0x2e23ee6165b6be6aaa097068c7c9e10ba965bf7b3cc35e01cc7),
(0x914f14cdc9674002ae5d502ee8c322c400ba9c15953fb82a2303f51,0x59c0c4b0ffb9f4bbdac43f55f417721843638d3d9ba952929d9d604,0x776fa1ca05f60cc57edc091892a84c99f961d4e6965e3c239eb2d83),
(0x12e2166c5759148ff4a20f6c4e47322e0ae30d83896bb950e5a32dd58ebdda980fc6d7177,0x77dd8d10e3a0b55f5382d2e5738737d6da16fac3719a87522d11116104f7d45b8d1d9c85,0x101150856be900f134feb132dd0cbd291c96820605cc007aa394ad181a55bf876629ec08),
(0xc75c723c532fb9d6d3fdf854b36e29079970a12bc0bf0bbe1307a42a1675b7cff1d74b108371,0x87480cae909c7e6128f10a20472ada672cfff187549af0f6f158625730a268ae6d5cecb80f2c,0x188909322bca8b045cda46dfbf9355284bb2a890a981e6935d6f4a612f1f80b863931bd0cee0),
(0x35fd551fbe3728bfe1a103445027913482d9b4653b5d1ffc74f7c37c81f5d62ecb47bb99c06e3285,0x9b1aa4b4e2806ea6caafde612f9388cca5f7483ab71d45d39311d74a987a8544c3d175f68c72c68,0xa9b3fe014cf97f52017e03be651e93bc048856e0aab6163f290e1609a11658e92f531fb8d5c97f),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000ad08b6ff,0x0,0x2e64e037df780c3e1053f15b27ffe9aee2ddca5bbcda0cba1897923d8accda4e9239e24d3da69455f396605),
(0x13999d3d89c36946cfe6b126dec7008cbf4db4e4ffb89117d,0x0,0x0),
(0x18d0c241064529c389c8eb023774420eb68ba08229614f60fa4a52fca4099679,0x15e55629ed6341efb16ece03eed4e15697f5fb97c0a3adfa9cb406c40a8106c5,0x2a825742f11951bd08f839cf1428648edeb43ece6c4a351d1454dcd0f4a56fe),
(0x50a677535460c7bb7fccfbc73439d6b0049882c24f13f7f323864d3868736951d,0x215d2328eafcb49c2e6e21b75606e8d3b7c0fe32df545f27005fde8a807499f89,0x1884a6f1afb8678bed0b3485bfcd32485477cd3a0e03f2e04e87c2680c0213dc3),
(0xa14ceea6a8c18f76ff99f78e6873ad606c234bc191ff5029d26d6d90ac98107df,0x5c103e4317df2790937877ad1bb111dac66d72077d392464d66002b3b4786988f,0x9e6ca56e7844facc7b59388b7e3893614d8265eae5d3bd0feec36610e9709724d),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000ad704101,0xfbc96134a941b1d12e455046851254a8a29b34afd91f058385fc36ecbadf89e25ad4a29827380512,0x13f76cf4ce3d4e2813e35bc0cd3edf59c3dad592751660278e82c76bf4dc881e4c6ebeb05bec2f84c),
(0x100bd69add173f1eb1d3436f9d3d0689e14f712e21170efdb,0x0,0x0),
(0x3054940305494030549403054940addd0301b6679c7d22d04a2759,0x5f5bdbb625809c004ed8b48e6e8eeca44532e2c46a7e29066a095,0x27ca116b9c96cd23a5f0678ece4cdba90fa4344a576b2cd07f4de6),
(0x800000000000000000000000000000000000000000000000af09c593,0x7087d3530d9e70c0401d224e1715967c8a79f6430e6838aa828ba6db,0x7e31b02c9ad0ac6660aea18ef479903b97d2198d352da880ead15cdf),
(0x556eb63250642ac22f4b6241d9e55546dd6e79b37a97d7cc45,0x0,0x0),
(0x1317010e361ea1ddebf964309eeb28b163afd4314268a540908ea9,0x0,0xbfdc44cab462d9766bcd90cc67a043b8d09e1a213525c1aa9a401),
(0x6c4f10c6dbead9a5859b80155e68ec6cf773fb3b0f383c089471b709667efa19,0x2cb04222533e09e72860eadedbfbe2041aae0256f06086fdd3406632235dd8a2,0x298f09190534fff03ce4075356e9adb078ce76ae6a6a61d53fef3afd29292caa),
(0x6281a1733b408f7c0862c69de94fa0950952d36297e1c89e454c908bf8bb90257878de9,0x0,0x1aa3f4c01c93c67bb72043bc9fe15ff2e5325a47dcc38796e7e0f57b44af4005ed3ff24),
(0xe3cbc55a79054bced3646b4d2b882358a59077f43c3aed541c9a5f1233b7c8998d9c4367,0x826419c21bc5fb5dcb22ceaf332f1ad55b46acc0fe6f52ee2123902cf416a8a33d80a88a,0xc00d55a9e7098e1d600036a96984bed164b5d17acf1029f363b21ce650716601fbdf8a78),
(0x4571e1ae2e82cecb7daca1ea6ff2c00d98ec503adb5cb69aefdcb167ba1b4d7c8806da815a843a404d46f,0x1a12905d9c951f43f14603bbda800a18afe1bce7156643f02252547af4fb1a3ff54c176aa90e81c5f6713,0x33f7e1e85e480abc1cc6424fcd35115ff01e643acdb0100c1a2e84f26d2f74ffc427497333d7624942d46),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000ae86e52b,0x28db70f480338849f673d97e46fac5a667760a10b0c128179bc5b1e4b05111aaa5f8831bc43725637a5728e296,0x1650745cd3820fe7810a5c7935f0326b1beb03f413bdb13dd6beec98e39a27c0d3fda38ce8d12c18c13497eadc),
(0x13743fe8e5f41b6eee1f6c453ad064fd9b6a3cce68c5e7a35,0x0,0x0),
(0x20000000000000000000000000121334d81ec2a70c8d19fd75217,0xc9270ae66f3446af211cbe3e57962c85d6b3cc26998f392224ce,0x53519340f9eba3633591d3a5562a63a9444428a8f1e6fbe1dda5),
(0x800000000000000000000000000000000000000000000af62b09d,0x709497140b56af1285d19893cb5db6b9c76a85a7072a48883e8db,0x293055f18eeeb6356b1310fb8d748ad70eb39fd7ba09df18254f1),
(0x429afedd47812177345d6544221c2edb2036d6470c041571,0x0,0x0),
(0x899720af36739f1f573ca1e9173661e435838ff101a78fd05a0e5b,0x0,0x5db034bcf6221849e4524cb59d7c5675851da884e830d628ea282),
(0x10000000000000000000000000000000000000000000000000b00332fb,0x0,0xd0084f5832cbe8f8b7711e460093658400542d223ad5e160c2ff8a850),
(0xfca636996f836e23950378093656c63b07e7e03c0d51ab,0x0,0x0),
(0xaa9c43be5abb8efc9de77b818a9da979777fc8a50ed514a08da3d,0xa1b7d8e04b7019e595e739b919c0761cf3fd145c2e3f4198c1cb4,0x9b5062cfc6c3f378fa34c26093461c39f4ae028d8b5e635a7fa97),
(0xe12968e0efe123a7885a136560faa4c88669d31775f72efeaf1eb75eed,0x76b25b55c9822ac54c65e912076ab8887d5fcafaf3f2e5060b5cd16399,0x8cfa0b844cbb891f8e5b950ca50391b9d25d78644bb92a1d7e091cea71),
(0x13eda6e76c5098eea632f7f99956010010e7b6ffac0f05c17bb0bbce5a5fe888185,0xfd6a9cc79cbaf87dc410b411d9774056351208e79c2b777764d34a3392fc34a748,0x959e1443c71ba5ed9b98b374419228ee65b3f4ffaa1f34f80a228ff396f72d8b50),
(0x2ff3d99cdca1effe3feaa4b098f6f26828db35312fc9e263f1642b37abfd9b4099c9b,0x3bdaf9bda7da1e03ce79708328fe6590cd7f79c70432633702f5c0374b90c12c7383,0x20b651411a3f2e4454b5313547fa752e2690fecaeeb70b0769978e62e33fefe96025d),
(0xafa329e71a973944f90b23c48fdd55db3b96cb44fcf0025c5df5a6a3f9955a42726fb5f7b3fc3d,0x0,0x82ff9a857478d002d26195b626547a0f9a8f4a525e8116b5b92211dbf0aa2c715da1a9fc944ac6),
(0x3e0d677b1dc93ad3f1f393463f2abcc7f91cbdb71409106d5701881fc1725f749ae096bea9d14e17137,0x10a2d6759ba293ae652715dc1b669709ea3cec642b126b7f1c5383957f6fbb1f4954017094e7a4fc8dc,0x34ff62908562a01d986e0b3221b9726fec7c0bf01d9fffea4a7ec6178244b3ed48d00038591281db019),
(0x1f60213e643cb962a31aff97ab86d89b37af23b57a3c5f49454e0dcae502acdff8190f78bd9845be89736bf863,0xb0a9984cd3c1a781c9678b54685dc46b0885fd6ffff18704af3170ac387f97474b241012be347f035a77f139c,0x193d78602a32d49c7fea84cc7a3c0f1b409db11a4d1e2f32b073ae7d2ac7eff9751edc5d6bb636f034d88fd150),
(0xa4b8ae878e3ecd45d84dbddc4483f12ee4577b78c1bcf57d348c6b1bb66077a21c6ac0dc118b24735f278f8aeba1,0x0,0x2e2d6b210423b2c86148a1e71d2b149524f2dcb272e5865cf32b032fa61073f066e6fe01e9cb2d368946837bb166),
(0x23115127dbc85eb35e8c8ceb649616d87b9c9fc9353eba4111a1da32dccb43bca18f8528d1c14ab0a0b6f230af36bd3,0x2070d5df174e4d2c1c5437bbd9b4bd60c94ed44dce9e8eb14154e1555fb98a96012bb32d49e008455a10876d58a3afe,0x116a6b6c6490bc6eb7836e774c5b2dad9f73569580ffb32139555efefc0536fe057517ca1c54414f651d655ea866eb3),
(0x84540447b8b1d5c99a01f339625aa4ac8b7e0f43e386629ecb6a39a076ef5cee590b24f11bc447c2560bc2cb1fd7ead56f6bd43,0x274cb533fcecb2bd7e2bfa1d5e045e17a36b857777abf41eaeb1181e4a95c3042cf3e7395f026a19a5104e00134e96b2952c86,0x30d1934d357e93017ce307c2209075050f52900906abc1139d4d6191e4562173ea2413239d4d49e47dc4af287be7099dfb53511),
(0x94de84d0afc81082cd4231a08ea5f9421cedd12c5ff72ef2a4d78f64c09b0174f538183de2f006e8d8ae299e006fff7860d47a87,0x28a7cbf789deac5d3cc0c89d0b59c6e97b757f31623b86c20140a371b4bf98ec23d952b20f89cb0c4b742cc335604b144df77bca,0x5266e9f8090495d2f57fde2ed4d21a32a430c5b827f0daa61ed41169b7a247777e71570ebc263ac853b144d6e5a6fab092ddbf5),
(0x1be9b8e720f58318867c694e1abf1ebc656c973851fe58cd7ee8679b4c9432b6af23e3a0be4aad30276c10f0f65cda02cf715e97b,0x0,0x18b42b8deaef7a4637b86b63632720921394f0d36459f861919e6fc171f2e052d798edbf8b394c3e43ecbe0414e2df08155197f48),
(0x23a78b2f3b199a7453c8ea82c42a2042a58db528f0bbe36e7d1adef424f29d06ab5617cea2c35eb73281b69e79d41a820e6b2263a75,0x0,0x68b11f11f5be79a63d6ecec2973ec15775db8113e971d7a31ee86a02b880998a2aa7e40669b881401912e9733cde9a903e65d71764),
(0x3cf8b576b15b82a2f0315fef2cefb6ca0c452a684cbc254cec57c82b874551f7abb12e29fab9cd2e0396d76e4694c509d5c899c03baa7dacb,0x0,0xdf1f699a477897f6e480e2a63ed6c91bfa5a2e053476fa4f8fe98b4a2bfd901fdc38e89baaeea3201f0e1473c02325ac7349eea807075cbf),
(0xb6ea2064141287e8d0941fcd86cf245e24cf7f38e6346fe6c5075882804f38f0eb97d40b26d1ec9730e6c0887eebe69bd295bc2b9f09e9651,0x0,0x1ab23b5095a63f535d8d6b55d44737e54dfa70cbb963ec924deabe98886598ebd2a3a29f0d3351c6221bb03e3f58abd183d343dbdbe4a707b),
(0x892f984b0f0de5ee9c6f17da251b5b469b9b9f6aaca753ed13c58261f730aa5f70bdec6648ede13b41e58f3b2665ff34fb203b46479b9dc533,0x0,0x86f4b72d4aa633846281a798294ddf10e2b07b6bdeb4b4a7045b890943b567481bd76b82c605b9aafc30bfc719675317d10cd63432b01929f3),
(0x3371d91c25a536397aa9a8f1cdea423a7a5a5bc800bebf78e76a10e4ba70757b354df8849bea079c1d7ff5b2e855ee24aef8f30a9b341f358cb,0xc0522d9937675466303f252adfd57013ede7ffbf7378b54b6cf36dc7159450ee4656723de99d0706f65ac8f7dc46169fc7a7c6b4bc05b439a8,0xbcb74639ac33a0ccb22e2be84efc0481277e958d5cc2fd7b731cbf6bc2c0fad8416ccd63df407b3edd3c4b2b58c22ac6e738f85e3cc9954c9c),
(0x2e41ee67ff197db1cefb6d98ec57136cf4e41f66e62b83ca8694af10aa6758faf30d0d70e58d0b8aee5ef4d38bf5310ab89346ea2d1b94e2fe38419,0x18d06fc1f612b9b0fbf6880e0378164a27c98589e2062da117263698d7adca8dd2c9f7282fdbd2ad5faf9afa81c89db1b6d40039a1b5215b8e0f3c1,0x2a852af91bb4b46943ca2399e421b63eb8a53341c517aa75b0a0c0b0e17980054540e9254590d74fdf5e4c0a38b0b1298b8d79a9913b5fd4c12245a),
(0x186f194a0726a9f1f336d368d4ef700a55710cc7cc679d75ff930210fb9fa32f8739fd5d3d1c67158b1252c96bf8723ca813466a672397c93e2031a7adf00e03,0xd1962e65997fef886275dcff56dc0949ba1022f5aae3412c0125dfc261ba5aa03ba0f4bc5b781b29bdc3ae358b47ceeee41bd692a0a8d960c04da5302a0222d,0x181142536d258ab32a50a4a7a405b5d6f3390e009111ece955dab32d9f9378608657cea8376ce076c7614838979936f269414ddb62df254f4f0e379309f218a3),
(0x39f0f3e81b951f5f4ece32b2c771099f813c645e8a2674d4a05d8b1665af3de7e63f53c4af02b4b2d96d94522073e0f8a3d32eca1e22133d753575e6412522d4853,0x2ee8df20a8b1642adcd4c4fe5a2cdfeb36d43b6c2c5165bd3b9ed02feb5cec3f4b6e3ff9269656bd072a16d97d285f9952e874e3756b6a3ce4677d7611d52ec4b9e,0xcef62a91bad7768512e33b575b2dd258bfef53922f90ad0592afa0eac5ba971af311196eb7ba696f0f0554bc706a7b8e4d828d325a85f2923471339e6a49aff399),
(0x4da1d6cbfcf4cd08b29645ed893873e4b627ea7aab198688e2dd555b023dcbf1b5c343449353ca50e35c9913f62bd105d2196a22ecb98072938bd84e3ad836eff7f25,0x0,0x4bf08109b5d4a5e19ea09ca0023827c16cb6293473ea8d246cdf2cadd2f2777eecb2ad9bd3d097d910b548ca02b65bf52ef62dc7c1cd474f881c11887a9a6aa739b93),
(0x8f18622b6a17be799b260b8ef1616566bf5e1d2cf1a701c20aa2d6d7cb66a60e5cf7698d674fdd69e90b41f34009e0f93ff5ce03f6df8c45de269eb50b46b509b75e7fabb,0x0,0xb40cffefb603b3f7e5a45ed295952fc7b66286ed0942289d9caa64de5c318279f959c18fa2c040d6271e46a31a75a7e12ced811582b3975b913ba882ee4e1a974d0f5d75),
(0x528c16c9212258c5f6f6c59e3231e0efdd6e67aa984e46f31473dac3b02b995a6fe6d313846c3389856c53a6909d8fc53ae9953bbf3178d9e23f9aca5aaadd5534e292c00acb607,0x1d919095775bed1b91064ca683f7cecbab9f1a1a6f7e207e47cd6dce7fb0409745aba22b2629ef1767fd0aa50837fbcf5ed8332b72d34b659fc0773421bd0ce2791c817baa04dd6,0x3fed0db4805410bf041a0100e257eefbc4b5c2ef9112d168f9a303e850a01dc0416f2132cbc7eb57a65e2f4a6714e6b54ab5556b6db59f44a5734bc115f7101fe49f64d9e690a04),
(0x481676a604ff8ea6617be0f3f6b5aeff78cfba67eaa1dbd5a78c6cbb8489131c0a5903b4bbd96af944a3d83784c2a90325530ce677fe3ea25958fe048891204ca27e447e0d594a11a1d1,0x0,0x3fed7b3f95da4c995377d08a5778309b40aa2441f41db161bea3ce0315f5d59522a3506302d1c5f6ba6c60ad469d34de301c5b6967c864602879987de6e43eef630d9102fb8c8b655cd2),
(0x3ed0dd8e8e1a6bc24fd25641280ec24b1d30d7f05a16d4a5d8e6c5e1a0b7fd37cf0c2602cda7616b19959e4c84fda5078fbd035cdfccbd8f69339a2527356887b26072ebc24618f3925ca9c464633cce8d,0x32a15ba9b31fa33ba3eb966695051d11d65278e69a52a3da95a1ca8f9241a85a816f2d1af6a000bc4380c7809d8d05126a4cda8471a92f18e9ebf660c1b43988da7e537e6edfcf99e10247af21b4c39e44,0x2a620de255f376b18c2694a481462349fa789bed06662448dce687b7249ad493d82a8e6cc95de180f1b885155d9a3ff04b5eb9c85ac2a075705127a1c0bc3e3ef98a23d8ffe54884badd2a79e1f2bf0144),
(0x1f1964aae55077611c7652757decb7e8f2cdd3dbd992f5b94aba7bb375d82c281f1f64173bebca81f826fff8951453994155a73353ae83b0376011dacd69108b889a5e1582ce5d7944392a2f2489a917fe91dc8bf791,0xd0d7685b5d20912c6842ba5cf74aaa87dcd102407c2b6d291cb90d6bbf54caee5124ab5944589cda79b03b042171498229a0e3e094c44d601eab349c76f1ec2fce4328cdfb4ef44a565868b50f9224391285201a19b,0xe6e5be26a0a737a28ba0ba45f1e38c9d55f0b63208281e218df83cfeef31bea06633f48c5b0aea9c957be86e1c3cddbc98a0d513c64009f1540b7e0d24a4952a2a9b3ce8b1f3fa6750a729d37b00dad9800da350882),
(0x6a523b55f52b81b1a3635056a7bb2a9b491fc7bd4d2d594d31c7dd69fff144ae46aebc9b229e54fb2815acf9f39ed8a735aff32ba20636ad1fa3bf34d93a3ec1f49d266f89b7a469625038f47b1d355466692ed756991cfcd,0x42e5a66870566eb31a971886b4c526cf23280a3d8da5b65f1d9056f3f43ce4d26db718ee1d4d20b92fbf0ac144732b5fa3b124944758fc2d776556667b2908d2f517ce0d0cade660fd403319153ae721c18be4faf3ec94a43,0x1ae61c30cb69f30a6d1e92c67c4ae0acb542fcaed91d5956cea037dc4554e0b52387ea9d23bec3d788ab2d9a3bda906dc797a416b42ba0bba649cd567fd8b6d7b1b39d8fdb938dfecc757a00299543ad5c539a103e4decacd),
(0x28f6586e38e9d8029143c636b2b523053da727731598e5b4b69ad174d3a45306e8a9581800d1621b974c81d978a1717d7009606d60b66ece821d55880fcea0d0618d4f8f2f7028aba1bca211541a20417617729adb83dcaa680d7,0x262778e36d547d9b182c7699468df5790245bfc173d336edcd5270d0c903f95403275ec1b7c331b0da1be51e6bbd81676a5d95a07212a337f24431b19dd89ae27d23d8e3857d353f987a544121dad8b7262d323a76653322a3974,0x266c67c7df3106d4b353c3d9ead3132017ca2918f55558b65f913b1ac24fb157a30d327a364702f9d5e155afa2dc277b44d6f44f49146fd7f4030a3ec8d538bbd895745a20b8e2026b3f07fc12e2b1866e1c88d5c49ad6197e044),
(0xa7ff53ccad64b4654949a8a27f94eb5606bd4a0c8b9d2ba29b3609adcb8fd14df7ca3a8a4628afaed1fe03711bce94dbb802ce6cf1df2f130f9c301b40bb6afc50e332cd8f860a7858f37af2acd8b76c7515f07540f56cefcd77fef3ee2f,0xa18cef3b91c6e1d80fe3d2d7760dc0b83ac8a72f80b07e31d258989d33072c164eb24415d02c3f2ed7563e3d36ec9ce6c2030b444eef51c140401655209125258ceea118af2d656c7f38f907c0c4edd2e0f6954aaec2e44f1a0e3333d725,0x78c8fd8cca555f12b8c955344ada676377a393c1c91103df48a35f2aed81e9bcad473e6d145f1814ca65daab1f5d897a359409797736e80e7153c29801d219fb77159acac31becac12774735bc62323336a0553c9624a7e68838fe559f3e),
(0x18f0a20ffd9fb464b34d075a535d7dd485932a7ea2d20a470235b83ce8390a8d203fe2fe69a63096ae2bbb472155732eb7459977c7476e05d7952b487847cc3bf5b42645f924ccdd8ef37fa6c877cb02bdf64ac11aecb584ac5de2dfc636f7579e53d18f,0x10e5b704ef2816193797fd54b6bf1b7c7eb01cd64da8b962d8bc4f5a7c8522f80df4dd0c30569e9a1b72b1c0be23fe9409209f1bd77be0123fd285cf1bd2d5b8526c437f5157f52f53b8ef6be46c3bc7646bbf2129d0eaf4d3c0fe0fea37de046dc3890c,0x2d132866f5872320e944d5eb865fbc36f8ba80fb63fa59efa70710b6cd5136f8954fce2a9c9a0616e6536fe2527425b51138aac5d6702281a1b26a4a1f1fdbb68c44634a25a8b27b258983a4194ed1ccb928614f75c395638e6ce7f9d99f2409c7c09f),
(0xb01330dce50fb71b0ce40911b40a05919ff8fa818ca957c1d2292fe51830b3e8948bb9f0b95af8304e78c1126788f7167248e150f08a36d34a2bafa448475c57532b4290af0b2f03cd74863b2e582ee4487046336fd0b67ab172aca59b64a895ff3d439ad4ed0d,0x263ce6c30ab417ec7dc2cba3b3cef9c46071bd169a8a485885cf898bcbc3478ab18f7f0df4bdc8f84b09c14321aaf24fe41a1e68da9d7f6f0c02aece9e5721bae51281debaadf649cbc59cc56694ce142d2141e466e2505c468b1681098b5431ec234a8f83c02a,0x5abf508536518140b7d21c57625ecdfbf0371624cd70f66dd46a7cdab5b3a407188ef3a1f23f5fa7a0ce2e5c12ed6b5411323c7e0601e612214349b48342777d59022a5553045b96cd35578ce7d284c7892433d81c7a1d33d8fb07d4a5be205f83b10158d60109),
(0xd2fa423511596b7b3595cfae535840f2a67a9cef6093598b38e8eb96cf449d0afdbba6ba0d400f8b97440bbbecdb3496ecb19430f67174849a7e857b2077097ee7682c39acd45a58c6b2e4fe4355fe2652494615ed1afa1c7a1bab8b080ea6a41eab3d1193bdd5607315fb,0x2408fc644a2453c95b25cb12dec4a096f465a1ee2bd890b16b10a4c8af33c9294c68e727d870eddbff8768d0112475ab5d314faed2ce3f4f2d7eeebe0627d4459e8628673b1a0f0bacc84425834727c6d5e11f5df80b6c6ac471421477de11bb1c7a86c47df5935fb0409e,0x4d007a6ce7b2c7956501a14a1fc8d1f66062bab9720ccf75d36151c84e2894f1c392011c94895b69435556eb4a541d864ce20b01796fa56d930290267e8d94ace03660a85c83ea3471fee2a129b0e329cef3b80569b726934b0af4c1f660251c1dbffff4f7dce744ec4552),
(0x1b823c6cae30617b7335e8d699b87264ae314fd796e4df8634ef9211b6fbdc25de9ecd7f385e45d8a30f15cb983e1403ccf50f8f17b01c2de51be7645c4d28de7315984cbfb5a01f9e668fdbe0cfff292a3a435ba7eff6d7b88e082f1be4a477a9a32a039884c269bf27712b5e39,0x64f78c067556c9bfac0b786f6cfbdd7d5d2b06a170e8f6a33844084d163808ff79325fc46b6211abd3780869ca41d01c7d558fd670f01fdd4a4e749e85ef3d10ec08d9d5800053f93827dfe777adb79ee468bebfed940002277d2c5ab4f18939775115bbbdb19975d082f9a89c2,0x194d19f76f2d95711b7be00098dbcf46157fb910d4e51a53ef6fe00cb06a8477fc488021ea1bd2f6736ff0f50df4071ffd6243d38cca68d3661b367add12928f8d39b7515c5d8c9a593b9cd9073282d26acae2989b8f8b7942eba97d8f9dffb6eaf8a02ef09c0ed29e776e130d2d),
(0x20bd22f39da690f2ef00e03faf0a84f6d2fd11d27ca469d9ba3cefef808de3e385ccdc4a5667581e85bdd22fd4086ca54fd46f582e0da8187b64f71baffcdad9b383c6718e088476a35521b51c3bae067b3ba2e414cb49149cf7c96f2a1c53ad1da0bd7c20a1fcb08be00bdfc4d5488ad0c97,0x164c7edde159b6f06586e2c6b07a63190f21b568e99986ecf475f6964a3f83876d0936baa05599b00c087b455081302bba679c451b71800c22c7dfd13484a5b580e74f3cdd41ebb79c8f3a4704d2bd741ad0fe5d4dbb27efe533aa308c8377f618536106025a2ffce18d9d85efa9e099b8465,0xa26ef3ce7d79b7cd95a0fa9cb87e08995b1cb996943725e732d28648245d5f544dd6748feabfc7ce1e2268009411e1255aadaf4ce8beb2b684e586202c3aa1315e1d7ea1f8bd1ba6b5e1f68edf6b9058a8908b3cbd29553a1a89c4ff66c0120e501d50e8563c946ce49b1a9f3c42242cbbce),
(0x1a78ef42fc79af346f41b5537e898183949aa16932c8f1970d974602a8f2bb44f930a6201bdd9040ae247cf4ac72cfd9ab8cc6084d3d0aebcbc8b197db848b85785cb2881b8297fc4bbd4bc55b45cc60da93b7f1b409dfe636be92d7271ed54feebce41ab871ce76d928356eecfa9bd073b77f7,0x1472acd7fb8079debc77d1d0b37a0a7a6485b39b59f0d58d94cbe5516f384c99b367ee7d2d2fe40c0e543b230567daca2c42d5e6d355312ee6626706be1548d97ce83a2274ebe6dba7ccbaf52688028e6e3d8cb816f649bf284485f60819c4bb5f35fe356fac6b03eff579dc7c6aa51bda5bec,0x3e4f1bffd4cf6ddb6f1163fe8b83a8d516196e84d8a3bcc9464abd9702b627ec53c7198d984e810a9b3a415c575597d68c10ebb02927df0c695cc08bedb47c2ad64917741447b25341b6517e60efc162fef23f228e35a71a47253f16704a7431d1ed99258e11afa58896f000c8effa0dde8bd2),
(0x334a4f91c92bc375978f4f51c52a6aeeefeb98bbd2655414aa5517a527564ad5a2ce41de35fd477d5166b21a0e1e72b5bc60bfb015a64528dad458348832da0dc0412ace54ede24db658f1a927d222a029bdf8b9834e3b8bb7f53e9cbb9accddfcd061afa9a8206f80f8a4137fe631c42bda886f,0x0,0x6d5bb4e86b9d75e63633e938976bcb193ffe2251a03b7ad613703d54053981b7cc2e2dcd821f767c2b77f7afaa8cf92075d580624a3a903740dd7b12b0d3ef8011fed56f9cc81d8ea591d3699f118bf95b9b1ccc03e2ad625b69164e44d08f240a0b614bc677f832aa754e019509fc005e1052c),
(0x46735425fc1dc54829a532825cff84b1348ab90e770e8230897fe7d3d3ff5a65e19d6651fda0e09008c965406d6d117783f94b8f4fc88046b6907032250007485156f9dbcba7760e05a4faa0dfd4e5405f8441cdd5347c39fd3393f4189243bdc31da0ae1cd3a9a84023321a86f11ab1d233b92514169fbec3,0x29343cd676f5d727767a556587ebfb66519c274f7de121f2802218d28c529f25cd62805f3c9ecb76dabc8c20526e653455246e69fe8f003a6a2518e1e4c11894869cf31fc6a2ad76e2cddef956e6e94b3f3e617f19568a3fb03faccec6a1216b13a28aafd7fbe8a5763a5d3fe00226b2a6d86a052eb3a4c451,0xf9d22ad93c6c39338991803c1dda053ebb379900a1ec1bb5540c852bf30dda8893fe3299d854277d386935d2bd7935ea8daf96118b8462513b336d92f5589e490e0475109267649e14a990580045177a8fd328acc2f8691c15e7041bec8283f235dceb6af7d64f8b4274a2eeecf42f9016fd59daff38ce1bd),
(0x13d06faaaee85f7c4bb67634aa27dd51d6c7040c117c149da6abf933939fd16ca77444c70f553f288278a47a1ec6ace99d1e1d404e706413e3589f8e1af57c56bd8ba1ff75c04641593823e61f0d041f3796c60c773d00be990b8e789dde0ccbab608162c3be5fba2ed9cebb988994b34e0c2b2e34f909bdfff3,0x8b42eec60c61a9d8ebebea14f20c3e9b6e63f1b66b89dae654c4470b8bd2d1d04a08b55ed6bacea48e79e26bef28b36556ee424a55bacfbb758dfb2e5b69e329078be5b4e46845c7887f72e51a0561c5f2d7d6f6d7d59f9edfd2651a1996090a813878e55c4f36c5d1f63374e3696bac988284c7422a820e9a2,0x8d40e4806d0f405ec564f7e997696135dcb4a0267b43486b8e3b0963606de52e41ba10f8e549a267ba5868b8a365c43b814c789d63f7e4c18664a8d103818989997b65e4320575b4c088d26275d3f940636125a49d69aef62a52d3c356d71482f80bf44612c60199802b23defaadce08f0cedfc0ec1c5db05f2),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae6634b9,0x25082180d6d5e3077e0b60dd2a952c00e607600c0b5e49fd51d49f5d9d9200fee01f5489c5efcd8c6e32735cc224444a3949a4f56b90916072a206e8b896ec5b9277034ccaf215abf42cf1156c0bd49017f589241ce1af5fea5a51c4a8819dec1ef1bcf60c146e841d5dcd0ae82062178c67c499967b99ecce30c3d30c507c39,0x3f990eff200e219ca6939125bab9720c5ca5b85d25ae27b476c1e4cca52aec1607f6801aeae297f2a1085b2505a7cedf7e4caaf306a293ebb785678492f6623e440e1a74de3a4d1153d0f423cbec9079824fbaf6d7685e33ed46d4f768edd87d651003b85e3fd48f469f75c3785edcac18f75814d62e9df199ffdced29fc3fd3),
(0x1a5e4ffe835dffb645cb9288b89e25f683c6b01897028012d,0x0,0x0),
(0x14c8084774045b01e4edba52647df91f00d11bc942f27fa222f01,0xa4ecb97f902fe7dcbb42754b28942bfb2793e57f4037daf270be,0xa0d777e44a6e6a4213dd6de47105685478e63f791884a72ee722),
(0x177000c109fe35eece433561d88d2c641624f691e0546a29123dffcf8903d,0x14595d51946e7b6efe41ca182ca8c341a28502d00bee3653c27ec128b5ebc,0x137b2e7855533e9c6f0f85648769cb0556455b1a22182418585446647ffe7),
(0x8000000000000000000000000000000000cfe751101114c9d0172109df9774830a9,0x1c818eeb98e79db8bcf2d811e5a99e5ff553ed97312e506a8366fbbc91cf94940b4,0x4ab1f45e32c1245a1eb5d4e55bcbbedf2c4bdbd78ced15ef00ed0ed4499ce1a8a66),
(0x200000000000000000000000000000000000000000000000000000000000b3d36159,0x160238cba11aef5663e568de76d989a4fa0382ebce3e3cc5ea3af100d5ad76388550,0xdbf6a21701b0858838a44b3345fa0561070738640718a8a11511c15b4dadd50413c),
(0x7ab866321c7ef021c5e6b84fd5a53c069ea99eb021,0x0,0x0),
(0x297e047d8fea44f27fb824a77d77a6d4d99206b5f3bdca6253631,0x1512091db57e43c48e8c3fb22d5fc225878ce8b86f13fbd82f788,0x200b85ca12288719d8501488cebad7538ad2d7765ed0bb7fd76a4),
(0xa935ea500ee7612cf0daf57b0bb1ca1cf70ed19bbe5b161da791dbd,0xa631d6537bf3f33e3bba0b3c8ee73be6865d0a87cffe98eaec9605c,0x46967149187ca1c52296a89c7a00a753f0674a2ee0abf16fcbfdd4d),
(0x371dec6803c60c2d130ab2e094b113c90691cd7a15e0dea3102f65162a5a1ed79,0x2311dcbadacbef05004a16cfa3c144c5b5122bf826b3ca29f270f5e50bdb08e9c,0x83b1cea7be12d44921f742f0a68f4d7604fa05a19972d87c64b8a0d8963a05a),
(0x800000000000000000000000000000000000000000000000000000000000000000b3f8219b,0x5cf0aae08d99b991c9ebe58dcd6e994c63ce9af8698164d23a9c94e04322cbc2b7b1d3bc40,0x144821a207970404ad065ed2dff56c793c8ad720fac5844e2131ab11c7ab19029905ec15bc),
(0x6689a7edc8808905a2c3d5d011f09c834a7cb10111ae169a9,0x0,0x0),
(0xc5091fc8277b2302a197ad9cd918fa98e5e56bfa518cd5a7ac545370991babf,0x0,0x9f7fb9713a6383e19e801d91fa21a9c6776ff4f7e41d31ed32abcf4b03d31b4),
(0x4492a4e7907d82b7326ce193ce2e0976a899d824db92d97e0d02c05f6f290fe40af,0x413ddec69aea6677e390622bc548fa0b6313346f55311222344dfa9f6556e31412e,0x3e8e406b9b852d878bd88aa9687c75aeb389affc8fb7b3636e84c7a845e31ed87f1),
(0x27a4c755df888f91e926f26973329d789946c11d1a39b2e1e995c31b45e38a9965fa5,0x2186ef1f85897beef6985cb5b3a743ae03b41c2af19108483945eeec5edc380fa9c40,0x37e9626ecf77d774887b8ea7b7edb9d9faee2d02be7bb584b4ea714a906b131982ea),
(0x808ecb327e8700225cc0e4885276ce3e4d10e09a48ab1ec14a2012aaee26a7d2a47b6f8f132ba7,0x0,0x7303dc21fc4593793224e1166722ca4bd77707a555cc2b763b7f8add8c5da151f30dc498afe4c5),
(0x2eb3dfd157f70b0c7bb2130585f528eca1ff2198430c607cae89caf187b065300b91622648dc16aa5,0x0,0x2b7adb6b7745ff8723a718e53abe8b6ebe714c756518d3a5de687f051f72973c3b2f83ee297e42544),
(0x1762f8f75e14c132a2104bd34f1122076edf5c0f1a5ffd8d6b3f1c453225f30aeff37e11d37a8344b132d19,0x0,0x6f8ebd7daa0e234329b1bbcd0e2659ede3d855461d50858bf2c69d3a2699ad985fad740bece980d0a20da6),
(0x1eb1e6c4ab7b3d9274b5638557c67ca9c18528d3d29e06cdf5161d9bc060f19286a7a7416afa83e9d9dd3267,0x0,0x1e74964c8e38043c92bfed840d3dd4e364b640fb87a6a27828be8f6dc7cedb18607926a6ddfbe27545fa3b2d),
(0x58897f8ffc35c359ba3fc9a693ba3bef65e12cb46fcd15c7a8f920b84e87b55d99ed7c536065b89ec3208ac0856a36db,0x0,0x40b217740814332be4f987947fd321bf6a9802974be059f1df8635ed3eeff51ab0c78ccaf229a0d53ebd77c3009e09a2),
(0xc7355f03f778f789e30f85b6cc6306daa53aa495fb8d71014bb7a3f36b5e1a017c0933db24fd1f07f207c8c7b5012c0119,0x6bd7620ae618d27d5bd172b8c6fd7dcf5e72d7eec75492c1de7093b4e0a8174aaefae02d02ad21f7e901f31edffc8cc5a4,0x2963e85737e3882c28de612a946b41146beb728665f798163a2ee40e8e0cb0a506024a747f96a279b20b84ad3fef55e1ce),
(0x15c9d6646f113b1314d5b29ffe5ad4bfea126a006783785c23cd8bed0fd43b778a9fc996ef7cd847c9bbcf5072deb658a8d5,0x2a3449bfd3acd31135afb849b856fe8565be81dfa4d32242d3c185cdbbd6e27bdba65104df03a5606d3e850b9e15584c707,0x9f3a5393dba0fdaaba4a46dc3138190c6b8698a1545a223aef6dad66545720a625c3607fa28d6f9eee74bf0ea54dc595c92),
(0x144b559ce9f98216543405f9c0d27566672767427d127570b954b0d67de2507267558ec203403460d5407a1544ce3e285f68fe19a60e68dd11459,0xb575a0133888eaf701916dcf26736bf218cf1b85a2e257c5182d34b651e55460a83ef518026ff77daa39c4957792e36720f00bf52f073f436c9b,0xe391ae2ac33974fa4fb90d6f2183fa44c9d5c3517f1447a09bca27c83b7d04ef2f51af4cfb12cc81e1dc84404e8a5120636e75de24d4621e8eb1),
(0xd6c00149b5fe37092cdf2584f388cd6f75a08c6a9a071001849f5820df8456a6f8e5bf7600fc5dce352268acfc1526afb745c2eefa9aca46893f973b775f,0x4cca57f2c395ddd0fb1d5dc13b4830ea37e6328190e5a8ccff7a81376fbc3687635c4ce1157eb18f4557f13263f4777707a4aa1d2b02a4b39413ca49bb88,0x28520eaecd1ac97712be1146513e1d0e922f8540130ae6ca9c29a599e205f8edd887cc8bc6a0c80b45cc157ac51661c5415cfb577c82c7063c754055057e),
(0xec12abee72d0edc9bd6869dd74ebe156dc384a49cdf41e66ae359f33cb9bd9567de5c7bdd827e756bbb8be3cba94bb128abb9b0e99106a63f98a658c25ada1d6f,0x7818533e2227c7bda14b16d5d94d8929b11774476cef6fcc0e33ba89a66205ecdef884f07ddb1f7836d17628e9d2e3f08aa00515325016073f22dfbc01aca0c6f,0xaa0b1118caf27f6f2cc240a54efa3d371002babd14acaffcd56b552b9c1bef6cfdac401b6b04a3902aecfd2330ba390abd8f2b0c34ac00c7f7a07ac931f952b3d),
(0x20add5acd204cbea9d28242797df6701761c0ac897727af556bd8c39bb7f62e5e982441b132cb1b9ebf1a3a4c0eca6a654f964801a3b97970c663cbff425df6194e3,0x13cac0645ffccd35f164b081db4df12d97b9a6758e65e0f09800bf538a07a4e42c3683f6bf4f5026c6e476501fa0604c64d2666f4390387041d61a27d88c992e79d1,0x57327c29ae8e6e35c8b115a2f83c45dce0021c14eb4550f430890e733c2bf746d54e2826ae837b15a2e3bd5ee1ee25224dda2e5b1279af3c6f7f50bf3d8b9e5b229),
(0xb0019af6080e4c0ba9cf23c75aaf25b13e15ea7d97f625e755644f847fddfc9e29acc2bd9bd314e3c78f60b9150dd20d8afeafc0a3145b8435c33d8e6948d5696d5c77fb6215,0x0,0x9bafa39594fb9f6790e5c9a7c77e5982075f59ed19a6ce44a9cf1cd7d041e8d98a32c02498f2451a1b346c3ea4607d87c2c1537670dead2c384c653ed7fe235d906c37e192a4),
(0x22b14501143cff6dc187d003a4a82b6c3466966122f2b8df1dd51e6b742b2bb1d5e3693fa328fdc22d6c5c33be9b548e4f5a0dfa8bc237146dcbfc640d7ef9caedd8e1408fb4bfb8bd,0xafd29fe6bf134d85ff80c05f176dabbcd9a4631bb46b04c8cc6f8c54a5acba297bb882770ba1d3fe888e99d519d66269cdc976a6bfc2b7eb1f230ad3c5b6037c1071bad095d3e993a,0x19fe52b3bfa3b351d458b6f82faf59416c7460bc5783cfadb49568d9b1318b3167a782477c014a7e64b9ba08e46d6831f5fa75541d8079b23f5ed4f4565687f013ac5f0278cfaf8f40),
(0xf8907996ab30c958310b41b11a4ba69d53b0c49016956df1158e63e382630f2037a74aa5a25823735796ec28d5288c76ae32b62c1aaf0b67bba61c10070b484cf4b87cf3b08b1f45c2507,0xbe5896ec0941168ea118ab5ced79d9a7a60d2760464afecf148fb7ea10e0efd8f80791e6fcac3541cfc694acd80a0ace45dfe6ce540386bf09fcec1f437f624d32fbb269eb670e18781a7,0x5afe2b71f1b029df3fe28f49c893ad24d60af2c6bcfccb2e6b4b84d9086b17323f8b8d2dd12c796e4a01022c4cdabc6eac61d96ed27988664ebe15d78edd228097b8277fcec9bb62342f0),
(0x3e241e65aacc32560c42d06c4692e9a754ec312405a55b7c456398f8e098c3c80de9d2a968a0813bdca9b16eb741de5a61c74cd66926821db118b04e4796919492aa46e1b6694d89aa638f,0x20255707ae69e25c33d1e03102b5e06773d35b514b7eb8304c30d85a0f24c5b4fad01b0d9e22ba9ceae310a7227da8b5b1992456d6faa0850e24c4707e5ecb92ae90e9d87cc71db3b0601c,0x11b16aa7cfc57aa1d5bb67d93c9211ee10aa696c42bfcf2263004a48e0df96d244db21295790d64023528bb56694c53af9fd0d4cc2ba4f1d81c7448bcb2079328063f417dc39651833c1a0),
(0x14e02236276098e8e81e72045fb55a7e3687588219e58cbbbf4f75639b7351c534ac8cc4e925c44f4e83398b9ad95b1b674d241bd0a744e6f63ddd77757f1722e97cb55e8af885deba78f15f,0x64f6210c47caed3c7e21285901b2068273fc2ec134c153e2b2615edba2188ac09d3cded5c479845e3a535b774df41553da235c53ebb9e717f5b28935a9deac1ff3bca4605dea9cbbcea52c8,0x385f502a51365adcab35f4a347f2491b4a99392b9133d9db4096bb2617bdbae926bbe07d0c6ee3939b07051b513fc2107718c72fa5c5b60eb764988bc975b6f3c9b41880217e7cb028af8a2),
(0x1f08f4f5f9683a7f03319f3f4a0ab5fde096449363b699e67829a594b5a0f1f47a91b35763a5480c50cd3ef2a65f54f33c28684b9c434d14ac75dbae76386f12c2db13b2bffaf5dc99aee39bcdc4bd,0x1c2d9eae6dfa679d5141ce7953d54529adb16a69097bd80cf5c2f9fd0a9077d44562c7d7d2344c7d1f14d39d129cff61a6d795be8be56b71b6a1a1022a92a46c021e77d1846c73f997554a74a08f0a,0xbb75fca66b09a0cea597d694f02c401d4a25a208bc532bdf2642cc779e9e9555b930177789c752f8c442cdfba71842161e33dd0abb4c63a57a8f2a63837a8c1170c7f077c93c41126b98ee1fb5edc),
(0x26fc891155abdd8471fa7265e408360915ff0388e22af3ff59eb7c716db20b222205cf6d1e623e5ffc3bdafec682e3723c541b4918b8472940aa7858baa2d5525fb4d1d6cc39bfa78a7a9b087ab7442b5908cf9,0x1291ba7ea2e24442e8e87f3f240b72c6e5318e0948880cd37541d59f8965f2201fa294696b7d1b3363431bbbb99777056d5b875ad4339f2a7ed56274ebaa0502151346d66600639f269e9512979e561683e6df8,0xf5fa8efb975ba25752c323b869699ba53e2199af3ee3f0ed00e1ec5ac5a8e2cae55a629152b475898396e5ae683d12e80e028be5865581b0113ab8ae3fd2a5a6aa6af9aa1654736f16334f7907bd0490880b05),
(0x8d5370ded68f03001d2bdeb15a9dc3e0efbc6cd033dbb47da5f5a31b2da5685bbb550feb8e24221bf2592093139539f360b3e74d4b9daf35a0da47dfbbedda628fb55c5a97fd1d6bb92d23a0c4c0268b588263dd,0x63132b7483c8ad464620b1dfd8674ba545326d52cfb6fca80e99355347a7988c23bd5422279a930da59bdadc4bc09c9191998e27542184bd9dd6c015b4d3c5ed755d792886ec4e1a9ffc86c13c50b4246c0e9f75,0x5164d4148a05eafd31b5e7407b2ef7129f9bc242b316f2034c888d2296c4893e20b6df6fa34d05c4fb03cf1a109b7cd95bef6ffffe17a7f37671097b13ba9d04c1e48a07f4bc328071c6850280430ac9ceb31c45),
(0x885b81e70103fbe51c2553dd1e6e37fe074eccfce208fb253b20005f390a97b081bf125c4624dce8f6d3fba8de56be94b01c3c0a5706631d56bdb0c961e80cb7593ed077d5e99f51cc4ff79f7477f58f3eb0931663d,0x0,0x2abebd8101aae012a6fe7e255fbd5f6e5d503eed9129abfec2e5306e22b029d8946510d6b88e0460a63c971fa57963583f92ea569d39b86bda01b14a0b98e762b57f300fd6c979e9e8f36e1d0c5d308f37d85f2a746),
(0x18438dfb10b8132bc05093a6b8cb277844b1857587f1ee7e0b8fc956f1babeb6db4f65aab1c68d5bf7935fafc9960f54644d7720718c9e6dcfab1a4bd3af8921e69c304f6132c9035932c7973ec900df561ed7e012810d59,0x133891bcab601dfeab82ee56a83571e364f0bd58762549e0944cd163c1d98a574138581174312b9e1e3b7ad5ac07ccaae96f3b16025f00268272c6e51c61a09fd00a41ebd96220f001b196779e7ec7f9f3cc448c75a703c,0x5fc0d802b318659d4161b06ea6c0cd7c202f63e0a4112c3c147c729e3a5c50abf993f608ab3873260119d6842d1f48613f2c0f292e1624df82f50c8f69b0a1477a1c0f427eb286f75b78b07a1a3b7d621ec203793641351),
(0xadde183215bedcd32e839edb7f176ad052f0614060b2ca058851cf7bd24facf956efdd1ea4497dc203f36636aac27078063c0cf8b4f992904d2b5a8e93ac483f87423f27a09098b4a9e15113bbcc0c53eb93b46f5d3522522b819a1,0x7f5e8c2202f78f952bc81ba90dd4ec97882cc6b33f82da3519457342af36b0632c7c73298b622353ea0ad115ae20014989ee10a19b7ab462745f3ed7d544ae3f671519725421dcaccd03561b20fb1d286bc0ba2646e6e0a7a125ba9,0x8e77bbb6ac6face23dec66f6087502caf9e0164e0e4167a49db1bbfaff070e6be630c1dba9cf6ea83725e8890dd3b603074d6cf2af7e24e63ffa64f9da11b8fc506c2bfc5b5451568666202a98e926dee0f06a5add2ebe6a9c3dc55),
(0xb565aa0e1402316f1743abcf0845c84d61c1e0748c8ad4277ae7bb7832eca68ae0b8cf19f19e99035883730439924c8c096867aedfe772fb79574e211f1b97b2ea25e5f2925f3a9a7e95b5af435aaea50fb868c54dbc31688eaca011a9a3,0x7548cc1466d2316a14899908e8470c6d75a3177ab216165c6df7dbd15152a3d05a21f92b6ba624405c12b5a689b299fb2bf251aa5a70a3094b583115e4ce05efcaf3b432ee1c122780dd31a8738a8a85ad33ad651bb2fc7667877563ef8,0x130d8d9aeae3f7b66819dc694f9ad10841c8d491606b7d1f54dddea6fa7854a42f64763ad234683bdf8f965d83141b9618615f28a900f95edb818dc5c3495b6252f14ea76eb1a72e1bc928a51c91e47a8de6823e091541321f9099997f04),
(0x48d053c799026ba1035bde67876b1a000baceb31a1528df3bc79e8cd695d4bfa09236cdd64a0ab894346916be367e9a1f5491e442deffd280c0a705399d22b2d20abe5788466139fcdee4ab414e3eff2f43ae27ba5e131b1a19dab3d1b580aa336d63b,0x193a4852654b84ce8547c14183e93911987abd4b3ef24fe7d3317bc191b6d1962a87461ca8a93b16c460ba96d1b5709d39aeaf95e44a5107d755e3a638fcf724532cee1c1252491faf13ef5310f530c45468f43f9f0a88cb59980e6ea9600a0f11df55,0x2cd4d1709e75bfc7b451432c46af1884a1b92be5dfd5e28888b37855284934735f4980f92fc37c009947c2a0a03c782a5151294e85b33b55853ddc68f821f33c25aacf99dd4964d7e7e7c3ae115535a58d1113cb228619ae652a8d3f6ceb934843c027),
(0x320f39993931a9feb24f28e72d19a1e00806e1b21ee8c1979193d00d3870243be6485ad8352e75ee5e4083fa2c57709f589efd897e9dbbf3809f6eeaaba4d91c5c66c2d38b4c9405aab2524a17e13ccd62988bbf7bb5e54f2231c7a6b977643f82098d3,0x6cb1d96ea50388d2d64b3a29f3a9faea039863d6872d1bef4f412e55a160c23ba67999c62463183ca825bf089f8adde27881ed144a045aa0eb531391a6c2282983d358512fec178497b0db0c826ac358f5dbe4d8544bc98aa1ddd99d723dfbd3965670,0x20bdcb6eeee70e64b773f340702938e994b589cf2363cee35e1321110b07eaffca3a209071ea6a79454c742a713b86cf2937ed3a373bcc44347e2de3524badac7390ad13a0a801201f88d74c87b28f23a0c933200edca165339fb5ffcdb8e442c9a264a),
(0x710afefd3a7d91bf0d34b71b923d26c693b157be2a8f581d3a2e5863e1f20707c3f811433035b1b008686305bd648614c79949aab5b183cc4b74c636a20a765acf0e012c28058c2389195c38395f4b9090b4bfab18e3ceda58c6cd3a80c12665bbe3470d9a3b41965,0x427994d206a1493e79201ac4f60fcbd4e91bcf42270507190172539b979ccc3faa89c8c6033b7ac1301863b5945ed60d79c8e6562a2b4f72a34ec6eec6742a342f435c3a0aa0abfb30bf888798caae60d543ba9799ee46f83bb834a1bbd54b84bbd083950490bd607,0x37cb6c207e9672786adaf2acdc7cf2430c58f2ef67fb8e8fc373b97265be667093ad40a6b74ce321e5ce7d977a186242ec6a9858532b0fb53492d38a519eda3ab4000e4db10fb1019b9269ce2dbe42aa226442d0b5a5a6b9f934db6b5f40ed0f429bd288c2de8bd9a),
(0x1cba3fff1d11596df5e483a0f614c196c2983748ec0b93cfd471375729133c3c9f938e6e0bb4432ef8d0fc1b1d4a77e96f9dd2d62d7bdb248b2996aa2f12185c2c81b4bc1ff61336d0828268a5de73f49dbc288d8c6c2c74e8150c5604e66bbb64cf50485e2140791e52c9,0x14f536f3b8c6e8ba0e028b0a07c0c5f1f402cff9bc1f6fa0ab56afdabb6d003fa9057b6536a97609b68a054e965fb36937686bd2cc31f2c41e887e0f80dbcaae094d2df9708c26dc1f3e9cf3fa7b0ce90da5fb9a1ce5c69bd15e2a75dee3a5d6652d61f1c7b7e048504480,0xbd5c32187ab1ad53add82d829a47fd37f78c937644dc079a1efc49f45b0864825de1056dcb3cf5a6e91389ff3b11cec19ecdc9f215a993c6ebb9d60a044e002e8113b5f9bf71fe8c432df3a9b8b177c05b96b9b5e946d52bb3e752c92e6bc26d1e7d41f8e8770c82eaa7),
(0xf42f1ff877137826aa165ed82bb06d81760dd5ebd66268668dc25664dd2380034c663aa7637c3b0f42f05ee678f8fb4034bd801c829a30226c2bb0abf38fd9084447a7a85a7df8f199f6793f1e65b5931da2b9ddc3eea50a229b2d79abe2d7dfbeb33daed7644f324c7a855,0x13dcc0eaf137247e981c5c6b1a9bb72891bde85711475ae46e6322b4ccd6b67bea86714f880a904c0d47a8f0cddc75aa6526c5622bbc4b8d20e256b0fcd7c4b183e94c2ef35e83158d391c41acd9440e0757781dec9faf96d81af2dcebd3cd4fcb942329c8828af6c8d7683,0x6c05200e1da636a9761e931ee04fd62054f028cab22552212ef3e60d5abb3fc2eef6de1b3d390aaf23048cbaff77b088888a8fca4c174959b97f1110f16bb4013a5b872847ef4bc8c0fa4c202069e7a1ebadf0b688c8a4b315741bbd810f386648248ad26c39d9c2e721f6b),
(0x7a31da4f1cba0e1bf4b4df74abfe6aef854730d34365792ba46bce6edbcdcf241e8e07156263c397bd4cd474742ce3eea7786db55c5ee84ab4f410743b7ef790b6af477fb3520deed12337fa37b437d96720d56c8ee518d0fb9b2d22812f51724d03cfe98267d2867a960edd3d25,0x2a5d9b5ed334f175ec78acd3f8d8113104a70c43b792a3535c3295bbab221f872db7d9a79d03960edf071b5a7a787ee3c9fd2b1ad8b960634a5019e548d9be08b2049eec247443795b223c8d3016077fb7d748c4559c1c41fbe50758ca5d40498cfc2ce6ba1f55bc60caa39461a7,0x44d2d3e0491444cbf6b99f2ecaf5f483f9be468068ea5401542d67434476f950bd3a5b8a525c8fc59403cb92aab2f7aac77701ba0db644dd5fdd381683f271cc9da81b2ae355875a523e4c4c142db0af1d52bfa51394b917a82d6b3e9448709097d1dd514c01daf0838241ec4597),
(0x15f099374845453c057c4d8bcad23522bd6c9c9975bfc10ce49338bd1171a0dd22d8b3f6d21c2f3bfd77c5d96bc33caba59fcf52451fdccce371225c6a83ae35e4fe8ffac9a742544fb1fe40c5243c401ed5144848350489d300ed7ef51d30e3797f45f561b46668a4d5043f29a0be2e86b,0x8bd1120a6c31cf50abb95731208803c245d9e215d98ed6866db6b3b49a40091e5473cf4d3e6eb855c311ce5e435b264170a4a9b54ec2cc956dd1702e5aaeafd1537fb58d8fd957ba7b82a619d54747f368a49feb4c86b04b0dcf74ad519e6fbf0bead7281efb8c8090f53353589524618,0x12e2b0a3884ae8582dbfe4d8962fbc2a027726b51589f8a526b5a4e7b645f9c79efddcc8016b83d75b6a93c572c475e8dc4048c1b51de8ede345b0997159ed4959780de91dae6bf0b8cc8a9293ed4f5f00a5007f8ff098145ddd878d694233d3cd5d1f4534985ea153b9e8faf3f3c68e918),
(0x7f6c35c90bc9a7037e0e51a87cbb97c015d359713b0a5f6ffd9b26e0549a54a2d02558aaa6510296486fd5ecf0fff3d91d9c29839f7f8edb77e67bc0031329c33832c1bcdff4db7c1219c36c769fa61ff6ea705fface69cfe5db1e8ab73b5b51aeaaed801f0de9d1cf91f2749393e8bd8461e94e2ac1,0x52f9ac341c22c4c318da5d24b2abce34d1e2251cbbd806b82d68005de2ecbe48033c5c904a307fdd369eb9c26fc1528e2a146d118c15fa6f997f487643a2a55c13d628876857792d4a493639e3186ab73c22aa83bc4b0202de8324c65aa246b1b9d9a287b836437d90726d8e4067136a8f6e31992382,0x70ebc8bbe311205e9d2f612fe255be6d3941857c213ad0d5a293106a23622a595a22192685136a21c688df60c208375166c2c611b656fdb55656cb8dd52e8eb46fd78375d2db67458a2b93cb01ff7343ae12b0a800ab3c89bbb5d10b507dc625825d2a9ecf1911371113b879519c6202fcbb5228e857),
(0x1eb1bc495373f4a0399177a8fe78bb8994b6e953605ac14c07eb9faf833fad7eb09482c6a2866727f4cbb8e8a88038fea211bf7cda4dbee8dd4aff19d000d51bbe02bb56f759c16bdeba9e5a85f759edf4a537812190b984af47c53c0568775a15350148baa0d0327ef99225228eb4b1103dd0f4fd9351fadb,0x0,0xf29c2fa29b513d1ec9729bb300b78162c8bf87364f19f6842073ac384ebd7d114b1f465e8b952837874e03015f97d615a92e46e5ae6031154294bf3a697898764991a51e7b9469de3d56e899eb7ef200569eea1e090b9519bba35c4df65c887d344de94c4146c1686e121ff52ce98f433101d054122d31b21),
(0x3f1eb4cbedcc9c3228afab62fb7ca90f7f3b6e3ffbaa68fe99ec54b966b6cdf2a9cd2575421b53547092f3d09f06f880899e66576f91948f29e756fa156652f78c3a0a504241bc32370c03b1a7445e61dffbadd41e942b645ffd0a8dc44b3a4acafe3dcf45cc49c5101e02493458c952d47701619fa6a79fd5e04cafb5a491735,0x0,0x250b950a68d0f540f2efb4b540d451d3117b3b154f21851f884a7e9734d093c02a60532415cee46964dc1e64b819e51755eb0a6918501c55ad218b1ce3a95d54b246baaf17b4e77d1a5918586ed612a2279667e5b50844cac1442b86490082d5b5f27541d50b5a756d1e1e487464c72160ebf54f3883e3cd14fdeea0ee58f31ad),
(0x7e3d6997db993864515f56c5f6f9521efe76dc7ff754d1fd33d8a972cd6d9be5539a4aea8436a6a8e125e7a13e0df101133cccaedf23291e53ceadf42acca5eed006fd5d7ab8f93b2a4446454a63f0097558c6162ae0e26d84a2707ea9986995ae7abf0e31346ea151ee8e22bd3f48cae1b1eb3955ecdbb58be976ccaeed6e87f,0x7083bb98a6caa4a5e1f1ab45e735b7553c39d18823e587b7db394c489865c6468907c4298fc16b8d6e79fd1d71b4a5018be43fd0bd02c8b4d75afcc7c5b6b7b5e3dde7375153b870dc7e6be379820e188bb101b53f26da3f1ca87fb9dfc5ec93e66c67f881d32f2ca11b30f1e1dc3b70b47659acde7ea0fd58dbbac25d7f37f1f,0x1bf13be2299eac7d84ae736db5ece44ed743bc3b2ca6fd1bb86fd9f56b94bfcc2eb029382d8f54a290a08c78e3ece6aa20979694f15186ac167ef193b563eae3e97a88ea574075dc12c418be61c46c8ed490587b687b54d10065944c68ae4a7da460a8970a32945f6c37f02d08faf8718be89fd4d638251f5b4a247f6c607a7c8),
(0x3f1eb4cbedcc9c3228afab62fb7ca90f7f3b6e3ffbaa68fe99ec54b966b6cdf2a9cd2575421b53547092f3d09f06f880899e66576f91948f29e756fa156652f76d347052eaf0bec1b1d253fdb29728bc9e004c89ed191f72fe40492814f78513321415e9ad69aeafd0500f7db6053adabb2ee31f1a2c0ea5fed1e5ee55cd8847b1,0x2fb6ad004830597860b134dc3008b732840bed90c38d5ca7a0eb31f3abf91b2b8f5bd2820b0697d1389602ccde386c12ea632c2248e96a2f8f84770bcfe7bc9e4e4e38cef426a6a90c0261be8a87f899485076a9055161eeb06efa204349eb2f7cdc964f54d3cbc40c8e03977f0e44b6e04bf420eecd56eebea077987018db12,0x14ab808f6f13fcb0d9607d9576b495629638d295690c0d2db92b5a734bcc6a493c22213a48dc7e6cad1f292dc02b1bac41c75300f2a852437c42c7b75e792a6a0a6549fd3381f7ea262322ac0d971123c4deb7332bbe179cf2d0a8888156b5dcc9303c5006b188638f0defd48f6875e6c1f27032f8ab103df64c8e61e0617329c5),
(0xf644e23c313c26db3ef8c2befcbe9143d3971d44c56d45a9f23dce8851d978677625e840deb4a4c7978d730848b74e0da664bfa1b8b5e9f1fe2db3717cdc0f5de870eefcb2a5a97216147f058977f33f916fde0b74ba34e071aa851db85e1e11a46a5fa4354d43fa121624e0f3c3d85ddebfaea5022e36abf1eb5f4bc4793e782871d61739,0x86e12ada85faa56826e61e0d9b5d32bd3b973c8703f31989d635439d8d8f1397ebe7c09f350708c120ec0cf071ee7a659561428bd64e35708853af9d2d465669eea8427a7db9f6c37a7ac4a29818fca6db78e228d60b2b133fddc7973ed03eae69d607827393824879c94be58f6d22dfea02700e096551a4b63ad13913624a48e7c54030af,0x9d7b5d2aa3592dba6a8ae56cd04b1626a2c3ab021ccb2975e2ca45d05be745e4fca6bf09949572b2eaf319beef0d329b16c5a216769004405c1d38cc7a870f1cc338ece9d9b438551cd610833a3d298fa26d0421b5de317d1757973dddf9ef71fdb35bd14edcd06a558c0413b486e901f9255e1f8cbb4d3719e4b22dfc59e1fde360f8f05c),
(0x1c381bbb9083927e6a31c96cdc79233945064bb9dcb42fe5b6f91448ddb329763a77886d5d880ed5d8ff334de152ead478bb58d08e73271589616aa14767089eb32f18710c83789c43c74bc7e6c3d69a4c751f5e63997a4ba7bb163bd13fdae67b3e1cdc1963c6746cf08e346edf90b8beadc98cb60ed875e10fbbec407e30c1e96c791a56519c1c80d172f,0x3b7313c21af70fbc53d62fac532f4ac6d7a065fc305e5baa9aacf37af3719c6bcc642a7f0db40f0ad597ce976e2a143244f4bf5e2b6cf461212b7987c1f370d56ed747e2aee3e3052bd7b0d0e98ec10554d1ee92ea5bbe3e75734d087c4ebd5ff5a41cd5d1b4512643f452a7f66b853fa9a4e80053c314d9bc6ae7a38adc2bf22f336ab09ba1d153d07331,0x16ddd60e3d3f1e86daecd2dc7952e4b242407e0413dc1f48d740327e12720fdf18f6faae633ffa943264e641ffb7dbe25eae6ad8ca2eaf6b70d2a9e657ce7c18cdee78d4cae80363f10fcb88235af61a71710f350b4df5adcc929c25b78711133eba88e054a52ff58ba39c73e190bbfdb6a3ca553948b0b0c05e32b86fc9ceaf7a7a4eb6fbb8e2bf84415b3),
(0x1e78d67259dd138061cc22f17d530ef92778fc658342d2789dc496d76ee627159ac2736198af9b850b8212f668fff973cf1ecdb7b4d2788451892194878a525ede9d2af492f332309c8ac0f0bd7b4cd188972705dca20ad8cc8d90e4877e82a1b84826b4de64b5e88241383334b1ce845f44f0c90f55a2ef3323b4b80b499009d49d46a9f70fbff663133e253f,0x0,0x1175d99ab4bf414c37c7d1ffbeac68ff876f39a1898cc537e1478a10b62911e06e945f89a82eac80a1d363d1ba34bd79f93b1c69c4c6d750f06d97b797bcd1337c46be33f63ea51e3f5d448318b185182bdf51798f8d72472d404e989e3682751540389c496d6769cfc69fd76d64a44b141ca1941bb6deed82211f380c95e876a6bb52c298e3bfa15a09822d92),
(0x741207d8528c38e86484b29a1a7f0068cc7ab8662b9be7f3aff373115a4c6ba02b1dedbf20b7e7432775d67ad8b4070f4050355860a4334f03137808e2c8c1019db46a3eda3e9a6a31b39ff6bb02c8f56e51c5e8e30370904d4682b8a74aee10f8d3d2389cf0c1753bf171105104dc3c5da3202f8442c218ae7f3d671f26f0334421323962750ad93a73755b775ad,0x42458018abfadaf962ac5fe51fe780404314aefea1c8db919e9962533deb8c3e8e3c912f78236c280f587ef247da7934f1ef7420a8011e384c585551925e489aa22c2327935d6d6da4e79ea939f6f5a6d5e44815db7940a79f9ea07f2f0f9b0c7f479e1e65694d62f357fffe620ae3ea429f57d0bb1317495f05401dc4141c8f4749dc6cd9a2c3cd4e65a165b6b75,0x227f941fb419c2c958a03b51281fd6ed5978434d59250ee3b04776be1dd9d6fc2fc0355bb75534fc8697b957b1a42a676900b9db64dca6fdca607695d47666ac665c6221106c4693bbeddaceea1a08ca15f1463f4abd5b3bbe0e7c4f0dfaedfc08bc82a35480598d1716e919b13d65f65018af7c839c4ffefb291a7f1555e0013515559923fca18c4e84cb4065c5c),
(0x20aac18f52394509646497c3daec54896c98f5c029e4b4b08ed7806755ad17adf9683ed5bc28159de2aee4a28e06d0710f46e86d9e4b6dfb05a62030e105ba1fda22adb6491b7ed759cd183ef83635e05318bddb2f2fa742c4cefc5ef434512d214deb9fe47a26ae937bc18cf03c431b9a0973be770f64ea2a9ba6ebd472f0b1dd49d9aa50c5454f5a08fea9e2d92a90cf71921,0xa5f63230540325714f87cadaf85c1c7e210c852373d92167844b966092da4cf8487029a61c03ca5b41bb7c56a6d784c59002dd89df1ae783bd5514535ea53217c38ab4bf3798111f9bfaa23ecd1681384dae3d2085d6cfdf72d44ebf749abefbf9c5c1be39a5a7fd81a43700d6d93662050a9c07439f0f44d1ff7675863cc36e05c6f4e4eee7616d12a2aca466deaddc6e293b,0x84a0431d7c4486197961fb8077f5c9cf5117a6b000accff4ff0098f88607bedf85b47369b4c3f5704e5f2e4caf56de8bf85dd6d8e6d2629d70f2502ae0592bb49400c3c82bf4545e455f5afae3319b375ae862f242bfc1ef3938a1f594fcb25f8f7b9a8e96c7d739f93134bf9deee53921ccf5cc9af72573fb359b8b4fbc501152516dd11fd3cfdd467c8ed676765531fe2a69),
(0xa9f8771db7d1fb34de5b65a70f15a7db090bdeabd9f9fc26a7394819a9c89f3535b266f0170090797f75fd9dcafb748c437cf15a5ba0783e19645f7e52d1cc6dbafc6fd874630ff87f3f3091e5d4d5a017f39c611910a84cb0b872ea6d29681941cbfc42d5489759dca8e19a111f70569bcfcf481f7e7077f7887cb995ff7286a9e9b64e92e447b2aee4597363358a2a1cc71ec4c3,0x20e0f3dbb028d3226f941bc041a036e35157e3ed4e932546645140fbdf34050d8754f6121a0b9fff3545b93c155cf852217fe14b285d155dd06a3abf6e3e64d7c2dfa2a0720dcbc262be218ba902a2eef33345794bfb0a1ed522ca8ff0f09b68c763287f813e0b42a86cecad9b353c5e23a7710fafe83e1b25eb8bcd7ae50723a1c5a3b7754413b086006eda365a856a4b148925e8,0x6f2d8c1cf67e32dd299ac6c80b4f36d5cf61b1066d9554ac9593b058aa9549d2dcc02de03d55aeafe54d8e07df64de696bf25f6ccf6182d1c9d81dc5fdd23250d7e91d3c0a446707373d72f63383135d3a7e31bb1b02f8179acf8253f28aee6d9905da8b44910c6070e2a228c3d7e8db1822ef22f64ae9e8e0ecdce6c8f7f28ceba518a78cead9f3080e1cdb399add9613b5b15e22),
(0x1b0ba5141e8bcd74bd919300c10a76217e447f82604322fb3683c154f56008353b774f191be8fafd15240a46e7985adf818d15775cac5ca2019254a1ddb59a0345ccc2dbf524f33e8e5f5207988b5a6cb9920a26f2406d1592b4f7b25f91115756191e27c8ab6ca5ca66dddd7692adbcb9bd581d3b41e3f9e136f97d9d153bd1113693c86e31fc6c4bb2022569ef4cec183cd3136cbb3d,0x1528b4d7acb8833d63d943272bf2e0b43ab81e8ccf04d4983e1cf38a5d9aa40e1423fbc4083493d02344cf9377666f308a1bbf335998fd374f0d8b0b598b74428cfc2d7ce5068b2e9deac37e3447174d985f230f46bd137d4e16941c2dcdb6263f2cb7fc2506a3b62a0153778522020f3ab539e2578570320cdd8d9b353e0049682cd50f01cbf048ddefb1e9acdeb192cf12651d170b28,0x5e4fa3b38de09701340b1c6c899968eacd7157c6c96f0c3a0c0b9aab97c231ea5a23aea6a52ce4a001e14879dbb8ae5c830bdb4b1b9fe62ac2f7fca131330568fb8865d6170198e3dea8bfef7814feb04a40d67a675312510de17916a99fe98d8e19fae907a40cdd33024c6396a9d1568a35165c58330e5cb6b07b5014ce9f913d083dda769c41ba926eaf5ba227b92ca418d84615281),
(0x13f6c3e4268ec6223dfd24ad28dec90457f0cfc7d4eedac2c3c4f86e26aad9bb0c43e119fab545822012951a880d1b4737050ca2165f469641ad3c1b263460be4dae662fe5781d12338fbe60f631216d22ec61e3e827294c75b48d90241c3ba12d12669002288e22248af5188c81d7856ebe012e7a60ff25565a4f3edc4076733131c4be9a9984fe79beb54282392ad7aa8c5301c162bba431c9,0x1369cab7f4a8034a69ee16f210abb21f623450b233638f773fa170cf1f9cc352d044792645727a9fd868953a1600711a8b0c218f6875579fba32b7a74f32e95a830c96c1f40f6378cb004d05efa152727c5937a40ab092132c1667f3e682b1dfb6acbda4773326a3dc69d2ae4b90e29218b6bf8a1637bb104517c33b1fea1276876d3ce4e8d8952d2de6ca7cd71fe911ed1b89c5e203fb943ad,0x13b274371cdb5dae01c84b75a6191701d5c9e48cb41b7cce948b85e0f27adc6643ff7ad3de9b25107d686b202e9e38b74f7aa5e8ac0dad0f48554a12da905b14c55f983bf71e907218baaf894b67ab02e4ab95b8835ec6f7fdfc1447a585678291df4b35cdb3ef225261a41861e4e09decd95d075f9768b6c15325924a1541289d027dac4a5ce8dd921ab5d0ac6c5f7e5e5037ae95a67a35ef8a),
(0x6761cd4089c689705a95700a1bbb30865c228bd6f2ba709b607c5e4fefb2040a2a47bed9f24fda119e1a1c82752b12bf0db1a3e2fd4a39270688aa0185b986d751454490d4db2e7c4e75f5716cb62b863cfb16e434adaf582d8bc2513b515524bb6f9ef9adbee9843fd065b9b947ed093c10eaad8894fd5ae5915f81c32c03ca0dc2b355845f2f5d36e4e5587f8082d32dbda0566a32b598b8a239772f882b,0x391860545eb6acd64b48ab4083bc427a78854002ddbc35b1a553cd265b8e8b051a46950336f1dc15ed9870ce1d53d812ca581d35f7ab198695724294d6eeb6cb19805caa6c81a51df5b5b17a5e5a0bba8cb245ed6ad381d952e5afaa7e6c619406af8dec316517179b604d6cbc99156f808490f2b9288a62eae7359bd10d4604dddb9ebc83f1d41f4302a1d9aef636d806af40fe96d6bf3a5a0465f959454a,0x3766357013e985251a5a286feabd352b221837175c94274e43768052ddca9bcfd483b98434d02e7dfdeb8ebc4e648aeeb1e9aa0b354618129e678dc1cc4231753579f48e1f275fd8127dc840dcadf80ed4cce5e3bc3ddfe4874ed4b7a4668fb028283e2468dcd8dd2265c52d96533668a9c2fff09d36a6ec73582f76afe0ff613bbe56392d1abb228ae2fd91f5fa7d416399997d34079d840a65753d0eedbc),
(0x10953700f0ccc718ca219c73e504f6a53af53511db71e3bb6f3c8b5c63624a24844e6576ceec75de3af9fc667d4444c85c4ed866263e42305935fc394c5d68f7387f1d67e768a7899daf7926c526398fc835781b849627affa3d1637b9b345a5766d40c6d1d6a1f296ffbaf874b10c3ee448f7f57923e43ab493d031b101b3f1dc567cca6d9a7be30eebabd5c6370a9bc6654985dc4bc311152b774c4fa84e947499,0x0,0x100d7fc0b91a7a9cd72fee83f059ae5a12e80a667bb80ca71f5db77a6e7b09f2f33daa284bf9a78ca5153ee3ae32a24f6dc1c6d2b9d3863a4798eb0beee8167fe6ce39a5d684bd4ad4190e6a0b5b870e653f2d7684436a576b75daccff7f953236ca6fd7f396baa436e1ef081874938d429a5b9d4cae7ddfe869491c145fbb0f0a321ca55ebc7ed03506212cf3c217fd8b4731801d1b2b805500ce14220e66e667bd),
(0x8ded11c10ce89bfd29f5aa03e5157af02398a133d523bc112d072cbbb696388e885af663d4f9c4c8fac187312a1b48aece06ce12414ed87bcb8509ae6493755bdc87ecac4588b1e2cc90cde2d15226a59270240f5068189d6dd4ad634da1c164000df2ad1ecfd216c630daa23f57f3894f7042056305fe4c7441c96ab7bb501a9707e589fb88b5c76b0b38409a34f5057716837731a47d84bc4c209f621fad8c8767b1,0x0,0x82b1639a9d09b98841db1307a4d41e5b42548b9282d2269b61da4cec01ea7cfe0818eb019f22b09b0f0026b5c6f0c9c4438d970119bf4a256749e9d14da6776fe2ca47744503de26a9f9b953727bb48c769b1f41de57c6c3513c6b5cef2c81e907a0f0147993f82e9ba71930f516313e72db08c8dc08a3005b5dbbe2b1c01f16997d2e51040b66d81a21a48b9507595feb846a1e9d9467c28ed35a05327df3f4c2d12b),
(0x132e67e67431ea7085d961735e66fd58444574ab7bc31dc5c8ac29e1d62c59bcdaf778e4cf1061a91e51ae6279bafe683827c7d6f048a4efe8735e61d6e29691db3bc9658a4608b2db78c992c2df0673e037e68e6878d7db7e64373bbcba4aa58bf25b5c618aec184a3e26ab7725b90191d902334752cf5fb05b19b4d3a57c42ecf261f55d4d2d25f3baec3a84e21c998eb5f4c11e421a827377fbc5cb07dc8d805c1bc3a72daaa7,0x26092f8bad35433386e6691e7cb87d6a59ca4abba13918e05ad171787fb2d416a9ee7f6e275fe0162dd7661566a693bcbf32d4fc76513607434daeaaf8a15e5c7b1323f90aa7cfd3f6fadcda1e6fe6a3ed17d9d311bfeeab9bc430d0493c1719904c8d767262fbcac168b78bbc6fa025b9ea0d0a895492b490aeddfd04987cfac9f7775a2711d9242f27eb67bf6c04f9a70f79810f123e8ccd84ebd4f0be85b6370ee07c13b4c5b,0x98023e78f5a09b6ba8f58b92b39f372dfb82bd759c2cff919311193cbcd65d77f15be590582b8d27ff0fa5f573dae66aad87dc3b812b01ce87eb9a28bc0103f32b8ebea57fd27963e4e417d527ecee15ac21447892b27070b190fa9ea0bc138c94b41d91c71a5f26c42524f859708aec60b03f5eadc9578ab7ef194323ffdbfb260cd2d2f6e1d4e9a6dfae129a73544159a72f8a33b8d01b879efc602120932ce47503a538785fb),
(0x32d8b4606d33819352bb792031a26b9cc5813fbb9d3a347df4bd55753b26b8adf0608e163bb4287321c17ba2405e79a8428dd228385ee165cd152ffeae612b8d6e30806142fc4efbf52d9bb8325a1da8496fe466392a8a384c7d8d2423fcc7f5e07c9645b05c03643160dddb80e2c6f67e8c34409516c530e26c2648147840773ddf73f0af3b4e47711653f495ff86d1131d6cd3ff4c2261d4bdc732078d833feb23ca6cba8b42b475aa7e005bf9,0x10834cb8803d9a5111bd30b7241a3a60dcba6c27a856806595b95359e9f87344f719865d6b55cd0676ccd327755c28bcd2dd792474656f87fa86c7997c766a98d883487749e0d76d1d2edc192c36ed0f8e63bd0f839acc3408eba1445f7ff985275918bd40c7b762de44091ff6a2b552549ab5fdf353b3d94d2fd19de1b31cdb84637975cdc2d018506da7a5633338d46eaeadc0f257d3c2eb1197450c83f47472bdc85d61367adca24ce326eba8,0x8871eb106870783de33c904931ed60c6f448eb6f839897636230c054cf0030dd9d26d9699a976b8fb44f9760e7fcf1fd68dfca1b9d532aed551e77b0667725e3c31f717c80e739627ff011190bd59b92ceb019966085fe93a7b48c9604c7ce07364a467619c27ca727051c5bfd735d783b438930d51d64aef15fc4201cb7d63da1b23bd56e6b412b4caa573d69884df2ef7e8edc5bb7597121b694d0c8dd71d9d6062f75b6b9b5d743a57ab3102),
(0x7b2cb6d1ff2babbcf2e4ecca4f630e7dbd32e4d3f22ee71710016c121ade62d603a10c15dfaab374db19e31bce9c2948fd754a55ed2207181e278b75af1efe2af75a7c10754f21c7b47a07a42e108e2c0ae1dfb04b0c0388a1a5354ef9ea10b3972ae6c82723e0add8a56b6594c00e8ddcbbaec8eafd12c86069d8687abac886f93f32dd75137a14d5542006b24a4e02360c21bfe3314a4b4f20bad046520c5a9ee357b8adea66d84e586e25ad3c13d4b9,0x19f43eaeb71ce2a8d5e333a3cec073fcd9b49c21de3c47e4258dfc6f077537a1334735dde8c4538671912d76a8fe78fbda91e4003f3084d2fb1bf8cb374ef2582929ffdb2c6ad6d1b8e6e001886037edec8116276dbe8d74fd1a45ac96c851a11916cf606629e1c7588faf1eedb6423233612387ee5884d49374bfdd4bf1bef1d74ca1200655602bbfbea84473517a8b9fe46a4bc3db7b9364aeaf2343563aff866e194f6fd11265fe31b15758e5ef253d,0x317a2f04e42368fd01587f70e53ec8b5a9b223c19eb6d90cf0eb42ce40b694a192ca881dc71d0610ef2a144e0508bbc3c73139d39d5efc31d9ac55c79175f52899a1e100756ca13f2d060e6a03c8fbe9db31cd6caac6cf8cac157914603df3143724ec999ad29714e762605428a63a8e24adadc172a5c5c0bd963fd4bbf5ee848fa9e16b1ca33aadc12aa43b9e6a3be9904df2764724773dde93b7b44f3721c85bd8aa30013b1f8008ebcf72c99a066ad1),
(0xf9f06d40011d274d398611934c326a099887635f29aeb81e461442c084d13ce170012bbbea882a80a00e795c0eafd3ae017d9dc4775b4a112a4011f5de468d924346753a8d697ff570f095bd5f10cbdcd25cf09b8367f2b3a0b1b3f8f5ba8412181198bcda1364ff7d02726dab074434705c5c525dec95f1abc223d2fa0a872768c714040002129b9b5ee20ed3c97bea0b415d4f9d1d8d62cc27c257c06e66fccb7c46f58e62aca1be0a7d4d8e813cef28503bcd,0xc5903f0e1f682c17ccf4a63d2cb966c3f571d4c03e565f9ee5744092ef0868e09fe7bed6ac7294acff941a2e28dabcbf5b9516371169aee44e69b59256b58d7c65bea8a78f41ab6997ddf5e1ddde34b9055df2ec818a75123c77c4446883c57435c490b89bbc7fd942e96704b5beaaa98e307cf9dc1c8d948928f13ceffff0a8408a2f8bfe90ab9df9ec421cefcdc9a14547c5977ed3070b657bc4558e2ba411ee7a2691ece6c83cec072b0fcd39670313fd6031,0x8d4314fbb9703f810799ffdeec729bf2387563ab6e0eb3fd45261a639d506743a0c8fe91c9a023e996bef0631424b6e03ba59bdbd0656b619b059978aba53ea7190ddda30cb47f98ea904c9a62c9497fc06ff3c0636468b4497a0f4dc3fe4612447331ecb0c9f5f1bd9ee126cda84efde7d015bccd2c3af9ad8c3f5746df6648a54fd377106470cc7a0717f53e4e4d39d19815a625ce28a8587f5c5492a6d53b44e1fba95ede2e790f2d43cecd3204dcb111d5dd),
(0x3e9537050eaee2389fc1e7f368fb6e7b8bd17d9bdc7dd688616b46255f5b3b2524af579066eb637b51259a071eb9e2734ba57cb12cef8391519af1ce48356a5b75d1084415545b0079411a99cc72d64db587b1679b67260f5ee5e35dfb805b79ffeccffcabb158114331262bed8c323986c524c6f07cdc493818878b954351bb58ef0683ed9115656a43f0aed302bb082eaf64ac8f67f4c5a9fbf0b29f168583351c355d15578395f648d0347376cc8631dd8fe74ee13457,0xc3c1e9a3ec8b540a6e1593fd3d7ce453c58db805023c3a36ca5ec231a6ee73bae578d87d9d48d2e942ddd0113f801a64d4eae432d9278220951c356f709fbffeb0f69df8037d702640b65ac6654d0e18a3fcd32ce4ec2954db5a200cb5ab0b730e3110d12ee0a7ce97b137110e932f67ab1e3152b46dd5657fdba20280b8395af45c7d7e129f3042273300151affc21f02076500f853d7747b60449ec0ad8a36157566c193209b7e63b5fd5a8432f083b8b03cb27ff077b,0x100f3ec8ea8f23cd27670b297e3d97c552c8f71c9d89514145c4588b1ee5d51060718fd8a6b5cfc2319c3c0f631e543d043336896edb240f8973774fd6aa54f80ac320af0500c8edf2dfb82080c7a6e9aff475245f6c29b293aca5c24a33d3d8cbc981bfe3205aabb2ba0390f89ec03f5fb8c5f2b8b9d3f1e166ec2a3f515928309a5bffd5963d79b8b64b8da8a83918348b469b1f013cf7d19602871de8e9c17b10ca2442850e2563e6a8549f6b6d06650ac8becd8329e0),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af305ec1,0x104946cd0114747b38698d0b1c6fc5b9947a9a8e86c2d1b45760f43dbd1c0f5c2f9f884840cae176aecc748468046cab0d864d6c29c962b15ff7d5ba68f94abd711743107ccc6a48871c8111d395b789b614f94946f4d59cf664e9746234deb9af2bf7cb4d7aa1f71069644950ac913e60c296ceb7c6c950d3bfb2bfc6e0376492f70132735da36119fffe354b08e385b18ab3e41296ce1eb063b50d2e82c44223552cf7d85f799648825cf142059fb418097bbf6fbd87178161,0x1d3f7500d6b587c5d52c3763a722196b5896d073bcc90951125259acffba9a68244a8b2c193c135746cc5b64ae802238dd98ca2fcb9f52b886ddac902f3370d4c330e24aa3ebb1ab781fa026d4f3270b0e2c77f578c310181443fff2012d87820e3c95d27d8443ca0e7fbebe32c3fcead21ad95bb81c0f0dee60837d81c378dca9bc431d09bec274c80680e009839f29763f3ff5e6a9c3e2ee6541a6ccef2db9fcef3ffdeb813b841f40b5ee04222edff7dcba21b1a6f54a6f3f),
(0x693ae24d708dceb60ed379595c71af0b3d118d88309491df,0x0,0x0),
(0x400000000000000000000000000000000000000000000b5c55a19,0x2c0234bbf6621106b34484e1f492a78a470febd6b8079ed04f70,0x91e25e6b9163399fd2556d9c9166da4b782a653aec1f75ddf2f2),
(0x3dc682613b4ca647c1e31f95d154cc66523cb4913d3b6399,0x0,0x0),
(0x8736d69e8afe4709d985d8e131ebb4e3643cb60a037d5d066941073,0x0,0x2e9b771b6c1d7aeafe57a6e211bc22bcec7adb4b947b309bdb0bf59),
(0x6b74a66a4609ae1232a24a3b48671d6d7c822753384a726af70881fedf98021,0x548d8384b8d39b5201f8b4f24153eecf16de3cb17e316f184f4aff469377ed,0x5181b767a4b17e081f1531fcf5d122f3484c91d66f41bc3995842c060167412),
(0xbc0c2339fa90f09fd89c01e7beb4737dff49ba63b872421e317aab48506c56a5,0x0,0x42b2cc88b326283cf5cb6adf3211ed3dc4ec16cf6d1f3dc7dd2fa2f5b29901f6),
(0x3532e249718957cda5793af73bc2a85dfe9a2d32e397d29f9f643bcc6c3ef8d472b57,0x0,0x2f45837a608611266754769004d422d2dc721fde933bc91dd8913d574caa8bd322a9f),
(0x542f20a1f4aa47933196b2ace66abda14859d0c7c824fcf2e095c1b4d3799d6367d36b2c05d51,0x49bedf8d56db5c6acd805d0139e55e69caeb0e91b11994e8390b0cb4038678924aad44816e874,0x23eba429ddfb75a304b4ac7d102ff00cc5f6cf74db616fbdb95b15d939ccb7d0911de4ccd3235),
(0x20000000000000000000000000000000000000000000000000000000000000000000000000b7748a4f,0x14d1a436bb086c64c8f5a78975da8bfb7a62ba0b76d268cfa01cf8fe71b625733e85058f4d14da2d3e,0x6ed655137bbda8c861c49dc2c8ad9e22162356a1447fb44d612a96b6f562971f094a141a594216245),
(0x33620e34105fe1cbbaeba2a20ea4a335448b06c20c2f,0x0,0x0),
(0xe6b505499024bfb2ab5ab5c4912f2b82cea03965fded3910137,0x0,0x6688a66c48bc855ad5a14556a5ff24012d6dec5e06773518cbe),
(0x734cccd6232201e04b50f3952e698550f8b48ada1295c7d2aeaa165e8660ad,0x120772fbd4562867776c8753102d1dfd1df685b12fbec852abb51b746cae30,0x115d05f37429b207f89a1136379a5208dbda43f2b65dbcec4f7f90f34dcf3f),
(0x4000000000000000000000000000000000000000000000000000000000000000b8391551,0x3e1bddf05d8671e0114152b7389e47e860e60de2773169ac020919c499cad49d1f3d7c86,0xdcba74f1d94f4012b1fa7673aae00d1b61c3eb979f54f93073501bc24aaabac6bce4a8f),
(0x4dc45b3cdd8af1d03cc1c3235f5ed20ffc43ed028bd07,0x0,0x0),
(0x25f8d21647c5124f2a9a063bacc2ded650d5f551ad31af084f8a5,0x17df9109bc68d631c7e7adb85fc091eca4feaa44f911dbe08ba7,0x32cf34aaa8731c8bfd5463058a1825b36f01f255fb61ecb6965),
(0x15f3d974e17dee95c4a10b9a7fe1772482699d4cf73eb75930d56f9,0x154c52270a5a541f810adfe89f6ba24e22ee808564842ac8f8d6171,0x747ea5ac4e288fa0bd60330a9b9f18f10e19f0bda68ac810e1a0f),
(0x19a434d7f4420e30bca3a16361eea242eee41393b48b83e14929523bb6112f1,0x0,0x171f63d70d86ccee4d1926461ed7b402c8bdbcde8c5c81efbabf58e75ef80f0),
(0x1bdf0dc564faa5c327273f3e11b49e24cf2708c6587d76886b5c02e58c7c86ec91c7,0xe4de70694c71d655e74fa2b66a5aa9d343ee1e5d8fe5eab4ad3fe6ea13688f5b98a,0xec69020a45d839ba72beacf1a593bda4371fa8c4c7572a9e9c4eace75b88beb231e),
(0x19404aaaf9677193d985f7b50cec8252db49fd3298d1c9cd51f6e04b1c7d7a60564a1f17,0xc7ab0c1e2c03bc06d6557e4e4eed16fa2a294a44235088c7d87d24bae15ead7b22151be,0x7b0bebdbace9cee73117aa1376b50f5b3c7b750705ae30af70ccaab1ed541eb6521c28c),
(0x1599ffe0435b7e297b159ae7e20e537ce198541743f70701958eeacaf0fac62592fb90f89d,0x0,0x7943df740ff4b9855ad4ec917e94403bf28e945e7212e7d22f30589f2f4335411979e6100),
(0x184d3fdc4bc6edeeaa784e44de501dec7dcb61058751082566d61b3ef605be951a4865bd27d,0x15b506cb81966b4e98016278f09dff2c87e39d20b6ccfd1d4c7323179ffe2ba61cc4a478bc7,0x1775cf66bf8573c35f67042404d93538ad0c1056b2c56ab1b8e81c8209baa3258f30dd1e7f9),
(0x164e442dd23eadc8ddcd11f011bb52be4ac221ebed6a150fb56f0a90a7ac8a909eb1c7a0f9beb936b6d,0x0,0x1540805c8c330705eff3e43b21974fba5de194e32079f60ffd89963dc8a64a2828b710cce2ca32cb190),
(0x134bcefd577a179050d719217857bcdec7fcf7b08354b3ac1c8e9f26513af8190f8104bc626aa4728dbb6687663,0x9108469b0df8119b389dc73df5f3ae69eec96175e58db3698deadad478df47e18bdb15e10c31185a043b3c5e41,0x48448e90f188372608fc1d2e66e405c402f28867c7f4a044d85b3724acbdd55f47a39ecce9b0e138be25a43f62),
(0x763053cfb7cbd053ef2579ed011964d488ed6d192466cd61943c08634298dfa6ee6f4c6ebf189ad134871c39efd1,0x694e747a61d3c436b9ef0d6222687851be9b6cb63a298b7235f7702a0925207f46a2644c45330e3f7fc72cca94d3,0xe8c7c6c79af2aadd4ae1854a483e4e90d28e7ad7f2dba6c4d9ffb5f2a7807b434763069ba28999de75b58c11d1c),
(0x38d706da17cafdbfa235298da5df1c518d3e32679b354d505006e7e0176c43bbfa895b81198e11a0274d0c49563edd177d,0x2fffb54bceb52e47bbd949a206891904d99e0d2732e3606d582e3f0af01d120f6656c1d591fad5ea1c4832b3aa94332486,0x19e8d6cc4f1c42816b04828e868ca74b45019da1cf04a9f4c2c4216db2c017d30a18e137d4937bc99f463c822779e6a50e),
(0x34579b9b78f4e1e4e4d2fbf1daf22d1a4177eec6409dfbc67575cf29841ba6bceb0951e746968494879f8112135041355f203b7e664e5f4b8b5,0x20d6c18c36e15d5501413bac78c007c531f361e95280790e87548aedc8536fcb089233ead6d770215d6c590d56d5ac92b068a1a69d9eff531e2,0x327813fda54e40cf5711035cdabbd93f381f9fa8a1e7f2a0d392ddbd4a034756749a4dac46b53012121e8532bd3bf0ee9ca20afadbc2335958b),
(0x6f3a2aaa6108600666405761f1429fd7cb1edb65494fb705b99a5838383f91b9dff2270d482c6a9da234dccd18b2833534ea5ea74b1043d15e91,0x1b1b1a1a78b3da56b37f8beeece3dee195aa6a92555cf8d3a85964ed36a97d5b4a8e5c23d1482f7c9610ada73daa11000d9772ea9c6ad7fe6357,0x35c9021b3d9c384e1284579af694f8dbed2ddb3df26fc5e9d843c228fda5db38af35222115f1d96329f20d9c06eb1af4ab1859959d62deeefbe6),
(0x2dbab44e0547ed19dff1d348b7cbf7a9b871b73b2a5585317aa5717dea60a8e1371da72c629d47555c1b22d40f1771f225b9a7b779f509897386fca0a965361,0x1d609d305559c48efbfcad7da2a80215fa8826ef384be29fe75eb17e817509b4151f539cd094f31a6766706cc3bc77233199100f1f3cde8a6cf021aec783681,0x2afb42c4a74db1c37366c8d5934f6c0e4c3068af910eb6ca89b9f2be6237887a98771de29010a1c8a64684bccca771ecf6f3c193f8df989dcc3b3993d769319),
(0x32c2dcdaea035dc949ce13deacf7282a6b7cd5bb64e0b4855283cb80191270becc89a2cd3167fcc888672305b60ca0c0a34882133a2e67243e63ca031fa864ae96185,0x10c408bbf19242c67974c8dc571bfcb1fe26febefb69dc3d93f308471d91adb4d4601699ff6c2e332b44e3dc2d5eaf3e28296e0cdc22562fdebe75d1754d47207b371,0xa1a3fa97cdd2675bd7ea64b59ba59db8875f88e5eb3adf717aefe443d6fd03674f0eb54ab5f02436b9a6695fef036d95043bb882f89b1a34dec065bdba7e23609d4e),
(0x3543b8ff35cdc8495711dd99883ed8858309ddc5c2ba496c65b58b694a4ef98e355f674b8594af31bbb81e39439a60449a262a9da49d3a9093d1edfd4fe7c3f7f301d223,0x2cf3337f644b0c58cee6eb49368656506d13686e3ae6ff0a043f81d12aa2253f935281f03d92017472662f9739ac15306c24bc3c5aed55de3c6103bf2ce841aa6790cdba,0x10e0a63bf70e2912c7e57ca038814bb107b7d12cab0aefb478266f1f8351d9e78c8a5795322726ebc0ea99d410abdf4718f26d7a9705a1d518d3eb81ee2ab444de822895),
(0x1278af3c88e18fcfe6f0d310092e834834d440e75faa680c5639780b9063e92cdfe44903d40703b59af11dda558279a375a2b872fa58daad660ecd670502264f807f1202c3d1,0xdcf9caf0471775702eb1f4b849629236a44019e432901eab88877ab75b6ab3f4f89f2b4109daf5e159e6fb2c962f87a702eb4ba07728c73e89f6df33e67cf0cee858659a596,0x1f0fe36ab236356a0e5bcbaff2358051d404ebf11fc79a04271ed7b6906841ed04193bc2439766312c2f5cea62ddcee5eae7a3897b8e512966517a9776f882521f0cd87f783),
(0x93c579e4470c7e7f3786988049741a41a6a2073afd534062b1cbc05c831f4966ff224950d6a4a551727ec5918c1b27eb14940c1c0984681cffec20b6eea13550eb8974a3329b,0x70d6fc09f3c2c7bbdc2f70de7eadb697089e1c1c9228fb81f368203202ef42509ac8af5b9ddb030aab4e3ff2e91315fe4e265da7afdef341a678b3096daaf665c1376846aae0,0x4aa13303300554fee25e7f86e90c8d3aed32bbb9685ce23f3fff11268bc748f902997cb1f6218047396134e8a9b745abcb9cf797f0c991c95471bcb885c3c58b657246e9b498),
(0x36ae982cfd877bd25cd53fd8d6db9a8fb603e20fed198d8d37cb1dc312e9ffd85f461338726d1e0d39b6cda743e46b7fbb6affdb0282a484d5b4959a50ce0e8168aa2c0009956932047e84ee1,0x294b1f286ce686e4b41dc58b5af5e31dee8ced9c2e3013b1bca8253307cb9f297e14f530e2b1cf857138664216a7cd2f6fe4de9bc22866b42df6288319e7cea5ce5a60a59528e171412cf52f4,0x14bd32a01d2c4224bf5561668d9fa5601d527acca7b1e25af0dd11c6acc29009288b0872c41d039b3894989ec6d10054c34f27fb134d610acd9cff3f3478d8dceddcd3714e29cc31b027bea1d),
(0xc18cbc623ee12d25f6d64e9d63800c73ec207e889f1a1227791bd0b8195280b3bc39e8c82c0479fe2495a0aad67df2220497ba0701bc099bf8bcd7e1622243c31c850398b3a57b4fadaf2dc8bc58ab,0x364bd65514299a13de1a433a4fb2c83e1c34c087a412898a38ace91cffba42039f5425a361e6c2e44d38229df63e80f51fb604379547e30963b8bbf7d965bc49972d023635c9f43ed97c197aa829d6,0x39cbc4899ca51d700577bab55b4b0a299ead2d80b02e10ed935b3d868619503fc51537d1cf9bc639bc6fc20b6358f2e781423346d5c77867fac6ed99c12f50da9e11c2af13b7f7a6c5e90c21b5bc0c),
(0xd3d7bb883ff6915c57649bd77f917ca138e7a8be24b396f2b82c13b81fa72ee1b8fa19ea673d7e4de3b80f37d92d9a5dc73266ed673e5dbb3d756bc80b4cf40f4ec59ae3765f2b44417f922ca4ece64e2b,0xc25505e3a77060f1f7526ef78a7c0e57c1598094bf0632aa6ae0b0cba5618248f7ac1e9098f54c5961b24a8de3b793384bb4f9c90e06632f91bdef5ab2d89d0f67dc47e743c81d580dc11494ca9c02867d,0xc0c780cde3d06f0937827c47c756a65e01a11363ae7e4d65e813e1dc9c0a119a21606a04d7867f7ed12780b47a5e80e98929a4c2b8d8288c9b129d5a9f558983831b2ae9f6c3671f94d6fb75a97f585a29),
(0x1a7af77107fed22b8aec937aeff22f94271cf517c49672de5705827703f4e5dc371f433d4ce7afc9baa46856a035de158a87197bee0354d40e6ef5d87d3566a72f4679ddf0d2aa9d999472a4c15ab218e0f,0x164cd02b749efe73b46cda318ca5f0b432941ec74a35d088a63cc78a27690f2394683023570f456126d2bcca8d63e2c81be70401dc4dc3ed3819d651457ff8b42f58db85d2bb55d3e2e5ca1af5c0be9471,0x1715deed73931542e0b0575328b0f3bd65055062dfa54ceb87bdfe1c548e0142af85a81516227d45725124063489140c972f6c9df9b0312f7a38b335773d15bc1a2344ad48499ffa3ea17e3ed8d0800195),
(0x1e802d909f9a47f851742003fd42736a0d2a3ac07ae4252be75d5e878fa31a2ac17f61bf3e53e531410b57a66e5999cb5f34d13ede2e0c976fe80b113e7ff44f8b249693773c81f2d519e26276242d22623d541b7,0x12097840dab6b68abe3bcd44da634cfd29b8be42d1133185875701015411175ebd64da7421c6e789b71bef59d063d0368130b77772bf212da895736ef24680c948124a1c69bae8fd54da7851aefe5a51d8f79fa79,0x12a8493610a9d5b3c38ea82295a9505c553cbfca7c6694b457a82b46ae926e145f0a93f3c04d0c98a66670c4c9d4d729e49ca0380b76c624464ae38ed0b718ed55a88a5a8194b8e8c1a5ce56fd604ce0bfbdf556a),
(0x79037449848167553174e29412df309036346814261bd1ecf592d22057e4ae504411fbf85a21df246a9e0995b4b55a584dd774b5452c5c24cd20b9486f7e7f807603d42ffb56afe0a60e3fb95af2684cd55455a75510f75e73d,0x4a4afe395a6c08df970abc0a8d53dde4a1cc0e05a009409521bb4530d6aec004a35072262f5d7e55c5735723dcd9dbdb40318e8b2896e8a1d1359efddfedf925ae919191607be0c5cd769efb347f31962767c65eb12c49b851,0x23c78f8733a4c9039f4d7e47d65285e53c33b52cff0b25be1c7937abb0f3436236fed3a5ff1967b8850cb6d946852b2f4056c66a308f5d4368ae64028a52aa62587047545ca11a2efb18c967280abc2c516173f5bd1e9f9bc12),
(0x30003f2270cd91b83e84ea6746cfd46bf5e62fd81d013937e7451fb5e90912e611ce27b389e56f3a3a83e592882c0cbfef199ac456f7e308ba8435709484d99e7729cfb5ffa0a30b4f725dc045c6cb5ca7912e4115778a101b0cd8c5,0x1fffa42d6e789ca9bd6bbbefde277900ed01e772ba1ff1a0e944135f1677695109dd0392eec3c245c15d8058aa2576d568ecbd777dd7483c6c7979c50cc5239be1edb5d43781cb87ed45976fbe32b3cf92bd15bc37294c267e89a919,0x12e17e8a517075d01e4aac03bd165d4644e21e9cf1389b059cd84376a5313c5e3b3ee4d0ee3f63adf7509ec7cd0f5d5476cf5bbdbd4b230af0e742c7c9a1a030204cefd2d52271442b7d3b20ec4f52aaa41ffadfc5b8957846f235cf),
(0x914b94aa781676552d934f2ab95fd226f60975206ba99d1d87b9145449d3b2e7823a81a3caa825932dbe0ddabe57490472befbb4556942991e40d986c4e9845667ed422dfa17c5a0cbb1af870f6b57af8bf61adbfd9f18928e74774e806cd1,0x0,0x333ce349a329f79dd2603f227729489893f27fd7ec567406aaa4e31ebd6193add052778f245e53a1a2d10797e1d18017adecf382775eb28f1d9691c4384f1355073b33bcf4c27d7a5579751f63a999c898bbac1adc04936b6b7480ca33aae6),
(0x44ff0513c750a2a748c970db08d1499a725bd3b7aa402654f2e05a705aa2e077c1ae6a69d88f42ffd8fbbd323cdd10f374ccc88551922c45abb92da014b5cea6a70d774f452cf570bacd0194fa71752dcc57ae51fd57cf1c7a4db074f0c87e2c11,0x32020238518fdc5f328c4d1456b0f661beeac2c2cf9dfe0080e30111c2d53d9a8b2c2b3ea4d0b2d01df0dac0a999455fb12a0884eabd1c9ec8ceb58c41ba17215a19744d352f5343b8fc2dedfbc07257e7d37f16ae9b37a556d4efe8fee9f98c32,0xc9634746e2382109e90fe1122e7c7978cbc4c2d5067400b3ced63bc726d7e61d9be2abd223e3e62558bd8ff643ec228f0cf7b735b3f0cdcb5f417addfc94459ba492abc0e4e2c8703ab9e23ff53f9564ca7d3f91771fca7480adc3fec7f631719),
(0xa77e6a15cbb81dc3551ed67ebbfded38a6526e2ccbaec08206c6e2c392023aef485c8b8a7873f4063de5bf8e6ebd39f0bacd71d4b8481d102f17e0e6587bac15c370adba14296bafcf54f6a26bc5248457c5551558771d87fc4fed944ec2f0b0b7e60ee23,0x6b1c9b8d273750d1afe80f2983f63fd88bf9cacf02fdb77942292c4c5e1f09365a65106583bd8b032f4d9a0d6a84b1cbcfc6ed07fee8877b4fd0bae11e30c475f23830d1b5dfaf452fe39bee6841658a89aaf8666c22c8a95d8376dad9f53781ca8531d01,0x3600ad0ed823227b210ea68edc251ba866fa56a85670913211556501478134450ac625e8b81be2b06765fb8793f770f662eb2b217d7bed0c69256d7c96e397189ef734c8e9c539e256baf2af147c6ab363df4a500faac19676b562e5b14a4e96ba4e213e2),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b75b671f,0x2627283572ac9d45ace4a0950bc69edd10a94b861e796d34b15cd997cd18da7b5d43601dde90f4797834b0c64f312696960b0a88c435004bed5f218d51208654c3b611a31dce9c386788c5928e16db760a3ea9e88697823afd1c45b84ec0a761fc4b0c63131417a,0x722ed1a2c437a74d380acd8ed4c345464e716fc590ce7662d8460ac4fa3df42b9ca585a6a4bf15a0634807e6087198eeaad23e0cd5b4453357c9d3a36ffdb5aebcf6de803a127d241cb5d0b8dad9b3d6ac7f3fda1eec5bc115602d62d37825e1023f8d2aa66c1f),
(0x164602064441a37793e83072f5d6e38fa7186f7f66293d,0x0,0x0),
(0x1d5bd82f781ababd943f32564a8e5c6451ed4c663c9bc669856699,0x0,0x140208caf927dda307bc590979bdaf2e8313bc4d9119521190ed72),
(0x703036db64b42416efbe7e1a3e667334127b694c83a301306744fd6619,0x0,0x2c100970f4ecc6e428efdc546a1273e92e0641803364ae807e75fadc27),
(0x6d8f15924057eb3e66200725a0f00d53ea46114f5959acedfc91ea5fd2ed,0x139dfa66999b6b6ceab1ef5d7c93ee12729e9513cada56e7b6582e8d3ed0,0x17bf2bbc96afdef3e920f65c53bb8ec52ee5f19acad5664a2184d1cbc026),
(0x80000000000000000000000000000000000000000000000000000000000baaafb65,0x653728a4bbcb99b8a6cbc7126f29e44f2da03f8471729b20cbca828388fb981aff6,0x6c633c91b2ba7798d179043a605a70cfa2ba3597cf835adce99e0008208d4d97942),
(0x2fbbdf8d9cf5b0d72caa89ee419e7a9a9460b5bf96e4391ad,0x0,0x0),
(0x8737446679dac80bc67aa5ef74eaf3e02fea70ea281239de7cc8d,0x15a9c889981d96dc5bb7d569e926ef1584847eff279ec99c1a3be,0x86168348d544e842c46e81431b8d2cd7af36e612cf60b498a2967),
(0x2000000000000000000000000000000000000000000000000000bb59098d,0x624556159ce288c815dee0dce843414f95bf102ebad7ab22a1b55463843,0x15773776ccb6b0152aa3496e27b77d7a6f1dd91cfd304e19bb8b84e2d96e)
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
private def e0 : PLift (validTo 19) := more beginTable 19 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e1 : PLift (validTo 28) := more e0 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e2 : PLift (validTo 34) := more e1 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e3 : PLift (validTo 39) := more e2 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e4 : PLift (validTo 43) := more e3 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e5 : PLift (validTo 47) := more e4 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e6 : PLift (validTo 50) := more e5 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e7 : PLift (validTo 53) := more e6 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e8 : PLift (validTo 56) := more e7 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e9 : PLift (validTo 59) := more e8 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e10 : PLift (validTo 61) := more e9 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e11 : PLift (validTo 63) := more e10 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e12 : PLift (validTo 65) := more e11 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e13 : PLift (validTo 67) := more e12 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e14 : PLift (validTo 69) := more e13 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e15 : PLift (validTo 71) := more e14 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e16 : PLift (validTo 73) := more e15 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e17 : PLift (validTo 75) := more e16 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e18 : PLift (validTo 77) := more e17 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e19 : PLift (validTo 79) := more e18 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e20 : PLift (validTo 81) := more e19 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e21 : PLift (validTo 83) := more e20 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e22 : PLift (validTo 85) := more e21 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e23 : PLift (validTo 87) := more e22 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e24 : PLift (validTo 88) := more e23 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e25 : PLift (validTo 89) := more e24 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e26 : PLift (validTo 90) := more e25 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e27 : PLift (validTo 91) := more e26 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e28 : PLift (validTo 92) := more e27 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e29 : PLift (validTo 93) := more e28 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e30 : PLift (validTo 94) := more e29 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e31 : PLift (validTo 95) := more e30 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e32 : PLift (validTo 96) := more e31 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e33 : PLift (validTo 97) := more e32 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e34 : PLift (validTo 98) := more e33 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e35 : PLift (validTo 99) := more e34 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e36 : PLift (validTo 100) := more e35 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e37 : PLift (validTo 101) := more e36 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e38 : PLift (validTo 102) := more e37 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e39 : PLift (validTo 103) := more e38 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e40 : PLift (validTo 104) := more e39 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e41 : PLift (validTo 105) := more e40 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e42 : PLift (validTo 106) := more e41 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e43 : PLift (validTo 107) := more e42 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e44 : PLift (validTo 108) := more e43 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e45 : PLift (validTo 109) := more e44 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e46 : PLift (validTo 110) := more e45 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e47 : PLift (validTo 111) := more e46 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e48 : PLift (validTo 112) := more e47 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e49 : PLift (validTo 113) := more e48 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e50 : PLift (validTo 114) := more e49 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e51 : PLift (validTo 115) := more e50 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e52 : PLift (validTo 116) := more e51 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e53 : PLift (validTo 117) := more e52 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e54 : PLift (validTo 118) := more e53 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e55 : PLift (validTo 119) := more e54 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e56 : PLift (validTo 120) := more e55 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e57 : PLift (validTo 121) := more e56 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e58 : PLift (validTo 126) := more e57 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e59 : PLift (validTo 142) := more e58 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e60 : PLift (validTo 159) := more e59 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e61 : PLift (validTo 171) := more e60 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e62 : PLift (validTo 178) := more e61 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e63 : PLift (validTo 184) := more e62 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e64 : PLift (validTo 189) := more e63 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e65 : PLift (validTo 193) := more e64 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e66 : PLift (validTo 196) := more e65 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e67 : PLift (validTo 199) := more e66 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e68 : PLift (validTo 212) := more e67 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e69 : PLift (validTo 221) := more e68 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e70 : PLift (validTo 227) := more e69 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e71 : PLift (validTo 232) := more e70 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e72 : PLift (validTo 236) := more e71 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e73 : PLift (validTo 240) := more e72 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e74 : PLift (validTo 244) := more e73 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e75 : PLift (validTo 247) := more e74 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e76 : PLift (validTo 250) := more e75 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e77 : PLift (validTo 253) := more e76 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e78 : PLift (validTo 255) := more e77 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e79 : PLift (validTo 257) := more e78 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e80 : PLift (validTo 259) := more e79 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e81 : PLift (validTo 261) := more e80 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e82 : PLift (validTo 263) := more e81 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e83 : PLift (validTo 265) := more e82 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e84 : PLift (validTo 276) := more e83 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e85 : PLift (validTo 289) := more e84 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e86 : PLift (validTo 296) := more e85 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e87 : PLift (validTo 301) := more e86 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e88 : PLift (validTo 305) := more e87 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e89 : PLift (validTo 311) := more e88 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def e90 : PLift (validTo 317) := more e89 6 ⟨by decide +kernel⟩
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
  ⟨join u.down (fun _ hl hh => scan_sound e90.down v.down hl hh)⟩

private def init75001 : PLift (Valid 75001 75001) := ⟨fun _ h h' => by omega⟩

set_option maxRecDepth 24000 in
private def w0 : PLift (Valid 75001 75229) := extend init75001 228
  0x7c2e0e184081057b247665d10213461082117c505820d515186b0de89a25481d1416086412a64fd415f35444a30c21042af8a78aa2c0e68c2058219010120cefcc1070c1035ceb290812589238c21042aa71cd5016083539241e0834117f2501c931b358f7f85711761754584915a40b238e8a2087411ff08369b786f6c62533c7bdcd11640c210432081fb05948089921a4832c6bbe2f3cc13141e0847110a0443031a8f2b54ed8b101f084108b964c1620a186c10af63204143086066a87be10372d04821e11a05346880f842085458209e491cf15810e090fa9c298e238e0b28c20856520c2d5e87a43ef668c20d821198674b48905b2cd30c1c12055b3a146dc03be48c2058211b031846cb15510b7857b59d11f27680804a782d880b840f0433e2639abef940471c431c56308215881302495ab512f0e0922083671443c764409a474a4329963cb2868820856b0c22030d7b406c69c42fab9e3a285c108f490218e71862610368e3292d09d205e30a182c10a825a4e0196c44902083530eb444d2502c10a834fe218782aae1044a07aa09010c2163060936e8eac096cea22d72870c170816086498209f445c254531e0415120451ca3943170c28260a0d11a99cf111417081608556391d31c7d4f10422b8a30841088297ee163850a098939c3b69638c81431042a8209410493840b041b70260898a084e72f4060ffa02f18160846718d3045d254879530f0d547f2bb7470c1e083627446c23451cf0827427a9b028f59f5811d943e2888a308410e8227e1b628acde8698b42fd2152943fa48ac610433ea058204a79b3eb225485a627533841903b18410cbfa2c2a8ae0dd21c3184208645ad48918dd8861be1a827481d8c286308410eac4104220400c1d7f94a2013a2063a747a1d80598a2862084630810d37147b5b05b1070c1e08467bd58d32d30c43081e083664884c218c0cf04d1036370c2b038248bc6098211a86102749b8346f098a20836308b592876b0d425897205e308215b854d70c5b466748690270c8920b842085580940b8420847a04378d204 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w1 : PLift (Valid 75001 75457) := extend w0 228
  0x3ba286d84aa0594a101a2208304408d0c8381220a671a81638c88e3ba226732696383449109bb8262888a308410ab847385ea50b39222a48821904ffd51530de308085310282060d4586ac8bc282982a82e1082116b1c1f084108b28a682c106828fe5aedc6f58775cd07a18c21042b61698a406104610992e2e12eb2e65aa3239638c81a204e105c10cec80812e9f307ee015f734160836e3454878511064b1a8c222882159425468135916202f0c6108215902513bbab0d79222481c3058215a92081ae40b4368671c6a30c21042ab13083604106820fea1ea8a42410219a18105442c511847178c3e28c20b8219671c6102c108a86208357e40b106104c10a8237e320604b3018015c22e282c106ce288c1ef10214d10c1c52c9f387fccd18acb1a8c0b8413043391a3962ae352a622c8158c3e2882159552d319fa7bd5710c705c205821188410224c7c67e46e551656c53125b4f09c2058215f990431d58470e12100d634271881eb027cfa88e8a0b04237b4f08594730e040d42a9446b1c5e30b10360855620e182d0c1608573141b1bb672c88bd4a23861b0422faa88ce56216203c10882d7e41e59a818d0460e091d2ac497470c6102c108ac41041b38c99f07e0fc2238e308160846a0446c739510f0830a19c6ed455b11141e86208450412929222a48a461c305a183c10e8247e1bc28a142b75d46a8f5bce131444507821570c4106a2e9620837d2d30602021583cd6bae2d5c7c5111450c410ac610818e0aa3856157aa8215938671c4451840f0432f8a3441431042be3c3021861020e18102558b797f611f20e9546880b0422aa4086f6c22324882116f2982e28e183c10aa456dfae20835c31041abc6d882ba2079630816085404068397f24358640c3c220c341837e50d1124710c71c30782154a30c2104228ad1405883081e085410bf04577d4d1454b1f1458813840b04334149f7b09bef889206105c108d818304c1b372f8e216202c106bf8e3e285c1088f0413db2226f144061ba6a0182481ba02f169e344058211610820d98d147 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w2 : PLift (Valid 75001 75685) := extend w1 228
  0xdd3433dd40818111f0c55073c27584a0298e3e28b8a344184208766096ec5445652c43a50821195c08d3130c206b2a582ca30b8a2628d10610821d41f4a00b041ba90404918596a9080d2864dc39116c651c178628623042af8a0b84170423f0218ac49395053c7b4c4106ce32a20c10216c01286b8838c1504106b86208357b6efac20834117f31c086043091023d1498478689db00b041bd0ca9efaaa901422101241938451cd19b9420b28160856e0496165484c21451120411131dff7a08698463a50db92308410aec40e192208b2268254851b5915a40e182c108abb5e88a18c2078215f047a12440d520438d8081812070de141b476ebae20c816204c108a49ad6a8c2388211041fd00c630b2c96041c30a346af396297963d184c51840f04329030e795e13141f081e08553d660bc61842085413aa22dd812e4098a0b0422d9110b73c23f748d41e8c0f0432d807546df9a18ec36d447705a2da02228e188215ccd2086890dfc502ebb8455f4d1842084708070c30704bad9892ef8b1050c4108b717dbc2e8b8a2c41042a09187aea0d922d21b471e8c2c41c305821d449e70a18ac10aab1870c610821505022111fc80da4886ca65011224d60f14c31204419f5c0e3db1c47128c13042358f0989863021a6538386906454ec7cac22c80598a2084478209a503c110c18382148b4a1d2409238ac6111450c61082216c0982628a18821545903d186103c10aa5e960bc31840b042a0bdfaa21810a08851a6061a4c7a24b637b9617041b502816984a1e19a604b32555601691870c16084672e160418514c2ca31b4d52470c235c0cd04f28110b ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w3 : PLift (Valid 75001 75913) := extend w2 228
  0x206a38ff2b89e38a460782114104cc702186ef8c6561289413041b1baaa85aceb11bb607c51c31842085627444c21473d910b43bb54c540270c207821191264c2d228130a44460b2852c348830204a6edeeb8e909a2a8962c41042aec605820de850c1a4039e362cc15d24688308410ca86fa884c106fa21609043631841411018e97aa5e1f804c51a20e188215ade20b04ab5d2acba2228c205821150c6104c108d81a2086d0222e1272ba88aaca1e8c308410ac431882418206a631ed61047e80f592308410aa9bb9f2c8c1204b900bf1444505c2104420983f950f74694a709461f14410aa85b9e251870c610821d051ee106fd01da04c1020912d22841d16b4f140940fa20b10410ace5248065842107a4e08b040883022a098e181a5915485ab980b4318420855431840b04229c258ac605b8a0bc307c21043a09dfb83a40b27840a038e1877731511f8942518688386286208751e0cf1becb1169417042a0a3f8241e08262e139f358ac8905304106ca40e18a2810304be99beb8c2923518160845e3045319471c31430982194104aa4dd0101e60e992338e34405c20782217339388db108a53053902518410c85cfe1acae2bac8bf2026083640c37492ca3441134440c3353e89c3fa48b8a3863081e086623431ca24709561c08d04c1ca1442892031410361adb4ee6115974f173260a84a1a202d0c6108221559cd7b02de1bd412f64f19b940b431043ac20b820d09efc510b5c27afb6386c02228820d94940f08410b34810248604c5010eb892f9a20835350ae65b1431840b042a089fbe33a218d0ac1038cc261aa08651a0ae5024048a02aaa3cf13874c90fc2058215e0278d4ca58480304083034bb7123bc00f0412a182e102c1088251ab9b92f0bc605820d4ad53c5c51840b0432d5ce78a183e10821517441c309821108afc2308 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w4 : PLift (Valid 75001 76141) := extend w3 228
  0x19c68830240650c2107120a850c69e52a2081a41020a0966659dae0c92582c106b8620835c31041a98a2083752020493c36f33408fb109a95a23d181e0847b3554026a04063580ce18940708102049000477ef82f0c1f084108a2c81620c21042aa32056303e1082154053d115d1fb9ad9b436f962e4962c41043a133f983b451821c69820c0c120d2b541c2e60c20582115e1982fc81a8c0f042ad104106821fe10306f791705a11142e083584a68088a2860b84208651c71d145c51314410c8297e20633409690428e30421e1a957b4861ae70c339a38c81842086764883072517c718110b04c41749030325150a08d2c254910a1440cf0480c20e741bb4aecae3cbb5017524610821550c4106b863084108a89b0a60b041a09ff840c3ae88ca62e28a182e106c10ab084106bf5284e4918420857a1181c551b3c20c0d91fa932bc3862860b0422a74fad61bc534772502e10821940c794c7c5104220dbf826060c32a0dd013a40892050c6102c10cb4407c210422e6e583c106f6b0a1037a4eae2d08609a20c807a182c10aa082770d7651746df16205c106ce1020a0dcada85711141744078211491c7c51a208215170816083418253a695b03b445005820d4834d14305821106cd95a988e38b1070c1708410cba2a86b6e8bf202686308411081903088fe408183583ddab08f5dd21de5e80e182e10821970ade90d1070c1708410c82d7e30afe1a4d617c9429c8131470c1e086710da24c2c71847c336010b093daca43feb3841b2c45491f146102c10ef41abe321ae2b481d8c2f1844518420877010d41627082ca17e40c20782158862030c52481c11100d51130d25430898544d54431922035233aa837c81f141e084630850409f44302c0d638a182c108a082504132a8e24b1a78410651344b5c55a93c17084108a17fb3ae0b041a083f821b448820651a62c0849b7a5213ce9c281284451042b68631a2c0321f5b6b7b08c8922c41c3098215cd150818160b38650b ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w5 : PLift (Valid 75001 76369) := extend w4 228
  0xd2228612c327486488a00b041b18ac7f582da19174f131458820857104269baf62d0f94a14310423396110fb63082043a7fffe75c11114f1840f042371040609b23345ab98218e25185882086478209ac16100920d5e63735b17e403c106ca61c0d56fbaac20e489e385c108b239b1cfb886102c1088277e29a20cf3a58e8904065086044aa20c51019628240a0d362f4eb4269281f084108b3f2bcd684106821fe0b08060c10353fa4de37c6b1c1e083512402e10821127084106834d50b75fc00b84208352c94308410a8357e10a09069a80b834e10f245630c205821956713c5992c5630821504dfcf0da2c4f1cbc9c2eb1386880bc31842087761845c75602cf78d0cf3490d20482034813c608910204cab56d614c7131450c6102c10cb860b041b5a4638b0a60658241050ce98984a0eb7e04d607ca50b8a2084673d180c1c24f7a7e76c694905820d94561a09c1c214c61208550f085b4a84d4126c52a0a182e104c10aa5f4f0ae13842084413bf4202c63101c11477c941b6c53034c6507082650bfe3bc02a7c55ae3d1284108820fe89070220611b01013470bad81f40e80a188211ac70a1d6adfd546487690820d5580a95c445184208547c21041a095fb0c040881bcd10f8e882416e86f6060215e11141e083650c704c3174bfc7ead0e182e103c108c45040d79cb128c26282e882c405c21043af779a2083712020420c141379d2d41d36609461c3058215671c4106ae28a182e102c10ab8079e3860b04220a3f90baa816f0a0b832cc901122a652a2207bc40635a867f5ddf10289c3863082e0855d2403c1068207eb840d948b55440ce290a184c108a0826d24b ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w6 : PLift (Valid 75001 76597) := extend w5 228
  0x3ed026042824250985863201026ea9d59ec02228d1070c1608545e18820dcc3294307082bd6e84581e2408b20610821556f6702c106f2e16103688cd12a40d1016c41c30782195e01cd5159acf19471042a09ff86cc7f5d41c2281281e0836d310141020af0da663ba2ba48820d62cec79dd1bbda80b8a0b042adafe55610c71840b042a0c12030579bf88610820d610820d5be4d05d1017082608642ebf44840209eb81fde1c421dd3870c1708410aec1a843f43b6373284b900b43098215d0b196103092afd94b436cc82a8820dbd2451a752e7700bcd9a3d185882863081e0877c0c35a14f6a0c03441c3098211a8d09e92576c0952050c610821590748920328d040dcf356623c43e28a18c21042ac8ce78d1016860b840b0432bfe2d55a120532364616d6d5178c0b620e18a182e105c1148310b0ad7e09892c48e334606106af3656ed8bf201e0836554c5888b0a90e7896ef8d104106a1a389ae344143184208654640ac61431042ad1016862084416ff0501cf18d0d3decf11640ac613144451c30b821dacb0842c728c4020c33037413b634405c210422f8a3084108d4a2619a618142418504c0658ad4f940582d3c711c5c516204c10ce20a038440e3944161971314476302c451c318420865a20a188211ac2551a4680ad20431c6104c10ac4a06e2dce14e402fc50982118d725010754560206bd2c49b705e3088a308410aa518160836f6903ce7847024584c204c4148aa3aa9628630816085585244106de10376ccd18b9346882c41430b82194104d249e18754d670ef205c505c20f8215360826a65810314132b8d019f884b86a02b648d4605821541fe70a829a23248a46104320d3fb239e11018e488c1e2b0404892d8e6a02060d8069c3676689ec9a347281f08410cac8e386308410a8217e48adf2498b221e6688aa588211c0428604c4ce1140d20483c1152ac7a0c2c438620836530e08521308128e0d484af980b431840b042a92382c106da60812c286aeee8ba920b041b382c1810360339db77c6d1c16861304228209bd260c08210c0d6203456dd6457c2e0826329230c48914f3c554c1c26b28e908c8da222d28160846d30c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w7 : PLift (Valid 75001 76825) := extend w6 228
  0xa19e639c2e4960bd145c507c20582190488336cda1eb940b8420845329422288215063fc240bcd6b09c09a25c816202c10adce8858280812a1bab965ae22285f0c260846d40755140308102424aa03d79387db2c70c160855647143104222d2e260b520491c7a30b1050c410ea228d10410a832fe40859ac0e794688304ed6cfaa2cbb0a631e96355284c5058219042fc82ca08c7c754180234110a2884cf28540b04aca58b9ca128c3e284e108219526509461f14410af468858c6985a3eb28892923e28b101686308410ed098d00e1856104d110a3345230b8a38630816087556476f64431c610821504efc3769cd1c4b347a30c21042b1305b451020e73021eb022041a7a59541a1acf09820d988106141aec162a89d2050c360845f5ae2d5b1958680f8a26288219059fc53c274920b6494cf24160a3980de04521a54d11609ed1efac0c5f3056308211a900c758c20268410643c72cab82849daa8c21042391a1306ca889cce782e102c108c8ba6498204d20a0610ce4f4e12471d145883862863084110c859c32298e29878c2a0806082ab799e397285883083608556c7bf25300b10160845a203c106827fe2a3741826be3b184106ca2bf1f46a8b4ce78b8a2084692df08d20214d19a9680377458a50b238a185c10ae8932488b06155913449d2c5c51a20c20782195e305c106dd0085b22085922887c220e182a2e132c185049658d34b80775a709bd4e1840b042bf04c33d0d37070c168620846421b09b978d571087cf131416c41042b89860471060609135b1cdb1dccb1041a55139346d1c5c5111450c6105c10ea5196386308410c82d7e49a39cf181940a238c103040c38206081aeda10223881e08256202c106b4fcc07820d4104b08e2e28c20782157d903440f821117d72874513141608553193762f00b79234405c210432c6cb4050c6102c10a821190a0fe2065a212cad3156840e714c41c916208215e0b481517 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w8 : PLift (Valid 75001 77053) := extend w7 228
  0x610a092b7280c120491c68828620865041329870280839248e1bc6381027b0e290885ea232b2874c915a402c10ca08240fff7882de0914df58c1020c1020e81e589aca1be40b8a3441c31043ab1050c6102c10a850aa7667aa2d481620c20782156102c106ba2882110c8c5b2988c09a22c814311821572e50c21042a135f922141040958d22a0f639a3084108be2888a20846d10228130a1410d2844107245437cfc30c03e28820d9443c256e4c31fc029e689d681708160847e7032c11443c230f48d2082d10aa34278e84a1d146108c10abe28e18c20d8215d897c30851c66416cb38c142a2d1b8423886009290b14a14e40c20582194d24d1840f04220b1f8c906c67ce16de60ec60d82119432914552c711c7c509c20d821588131f6442071841c258131334870215430334420e09b6f6e6c084b6d205c2058211b8c4d208336712685c1bb65f5454913c7c51a20b106102c11093842083415bf41f681057081826f2c7d40c02f3cc112403e1082154e2d14c471c16c41382150a2c12a9e0f7ee88a53044518420855431041ad104106a8a9620b28539022c805e182c11081137069fe6a0fa42a020608840a901678ad93051903e2888a20866b55131a5481161493ca24420219c1c30886060451ce18107044d8ff8776470c50c1708360855059429187451714410ca8813864491431042af1485d607c51d1416085433360e60dc100c4f13c71430b82154b90251850c6102c10e831290b37e0b8784404d5ebfb3af8b1070c16084670811084d61033ca1032cd510081036f2e3d519769d318a8c530782114fa5d1141942860b8420864120d6e168b88588308160844324a3f7fb625c814318420855a2f4f05a188219022460dffd571f2c54fe0a037fcc13c71840f042b32a1a631258aac61bd6148ea809461042359241078a6969824301b409e3af4f32a88c53406d92c4432c704913c714310442097f9a218b841020e9783f7da16d3e802e103c108ba5314850c4108b7a99e22288211058fd7 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w9 : PLift (Valid 75001 77281) := extend w8 228
  0x3d08839ec9040e12a6061054a7cd75c76213c410682645a193fc02628820d160834137f30409a05c0c3b512f8d81b0a60820d6ac4d124718420857a28f6b61d754710f8a3862860b842086701c76886030a0d2e2e3f5700a381890ba3a7f15ae2d1cc1ef942628e183c110afa4c1840f042209ee4595fb009c39a22282d0c610821950c3e084430ff1600df24431e0812d825018639c3a283e1082156cdfaa82364892382e10821904efc81d234c3175601d5a61a434d668a32050c1708410cd891c2863242b91ebad960153270417465e33c4451042a0a1f9010c610d048c072409610716e19a20d3806085511041a820945902b1858830816086411bf6444124580cf74c3c7621984bb82f1868838628620866b04811348d40b0d41d9957197ccf09820da4931a0881d309c73347d902548128c20856231018125018910b28244f0dd10c0894583ce20759d402617f52daf0a8920b041b42c2b42a3e2c8972044510423298b8c1075bbc7d326119839ea0820d70c4106f260658aa1051aa0e9a20c078a30e048f17c1b23c4df48160835114168630816085568ca80e9206a302f0c50c6108221060fcf2c15071c304f48da04ba2be006bdc1f34b13a4088a0fc31043a14121cc8a02e8b5d304106a961e8892bf404108ade482e1082150aefd13d70543166951c215930b4810de69060a0876f94d114e33416860b841f042b61e1a22089846a39b9f76850c6107c108c858c14039e30ae141a22a75e88e18821194c1811c102069b9e8ab8db920f041a9f18ed617144108a36c99a4708c238bc61314410c820cf043bd16f8c205820d5880f84208451923d3122b346104c10c8113d0727e39e928804b02da669c9aff404eecd1d8c3e28c2098219b0879d204482843095dd1bf2e0d64a1c3058211a8a508 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w10 : PLift (Valid 75001 77509) := extend w9 228
  0xf9261e71a6103824083341020c0d9f655a3bc3429613041aec609820d4104b86286308160854103f1036cb3d35919234f18420846a3446da154dc65ac34a48f4610423286081a26456eef08f5a35216204c108b863084108a1b285368776e70e18a185c10c8387e99430221609020e4984241027b61201849967f52d8b3f304c51042358ca0e107608cb15c7630a18c20982155fe73c65b2c7451a20e182c10e825fe12a759e395b385fc905c2058215a9831628c0cb34920e78d1c33410c60c328d55a62ad4c05a185c108b084106d4a0e3a421e9022a7ffc035c13fcb148c20846c4065913031910cb094b7c02c0b1d7b5610e55d316202f0c410c824fe68811480e38a08e5a5004b65fd2da07a18c20582119022442c32443c52690fcd505d0a70c72016862085504137b241c961dee3ba2e28a185e108215b023441cf44d0d3fd353644eee70b5205e30a183c10cf078aa963ac42018a1026a62a037df38629020c81042ae18820dc4828665b2c11132898031820ab9c46eb8da382e106c108bd648c21042391020cc929840d26dba428a963860b430f82154104d61204061a66523ae368e23041b28259c71880630206d17d5217cb345952c6108215431c160835842083763430d208102577a9db029185881384208545820970c6102c108e019408a4362824501575c74caa02c410422bd4a1041ba8a20491a125704a3df08b1050c4108ce91a61639208851a4083922887921824de13c75a4d1d3244c51042afd04e17144451c314307821d048fc318560b0921080c604368a0434c6207 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w11 : PLift (Valid 75001 77737) := extend w10 228
  0xf259307564533217c6106c106cc1187ae52838448223611a1ae1b6f2ed414eccaa098a308410adc4a838c09870209658c20832a23e1242101854c46d24b834dc8dec8820d5af7822d0a6bd2a5a182a1531f14610821d082fd90d0efb8d646b7cfa80b842084704074813c314d2c6158104cd712e409238b8a2c40b8219c4c1161410d19033d71eb9280a1f306108215d030590cd500474ed0b8a0b84170423302408742406586bfa169ad89b49a28c8171458838613043bea0604094cd20a7df179cb10640fe38c2058219501a70e18a182c10a827fe1a2636125c134e1775b1a205e108215042fc25349fa837b96204963860b042b68e11c61e1a62d3487e1a703c106c4898c044a038eaa022c31063c09021ca837e8f1d5c574909820d610820d9850c338c5c60e90461d17050c1708160845eb260e092308410af4b20f9e528d96c9080c510604198c4847645ce50c21042298a0b041b5b46265bb1fb9ae3e247a63f6be882e104c10a8217e0b018408ac068ba7961aae11484cf2c5ae50e182c10ad4a1072c906fcb60f840f041b11248878a6081075dcf295c5092c5690248e286308410eb084106ecd2060432058e110796312e060d9b9dbcae0cbcce05a184c108970413b942187a2210d828049dd5698c29227481c30582159c278efa551f147451a20c205821999581f0998ecf1824094607c20582158893075c210f1d313055ddf1eb2470c4108d63082b8c24f586e44d1c31842085681c206f10c704ba2c405c210422b104106d20a632413fdd348567a70fd29a308160857051304fdcc65619b94388e0b0422f29f69b23081e084411bf1c1825409e3b03413385e2270e182c10a877cde74c404917e4098a0b4305c209821d7c5171450c610821d428585ed0a9ee78ec605e18c21043a15df90138bbd485876a02628b10160856b4c50e09295cf1b653452c91a20e182c10ca3648b8a3081e08541a8ed354161934591c7451842086412a83cfd81094b05820d7560c8b03ee13870c410e939431ff7e41818a61e5b71b3841c91a8c2628a1882198c214c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w12 : PLift (Valid 75001 77965) := extend w11 228
  0x36302406321500d1686d4b6d505c210423928da6910384b382341020a742a8a49a4dc1e8c20835e5260f8a3081e08542a1f16eae2d481ac710422bf205e302e102c10cae28e1882116d0425c06117324c6ee0f12070c16086410c98437f3442922044c25075c164b1c220718260f39d05b1c240b38610c0c62105c206e4e65561ed59c351850c61082197dc13eb035042f5875913c1608541b7f44708204b38193b239ef381e8620845d8c3860b0423c9a60609818c28261d4f66b833ed501a20b106108219624cfa82ca9627248bc6104320c5f99006aba20c0a058449041eb3823630219672841f0a860469221470ae5caed6185244949148c20856d10328c1024504d483d315b1202535459c91012470c17081e0874123f4823107891042cd10418a548285578982f64899923e288215881103448302344502040975eeb545a7f5110589c3a6482d0c1708160875a8c30816084544e4b1b430841088357e38549d2bc19e111a4b11994262882154d14d1041a08df990168a01aed4d1ec8b7b9a34405a18c21043383c09838e88221cc821bc092a06a8685a19203802e0826410a09c0f6809896782e1082118890c6244116081bd58d01b5934471c1e084591cb167244108f409092c43899630102544916471a8c251817441431043aa7b678a1882117a50a90d1050c1708410ca7d09d586a12c6102c10a83b7e44013461030269e104ce02698c2bea23446688211c4808302446d6064710b388a22bcd386102c10ab28e34405a188215531c16083416ff49e1070c534c2c21143c22075c604c1cd148 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w13 : PLift (Valid 75001 78193) := extend w12 228
  0xc204f1834b4a6d5105f280a9f3074902c4078219f4c20e34481224f610e4551163cf05bc605c2078215d0859a6544c21044d505c2850c18130c4c1af2445902628c210432ad1172b8e18a18c210432e265888a0b840b042ab10410682cfe0a05826102830415c54244db1e0b9c3a2898a2085568e9c24d4c11b2416862086548c0b8420844135a9e4581ea1344106857db73c43f2c7630b101e08551c707e182e103c10e9b9a72e77e1027362ed55e112816a42c4104221d8c1c6d7119660e18a1882156102c1088317e0c0f026060c582413f3c42f98278e3a282c10ab4414305c209821504096bab344f00a182c1068b620820d7a1b32b086384c10ab8617041a10ffa6698204904c396b348e21c31840b0423418f044065a4620184390dd7d31cb53416628c2058215160826d15318210b0d65417c1741f084106c4d28b8629818a093bd95377416c405820d6dc91041b79448690244019461811b0061054e8d1d5183d4f1041a88abbde2f89118fe5706883862862087419ff0882c60c5a6d0a88a3207f1c50c6102c10ca6f3d0124cb078211041fc20aa1b095062fe70874a10422f8a2083713c8a7045014099c0b84130422c91305c51620c2078219f0564d9da82054c158c25185c505c21043b91c8060daa1e8ac2384c1becb1620e18c21043ab101e0837b2c941c1d21042ca3100816171d51030cd04408909236e07fbc29185880b0423408f049ef30749035185c51c305821988510f0445c255c0d16ac4fddf0b82098cf74530f3491c1bfac2aa8db93b5050c2e084543184130423c244b83a62a03860b220eb20b8430282410d149ad7ec47e21be660b8a3862860b840b043ad8a58e182d0c61082196bdc30ed0bbb0a20b04220fbf9260e08900ee5e4e1a6409e38b8a0bc31043338409017a8317456902e282c108b5187451314178630816087410bf1042c15081410d2e09202a5319bf9c308160845073b66c0dab4e1b471a20b1070c6103c112a71d688a18821161ca935c4ee50a720688208647c20b820d0433a127fd919aa2c43fb84457a70bce58c2058215f171c21433c52081da2543c21435910430915a60ac24f16aa8ef20491c6108219e8d0d7a45b544f0cd131470c50c1f08410ee038ee90d9e30278ae2fec8b227d668e8a20846b14134b1251ee8c1207c505821165b2c6172c58820854117f104 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w14 : PLift (Valid 75001 78421) := extend w13 228
  0xd424cf11b660b9ca07821198e1043c306eff3367ef8a183c106ae2898a13042389ada430860c118f84d3fce1b69425185c51042b11a08631302811429e92c606592a28b06bb3569fba3d0c55412471a20b101708410e8217e6b030410262ee2a8262888a344184208647c21041b40613edf8891e010d247c5058211bc92444e16445c204f286183b0cd507dc148c34410422ac6143184208570181a0f16a8e70884a585c106a863084108e8f84d979404950a034409c21042b5103842825a410a2a43305f6874511144108c69841035ca74d3b80bc31842084533f3472e02c106820fe206286aa88a230a938588308410ac818c69058e150d29c07746734d11a20c21042af7c5fab8820d04bfd21100c2295824d318471c305a18c205821990f3854eea14c6673d113f4b1a208215c8c3032480ca04c20205430f0880c1827ed033eb80bc314305c21042aa183c106b084106e030a2828247310076c4c6634c61fa70a1882156102c106bc5963860f840b042a1c121668bf7be2de48a182c108ac414310422824154a5e183f3aab420854050b834bf6032ce54448560418105c1c6207196092b16aaa18470c160836521b7442136447d61883020601060843030818a068309d45a14e40c210422dc4a171427081e085558c138420845842083412bf3580ce11b1c15472822040da117a1db13c70d820d9c7067d7be1c1db1fc89c0b431042290d252b89104e1cd24471c50c160875727346103c10883b7ec187060858306141ba1f38688a70e18a182c10ab5183708260845b4717141e0845b471c31842085501247451620e18821906e1da632d89d8ad21d9ccf16205c10abe2898a3860b0432809213041a185fb8214498634d1a414308386532206b0a6feb8b8a26283c108c42a85a649240688238408210206ee829ed704ca503c1068f840b041a88a20837418220778680818d40c4d951c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w15 : PLift (Valid 75001 78649) := extend w14 228
  0x62581db085ad8eda62bd28591c16e282e1082194030bd5c539f92b0f8a20854187f2045c240c08540708d54b09b39ba6d9845630e182c108d6508984e89e521ad9ba4386308160856a74d1030442020619edd9c3554c128c26282f0c610821d651c1e08350413b32420f8c0901af2bd1585749107247c5098215bc1304282662915512e408b2016084653107c5181a9b7d010f84f1ac7184208552bff7addf1c305c21042a099fb018caa011a40aade11d606a30f8a2084633961102d2402720c9a82b328745104231a612f25288dc2a78f461a8c0b042b68a39e518814b104164aa43689078c11a204e52fb56052133c65f270c14a158c2e28c210442095f8a094769c2aca6895204c5058215483270c2098211e907ca84410608481f34840f2440ce7448020ad83da989dca148c30836085458209ad51603dd30708604828d081ab50ae3ebef0a18c210422af330763098a3441620e186c110a4f9288820d059fd00d120308154c4c154c1e104c083037cdf3fe97c711c591c50c61082196102c106a6282c106f608820c1afd8fa63dcc50162a603c108e229012ce89ea8b8754016083661810c30885d74841c506ecb9bace6219c7128c34405c210432871304d250821104bfde74358243f7546d02ea30b104108d209efaa618d1260851c20890a09e094f1a9e60c238ac61714160865c31041b88838648a19609a92b05211c943862863081e086640da3452c238c20309146cc21b009238d104108d4c101223f22ab62f18610821188120779a0476d234b0a1218 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w16 : PLift (Valid 75001 78877) := extend w15 228
  0x1c93180c120c18130778604429d60c0c10669bd946d0a183e102c108af648e18c2058215040d3139c2c7962f1850c1e085594705c205821170c26084419ff04430708420e4440d785d107544153d1053db133cb158c20846b5c634c2c13040c934f582040900cf8d645074690e18821174505820d4104ea406baa616704ec721b6d88ac9a0b041b49ac0cca231481c305a184e102c10cd039e120204081a583b0a5c187cb171470c1e0854129d09cd1785032c61082114664fd505821170c6108211076fc23020acffba2305284451c3078215704905820dbc24843de7880d62897031844034410ca441834d528db023a89e296268a183c10a8254ad29f6c4f83511f146102c10aa5826894613141e0864133f5312c8812582c106ad99628613840f04320c86c28bfaa20e1020a093b022a09674e103cb0582117624d1c3104223e10820d160824117f354095527d313b942e282c108c430220a8e56b505d12c62650ce388215bc115c0c506bb9aa23b145009820d66a50ec610423ab82146981945150d4f13ce9c2c418417042a9c92368e298e2b1870c6108221046fc24043826b6127b97c40491314160846d10c3c110c1cd485ac55c727f3c4106cc61679c8b0285766bcba0c02a5de8898a2c41042a8209e8530f2d914c1c204c6c2103142a5ea3486cf5a03f8e20845041350c204b08f725ba39248d10160846b1850690e5738f8042acf15c4b8983a5963b1856303c10ea8b9620834197f31c0813044c15180c5440c8b8ef0bd11b50519020847910708d04b2822074c52026da764d910a6602e108211a020500ce0844d32601dd0cc7c0a97b807f1c5880b431840b043209e1a495711b2417081608441a5d89bffb083c104b80d05a8f089f631504451043a167f95008312298904086914610b06fc9c52161244a30c21042b14060e71860c08c2919660b238d1017860b84130432a18c2058211a102e180706e45e78fa59a351870c2708410ca8620836f ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w17 : PLift (Valid 75001 79105) := extend w16 228
  0x6c504a1f4081ba28d287cc910640d101f08410eba28820d045fc41c314d2160deae54477902c8e34407821598206b5ca1c1246d1c5c51114610821d4640b3e2f0c210422089f8ac379750673214c68820846b1c30e191ac2a43ec81d8c2228e18a189c10ea162854178c0b842085498209052fc530b08c20208130ad5aa897b278ec84e1114b1840b0432c205820d042fc430624810b65471f04c21284d0ca29b69b30d300b350aaa26da68bc61d1458830836088415bf24f1c284c18580308d058081a6505005b8a2228d102f08410cb18ab92c89b6278ac605a18821905bfd609079afac08fd9a3c48178c2862086740dbaafd311b2470c50c26085643c904868306b4823505ac270a183c108af273845901b0422083f9a3b7d9a6d0e01431041b18c142a13c572b78722cd16a40ce388215170816083592a47dae09e1b950617a5110363441708410e8497e3121860ab13fa38ba21719e25184108b4e7ae1b620e48d10588308410eafc70a60b84208441d3f09511449d704089414092ad5f546ee5a00b041b31460e1022105abf1d541f6cb1841b042334220e78501e51cc2093253bc4b5584a32c7e250a18c2058219c204c2498612cef0d1ca1114160846d30328d20318954c3e10586c12444c640c08540769d30c153e16fbb4231962f184108d4338c3e1020ccfe9d5baf89fd307a30a18c210432c21041aa36ce12713441088297e80613c40638440e186fba6298af95a23084108ccc9811ac10502288d124201b463098221850c81888354f330d1c00f0412c0e58820db8220379996f36c43c909820d9c74854073810c304090b52d545cbd3c52302e1082157c51431042209fcc61546b1c6880b4305c20582191a863b4cfba238e386286208555517d54672c51184208740d14847bf28c081ba78c1584452c610821158820836709960b3d5407081036c9b3a8232488792328e17042aa720165481c314305c21043a9ebc1a0b805572c563088a2086420ff1817172956da26c0b95da22c418420856e1133ca14f58d24b2c1107 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w18 : PLift (Valid 75001 79333) := extend w17 228
  0x1e111c18a045563851194cb1be40b8a3081e0866c7cd1073c21083d961b2ce2506cb041dcca64f930093a678c207821117084106b343a4b8e01bfe60c720711c4c51043a0edf8a43c3428250881b23a8a62cf9688e92044514318420877408960c6c10441817040c37c6cd1d2402ca303c108c4084e8d3c3370591c5e302f0c50c1708410ee87ac61e13c8301b5006125b31e16840491041b1146b5f28531c4c516202d0c6106c10ec85bc5861c4c1054a604a829648e8a308360855f14160835bb2450c4108a0c9004ae8ffb305fc9184208657dc14441b2c7451840b0432f7658ee4a1b12450c410c8ea3119d7ec4031460818c59c7660a3d3049650a182e103c10cbe282e108211c8c1025431a0d0f2ef0b7477902f1868823042a9a4a1431840f042ac21041a091f90184098b0c60831a62612537c9837843c91a202c108d64844c12aafe75812b943a481c314305821970c6103c108a91976a8b8a22288215055fd428104c1cb049964e150a60ef205882085504133084042987a411880e1397938496a70d4609e188215b581022d25b64d71544b1c318417042b50220c1020a19aabe80fbbce1a20c205821554b54eb0820d671c4106a24df7b11885253743dd15d24410a8457e41671a21628353e93c5e79839a484c108b0f8d01840b0423d049eca545707a30820d8883064890c75854c32480c215c0cb08520f14c10344ce70c4d9a2182682e883860f04339820a01827639511162680a94a14640c2058219651c3e083410bf54c5021841de0d0d04fd6df05c21041b110d843068703b5605c754a8386308410ae10061836f55226b8274811141708410aaee4c112403c108820fe2881025532ef817c60250e0920b04229238820de8d10f79a1072890d9e5153107247a304e108215a130c104c49a24819d3040d220242409d40310f8a0b041b40e0a212c465d4119660b10160846409110c4860435ca304 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w19 : PLift (Valid 75001 79561) := extend w18 228
  0x3c53083834178e4403104c104ca0863c240e195018120f94b587792c47f2c4ee50c210433b246b0f9429810c10706c7a58b9ca16203d0c1708410cbf8e386286208557146102c108f060612426f486d167088a0b042329218e08a20488f9baa35184c505c21042b10a081856a1bf6b0985306882c418420865fab4f18420845fc44ed7160bd6a0f094698cea7407c51043a8910054ef8994a171470c6102c10e81277076fe086182610bb212200854ae8e182e102c108c8127403756e896d3406d1c6882085774d63030812e7450146942c8e0b430582154104ce102216938206f1a6040d61aae005841e08255db1445a72c6102c10a8217e52078cf9ee7889206b1c50c260856335050e08510f1880c70481c319080a08930b1c6b1c3a88c238b2389e3882154104cca885240a0504e0fa9aa263b387a302c108d421e3024ae1060c13217a3e1e010fcb1d1450c410ab084106a74812a40fe383c10a826fe4367a209e10c498d9210204961cbaa2a248e18a18821551b670d4658f8a2085524660b8a2860b840b04320b1f88125c6c3581d9940b041b1a46905141d1d39212e098a30826084558c308160846e1481d560a537e70d449a2c414305c21043321e702e34c88facf0278608810f048626a9b236c575414557aa08920160855a8c386308160854530e15cfdc14f99c2e2882115c81d11c2f9c3c2cc1a20c2058221044da10bfc2048bbc2595c20b041282098d51536c248250ef92238e251870c160866220428534f0d8ea9bedb15f6e80ef920f0423b1213b8e21b3787451314160846911b19c0c67500c26cdcd1b99421e48e8a3441c31043b5a420698ee5212a40b1070c50c1e086640c90927851ec0f46111470c410aca61609018e08858e5831cddf22fd7e2105942e28b1050c6104c10eae000358579ce6b0b102e085412f396287285a9025186102c10ca2adfea8ba25882150b2fc16c21492d704830724860338c0c72581ca4816cf34909007658c5f101244106ce1021b1eb8d75c1483455707820dd4c ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w20 : PLift (Valid 75001 79789) := extend w19 228
  0x24be53c6d92c4e903440582159822024d39b0e7b10b50ab501686308410af8b8b00610371e8f856c471c70c61082154b3fba82364898a2085411ff2885031412c427915c11146102c108ba113b584106f420678ac8638218222ff8547b23e79e88d7dfa2290b688acea789bbce17f246b1c7451a20822d5ff0a032626888a0b042a3c104852fe20e71061ec88e0ccb02041323b4140784bf3278df205a90262882158c630c0c914f081861c0812efab8ae220cc17e40821154b9828620845a20c2104228fcce1aaa60a18821548a83a8291836084504120f7f8a22e1040d632a7aee0d70fd8da106c15571ac7078215410482b7f01893a68653a498904420b0c22078440639a43e18a43e315010f92a16b040a05a40a8303060d1ccc055b1e8c3084108a3f1ea6280738472503c10ab084106add286102c10882f7e4a038eb1019e5101a5df9e25481d146882c41842087642d96073dd1030c504d4b77d1160f34563082118c6282796e1bd3e11fc711144108da1ad06f701786883861f042359c8a030b70bb290892050c6106c10ab38e2860b8420857028520b4d53044c906028210b19a5170852c537919da97884018dd51d240e8a3441620821d59e50d1070c50c1e0864183f1da48560ef5d510f247a30e18c210433410134a241ae324efa62c405c2058215c83041d89c44ac31419e368e0b431042a86382e1082115c51842084410bf1180dd3072dd34c08154b4d644328d1084824184ca30c0cd1047cd1481c604709ede95546e250d106102c10acc0840d177f0ffb004c104a18e38620846d2074901d209830206d91b323bc2386286308410aae28820db9220c2cd5477264d131260a125898a0fc3143184208874 ⟨by decide +kernel⟩
set_option maxRecDepth 24000 in
private def w21 : PLift (Valid 75001 80001) := extend w20 212
  0x185205048f82666ba3a28e18c20582156103c106d8b83008386f4e4896b80431c1e083690480812dea6541c9e9c2628e18c2058219160826e3442c248840784d20364c40709c10728d0de09da260999222a48da382c10aca0ae902e083ae67411f308f0cb3aa3441620e18c21043a085f8aa0e12c610904bb7fdda6218e34414305c20582199144da5030da62b2d5b136793ac0f041b9ac640582aa651ce9e91a69851a3a0814a6dc1fc94dac22e785419c7128c0f431043a0b1f9832a20ed8609b2091d2b00ab29a33ecc1ac714310432ff9404da1ce134531c4c5184208741dbf04428155f1c3731917073102e10820d9837a75e551c314315821190f2820a45781c036e0ca38820d6103c106aa12870c16084762170c29147cd0fb6c425eba828728170826085541f5d31041ab72ae988c51d2166a34470c1e086422ff0c3067342adff6118420835b172aa0d1070c50c610821d0e8ffbacda152e60e18a1882156aa50a94a1ac71c307821d08dfc44c37811d71842da0812f9b3d411d69c341962084548c2518160847944245f9ce36c17862860b042322c89a41409243453a604b2d2ca55e146402e102c108d47323860b8415090a162d2eaad31baf4f05c20782114a283dd6c6103c1088237eb10204d030261b62ef75685e0d3c479270b8a0f042be8a62bddd31684dc9148c286308410cd878ab38dadaf804e04366d0972041903e28821904dfc10c36883df0def587ac34ccb541b4cb178c13042bf4058430a23c10818693560146f8cd43b6b89e923860f042a087f92a165bf8cfa636dcc14c71d14410ad632d80b541e7cb1c31042311aa0c0b85861d9c796c6e0d461840f04224c104d4508224b0840612dc93eae39a48c72016084690574c94080c1026f8635d2f083920b041a82096882c4058211c8914c6ca2031c154c ⟨by decide +kernel⟩

end TriangularPrimeCheck

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro n hn hu
  exact TriangularPrimeCheck.w21.down n (by omega) (by omega)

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
