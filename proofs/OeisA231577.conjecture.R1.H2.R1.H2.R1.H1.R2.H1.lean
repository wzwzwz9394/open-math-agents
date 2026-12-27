import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H1_R2
-- Credit: @ddanila
-- Adapted from @Kay0k1, proofs/OeisA231577.conjecture.R1.H1.R1.H2.lean (35495da33836).
-- Uses pos_of from @PieLord757 and the interval reduced by @John-A-McMahon and @walterreade.
-- The original license and credits appear below. This version replaces the
-- data and certificate format and the whole range proof. Changes Dec 27 2026.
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
(0x200100080040020010008004000fdcefddf91b04124bde197,0x0,0x0),
(0x4000000000000000000000000000000000000000000000bdde35b,0x3b5d64873744e87eb3b66414195a8b47251be70336be95350ac46,0x2b9201a528213f35722dd90c836c99a5a5e34cd4cd69409f79765),
(0x42de6e1a0611db1732a9e5406daf37f7a5638cc9892d1141,0x0,0x0),
(0x2a82e87f0b5bda08ff75827eb5ef0c6141998d84c1a4e4f08ff21,0x0,0x33ccd0a3627f50e03414052e20f2d664b9fdfc46e37d94945b80),
(0x84d9168d037f095c1e4f37cbf890d5113e9dd93a6b15c82c2ee6fd,0x16f770366d90a68e3c627b672510538f22293d215d6db89e254cf9,0x346e4f4db12c05bda6bdc56597cd0476d49087e47bb13772ea95a5),
(0x2f6ce7857ec67c75ec9138edd1e20c3e4406a41d6adacc2bb551b8bb95d985,0x224aa2838c73937eda6b6f6819535f8c46fa4ca805587f435e91eddc6a9f3e,0x12f157d78a9c44052a26f0553d5c734b8795596c76f41fb48a9b8604c529f9),
(0x1b209aa0a26af21c38652c2dcd114ccd4bfc6d1131bae8785c44dacd646e63fc18482726da4f5,0x1924e31f2f2ea1a382d1243b202a89b92333e1655b83e7f25038a6e34fc192291f70215beddde,0x6e90518b948be3fb2f227100d4b6d55706c0f10f18fb97993d8a02f7b19c4ad90187eb1b339c),
(0xfd226029b1e9446626baecee69a2962e24d08a263edd17c87ed14257bddc4811bc801dfe77cfaf5ab49,0xaccdc5fbfacac0523dfb5f481c9e3da05a7ad98c9264aee1b7a5c8730bf59dcd9a87d4b5e08280ad122,0x2414164ad9841d20096eb20d0c31010764db759cf4a7af52a011037ee2d1f7201349b77776b70723b3e),
(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000bd2a1fb,0x364a33675c4f374bf236aabfa504937f6b501bb18a343293a196c4a7d93fa684dd8bdcb4f8a7bfa98ebef77f0,0x51210e83e9413cd28490571d151023433a6fa63cbd924307f927e64d6a6eb2231a7506e17a56d488808ca9d79),
(0xed8c33fc900a0af95a3d7b842a1da33655414afcac119,0x0,0x0),
(0xc126e37e32793242c396948a32ca0ec9ee889cda2b8c5b4eb0c9,0x8ef022466c45daee5a4c09d4d782eecaf64d423471368b7479e1,0x60c94fb0cef0a698ee61be44479a808071eb919e46723e7b6726),
(0x41f962d7bf32ada9ac0caf06e2dadd228e1151d1e42da3940ce549d199,0x2d277bac36e8c2de2207e6dbcbae52540b0cb6994c0677b65038332e42,0x15d66f97a7c0e6d0b3d8b8df3b7252233461775c846fbfffc0203ce53d),
(0x1de8494f4bc67c624353d5da1ff89a520a6fd7d120dd6da46f4c02f945c927b722cac9,0x1ae4fb8426503fa49205efc01e614d67093f48e07a39da22c57801c6ef27eba1149571,0xa552796b178b3503ee406012f6d4ee38780862d5ee713b59846ff7099a32e2102886d),
(0x172922c5a86e75d318a3ac5c2b4245820894f8f6bb0fb351e1d9c7923fecb830101b3d949,0xa98cea7e4cdfe8292bec90b76eaf22f5546d4a6cb32e9729a1580415275d978ab19ce610,0xe2126fb0ab889ab073ddd5de0db0d6127062bb2d51b45bd2b3e12a94cbbb2dcdd3d246bb),
(0x5d2420a1fcdbfee1128cc1372ab72656357618322192582a8a9f186d36189c7c8117d6daff044fd,0x25c15ae6bda1d84c65f9d888a2b2edc11596638fb699368e0de1acec741fb2f3c398c7563039c44,0x26c0d11cbc937d62fbd7a5aa297dac66997f2e6b545c2b0bed3bfabe8db26419a597fc85a67a988),
(0x12310e5fa362f7c7f59f7dbcc657c57cd67110b9d4168eff0ebedcddbf64b36f57956b45eb427fd35,0x6e72dd4be6b85908171375dd317b909462ee9c68ffc163d6c8f034135660bc05304a1038162f663e,0x18e7cb0cd3aea4976da385d2d3e13c494574a98dbc0847608c9c4d0dd1195beca831d76139e74540),
(0x880609248fdb521f58dc156402fc11e75b6011f74c152cbf4929dc93646f4562cacc1eb81cec5ba31f60f1,0x0,0x2b86bc6ff51e6424b10af02a73355b0cd94c9f8e04aa0c37bb45a587c277a6f97380ccc88fdf912b1c9918),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000c0d441b,0x3e3295f3faa71a75d9d4bf82f12a82efaa8e330f97fa9519996c8d0908812e90de423698d91f8c122cdc63e9add,0x32750676ce45c440af609dfe3602c928f503bb0705e7c9054ebce17cacae5202606a1c881b4fb949728ff00289e),
(0x7a6c28bc4dfd6543bbf1a4b4ce39e9b1b96de61124021ad789,0x0,0x0),
(0x5dbacf302bb60187dbe5021a6cb2d97434b5fa2b8005cccf7081,0x1c5ba8b524addac807081f182b056fc374b5a408fc4b23d2bda3,0xc7374311543c0f15b946b5eb98f882b587b136b3ca2f6aca8b2),
(0x119306d908322049793af064f44d1b8a93015608dc098bd1b6737,0x9dd007216b4160f18b7985a37ad8456a71be49f0035d43ab0766,0x6c52886204874a8b0afd2aa8b1bc94a9d195dd875b784b005520),
(0xac3e63375f473a73e03e0e10ea0371d6b3be417041caa349a6f9905ba7b,0x9bf7d3c8f6598b581940c039850cf7eafd785b2b0728cc2d8f6f9207352,0x7faf33c14638e6b6ffa304757afbd47eca9f616c1bdc09a531fb7606994),
(0x400000000000000000000000000000000000000000000000000000000000c44bee1,0x0,0x35caaf83a47a9771f9da8a0364efdbc4658e445f0d0852b780751b9d0ecad025ff7),
(0x102f7080fd45b0a0ea6303c028e60c251cc97bbe6bde0505,0x0,0x0),
(0x38249d6be802aa1f829e50bf619de7474ff8d1ace518c701747db,0x0,0x34944be6aeebdaa25ad4ceab1724a6ed564f5e9b453dcd4ded4e9),
(0x4c2be34974d2cf7688cbd16f2b8d9816fffc27d4b8515f81ac4f1c626b,0x3b58ea2717649d2bc44bcdd32c29fb23f6a3fd97a7b3b49939bd417840,0x2348f1bfd53838333d7c2fcba97e3ef7b95f0a66bdea805c3f759d7984),
(0x1000000000000000000000000000000000000000000000000000000de864f3,0xc0d86e5929b23b147bef15a19c65cc3ee505cfd1999132e8a2de0dbf5119b,0xd89fca968f896f6bb8020ad2b57fb4d3ad59307a8a2a835fa976d8129c62a),
(0x63bd76fec7e6ea23a075e2829dcca3edefa34247bdd,0x0,0x0),
(0xd7ab72987393d9ceaa9d105ecfc8d0bd075db59ea9a7b94ea8ba3,0x0,0x71a2cf625a9bfaf47f4dc565b996736e998241f89f76401f04c35),
(0x1f2bc79008b45e7adea8b35db40ad066eae00c9086a9935b6ad2f81,0x0,0xf7cab6e46775245b41281b65cc522fbce590e76b2a80d79efc6fd4),
(0x1343a60a25102c2aacacd7b3795ba52512134df734eb899ab9cda35f3713,0x0,0xf31b68b1c31c5bf7231a5ad22a6fcf3a5e1d75e6165cbfabc6e8259b6c9),
(0x1afa2a1c5089b764b9c05f8824e9fbf12ec30ec9a6b026b762420942c1dc742267,0x68263cf5735806e533da5cdca9cb733fd9e3855df00963fb502803b5ae0114dbb,0xa31f43be953d362ac86c7fbd4e5cbef713dae8d897c874645829771dc0f83e70e),
(0x2bd6846e02dfca03add89b3d3bfc3967ebe79a42438307569d082036f37f99918d1,0x23ce0e4bdd1f01a1fbcf2b7e81b91c5785733e5990e7d80ebf9349a1e57c186af2b,0x1ebac14ff37d3fd0ae296bd70784be026acd2bdff1b25155aa75083a995a28ebf77),
(0x288b871452f7359f879cfe657de03efbe5cfa0853deaa25c6afe4130248ff2079cfa7a1d04d,0x95c1cd21206aa8f9245b11e7163fef2e6f9f4d338de634f907e4628449c07879b077934410,0xa83f429df2ceaac6c4b01bb9b33989295e909dd0bc2b7c5b8a9043abde77e568ab0eb9d292),
(0x11bd0b18e44c2775cb54af4c67121b8e348ad65b7015c27eb4b3f66cda76a8cb44284c2d89991,0x0,0x5b5449fb316a112d3c51d0ed59ecb8fd213f426702e1c1b9e748e026b62691ff97c79f7726e8),
(0x8000000000000000000000000000000000000000000000000000000000000000000000000000dded76f,0x3da0b056f29d4cbeb8a99d9f46807eb86f13a0345cd67eb7368673283d3f73bc6be785ae1dc60b48cee,0x1339dad0178e3cf2601048e72ab18355e923f8639e4fb8a80b74d973daea2752993b87c9e6fe9b7949e),
(0xe42899c95398d0b74cb7520f8beb2f211d110c0a46913,0x0,0x0),
(0x2609e7492ccc5f6e8b63949320da82c891a31e7cb2ad14fc6790d,0x0,0x1e989b19787e2cd28506ca35dfbaf749a832ca14b544a785d87df),
(0x100000000000000000000000000000000000000000000000000000e15087d,0xe8d62d488a292b567496af02ff8b0dc39fbcf05e5320814cfd426f6325e8,0xc94a034c9191e67399760b78e287a25107213f1509f3cdbda30e22d83800),
(0x177d11cb64084bfaad78cad0eee7b8d2e4597f64276f01,0x0,0x0),
(0x1c8609e1b3e93966d60043252c28377ef834ba51045de4cf324a85,0x1497a0d685f1290ee784d010b1d2eb460b996dcd2e1a2b5f2b85e4,0x385e792e5669d6a2bb35636379bfeb9484ff1d94a6f0ae8b95337),
(0x147eb10adf17ef22ec7289b6d632ddf03bbd540e618ab41631a9e0b0b775,0x455c01079be8194ee333dcbc6314748b271f274d61e265908085812d211,0xcf61541e0b6eaf09fb4e9b9d0a5eadf0c62d7f6b81d90aa816422308e0),
(0x7a824dc73c0cd13281dfa7b129e18f27a4da4255c8d6c7b61013346d7381bdb,0x33016b98cd14b3b51c0b009ddc07b04dab424f7db03c0e780eb681eb18264b2,0xb5b5375f85579e17a93d62f88c3c590e35f4ebcd29cee4f9ad74a8535388dd),
(0x52ad580568e2965e19edb3e76bc79ce04109b496a708acf8c012fa269f0f35d0e2f,0x17e33ec31b6f65320a63c44a08cbce5b1f329d359958e288dd2b7f81ce45ff73ff1,0x164fbcb5dce93f9af332449a66e64ca8d89be37b8de6a78d3e8ee3ebd9e7a6ed5c),
(0x59dbc277030303a2c8a4f7f1f36a402691b909f3e275094077ff06446e40640851f63a0eab,0x0,0x485a42ed8713a06ea407ebde5b2577ac0a38ba147eee7b4676ef3444ead5e44fd5d78ed57),
(0x4302cb0c6f115c98a76f627ae2f4f3c820b989164948719e83d675ea3589b4dade5eb04b3b2b3e4529,0x1385588a883f992772fc0b630f50991966f17e9d420eb965692f10e57be437be79f492c9d2d33b017b,0x206d6d001449eefbe4ba21d276a1f6dca8da41b24ee78220fa31fc85c672b4f59d0de6ff3243c5fa78),
(0xae48ed7d881100c85baf4ff206ea2b402262fce89a02a2bc75551711ba371aceb8c2851dca8e251db7087f14b1,0x0,0x85a56c78ee7e2e13058fe8d3defaff3d6833bb8862aefaa2c42895ac12eb8294bd039194bb050ce06fcdcb16ad),
(0x1aad53aff1aa08dabfb2180b34ae41e706cda7a031aa16d5ffe4b6b6eb5bb410ab91f921c3aa59900eaed6d2d5f75fc9677024b,0x0,0x9c1b6ef5f42b525181b644eba16d3a1c6fd24a0e9d37f014fce6ff94d30896a470caa6f3a7ddf81b526326a072823a178faae2),
(0x19d8af7b90894df48b8f79076ddc27a7d8bd7cfcbed4378059bd307e0c32eed4ffe503dd7dc180347f1a42481a24572e62c1ecd7dda3,0x13d0a4672c89396608ea41f19ba35e3f4d70c7b085be929eafee820a0dbbcb3495ff40491c9fbb17a3eb9cb9cca494d95da698ab5a3,0x14f8ebd97c6556a24a391d91a1dfeaa9ff58bacdb35f01957462b6a3f790affb9a43a1c3f4e197bdff6cddc063dc5ead0cb4429b649f),
(0x29c4cea3d9d434148c69ae7956c2f4f664d7bd24406ed95a4957ee1e1706edf9a3d0ee93ae57d5e65372d0ed13d0607ab204135c3bbff477631b9,0x0,0x77fa525f9974e9e1cd1f25a58d2c379d4f24c22d170af9e17352c1931549d6dc9fb706cd65b0eff44b1c8735107b423cb8620d63b8967c5b3ea1),
(0x1bfd4e83bd58bb0dcf18cd37a223a9460ba14ee4137e46207252f2255f7856b3961028536b377809a629950c6933014b7d56e45c8f88f9fad1e76e97bbb51,0xb56a2dfcdd402bc0a7865cf491b96617a607b5aed2c25c5c59a2101549bb34f0a8f04f86b31ce539615a1932a0ad32212248a773727c1ff94a72c09e4e8f,0xdeec1d15787645a16a18fae7f2b668b06114b1e7870915c030ccb0adb83a38914c92cb637b7f15823c428e75fb0dd49897a23edc1405e6a9f6b47d079b44),
(0x2de683e8a2ac90b2d83a3fa6efd96712d753b664d0b0176cfbf5fc953d040f674b7d465b46e6da8975f3acd503f9cc263959eac0f02acb7147a1a9af3e1f412c14d12c6f,0x28a7763bf863f79b937c2608d6f6b36cb4393bd5c89c1bf228c36f8ba8c196cc9420a96312821f517aec28fadc0afd45db90a363fbde6c4e7323414cf328f955fd1f54c,0x1d1626dd9eb55dd46d37646e0ead9810d59e58111c207abefeecfb90f7d60a2c8b586aaa7cd25758392971992e0048a29cccfe231050857ff4521319dd52c8ff31b1c6ea),
(0xa2cd9bdd20fc113a56ee99c41ab71996d3bceaed943093168dac7be1546a66a25fc053cf41a086bb2c4cd1b63749cd02f6860c889c58994430ec98890b3fc1aac9e80e747b,0x3d200203fa34b7046d2f863869020917ce0a6497460cd7c8b070dfd64c31180405a19c8a05daa7b2707875921a64e7aab786277f8914f6af84aced9dc4559b5f823af05f55,0x671fdcc3d62e079ce370a31ad180b0e812e0324e00b1ec0bc83adc8a7c6175975d000db24e81f265a995b771be5bd5482caf7f651859776fe90833687a79df44ade84415f3),
(0x37824c8d5a4e195b023994a8748ec7e98bb2e81e4f27197936ecf4d6bfb8ea86d9d7729d9f05c910c6f540698dba6b1856351f3044ecf91f770e928c40529d6ddfc651dc0577ebe1bb9,0x3514bd08de8f238abcf7544424f75bbe7a47359d0a8916ee530c7d0c0165612654ff9ebaa749f222adacbee5e37456b71e5a8b91707c53cec17dea7f30fd1ec9fb9a92694f516e80675,0x216606daff77a57f8bcaa1207fe0df175febc74ace4661f8200e763ebfa697652ca2a1f3da57af6833754445bd7db655466284fba993b36367b034e02c00fc04a3513e767bb05f7f336),
(0x5a33bc65b2bee933e39d9191bd6804db8302b931409f8964f9410ddcf78c7d1b21fe1a4022faf888832eb89c6a17c34dd424600991a0d470b11dfef7d723fd32a574a78e590642a348ff,0x4c1e968344772fc41d21c6471b73dd462f05b331e54d31d37eda840ae503ecfc6e7663d877b9472342c842fd7b9f477546554502c5ba1e8912e2e67162334f6eeb9d7f4a08c8bd6ddedd,0x48b894ae9fc459587f4d2b077e1b00aec703535d34cba8694b351faca9f89c3a7d2df8dba1ae76fabe6aec3b755e7417934a034ee84c77be9ea090cca146556d2fb18c6c0d1f56152166),
(0x51c92b8234d5547b3ce14f731c740cb2fc8177b41fde22b3fc161fab04f8cab51a5637f2bde372667f8cf16eacaac1823bcb0bc54516550f7e90cebdd04950488a60b814581dfe0617d4fefcb51,0x40a98115b647cd20c808ecde55536d69c42cc7e2b5d224967df8956062a6d751be52f657d0b6d44d2ff33633c23664548f5d4cbe8968f3cb8a3c25e21dff3cd4c8afc4ce4ddb7fb251092bbf33b,0x4c6d72d24d2b0f94a6b198ca857e90ea8a5b7003f3755269b5ea252512a402e9412d189a9328900a847142daccc6576f34a368e0dbf6fae729982b280c9a33089ac5bdbcf3d6f70b32b166cd986),
(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dafec8d,0x24d14715b035918d55b40d4b32bc2606213789c54cb54aa2d68a35d52b3ca7bbcced2f56791201ced7fc42a12be2109a09a8887aef91dd9ab5fcfc3b8d0cf8149a0f5b8942ad7d45c42bfe14b3064b,0x22418486d8d33599abe9e4d22411be32b0c69f785d6721e4a8e14a633f98cdbec053e01c904c668f01effdb26649467a3ef7f9f62816f7d4cdd1b6c77050c14354b1e5fd6968f1e41c87efe5e00662),
(0x31e1fa4d5d4c1434ffda3daa879351daade76c5559df727,0x0,0x0),
(0x14e5e0a72f05397829cbc14e5e09de2f3180ebf9e22216fdd8eb3d,0x8dce4089cf038de0e7fdef7350793d946cb3e2b2ebf89384d593f,0x627037c57d3565473ec5d0c3f8b3bf6c3ef29ebe494161cc284cd),
(0x1000000000000000000000000000000000000000000000000eeb6a05,0x6023b4d3e6d08ef400d0d73ec5cfe46131d0daf2b6110f45851ee98,0x162d8ec21e287d84a838740a2b54c8cf26f16da23fbde7bc53badf9),
(0xffc7885541c141db1d10692f7756318923900b2d531c25,0x0,0x0),
(0x1e668ae17374f0f2babce015d9b3d59a91fbaefeaef1475991db193,0x0,0x13f897486d4eb98f3d33dfc56bd941da94f3e3eeaa2bfb64530c6c5),
(0x1000000000000000000000000000000000000000000000000000f9a7811,0x0,0x53e72702fd54ff4bf5ee84da4bf5543545e1b3a7b5f23c25e27603ef92),
(0xaa5b8c9a04552f15425f675668545092667ed0c5137c731c3,0x0,0x0),
(0x2d90d65e7b9df30346bc0e91e7c75a55327c2359cd623a582270b4f1,0x31fe278a55273bfbc72fdf386ba2f53b72e5fc9f2c190a63cc5465e,0x10ec7b916eae939a388481727ef97c6932944ccfbb9352eb3a8cdf70),
(0x6ef250e443c380b8a8a604be16c975ddefb7af89adb3d49bddccedcebca869c75,0x3dfc1bc8ae06dad124e0b1c30010afa510620565b93d99f37ab1901ecf1d88d7a,0x35c44edbff0d40e70ec80fe366c459c34366f2d2c573881f4200dba558323d985),
(0x243154ec8fd462fb72a9f6841c9ac009e8e92517e0c6df147697a7fed5e2a1c404231f7,0x15a17c62afb05e902278ca83baf44390f179a421dca07a95e062147cbac687db0008b36,0xce315ce02e98205023472744c381607599f906e345e4bf6ea996bd5597888da5ebfac9),
(0x5df4c4d569c0cbe0f982767b836629238fd19f4b57619dd86fa9b16d7805f8ec4c36796c3002b537,0x1f8b117f7ca57813ce2f335a056f3fb391fe35b760a0ce2bcb333c1941cb8a30c5b7fe1888d67171,0x49d746810f70147d124a223ee3ef30a56ed92d0d926ea396e694f5284262d67512406930993ecc6e),
(0x1c689f6cd1f8ca4110aadfdf86b3cc302b485eabb4de9ec558f3d2ba7f8e9604af5bf225cdc608d7ce63533,0x0,0xd3c8e78c0b37347072f4f5370a88c0afea9ed1eeeae2f0580f0d08252af91d672b24d1b40b35992637007e),
(0xe62eb5bf784e14c5b14c8470e12e51314ab32112c240c2833b0ff31f1b170db0deab58642119ba6d0bdf1128e5,0x8a0f36eb2272aea29de2f6207edd26c30dcfb31df046f852ff31298a7e6407efa10fc84c1ba2ca075ed9992913,0x1250306d6dd679b1a7b57324601399a6445272624bb4e3458821af6ae1d46f4d296814a1fca78624a341dc6d1a),
(0x67b665a705ea33984b786d0e5a17029127a76968cf94fe8c179049afceb271e84a31a095709fa8007d16f22996bba4017308a1,0xf1244a1b2a1d0140d13a3e246c93582085c9bdfc69fab8062ec022499a005c230f1534b6b59d8f1daeae710d8f9b3cb562e44,0x65788a33047757820c61d49cc8cbcf265912f886f1f153f90da32ee286a5efc4e7a2941ccadc934ef891b1112966c38fc5f911),
(0x42bb456de9a8b3a11e7e2e03d3a73b7000f8a815350588887837c76a2f45b74068023cc0ea3db55794fd31abde46bf9d4f7ffaae1c8d,0x164ab2f3d78a34df722815e5a9452a2bcb7634cab2514405fa2c2013bbfbf91580d39854c9b1239416f66f7cf9905cb36ac4b9947c2b,0xb0d860e0a848b63e7dcc171f14b616d961e6d31d537c5046e65493f3ae0f0560cf0013fb72ae62d0547640e75948ad31e7d92e9b3a5),
(0xd08938f77a2f31577f4a4fcbf56a99be03090d4245b14aaa77ae4ebc85f9cfb4644a65e058356724eeb1482245c637d60246b8fa23951,0x82c5b849d3ad89a0cb5ae152d861f989857e1a25b6633220def060d1a2949d73585f83ec1891b3bf5c04c097edcf098f3579c801fe399,0xa659f41097eb84795c5d6ffbedce36e6b7cdf4130f44dc6e9508dcd059ce94f2c3e50ffd0d0d426480f638612dd6015b55693f5988d1f),
(0x28bacd2055dd37a316dc8395d5eed2071c97c496f19ca0954b600b613b802a9f48ab8c0e38fa003541116afc23b2fec7f020a3c88161fcd,0x30d0bc4d4542937020eee3aad3f467178771d30e3c9a4ea06a26e6c872508aca4bc6724b9d2ffb7b76938caa2c10914d9758222797f30,0x2702d4ef4d33e1f9db06cecf5673e432261539f5bf1cdf61eabdd78043a6d5d91261c092256d7ba31f603f57190a0ab40ea2f0192f1a8a0),
(0xc41504e6356aa29961df7929dc08f1667d80abcd1b1b058c18dc786cf98527cf62f47eecd2b535737b4e42f072e3474b9ec91a64c1b2542bbce9,0x83f5b38cf42b494564e306949ae033465b066e06615df2b0008c01bcd6fca73e35002c8d72d302c91cd388c866b90ffb39d4b5b9ca4ffa4a00fd,0xaeb9b4fef7529e2fb7a0ac5fcba6ba2bd341f39a01574e4c47c4006f1066c9cc3feb074a713db3d8538f199c8c717fbb30f511b884a70bd58c37),
(0x321f4d65856d667513108279039458c6bb48995465e1ca9554e7b0dc074176031cf7dc23dfcb85b9844581cbce569ba05ced86300daf6085a2e3694a2f,0x0,0xd4d453b53131d65783c4196f7573a599e2e233b4901231f7107a46e9c742e637d802948226f13c5a3ef12524f5f1e3802c0b47fd58c4753ed7633400c),
(0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7ffa67,0x479f8612429e3927b98c43bdbaac8cee69879dca0a5e24f4d2b1ad508cfbf35f489156454f673b1a49ada47bdb1ef1230b084fa493c87bd3bd8e554c956f693,0x659c2306f660a93cec7bf1f1e5e528f8c1823b082ae4dbf1fe4c29b14fdf359091949376d2d8ccc14704e73db9acc80d78b5d7b3174ba54c98d5ed280ca8d1e),
(0x1e4fc7ff05a6822157152372790aa6b3cadb87499ead0081f,0x0,0x0),
(0x16e79fb619293a7619fb0fd06f6f785a2887a176a90e15d0827812df,0x0,0x15adf43d8965e26f765ca678fdcfe7752722dafa6acc60927267e742),
(0x12269ca3764ccc2c1cd2ead584fa485a6800388fd90caf026750249bf2a2557d5,0x112f2bb5dcc0c00dc480df88f7fef66445d00da29d2ac67e37c231fde25a7fd3a,0xc057fae4ac673f08358f44319f689329c023449f8970a5f2d7fd6b34b5986986),
(0x168c432f0513526def8e2f5d735919a2ab91aa359e9bad6ec5897a723afb3463352e41b5,0x8dde17465009dd70c28e1020285fa49ed1a3db580c5de6ce4359a6fa292b0373ddbca9d,0x13f1f99a03611df00c1d4d489a1b395300894861e3c41e1cca6598ee81ecda77e6399131),
(0x36f5e3c29c5f18ebf7ea9373c9292e7c823311b24e34e71ed153bab132bd6e604fa8eda25,0x0,0x195383a2a493784e8357842045f4ed14bc071cd53ecd3fc2fe8aa45a46656de0381b2288a),
(0x1136d2d6afb71f0fc455d62ff764e881da4d9bd0ba7ba41cded8e5ddc752788adb1fadb4343bfd,0x6e179a33f0c159104b191ea407e7cac8f72f1439d7ba793b7261582d5c63131c4da8ad269115f,0x4f2f9ec10b5a8ffd760fab5af1b0d29dfe783e6bfb0d856f6fcaa494d1e41d82d5bc98e5a2475),
(0x2e27b39c7990087b815679d209dd01dbb2371827cef8b5eac7f2921404fa32907f9bcadf760a3544f9,0x87f733d15cdd300a38d9836926ca6d9d254401600ac1075d0eb5959bb3da3633a5d514002da4879d9,0x1ecebd279cb2b44e84950fbe46d49b90e5c7546657a66820f8842bbf00105e933827e52f44ed1bd285),
(0xb894898f80e30eaa58171b0f0229775a790a29baf4b2ac77226f67cf839af1d903b080f0d69f354b9b83a3543c7,0xb4a6bdd876bfd11dc3d1f9e45f9ea6ba49446a58f12455a2362c1055fba717b72b3472b5014400e70a9bde92db6,0x51a83fb6a99c0a7343df04eb5b5ebe6c6513489734b8f94fb47c2315dca9e355bc16e71118a9c019fa58fdacc52),
(0x3a2a6ec944b18d2315fa67fadec26928769c7fde76143df17ce31a5492181ac718180c4663e0f26d8bb66c9abb337119,0x2dac51430c4cf7ca5db2bc4ec2e9eee6565bd00d44c384a138c7318865ee7d1ee02aaf26cba61e07e0f329a6fdce9aa4,0x2bf28b2bd06de8f9428bc370e5f24df14abeeff57d047ac7fdd2ee731f4418859117e72958d6c51baa297ffd383e6976),
(0xe8a9bb2512c6348c57e99feb7b09a4a1da71ff79d850f7c7dba7060d888362e1e048e460bc950308ecb6e34ebafdb9e9,0x9a4d0b663f3172816842b12b38c3e74faaaa57a737d56877ce3621a53899bf9a84ba1f772a9609668f09c6d115c0c253,0xca9cf300b8ed9929c518aba823ca1f36e6aabb5e8e8c54472016889854a8667d7041b5cbc20b8f6f3e39c33cdf986b15),
(0x1155dd7ca4251a9c50f0dd35589bd8ef3b39ac6c0119106639201447d5f3f3dd14894e7e7634834962c6196b80c6add31489,0x3e734d82c3fe0bbc0b09e67a7f058cd642da9aa3e78fce5149626ab58a1c3849c501bd8a03ba68c7b95aabfe0c0ca247d13,0x4b661ae797c64ac939ea1d517dd2cc0de0a2c957adb12af8dd0413c181d15208a85b6e9f27916101c2c85ad37a926e27ec0),
(0x376f637b1058ce7ddefbddf2a5c18fe4645745c5bf06819ff0d0acceb039bbd7b2442dc4cd4a5bc405884755e097573c919f31aca1ff34ca9,0x32791aeaab8ccc4f0d79daf0cbb52d8181ee2c17da5b8edf8c814c2b937f4a587954167133b14e979421be66d8f60338348907816cbcbc230,0x3040bca6cfefcaee657f3a3337ab7e14ce5b0c9c905e72dbe23ab7ff361635e9dd183076f82b92e405e001570d41adafa297dd54a8a6c7c73),
(0x1339993805c34c5c96fcc910ce8c08aeecec642a7c2779a43fbbde6e0deb30deaa468e314f42b4e9a80b55cf51ae2887af5b71d1a5add102b4eb7,0x11f8936d5cfe63f0b3a2fb621986c9e3ead1a56c89271c8dbd4d241dfe15f7d2ccb28a8f247941864bafa5dd75736fe7c1170fb36209b4bbc2703,0xfdbea5658f0be287601baa2f2c0c4f2b35f76d1311095c357bb46a04676972ee2221d87981d745a2532a359e1cee4e9a61e67a1a2c1e22142af7),
(0xb661b313f50adb7f0225cf34e86ccaa064f2ce6d8acb5e7a429c435a9b093972bb9ad6ff1ff85c7ae02a551afadf116d33f1f288650be7bd9a121c43822a5f,0xfa44827f4e80cc900216d3c2eb8fc48ea8546cbbaf39f23f7167ae01d36769d257a657177ef2fafb200351057f80a00ecb1fe014e05aab9e2f57d2cababfa,0x93075c4254542b17be5595f15f807d12a13d8bfdabddb9a93f445765b4015686dc14a33440b02086aadbac760e934cd6ef840a8bf91b13d9796d39824a5026),
(0x1af84359028175eb537be8c574288e8c44d2d2deeb96ad9210a7b6ba26a2c1f9bf5e0df27d9f28c526cd9f5249036ee3408df55a53016196dcfb1de858c303d68911a469,0x19cc5ea72434d76cc487de9ff94a0a185bc9475865f4b46e7fe99b17f190eeae1d97f0b08b94f1bb51cc68b5d1cdc36a37539906cc6bf5d7181fde61fe6822a8f06aa153,0x9403397b0424c3657eb50f22febc8ea4029bd893bb3fcf296aa43affcf0017c5317e2ea835eb209cd6270d24b8ee06edb079fd293e235c349cf6975e15cdab26abc61da),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc043fb,0x2a19cb70c6bf85eb44ef95c2c1ade4cb346f152435b26a65a70a0454780ef09c3c8304983da95445fa2a271662ebb0428cd6777a96aa5527ec45df249e5eba084296970968c454,0x1fb0b55571210b2bdd929f776b4cc014d5fd73e4ffbdbaf00675899130fed413cf1472f31c4ad1ba9ea0375132df8dd97634e938650385c07986603007be478595ecf70fd0dea3),
(0xa377fe10d41a028d48e266be099932d6dd6b015d0e15d7,0x0,0x0),
(0x1ea061e9da4bb0f15d39352b224abfceff991314bc3425846015,0x1260a6849f02668f96f32b567ccf1b15cfe00e29552b1fb66878,0x96f31f764a72bff44c093b5f9c78b1f7b5fd5188d53cb3da6da),
(0x40000000000000000000000000000000000000000000000000000010dc547d,0x299e379048aa2c4d0ffc87d0a8e70500fcf95074f568a8dec5582308a491d,0x1f48e8baeee7472e89acbed9875196205da6fafaa175f809c9a82e45e5d8b0),
(0x40c5cbc3e0850535f15b2f86f31e203c9099ff0e3,0x0,0x0),
(0x1424ceeea58b3179376ecf297252c002d00ebaa42fff7f393a391b87,0x0,0x113c5aaa9251dba63dc51ae1a2d5fc837f621e74d4bad10cd06384e9),
(0x31cf03ac17552d54ba10fe3d7baeaae0c1db41776d5b717fcba43179ff,0xe0a04df9eb733521a8113d62f1959284263c143399e1fef601feb3b0b,0x75a8c8357016a74a9326907c43a512f25472a3c227dedbefe2c31ec48),
(0x511f180b174049842dca0d12429fc97f1a3ed92c324d056bdc3c11ea535849,0x3237ae8da04bb792fef8a8bd8cec10579998ffcb62c116804bd0e07a9aeba3,0x3e10bfd21ba3c2af37243b9979f2c6c6ef5bc66026c4ecb4154678c4f4bfcd),
(0x200000000000000000000000000000000000000000000000000000000001180751d,0x201b9ce4bd471370f535e9e1b7d7ff83c1ffa25a4c25e6f290d55b1b5cb12294fe,0x1d38052a37c812df0539a2aa4dd931f9078a6d0a736768409cdf1bb247b5cce718d),
(0xea2eccbb10fc78e95ee51b4db029175d565e8b3e73fc9c369,0x0,0x0),
(0xf674829767bb33a85883fb18084049f70f976320d96c440bfe5ad97e5,0x94ed5346329e0874b48d7e69d6b8a79e9713244b57b55ee2c34e4be1f,0x9830498882d9f2620e41722421ee745433c52b4fc8d31616d9b4bf6eb),
(0x138e1e9ca36b0a894b85f8dc582799bb529d4ee03ac387070d25727dd1a11,0xf63320a5bde9302c580ea774e3b740f38555b26c1dc026abd072a188ca3c,0x5f4b720984e809952ec3538748c36c2d0f94795413acfa307138d59a6c95),
(0x2bffc4e06fb0d7b4e9ed6fefc65919edbfbb50ac29b2bdc61f13dce4b10df9,0x23bbd57fac5bdffa288d498db78e285fd2ac25b514ccb02d48c6b4dac8e67c,0x1738f614b9787999a2f131abf96da8a30b0d64e3892d2fea0a9d65629ea5b2),
(0xd2ec36e330d0c35b0fecc66b7e7d188ede990d7fc255435f48810ee7b3c07562e45b,0x0,0x13968973c30e0916c39afb35dcc7e13fe585a63907f2175476ab58628a9262e513af),
(0x2c71f8810085533ab1cd667da3cb412fded7943364d4dc2aecfefcb9c3306cae2e5b10401013d,0x20cd23b6fd20ff85e1d254d8b40b4ce4a39c55c649203f25a08d1c8d39c70399be0ee37b52803,0x177c578d92c09c7728093af5b5e582da01db90289f8c40d6ac26b42341d4ff06b6b59fd631ee5),
(0x34c75719309e52d5b323e9b532815d68d8a00007c3a55ef8fcf1f3a23fcf0f5f86a357f307a90d,0x0,0x1f1b60a5a1c42aa5396b6b37360228e74fe49500749518492f8d50a0670a3614959e54d1ef877d),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000013178db1,0x0,0x29373e8196fb706b4cba1d1f910dd61ae14267e4ba5ced8592c0f04351718800b4907873bb1f23e24c84),
(0x4ef9c09e16a3320ba1f2e9a43355416b96adca6ec3b2886f,0x0,0x0),
(0xf863ca7421a25c459c03786d507d70ae25781a0e1761a2e2f6faf11355b0f,0x0,0xedf373538cecf3e00a09644c2f07de7ae3b903bef2ffffb9f5e4e096393d6),
(0x22e60e659f658a9057680a87f65c1c52714b1f01213bce0c5059616b0ee6b923888764b,0x0,0x104a52500d89c44f45f21ca9a573b0e5062493ab5a7a9ecb4d43f6bc02309a96814cf3b),
(0x232bda826aa455a57816da9d0648d48b162d85cda872c5ff04456878d4262d6002a290343,0xf2e33f6494ce6314a060dd267edf6685d91290c08256fd6ece0f9e447af74cb43cf976c0,0x47f4e03a39b786c89041f8f9f73e451fcfc2b8863873a43c0024d4abafe7ebcb2c4ce661),
(0x2d5cc60b0db2a8c78907414d050de99515af845887d2e6f893d26ccc3815f2fafdd72539df8634f,0x2aa068a0af47657d79bf6e9df4346f71e7e9b1e3a7849923b245111623cdb59063e0b7bdebdf347,0x26c963b50e9ce4d6002f88f9f22c8fb1c3ace73fc9733a378949a69d9aa3c08eafc55a02b80d280),
(0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c2e60fd112fe7a68d558bd10c8c192dba460b822a54e5,0x0,0x141ac6e0182069ebe7f4989b26ca16ddad5b126265f7be26f5a360d6a9be851a0d2dae58247a3438d20a1f),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000141c8c55,0x0,0x370f135dac8ea33e0bf8d1299a8e396c727bfaf03ab4dad28d10fe1bd023b57c804504f801ca653bf1493c1),
(0x4ba076555d12c3d7c2ca0c86fee908ce071f4697,0x0,0x0),
(0x35fa78e57f7bcc014c9e116474ee264961aa4c78f76f827748c23b1,0x0,0x2718a78407e6c8d1fa2fe87e7f2adf15d11747a28b6476871707802),
(0x14a2f05decc64d1aefe9b71217e65ed06eb6c7e4c0137aafe010ebc934a7,0x0,0x11c4342bdd13a97a6cfffb72c191bdfbfd4bbdf5246c4e4818471db59c4a),
(0x111c17c9df8f696d95698608c050c01da8dd6d94e1d6800b53461dddd29be67,0x0,0xb90b5cb15e67fa033f2748601a15a42b0c6cc528b63114e19a1fa7b09c1ca4),
(0x3ec9431b802d58356d451726a51952bdd8d0dc69a28bd9c62e069febbd7f1cc3719,0x0,0x3b0e9a2c29ca02c1fdf0f45c90583bb02d9557915a22aa9e3d9e5dd6d054d380af),
(0x1ca030f7fbfe82bca7104d455b19125be5a65515d9b48fd4111a7605e03c5dba8aea71c744cd78ef,0x10f02e8013ba9e6c4cca43e82af3f39afad05e00131d4ec1d906f4eca5417dce04b2664a95fbfbfa,0xf6d004c3dd6ef0ae9acbed6af3f4e86b12e768ab90699b9abaeb1e0d0024b6c87c19798b837d375),
(0x321855b1f8fd64ca245c87395f6be020d1e314e60468a2a03d778043b9c43161f75a3acddbe6ec731,0xebf19b5c8ec93d821920b6cabc966e777d121464851320650853a0a9bb19677d3c61f73507fadf47,0x229ed0734771e58fd3113747a679ab36cde79d2013e617a7f14b875700880620d4d04f759ad86e3be),
(0x14194f71d5bbfa4e3232b7a8feced1fe6af5b1c48126c2b209d16660ef6ef59a649c4eca81aa23aa558a5,0x1339081b16b47e45bef5be987a73ea601f6109e15786da66d48871399f36cdaab96362feab2a95a5b37e8,0x134cecf6b78df18bf97dbe321e41fafcf2f2dd99353046b4d8e9bfab35925f3344e48dce4b3f617dc9e15),
(0x6847678a90b21f6f3a81bab9d18972fb1427c5804170caa31428b67d0d83bf2a540e0a3ae2f5459b5baca1f62b,0x3ceab9e0d1bcadd45eb0776de7581c6729a1cecb7aa0cc1e56b57abf5fb17615ece7bce07720fd15563ba0bf1e,0x2f83aea7966ffe4f52d4fbf8aac68d1e8a7a7fd2fd7b8eee2a0a07e38ec3bdbdf7fc5b645d1448483e4e14977b),
(0xf71e8e35dbb9002ca1f86a630dc84383337e25ca19dca198037cf6d2fc4e0c520fcb582c1d91d3200f366c604c1ce2d,0xa2aeefc1931a90579f288b9e6b7113fe59baf5d0ff3a01758efc32ccb2f0721ba67b56b65090d0edd5221212aa93177,0xd48a286c4d36469207c323021539c152a8b8afc2e6a84ca8a61916ddee317bdd5a978e0755166e522622f1fb58c52d),
(0x1263d11b380ae3685249a982c10d902e2a7bfa35eb2eb0327d4f2112a880de5ff1bebf077db10b28b4e8419747cf54cea05,0xb19d8b43f2f62d8f26224d363c2357a40b707b50e5102fb33f113a5916a09cb8243b3313536345395bb9406cdf056f733c,0xdb5216879431dd72d3f1c53bc8e0cc81e974d226df4e6964714df6ea92a1ac2e9340128ab8f3d4094694e87c8eb241114f),
(0x4d98b88f1a2916849acdf45e598bf54e0250a3b8d4891ea4ec964eb6e82bfa88b52da695cbcd10a2cac02b8c9cee00f93dd5993d,0x13290f3fef43afc9e8d5cc89446a9e713cafad1efaf266b61999392e38e36541e0022da7f0e1a3cb90b0386929fddde65ad7e218,0x36d6da85a8c0d6f9ba282892ddea7967b6e3ab12fde0ffd927882a287bf4dbbc37829e6315ebd51a988060ce1035d5898ccd93fd),
(0x12029b5a08c04589eda57344bc73a180964ac34e2ce93cb7ec8f060039279babb3e25798a8fefea54fe4eda7f30a0982ce903ba767411cd0a9,0x9bc1eb0772326d37462e374ec73503b3b838954bb0bf6c0086b93766ca33c6734dae1b70f0169b1d90dc6bd0e801fd966860a8958f1bb4ddd,0x7c0eb08f5a43558761bcb0caa4f851ce2c95e4eb9aa18ede7158a6664d3c41a94e18afb79797ec0c1301aafa904e770628c2e765d6150812e),
(0x2b24bea56d769694a8889660686ffea14806985b0515b8b3976d9d2008cb7ea761b6023ca4ac31901deab45663adca9ba67b23be879c073bd1957,0x9fbceb4e2307fd0f6c3739cb29414e09936e5ac45013b8d4e61b0455f875028a7ab80d69add44e52abe019aa261d3fc5d92908991cc3087360d2,0x17228fb20673150d2bf1bf5d2c59dfc31a820b374e6b4bab4a456d8b2df9558bd1a52596fa6081ab1d9e83be95de3c31cb4864cd086ae6578bf84),
(0x6112acf4364ad2ce7b335258eafbfceae20ed6cccb70df9414b6a18813b99ed3a863c207393cc164050a24e20123a9b64347563675f96c1281bc9f,0x4fad594b1222ed3b6a5b8a36c741e1e7324f8c93afd30ab7c4972e9771b7f91814ba082d5ea887a72334c5c22df8e7fa944eda5dbf2b5cab743b1e,0x3f71e06b20649a7d717251d5c60c6698f2f6a0b8b6cffddbab213cf68d64a727191953b9d6c3d70da4e7cfa643a184289db09f0df2331a9419cf6a),
(0x129225fe141a994cfb83579c5195900323052df40f0eb2f71e7061766b895a8c2b3afe5cbab5ede1b0e2033c4b522129b9676fea40416100bc16356cac7cd9b,0x0,0x12bd953e444dfecd33d196f1f8a2fa2ca6e08310189b5334a6dde0688f52d3921e9b457a39961d144f21ba5ec4afec311442d5a2203501d9ee6c43e4aca79b),
(0x17c5f752f90e1b583e762f3cb7e7e710a5fa0ac73e710bfd6ce732a1fb321f49f104ed9585604774257e7e14f96e9d42c8260c381affb6a4805648a341ef9f5d6291,0x4f1e438d6438d815ddc5f84a2b9e523bd6a1ef314e8caffecb60a5d281edf3217e303ce5e852cf88855f5b023eef5a57179f161d603d411382e7e73391a8466b2ef,0x1214e93077ad84c2630bccbc33a760ee5091e96dc2df2b34faaa1a220b16c1fa0f5df3eda0d181eb582ae1667e477e584a792d921198860e59307bd04dfe5c99f97b),
(0x2f8beea5f21c36b07cec5e796fcfce214bf4158e7ce217fad9ce6543f6643e93e2a3fd96bcde52fa11d51e287297c2db3a4760913e224e9ae30eb9f5b87cec642d6d,0x2d3f89621f3a3f0e2e7aeb83f00ebd0ab976b1a8c96d93d369fe7ce687b1c45b3aa983ba5455c1a9de3c1c10e6ceefd61054a50ec9614bbb3b621d3dc9d6a4355f39,0x23595c433d360a6692f2819f307fac9c58973dc1977f8979d952204ca41d77ace07fb96657edba5dc0fe7175a3ac385e4b5ca1135703a40e1baa2c4a02aa7e545ede),
(0x389582b904f407d6c87f2e922c808ec0d4d04d9bf46671d5eb6b2f8f608b196c4567a40b8cfa29ee6d7ab54c88ffe416ae04594dee3c564cf3df7345d75a8d0af0ce93d4339,0x22003bef21ae892fecbcda174d11b0afb41e7de3ba9e37fa6142bb01e78a1a293ec6bb1f5b57916b4115af29ac18b6705d27044d5adf47132733f95063a4625fc171ca82f3,0x2e67b067b4885adedb56bae178cc6f025351a0cbf70e8690c3041e8d2f263aebeca5cb9069bfc2da988f14b3a2cec982ecf9f82c52a99e25f065e9a4888ce2b58d6ddc7f76b),
(0x30ebf43f89e641f5c8d455264b53b5641c32d94488b8d1364a1049a475c1dd5ec3fce265474c08fe7d183f93c4d17786e0eccfe1061162c9145ecae726237a63155c833198ebb427,0x28e17dd473612692971b9f8b756c54578dad3ac9260e534cb554ca03fb8e3887699d212406a56f192765722a938222240647f1ae7c942bcf0fbaa8268d92c4e6fe784f98b1c6e582,0x20d38492f5b5db31a09f45c9b062f5db194bd3fcfaf67c9aec7006b9fde9eb946e2f00c12d8e12e108b40ed2f22d85377d861cbf7002d0aa9cee25d1f4c67428291fa29832c1b3bc),
(0xf4289a0954da006a550fa768db49d6cee7e77f1f224e040f48562171db5c6e1cd77ca43b11a6b76c95cef61e6a603e05e53c8b1a1fe8e7442945383e42eaf4c36cebb79fc218b8e2218d757,0xea2488d8b64c221ec5c15d791a48157dd320aa2cf20a5811e27590f87732f2a156e66b28ef0e9617f3abc0697e0f12ba9d6306b35ff32f15f218919d5caffbb831a58dbc0c548dceb3b5b,0x30560c6dfff3312aa70c14d9a3e9bfd3cd3689ad648deaa3aa76245cabb4a8ead6888dab7fce6d0cb39477a2a364fa05d57e163d93e1b8cf2a191f4a6dbb080da54f7258be38d0d00b59398),
(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b7e581,0xd99dce5552b04366c9d175b969b42b9547a1c03139e9259b0acbc79a1ede0a37d2a92f0cc6c41d80bea5dcbe9442ad49b88d2c130301266b154cbcec081bf09881a127b4f8518da51aa92750d59f0f,0x35e28cb621065a21c65e24e6e97d287ade1f8c9ec34e080c79f4cb6f172a03fcf4fb740ee514b15784573f5e0e47f03e8200cd36866c750466cd54d5765c8a44197671f2a7bdb5ece6fc4f7ee020c9),
(0x2bf4063148ec3d75d5c13a930457de705de1f947e896f,0x0,0x0),
(0x386e5cbc8a494167ca75881ea5afc72f1cf5be582e3a9c2fc3587,0x29576074355c1bb94ed45544597ce065d46e89dffe529d6c67972,0x342295b74b7e3b2ffc2dde3cf984449035c55fa01bfead501cbcb),
(0x4caa5919f906cb2c55bbdea63e01ada375c0cd6eed95103ae0b1d3a17f0bf1b,0x47544ad561d4ce89a83df8dba08f22802e2e3698045b6301299084097a1debc,0x464e5c946f65676934c935f1790665490867b6878fba4980c351e07d5041ed4),
(0x102beecb7a876edb5a15a0f711145aa099cb3c9599f2145995735d87b5c310fc3,0xd0e0651e008c8895e8d0fb61c4808adbfb513ab3f061d4cd6b8bd97388f87886,0x8cb4a9a30a582aba5ad8f72b0a9bb693e5a0603eb6e673d1a191186522028f),
(0x17d1bde43ca80454cc9da45df7062539d11f83dee2f18bec92f590b1f41495db364ec277877fdc05,0x0,0x9017fef0fca167396dbc4f8c80cd8b658788f5bbd71fc9d24829614c95655f213a894e0793eb511),
(0x55413d0db2af37f3aea59df3201d176c1d5c09f6ee93301389aca9012079820ac631d4d9c2ffce2fa2c0551,0x457562ffc7878fbd159c4ace8dd894592c1cf0b443654f9f2e7e0d05f7503343147e68d2ffcd7b796d66592,0x18a926e4fbc287839928c260346d795af69d82515f78b35db6ca7e0157bc10b9175a3fd06890c5c84b269a8),
(0x45b995a0cbddefa369baa427ddefd01f837e8b97f80240c7c2c0572091d798dd306d55ce50ec388abfbdcb20b6bdbd,0x3c97f7e84418c68ba7973699bb2cb80f0935f1a11a313c240a44223e7b60f427e03bedaf9bc9e1a68ec96d38b9e25a,0x215976e1c31490173cb88fc35ddf8a20884ccc94435452ffbcbfe2233c0b0c4ff47d9b29ff52ccfaef13d062495a4d),
(0x876eb9e293fcd5b8291dc75a6fd60f0136298ca4ee7a6053a9e8f33d38a66e9781c0af983d38571fa8b7fdf20b3a6f975,0x48cc32eaf401df696cd0c19f9a60dcdcc7141127142f23b9e95ce8a3a195a20946d32b6b7d350e40e3c9b1e20b1e2e1b9,0x8325517e444999312766a63ac6330bb7d7f4fbee0892ead1ab83b7ee5d894b039e1bc5bcd6e69b3678704367e84ed4ea3),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001532800b,0x182d3aa917cf933aa47d79452afefc89537e2fa9b4112ff625952a0c3cf5648de64678b874251c8c11b6f35b5f17534f5071018,0x20e4355dd89c378604ca086ba54e55a0f62a0b8b94d2bf88dbfa20a788294da07ceffeb11fd8c8e322f463532adcef334fea7c7),
(0x1431143a27d779384ea1759e8e0c82dc36cb99df34dcad,0x0,0x0),
(0x505050505050505050505050504fdf0cb6f50805da7c1c925fbeb3,0x2c575f10595f805d09b43bcc22bc69ae4062c0ec8197ed9c154d99,0x38442a975f21a5f810962808aaf05f227d6335939dd557f4bcdf48),
(0x200000000000000000000000000000000000000000000000015a365e1,0x1369b4886f35bc6df2a25be67460cac002abc2d7b3238e9cf77e2faa9,0xe11ed4e986d649048b3ff463720fe2d4569e4a0a6ed6dfc5722717d),
(0x15575a73f2daf04c4a28e6669d8d4f37d3db667036213,0x0,0x0),
(0x307903ce0564814268749822a859b45d82070c17407650b39affe9,0x0,0x1195c6ca2d595e6ffd268dc8463e79094bc0368f34dacdfbabcccd),
(0xafb6adcad38c5490baa6a77da24bc70d7fc3570da09c17ed6b09df5,0x80695a522dccc1c06b0f0ca485a0332d0b3869c56d21f3f044ded8f,0x3e34c6f02cfac26c91b38b63ef2e249db39b7e8dda23503ebc143c7),
(0x51acfc1c7c4106da3d849a4758573fa52fe520285202a3acb18aa0ab215abc51,0x36323cb1bf6ab02fdfcaee85f7f052ada98ab0cc7195c32c273b00a846d568c6,0x3c89b8ba0806a1bcc0628bd1bab0bf4702e085095cfe0a2ac13f39907a845cad),
(0x72d6f20f8ed1fbebe60156eae6c4f0ac4e25cb0e7d4f6a20580ca84aaba4a8eb75ac5fcab,0x6d51724a539b57ed0c128bc4aebb92a98b65b873947f57d8ea9ae0f0881b923385f616bee,0x53b109df9f49b6ca8115f7d65d135bdd1ffbecc6ef85e8ff1203d9f6dbc241a0b1033eb04),
(0x34e5113732d9a77177052212630589e53200dbfba585e7b8a555f48bc595e2627adacc2e8a8fd3,0x208df7685fb5c260957a2fb9720160b3cbcf506c2a05c12d8327b1025c1bf34f300a38835e2d9a,0x6adf8882b7db6030b02e303d67d16acfc1fd6b3af6982754ffce61bbe0834c539d2ca622ba985),
(0x1e1912ef2f67626eb696a2de17d5fe41d7434e6475cef2e991761e92f7cc4907aabee9596684c148514b,0x0,0x129d9818f8d62624706ebb43fc873f4239e7530e19c0f629a0e5ff1e31c98e09151c38b4b927832f841b),
(0xe94aa9d05e886d8fdd9d2696fa252d5a68a835c119fa30407a479f7b38c2bce5f8025040a2a6e5d68f2f5b78bb,0x30cf4a7edbc6e189a4173156c67d7658fb53b34898269abe9e0144597573191faa466f5bb0b6af9cfb1854405d,0xb0bd1e88317ca546d6cde20518abd61d417b54e4aed72609a1b81784147c51a93b72a497aa9a59369b2dd11b77),
(0x14e37b6c7436df2f5dabce308cadcc2b9456efb0263f72cb27ba2cc39cb23a0e7fd48a9114a9c8c4feb0a94c499a1f,0xc5e403b5ab2234f1589f0f609b1f88b77911c68ee6274e5d4570d4316c3fecd4a045d0bb7b223952a91c25eb2399b,0x976a301ca5276172ad258c9089384f557fbe410406d3dce616ca823c5e8475b4d170e201e1e2d754d72b33978f6c),
(0xbe38cedfb8fb0b8ce87fbf32bee5adf43cd137664ddfbb1634259cca9d65cf82e9b0471dc83c0cd83f74d80c5fe1281cfd74489,0x0,0x8a0f5bfcdf54eafa1b0cfcab3bab4849f8c1f92fd9681a249598dcb8bd9d6e2f028b0ba913abf75ec4d871efa42b3f8d69ec496),
(0x17c719dbf71f61719d0ff7e657dcb5be879a26ecc9bbf762c6854c98405ed2609847c0e1156bac5b3581606091a5aa9701571e75,0x574c4c97ef78e65e130d2758c1d07837279efe54e78f773dd32b3dc158ec4036ae713217cea35aa2817b2150b67cc29d1d47c6c,0x1229d01963c9fd34d84d0e3dfd463016ec77c9260904b48dc27bc5cf002a71c361cf510862dc6c9d94d935c595a7a3ba9faa1d4a),
(0x17c719dbf71f61719d0ff7e657dcb5be879a26ecc9bbf762c68572d7fb8b587ca70c2ee06c84b70b40e611b853100bfbd9c143ce1,0x491ba46fdb7d6daec711850ba88e480dbcaae3650b5c758e58d6ad1ae2b1910dd8f24bce27a3f8975a5a7436cb3cebac7a9e2485,0x71a6088a9f3f78b791904ec960de9de03276cc378ebb6dc06a62d51c7621d1aec04c87ebc39fe4487d2b3e7bc456a15714b745a0),
(0x575504ba266501a5891de63fc4346285098bed772ff09f5c89a3a2c678197bd2a7b4f9be2692770ddf7ba6f0827e9de4e0615fec8e269,0x114230ccc1f9dfb204c2030589cb7b9a994778415bb61446f24719a416ecbb608b07abc5faa281174258e39f3a1397122587192c00bd8,0x161783e92274d0562edf680351d3b2d954d327680edae98d5336bc2ed2b65ed3ef55b053ac6552d26f070f94e8b1a79812dbed68a7a1),
(0x12d246a0ce3e4cb6d8e8fd9b461cfa2b83eab4116bc8ef984579d018b55d15172bbb17072c0c7c30cb72e0f63dde3e3eac779e52b03b318f1,0x67954784aca322396c1efae5a4f76c2c4e0d788c279db0e194eb0cf9614f7791377c59bae4bb6c9a2236712c31e9336e002aaa59865f2ebb,0x71971568de490912d67b61c32356b4df96fbba9f0ac6141846991b14c88d68732cea32ded30aecccb31e20a2d52378629b6fa78703a012dc),
(0x88039266126e36615b83b8b418ad67de774e1945e4ea1372661249d28b3e82e0e3f306d54f9794d6b6ce5ed0ea6d9743f07ca0107b16241e8e9,0x2333ccbc5bde60ed1607622a38ff44ec3e922ed5c7acfe5caedbf6fa21e6e1da4aad11988794713da24b2985fd4722844277ccaffba2aa7a41d,0x4621715fd6c5a433bab01385b5e15802970bf2413eef57725ac3241d743d6a3b958f27e14242d9cacc8225b3b45ac4b6ca8a706f9f8c90dece3),
(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000156ee521,0x5254b83048765e988a830ef5462f2160da04985892c083aaefdba0511b6a8f355a9d0f58b3def331b0fbf94d6935a9b585e3e7d12d847b352568b5836736a6ec0915,0x23763936eb0aedd0010b19310c17287f01ef237b71e4f8460a94f2637747cc812ae93e7a8e25c50fb0900dcdd6255b1fffb3d31a914b0a789cc5b20b4ade9657dd57),
(0x317b33b246beb39d2a97a5eb3319e3f973,0x0,0x0),
(0x8000000000000000000000000000000000000000000163d6757,0x1b1c2141462c7480d5cc1557db2ce1230155f27c45618823d62,0x610c5298290a38c72a8e8b26cd4fe7f089b589e6924461f17aa),
(0x8d3dcb08d3dcb08d3dcb08d3dc51eb5cd374ea5626fc93866f,0x0,0x0),
(0x400000000000000000000000000000000000000000000164ac007,0x3d78e2fea1f68dfe0984fb0ac829665241af09afe0c9bc81a1666,0x3eb82212dd7c8040646253a1afa9a0c20838961db8a84785a4e71),
(0x87b482efde09789ec667bc28574738e9ba22b4872ba27f6b3,0x0,0x0),
(0x80000000000000000000000000000000000000000000000016b2b6fb,0x101d1186f327263bc88df1fb8d82a2766bf51ed542a15ed11debe5ee,0x4ec750a1c7ddd81abfe71563b526e873ea7f974444478032e7f850db),
(0x38d54a41076d727af3b952802dd5c8577b35f5319,0x0,0x0),
(0x210fc0a107aa89f06bf9942d52a75f41a6cb9a9713ca96d739fab,0x41e7f69bf424d281b7669e9433b64bca551149a7ce2c6b22ee21,0x46d58bbe72dcb36b81f92deda2cbc3e42c612556cad5dd7c1a48),
(0xfb80e3763da91e25d0d036948dae6cf3f705fa31a0087fd594435685d392218599a071,0x17d7db49043cecf451afcdcbb387da958c0abc792f3c730ca06682cfff45baf264c2c2,0xd47334c07eeefb20c98b08a3592408be596fa3436013f2bb0f8dd62faabcec496babea),
(0x3741940cf787526c7b41ac102bea7c1f5d1204bea2ad1c3dabe2e14a3903420fdb0c3f72db3d02a9791,0x13d4464d74f2b95adebc41a29db499be1add77114a56de966cb960caadc72c89419808da7902dbed04,0x6e0d7362dfcffd90b5cd6ccb07f3ea619f59f5cf7e5a02acc4dcb10f77020f8a5f278755c70923fd75),
(0x2c1bd53cb92bd265fc58ab6bc8a579b5c102c37709eecb413355c7516dd6d5bc73e98374fb9241e36ac51a473,0x0,0x353b521e2fd4d89105c06dbd2fb2320e7294133e28ff721bf64241af78e95582b6299cfc58bcab293674fcc3),
(0x5ec3cc2075d426071c2680499113837c7cabeff1bf5703ec49fb2d1decc7d381e91c1772a8d19f72457d3f00aab,0x4057572da1294f036114c7ccf152828ead16297f816e4cb9cb5d69411d6aa4fbb75469b1236ed5010064a0bbebd,0x12c297d29427e7fcab025c5aa917fbe54cf7df08e6a1fbcbfa7819704793cf4b84bf9e435bc66b1607b3e5f3320),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b17397,0x2e8a35e0aec5196822646e81c199b80144f24a004d34698e4c0d3565081ad622b8a2593bd333576f7cfa0f8e20527b541a6,0x1de9d61be8ecb21c49bc180851836a537ffa5c2fb5314c267a438fd50c2c82b1f58fd08d5bffa76edc73664389979e1db53),
(0x16ff296ac6070de1eac613cc8afed4508e5d6385736db290dcd,0x0,0x0),
(0x8000000000000000000000000000000000000000000000000016f7fb29,0x7b2ddded2dcc83b14f7124ab472fdee8f9984df1c64b00035781553374,0x4d45121770ea091fd59d104ba294290eac77e837a0cbe7e619c2bdc923),
(0x46e2c36e0aaba4da9a62b07f8623584eb1c4185acb9,0x0,0x0),
(0x777939962ef88841bcf75affa62e2555b68a68469cb8bde00623893,0x4ad8681a5308d8e9b2721c04fe9692e6c42ac9e5903453570d3a1ef,0x41bdcd2a28f34fe4fbc11bc00879eb848aaaaed5877b0f4fb7e2bf5),
(0x1070d759a1d2a4b3a8f7e73cc7394cfbbd70ceb05fb34fd98bf7d3efa12af7d6db2d,0x0,0x2360bb57481e23d0b04115d32d76e11243bf10464ddd3f12524af53550ecea83410),
(0x2ff0eb152fad79a09acf91daec77088979f20607694af3f89200007f9dc46108a66df4cf,0x2f5f9dacc61e3363e0c18f39ff3d7593c874757ff0926a987ff819278b7c8d6bc0774c14,0x202ead66011b89661abb3f3ba39ed8aa297643bbef7d57835cd3dced7ddd671f3506cf74),
(0x2708a63dc6eec7a6f8f686a909a4376a54fde7945edec5b2cf2b55a8eec565b5bd444c74fe0e65,0xe61fd83e7bc5e5d69be73ddf1a4f7a0d10e35d6339a1f8f47612376e7e1ab53a090ea89bf6cf6,0x1c6a40cc484bb282573c1855f34be5fb5c48acfbe9beaa849176afc19fd1f30f2fd085e4cd501b),
(0xdcdc70a08c1a10ac43aee4ef730dab8d25e6a4d378461efde612f65cc7ffa246cf883c31b77d8d005,0x9ff105349c348e6feec81672b57d7d1a63160250997bbdf25ca95dc40b58985c8753aab30c3b4f60d,0x735bf8905745d903fa19d725e73861f91aaeca93d14166278c30ad150277013c9773017e1943c22ef),
(0xb3731b8271d52d8bf6fe1a028d7b1b62aecb65ebcd37217b833ce0e62e08f098438f7c569fc2247bef,0xad6ca1423fd6639178341d5bd6774468918556f9154e1bb2377ac2e8562f868f28e75d1cc0082cb770,0x671ecb672427c55995e84fb8d6d4c2144e5995e944c5efc992afbf3ca1fb05523bf4a5ebc5b5a7e913),
(0x14a03c99d3e701410d7107832a131499727253cae84af4bcad1805f521bb1372eac5964a6148aa61cf03d092c5,0xb6e2c45af9d63ad32c8e3df997a9fb32bb098bbbdcc63c08e098a5f736d9f9e707dc4c3ac88cd8fb892ca0297,0x1232154f2040af2edbafa5fd9bb0dbde1901a23f2bcb458a9831395a0a931ca6a5f7c6c0613d0001f84d84615a),
(0x125b2a6e96495169b8ca5b4386edc3111f8e26fa5002d51410f9bfac86bdc50b4943d3887b32beea2bf72412e07ea7,0x0,0x484ffdd5679f41ace4e8fe23a5b404aa701ab9b80078272aaeadd123f2015456a2d31a157e426dd997f9eee761b97),
(0x605e9ec49500eb6b0a265f2284604019e5aa4ca2240edea963faae0850bd25b41fb9dd8e7078f22454b87e6f4c9494c9,0x0,0x35e4529dbd414555851c5cfea405ea67725bd716e9452456f0f92d5d0d404e95f90217db613bd384d58d6bed045d1681),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170226ed,0x0,0x1edc7d4429adaffbb7e3cab118f1d30e4ba4927dc12e99464df1941a645d6f1823cfc3a9aa88c14aeddc3b09affb3670a6a380b265a7),
(0x37638a9a385f3a54cb0d25980760fd2669d6e4d5a1d19169,0x0,0x0),
(0x477f3fda0466142da9c547bdcf31e40ff5467a10a2ffa1fa8e97949,0x3332005c693f250944e3643f933ef46e26080a3025ac5ef3713c1d9,0x34c689215f7399667357e89eeef3855831b84050d81a2c9e44bd655),
(0x2000000000000000000000000000000000000000000000000000177d5147,0x1a4bec3235b39a59644b95afd28aa3481709ad0798093aee0a3c3f29009e,0x472c441755c459466ab6de9d2c3d9d6c5d16ef42ab289428fe74e68770d),
(0x3ebdc87a27adefff848df89e280f7ac1fc3220f2524ae3833,0x0,0x0),
(0x10000000000000000000000000000000000000000000000017b0d553,0x0,0x5044387244437c17a6ab0350b2a0e7512dd94a4c0441808f15d215),
(0xdad7880a8b8e52df8418d8c6a08ab277a2c38a55465e060251,0x0,0x0),
(0x769d6289213091dc8c6fdc9cb677d5fda4cccbc3563f0f834b0111d,0x1bedd7d6bdf80d6f87ad41d5e4ec2adf3cb84623952993cce4d2a1c,0x5ce690b7bc4782c975f073634041a96106e0d4d0f3c112baa791e8c),
(0x26e90acb2a2dfe79d534c4cc0ccd48573eadff5f8e6a29fe182cb0c36645922d,0xf7d0948d90eb39176f12125c25abc7436118d52dc4738f16ede535776784fd5,0x25cfc470c67ce8ac9c7da028c59df38ba8dd63a6fd69cc836d241f3a5c8edc97),
(0x9ba42b2ca8b7f9e754d313303335215c6faa41f67b4a53e914c3713e087ccd71,0x27b49684247007704eeae89ef4d60245b5d894ae84c44c81fe70b2a04a8855cc,0x3c3625e1313dff25ab6c64763d9c566e6c4377acc792791a1bbeb9f45997201f),
(0x2000000000000000000000000000000000000000000000000000000000000017a15b01,0x99d8d7697a58239f7a49a16d17ed7d708837c4383a5cce9d589e2b647053da87ded3b,0x1de16b4c8a046c3c3a25d0b375941550ef4eb801a0fd59958edebe1d8e7667cb017083),
(0x18913f122d351d5c1f743817462cba0cac45139e06c5cdf1f,0x0,0x0),
(0x3762df5c7b7109d1fbad4ad95256c406d0d4e4855325557134e266a7,0xae6a790d9cee773cc9d79c8ffae05e2fb2e10f5b0ce7e0641c259ed,0x52cbfab44f2e1d62935a6f0bd98d6b21822abdf1468b77c70793b0),
(0xa2b2701faa9c0cd8d34d0bde61dea1b17d790f38e73904603cbffe827,0x7a0b5046210e5ec0fccae66342574b104f5c3de1d3c17628d9ccfd025,0x2faf69587048c6f68d086a3558abe2e6bce4433ce5153243a6e0819b3),
(0x4000000000000000000000000000000000000000000000000000000017b21fbf,0x0,0xace1f09f30eca1756ee0c748f70ead5feeb01e68db0d279d2250f8316c0be9e),
(0x2eef871faddaa33d213c14937c47caecbedcf2bc56e712e4b,0x0,0x0),
(0xa19b659db88884fcb3d5b0ccccaef8f125078fbb33bc60586bddf,0x0,0x935625592b0963feee7e4ff9b9d727f3e37e262a517c69e046e40),
(0x60f39c09e36e3c3a8b0d155235a448fb8afe4ead070257d07fd82306193dd,0x0,0x4e9f2b03865a7eb32f2b5c67dbf88f7826567b429f4a59a53408ac6c7b506),
(0x74cae7483f4223e5aaf945752e52b215e48da58626a7ed243c1ca3a930508a44787d5,0x0,0xc0db202237acc66ceca961e25a8681cc10b506cf4663729d7ed40cc2e89a724ee933),
(0x2804c63350182789ad49d116af829610827b75b73f91034c928d6aa36486d0613400727f3a213257,0xaacdafa2b3570b284641b8ace335c7495ada7253ec8f0668f74638755ae60d2fb604c3bd11bd315,0x25e73e9e6462338623eed7be5dd36be7c5dedae06e68d7d5da6828d1e4f5d2bfadd11ee81b7d1451),
(0xff61d699a5d4d9cc807487ad9dd2f65dd9ffa33b18724d95617dbeb845d9143741f4f05914a67998c66529,0xa5caa2970fea7e84bc43b7e7b2105a8f6562c8367846ce08f963a465191fe1647aecb8f99b7a8b8b466d04,0xeb4e8db7e489596befbf3c1c8bc25a00dc1ad1d46db409ba08978f997ed3561974487257ff30e5dfb508d2),
(0xcf7f7e5cd6bcf0f6285eae3d103b682c411fb4a003dd851c11e6b8cb27d65aa66a9a61175bed86d9ee47f841,0x70347959cb086fdfd25c5084d493e8159bccdfa0f1b6803504b5c99466344d2de8fd58d0ef365c63d4b6fc9d,0x348f6ba9c63b2c433d259b9f4f15751b3e1cd482ed521fcdb63aa22881d73827087e5857bb55a577475926e7),
(0x4f001a53ec0d4b1b0ab7115e699e96382734614a7a2d370ca207b0fc1beed5c9a160a214f500d7174958460fffdb73f,0x52abdf4814b1daba9cfd1703a9c62104b77680fa561ab1b6b85c9189866e04f169087a8e42a8943233320859265210,0x31605a409a012db4625ac3cb7c1cca353ba61b7fce4979b2b32e4e692c29731e82f807a6949fc2ba43555b87f6bbbce),
(0x965af84bab657c62fb25135f609f6a6df545ea7d98199203b89d96a77971c8ccbc2916cd36855b78f6253fadaf16bf52c72c8073c98a28f57,0x5808c225fc9b7fd63355e437076a4573e0aa2b1041856e933cec8e14e94b077096c542ef1be5cba58220db277f7601d248cdf00b81dfef0a2,0x314596883e638c0bf6042f42069f5218797c1c75eaaaa8b1df950a94140e64498a5cc07dfdb726fe64456c21295f53c18521e73c025ed40ff),
(0x1ebf7f87894f8fcf95d2e3a452746e1557947f47112b023d14bbee7c12bea5452e36837fc5435968e98409316126896d898db1aaaaaaea12f2ee62f,0x12393344ac9a89114eb6cb572cc3b0a9de85f67a86c5023cae873070f3f4820d63736556ac5d961ee5205b90f39b581ccc725c950f229b0868a4c4f,0x1822d8251294994fbe481f59d2c286f7d9ac6bca0ca3f795fe50f84e8ac216d19970d9339c201407507deda8673d31cf18927c9ff705f6f48eebc3f),
(0x90fd9b104de6651380f6013e55eedc87c7942715dd8b9a78c4c350870bce7f88437ada1015301e7e8f7dfbeae91b8956f998f59c41d8811ac93b777e799f,0x5d42a93b32070eed8cf7a6de71040cd0ab8a49dd87af3499320a5d893e54ab7606ada96f673299de7bc3df71dec0a279132044e04c431bed72bbdac3302a,0x40bcceda72356996542d54771133a148f372f17e13d1013844e77652c2fcc8705841de3999c6af211dcc904f9934d80f4a7af1508c66741d000a3be6b341),
(0x1d75562a4295dfdbac5a65706c637da81f60e113e3488b9b8656e3dc58a557edd89c0acbed7085b8505b7b565af79613c12034a05c8005bd805dbd592aa4989af2623,0x293a8936c30eabaaee6fc27ebed77732d83067eac4e9f6ecaa67c7d2bf510a1d0ac53f73b11c2609b03f5027f4767f7e364d8cd3a585300ef6517589f3bb74595b12,0x3d339ff5ccc31f59950eac8086acfcccdfd3f4e6adaa2d0005dada7f482d6398b81cd8fbc6513fb64670cf5e2bb0b797223fdb806eee1d2e2b3fa397d1ffe41cb51e),
(0xe3c9c5880895e354e65ffb089dfc289e6a9f77b1274d9aa6c3335a46351555e0439769d6687129f371175a627239c03c8b152968608016d71467529d22e75e485b28763f74e6a1,0xe0bf03978e48ad1be0cceaf38e9fe597de64111adbb3c1bb5a6e2291bf7845e58d7620f97cc21c6765bde5fcebe80134503d1383d8540608a6f44b8a682bc351611e75e9aca1eb,0x3ae97419fd4fde94ee877eb86b3fd96606523652bb75515649fba8f7bb9b8a4d3f14e0c0435ce30e3e20d274ae427f31a42043cc41e3ea6af56dafde799f417edd6bfd7726761b),
(0x2323dca06ab0e37d499a56bbce42c1d7169c51c374d965a3c7d386ef2106101a2404064ebc09b8cac259dd628c23bc6fc3e846f297d4b2460a089889d927d171588625ea3dac622105d4f,0xecde6398a9f5d3e3791466d5c20a4d4047f5937350a3e0b57d41ad5b35074aed79c7d556acfa9f4d9a09c78c71173c453bd597e3d722420816a135eb985f4c004d60fbd9c80449970055,0x14c852931306548133193ce60a6b8fb933ec62ce06ec15a87994d0f820395a9f2cd2bf248330aabc9304af904e17c24ecb700e4728c41a5af955ba8910d0f992b979414073f483c0989cc),
(0x5a0be55b116546f10c9b7e41408b10b729f09184db6d1473b00e09c4c49f8942fc4a5029c1da37129b3edbfbf8c4451ad62f5e043356bd71d9bc038a70911a57fb7ca42485d17b60801c6f,0x2bfb3d9b32de22f05d124e082eb0e8475d0e73b2b1b221ae32140b63b79d7dddbcaef7d828f3b9a68311d701468216b74ef2c496cac379b01460ebe32130b63f16b9a2f3af9ce31636c12d,0x26bd76b3acd6ed06a358f1127aebe686f9e1462cd13aef12c71a613c67d3c1be284d28630edfa05ade3194fbbed74294581a7e40aa8db3936ada901548aedfef8056272986b86acf7bd93d),
(0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001716f1ef,0x280bd9db8b45adfe0f435ab36ec014c5b225bf03fe8fc6bcb945723db93c7d1aaf98dc80b813058bfab60952cff9a4440f98790e1b2b1671c41e1656898db579af31a15a033b0e4980e3e1b9b36,0x100123e65ea4fd9803a7013608b024a7cf63030b77653eeaede14413b29335d2917ba60c0d95fd1a708d1623504318adde8a97ac9c143f59363a2d1bf56e1addb7fb98cfcbc12c0cfa2dd50c5f46),
(0x94bc71e355b7036ea2999a03dda2daf23827a2460b1,0x0,0x0),
(0x3ad0f55fbfab739f465c7989cb0a75eeedfe5e0ca6db63cf82e39,0xdc03604f026a5e204efb7b64954bcf41063dddec100875c49593,0x2207925660353860d1af8edfcbf38af236f2899731978676659ed),
(0x80000000000000000000000000000000000000000000000017e42305,0x314a590503b5adf76cd79510de0d18948655a2d8538fc56de572ca29,0x1e197f1f865087608143642a0cb0c28547887263698cb88098d8c332),
(0x142aa7740e80ebf56172dd8157b8111dbd1f314c3722c9e7dd9,0x0,0x0),
(0xc2f860ef0838693d552183817aa495d219ac0c31c0665e1a7e6b3,0xb3d0f0c1e1209f98b43f45601116653df2c147b8d68b686a012a7,0xc00196441aca8d61ccc000582b743a1caaa766e90efce07e68aa0),
(0x1f57e3b3f89b34d90b4c28b9b4be531c7f794b22d1b43d93b3c5a5826d1,0x0,0x11e17f0527fa95d4b22f104985c1946ef2f4dabcb2c1774aa9cf89933af),
(0x52aa9dde3a3fd972317beda94a63b8e5465ed7c8efeecc1e190ab5ca89d5c1,0x0,0x22c7c37135bf1a076e12b778bcba7d9a4b2c2e623b6e60844a798466118395),
(0x262cb2c4d14ddef059245c277db76c6eb0e683dc5006d0ddb017569088549e733a9ffad670fb3,0x0,0x237f626b3ff0fe7c26287557d150f702c8f340789f7f98f40eadd39e1fd038a23bc05316e3ccb),
(0xded266754eb0c68664507ae5818be0a9180d7f2a7d3abfb1c90c35629c75c6ed20d29ed6d9cd6c93,0x2e3633cfd1c562593e63d99987c548b6ff93be2fdb20dcf2bf4c5bf1c2e2cc5407fec7f6852918ca,0x2d140fdddc5feacc2d22ccbaad16ec1f443732116d3a7fc583ec2330060e09fe689a125ecff952a5),
(0x66c2e860799a668e5aa35dad780e924bfba7b97584c70e84b9451a8c54504cfc8e0d4cf21823b3f42c3,0x59e615e025806b6eaae4dac486b4289594e9f229d21edc5e70296f2d9f43aa864a7d7f1de95e5076f29,0x2b99e97ad96921514d275eda52ec6c63efc775238c3ba6e6e0ed351d705b04414b053b1d6a087c5a663),
(0x187d1ec7e51c97a478a9264603b03374b1d72fdc099a49a5f6af85f477421da30e0e7e0920f015515b3d40df,0x59d798aa5b0c661cd6044ca0c5cec1a9da32cc3fca1570decfd5f59c7227157ae7fb2b5d1b22615f20fd465,0x17144adcb14fa70d18fa7ad323341fba43ad095de6c06aba6c340a1734b45425ee04a163fda81198470a4321),
(0x904ecfb2d20d4d5a23484499f51c0238593b9ef714563e81ccff4c8d5b032dfbea3200d58285067f2e0bd673c47,0x15b057272e0f17b193d5efcd7651a51740b42676bef3ca18783a9b790b33ef969426c42472ae053887bd3f27de7,0x7c650c26c039d24f567526bcd8bdf9eb78fade5ea93e61e8cfb14a2c02ce3346fb4cae58d53361d805832ee7d0),
(0x46767b6a50907ec5033a497f2caead1583921c9ea4ee1c45e078b49458df646b46d0a40d52431b96949986af2c9c9,0x302eb71162681d11217cb7f25f284c9b8d90c674455b4d7ef3cd36e12e3354e5a92aa994ff8d49772dea263fa01a4,0x3811e6123111e2e043741a25d77252a899556e19a04d851122fc127f31d488c6d8e6681176d58f5a24662ebf0310f),
(0x2f726695d8ccfc3f3362a599c90c002f726695d8ccfc3f33629fbfbd9a1e20dd25d17775afd1bba8ce89b36e1c45b3bee55,0x2710c0b046e4954ed3bec54e451b9359c989450b6df67b8c4102c98308e5ec82963d6fc7ee65babea64b28bc571b33d0cf1,0x1fef33d20ec4dca2eb443e3055a113552137f2260cff74c7c8b6c473920bf53fb173dcbcb025d7f9a59798dcee037e93d),
(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180dae95,0x4b168f92cd097c065622bc3bca1382e2aada7d7a2e4f3a7fe2092610ee77e15f814f5934ca0f5f2109aa92d2106cca16c573e,0xcc2b35cf51af62fe95ceb64ed4cefd5690383f444e59a1a3568a2a05c91b9f4c29ce8a5ca45afe2d9c6c391a11c6c71b0a08),
(0x48717556118e1297be4b4ed3c09e6466eb6bcf2f3f959ef,0x0,0x0),
(0x15dca2e32e15f93992d94ae2c4b7548bc48abe850ba08edbe71973b35,0x0,0x6cb5996eee5f79c3e64f23a920cf87ec6a896fc202b8a5928d6ecb19),
(0x4afc147156423e23093e6c6a6cd90e5978fd0ffd58993a2393e6c570fd4d,0x0,0x2fb51e2336ef1e1a9f4297a7e197be56bc35dbf858f57bdf90df8e4a39b),
(0x252b7e28effeb0441a50649f9fe1f4d85cfb11a2c0b57b46435937bdfdef018b60d,0x2326e295ffd8c52db429cb021a369bc5479202653369ad76a06aee7bb887680f004,0x1165c05bbb99451540d4339abe1c789135190572936d660934175b76e4f92652f5d),
(0x20860e63d1feda3b9706580babe5b63d516875a66af2b168436e74156383b112602a7,0x16bc6b459cdc1c78e8cf9e73fc189d213586b47ce3c76f33934369d2d39fc6b38d83d,0x25a5e4f24df112c1a37f7fbb5a2b1a46a22910e57b82fc1cfb2e6efc4e839d450393),
(0x5a369565b416a0081856d94b8a3f226d5da8df0760d95718d39ec4448a813422cbf8d451b459,0x4ba37fd8e64cd51421be08b867cef2ed7da37ac579aca83b858abbafc33bf55e693501afe293,0x48496df23a1cb71713f553dc279d62ff03a30fa46111619d7507da25523fcdbcfc9199c13b7e),
(0xd70c9da1b08aeefb4c05077c524cffd13483cda47ea1e64c7ec2fc35bf325f3b947af4dd8fe81c9,0x3289ccc71ce8b97a482235647a80addaea8fd8ea9858ed20e5a64b340d999825a595193d9ab36ff,0xd5db3f1a2d4508a5c751c674f3b79eba9eee435c1fbfca04e2791ed74f0370a6cba4c6a32f50bf6),
(0x788666770cacc2517ed6cc4009e788983b320e89f33af569f2573cf3bf80c94f7c94a910742ad3a575fc1e6d3f,0x50b21285eb160f13725dbd92c60cef2788f7a76eac0586c99c4456c03328bbae5e8632141f57b16c183b35c92f,0x1131a0eb4780d27bf4c41c403a1498ab3359e1749bce6f324e904576b04b352affddf7ed6e01efb5b4a1f31413),
(0x61d87c271dd63030d10cb908ed0a6b3035ee7f3595ea19577994ff896049f30d814dde921c4f9bbc6fa8d8f48ba1cd,0x6000e5d7b8c3f5825f8be2a58b9db208419fc0e6ebe7790d747dbae319dc44e9dae6c2a341f639d08832eb24ba96cd,0x60c22a0ec3d84ab8c1189114592ffb5fd2bb36f061c0ac9dbfd2b8d4f2a7ba5d58d0c1ae0bb6cf7fa9f70c4f3846e0),
(0x18761f09c7758c0c34432e423b429acc0d7b9fcd657a8657351fa963e18dc8d512572bd53aa429e76c6baa2e8d71be7,0x86c8607ef565ff4c04ac6a36ce07bf4e5b1a4f386b0b8667050bdd71b83e105ba79592719546c0174f4c5dcaae51a1,0x1170c848f8d2cdbd0e8e8dbabc60e9cf6984f4f917c622254ffdfe5f7b196f431928b40debe6849bda65d85e7921dc),
(0x61d87c271dd63030d10cb908ed0a6b3035ee7f3595ea195f330a2b0b899f1ce1c665386912f3e24b00fe13985a8060b,0x0,0x2ece739a4479f9ad4a449621bd8d54e0a8b8db2d7c2f1f583946e6493163f219de6587be95a5cb8e10973edc7722825),
(0x5ecfd5cda7595c124d91640c3630e87d67426a23dc942735bd7d834a804656a3a99b22b93dee8dfb6dab28414217da3f47,0x0,0x2f9e65916712d2244cfd85ff1423dac9c1ea0c1b1d4c193de77dd6ef078ff794309d1381e10f7e30a256cce94ce728ddfa),
(0x431ed1fdab149a26bed0d117c761d5094d7097cdf7dad3a74ad0cf7888ee22ec4538bddb8bbd157482a00721c5e3d254c902a7f,0x0,0x6a58bf521a129af51f7d1087f78b326ad9638cc4e60d2b14444e1391fd7554f2ffef566222c0170ec345693ec0a156698b1d2b),
(0x1a05b2e99893bcc3857a7510780cadd7db45e6da9a57968e9bc16a812ea00be4f914f9032527e09883bd6e4e12fd562ac27b273aad,0x0,0x16067d4249e335e7bb65428a8401b7709d26ccab63efd0dafe9c885fa83cdb2c87f7cba43a1ae5a1619e1bc465b07fd97d02ceb1df),
(0x17ce7eb1dcea088d0fb90be0d513f97a9e466f36b57b6968ef566ea2d1862c5f326643aa6145485c9fac76875925d75415125bbb3d3e11,0x0,0x119de4c1db1eb42dedc2559c2c0ec0d230fcfb039224a8cb61ed8664ccc24957e4753a36e9a0fdf3185bd1ca023de9a4baa572fba2b5d0),
(0x31d6dc5c7b6c3346d01a754e0014811923b99473988f0cfd1e8e023de535111f4f0a78d6ad152bc44c2e9ce51a7317b576b6bf52120b39ff1,0x0,0x177a16efd95879815422734e644a1c72f49e8f7114d938a9c97e28b3e98d6f778b7d1d886352361e553fc4820adadfe5f1b4288deaa02040),
(0x3920fad9a79a757f2006ddda54d85ade3bccbe65d615cef3d0b4e0e1b020616b48f46f14087922e952e06c7127a4d6bedcb9be0af310387c9ba534fbb6e89,0x0,0x1ee4b92a5f6d6133670ab53035d62f9aa98e661bcc946c57160abc45c060a3bbc5e0c4c3a8ac8249906fc9ddd644b7107d89c615001393e63e43637a607b4),
(0x3146237b2333905320065b28c947a1e7133a73a8c52d742505dee7c199473c2d4bcb63ee2498dcbaf664e423b530ca7ef479540fb4eff1855f324e94933b206619e1,0xf0ace0d14c05a7566a9bd46db3ec48399dcc3f5c62f8b788ba6fd7a34c6d63f72f8ca1fcd2e37bf6db9fdefb393ade222c3f9b3681a7094d77da747141dfb105615,0xde574bc83b0fa2a5e8295e8a9acb5fcb9b3718257e1f14ec3f92c5105734ecd68bce352ef2b5fa578f24d495be6276bb95759925828962e9e2f697601daaa852951),
(0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018b5b54f,0x1734798ab3dd7f727f7811cb6425155757636860c31c8c38588c1023bac6bdc8d4e0e826dbd9e545c68a11d422c9e4ac3023f6196c4a16fd1fbd65afa49b962a0c136e6538d4,0x34164cb39144ec947f33244c87cedbe6473fd419578ca450a9250f1e3427f1cac27cf0ecd4da1ba675bec5ca18cc08d8cabc0f47bb3fa29be986e22a7919f7e425617e1f8cf),
(0x106e84f0ac97e84d90a418c01b7a651588132a6399,0x0,0x0),
(0x143d25df9a1a62e891fb01c6265d78b82fc823f260fb4691160e1,0x7cc65f3e2da10e53f85b7007367c45f9fc6b181868bf2cea6d03,0x13ef91d472d7693fa2613004775a3725adfad8641081881e68698),
(0x20f79ab13a04fb1cd5c9dde3c47e82e6ef9628f6e7f8cf03537c1c5,0x0,0x10a363a036048d0fc61a0d3510facc6312fea1c957b9d2bbc9c7614),
(0x11acbfaf845b2ba1359e7a365d18d7b3ea31979419c0c1b0bb7a968359,0x0,0x167e0f5f119c4fbefa3eb4b39570094c3d87dc219346b8049fdc67bf1),
(0x2f98f8493d1db4e76a487af63aec3debebbea649b315c44aaffc115c0a5ebc4643d9d,0x0,0x2180342198cca3c72cd9d1d4c2596efea0dfcbee93f1e11ba3af5aca692bc86546f9),
(0x182bae15310915dd83f8ce7109ebf771cdb86d5b65039c22c1f76b12458a58093e41ab9,0xc1c789e34e934e46130ee0577aadf9ad44a5a8f784b61eddada2fb1c5cca859074333a,0x17841dd754e863f25c49e09a754e4bdb2ed046a5fe3d1ebfc64012fb0aca02c7631c95c),
(0x195cca9f7431345c986cc5ce1fa6b54db28212792f53655989a6dbc116e5f9c3dcf2530ccd5c6e2ac9e9,0xa8b6b63d6c8114594f38b6d7672333e51ed02a517e95d89eed669b2b5006dbfd7a6b57d4c4fc42923b,0x392113d72dfa24f39d9a16a4bb9d465bb95df38d4ec98ba0ee5396fe7a6ff5d42968f4e7c604ca2bf04),
(0x23be69f6ebeb5aca7998369ec4130cce73b1c86b2e029ae80adf133ecb8e25061a00a59ae11ef2f65a2cca331,0x15b6cf94f6848cee262f3dad4e8f1f24e36ed8573d49cf88d8d275a79aa1109fc5b4023992a129e03c67087ac,0x2161a38c51442cd1e1bd8cee92c006c1c86db2786a164c43a663ac6efec8fbaac80f48955b1b2aae43ac2354b),
(0x33a93526e0fa2938a3bdfef1776388826336f3aae87fc06fbe3d49966868b3bf031144e1e0cbb727b748139968d,0x24ec0ed25fbe2206aea512dab8fab9a222de9255af7ac96254f6eb6fe50aed7c76e5017857551790aaab07db625,0x70246e994d9a5bcd4e8779a142091fcab683c5e78388bd316d787cfd45941871cd4eb83af10a2df56d4fabcd6e),
(0x1460d600862b8cc6b431702b7f8df7389fae9e557dded1d40771f0afeedba9d5a64a245e2e94f368a83b978dc2ed863719,0xd589da6881cb481cefaa3802ec7f9424dbd4224069e181f528cd5325dc56d1c468e83cc321b5c9340e6eb4bf142c99d23,0xc55a9beb9f205b4c5792f8b7cc5e46dbe27a9850f3c5f33094147a021ee4255831bebcc915af2f1b88972351035541167),
(0x1ec1e41f8c818d1b0c8a3a3ff72662a9fbab0b4422d9a58cd839271e55a3b32d32fde4aceaa207343cbc134d273eaa6db885d3,0xea8baf80648ae81ca633fa4c9f9e9c0d663f783c9747c036059b3049532720d23fb6b145e1eab122751ead9e6e7e80f508a48,0x478bfd563f0db44ba70d9ef65d60d3bf7407b49cb79dc04d59a0c82917ceab6e355613269e2d3781a1954d8750df31e62adc4),
(0x29e9bb78071f5a49d6f86593433979610d2149eb2070364f7f4d7c83590ae7321f084036d5d4dbeaa2db247534afb26de9bf38842bc921edb,0xb3405fd03f96dba49f0130a393116a4d590dd9708abc4d3b1a1d95b7e3979953163ac0ac20d61116abc0e76494482f49f40f6c2924e338cd,0x174829c9f18b4eda8bbfdd44ad15760d88e1e69e75ccd59b7e314470f24ad47f43c1213c6374d7f5e64191cd021409bcaa43ec98b8d9fe053),
(0x253b482f9713b1cc279d96fad86f45fa5e11da118548adbe8e2d6ce30d2d8f31fcd21c73ef608e7189ce5ff013e5c403ab72759710ef5c3c7325d,0x2446d3ba383e3bd8595cc9e25c484ac85f0ea4ff71120ef70d8d6fff9bf14fe3d8917003e31b9669e127769d0472c361b1bbe150f390a4f1a88a5,0x1c37c4d56b2250552bd9a15da2cef29f68836491a0598c44a6a985554ee49a9155d0dbe30f7973c4cd56ae8c664f3a46257be2ea2b7aa64d91a2d),
(0x4a76905f2e2763984f3b2df5b0de8bf4bc23b4230a915b7d1c5ad9c61a18d06b94f73d7a36587260e63f3823a4776990298123583c83f62d551e9,0x419d7198d8d8887ea4cc80cedabefe0f67d2b67c1a988e3b3142e6636b2fbecd8d9356f99d934c95752ac6937700448923e7abc69e5a0887e04e6,0x3513a7c2c2292e331f08f70680569ce8ed2d1c41aa565580a9ca76d69b1d41dc4aa6c54fdaac450cea1b35f10e9b1bf26ed854c555c5161f26952),
(0x32b4701aefdb8e4f6ca39a31b6e9ea692c4487df84682ebe5758d51e673137dcf8d100700f07dd80c531baa435ae2d4932e976d0046b284ee00b2b469,0x2bea7958c277c52ded4becb16ee35351cf37379b19ea612ce00638a7ec4d8239540de9b36c064b45830a1c0c991f40ee2ab583cac16286dee6bfbf02c,0x27a49b7bc888b4f7f9f9e2d589aa39426959a5b3126539491dad6f23422bc14b354a16c1f0708b49340831fb88a01e72b55955b37136ac7dc0ecb9dac),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018fdf851,0x4959c0e49d31683d73e4b20cf873759e469f2c8c704a2ac8ca1908708af10a0ace5fc3e573cc33d4ee5a711aecbca6529026dbb4ac8fa0ac7e8333c5658,0xaca0807c11c8c9fb7d574198e7f8c9abda41925fc316c2d1679b6cc6e6fc9d36991a3a5e6ccef6dc13d198db3923850361bbf949d2e3b634aaa5021e7b4),
(0x1ec4eb323358b1fb313b4661f4f2651f68967b6d313,0x0,0x0),
(0x1f3d793a49970e912c98ba27716c75f9c808431513cfe5abfffdacb7cd,0x0,0x1440557bf43c9532e37b276ab977a3e983549aa862a6d52e393ff4069d),
(0x247251f746ff38c123321cdd3838a8fa8720430aead2b2f6b2124f8acb8166b3,0x0,0x24668a2a6fe157c8471e8d7abdf635db9d2ed5aefd331edc58b90dc8badb91e1),
(0x26bb0800410f3944a5b1c1d2493d9df971ecf5255a0623d79aa194d2b661184a82f9,0x0,0x1d91e2748f707e4ae28e11fe7dff773a139e493c11b6c9e2a1286678683cb44f533f),
(0xc0f74e20fb009d05ee24100fc8fe86496a3a715fed349a68dc6a9705650529047a5420579e9fade80c7,0x8f32b269c4e7de323d03e2b2255e1ea4f2743dc651ca7b8f471df8084e4e4b1ea47428b1c8eaa83098d,0xa243eb71af70116a7abbef0a3a81f94de995dd209cef3d4dd7dc9303fc13bae2a1aeac9efbdd81fc139),
(0x54d4ec6664d67e57d097b5b95f8080631ff1a8b1dfc63736620f6ac06dfd84d93a91c644da8889e358b71129,0x0,0x52469386902383e66cea08dd6abded0b7834b50fa47a7ed8bde26cd494d6adce2f6f81b4fcefbe25328cb1e4),
(0x6a0a277ffe0c1dedc4bda327b760a07be7ee12de57b816452980a75f7478aff71541eea76755efa5bda36b4e9,0x1b49fbce287a276bcb97d36943bb979e8aac90cf2b5ae7d43506416e005ac5fdb1218fe8dcaa2e8bde3bcfd4e,0xa63d7e8034d96cd783fbbb1f0c517d6499d539c9cf78007bd6da3ba6f5782ffea4557f2946dfcc4b161c0618),
(0x4f265691eeaf9d1013c995a47babe74404f265691eeaf9d10124e70540c7d6a6f01c6976a9ccbbb506e695ff1f80876a48e9,0x0,0x4109ad10ff2877b11146d144408f6e3d8fb8cfb1554d1934ab4821ddd15577e9383af95042a488488a27583324264a09b6cb),
(0xed7303b5cc0ed7303b5cc0ed7303b5cc0ed7303b5cc0ed7303f0d03f638b4cf32681ab0d02accbf1ee9ec54d42b9c8c67a69,0x0,0x3eab8eee5a728d48f07f2f8eabd0e149863512bbb81297001beedcc559ef4f41116335f7fe265049d16c78964d6540cc96f),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001966ad37,0x26bd5ca36adb1871bdead7f6bfb451d20f9739af79dc3ce4879cbfc73c88d21778a3e68667c527821936575a4b924ae549f76b,0x63c76ecab15052542c20e836ae5ca94c88ab4a8fcb972d682a2d2a31f1237d6d2cc4448d05a6ed917b2c5156ac0a55c59d959),
(0x15258cad37becd3425f9cddcb665a9050384da97ba7f81,0x0,0x0),
(0x1bec53dfdfc7c36e769ba2d91de25345d16ab29909ce56e4a3b3,0x46857a32451e533c68f2e7bedb57a79ee932c0af83156604291,0x177f8ffb9419148105388874e7a0e81db75632a881a7036ebcce),
(0x12a89acbc8786c0700215f81348775eba3811b13c793f48985e4dc1,0xaa8371e810eb26fc66508e90285d4d40308cb89def15ca8902f950,0x1117fcc4d89d33399172d912e9d5288889c83cec616ee743210b8dc),
(0x6d54787a684caff20fd49f9618e859e7db3ac105329a0d789a866aad0dee7,0x0,0x329f86f76827772dec9763ce1b7ff47eb7fefb3a51cb99139972f25b7be47),
(0x4d3b625f4aa80a63ac5afbf041224b28aefab24479de12274d50d1542cfd0380dd4c9f,0x0,0x33a681d6a39a30e619020423522bbd7a7ef001723fa838137be31ae2d1756845ffbf8a),
(0x126c1037b4a0d91caee3d7d4dd7d3da660b445dc542c1a97345ca3f1b45784fb7ed224f75e0980f,0x10cb9d8bb1663f99896c144c2ef151a26e30c2d2ba286319987126ee773a1735b2476eca447bae6,0x11516e4c9fefdf91b778128aaa6c46df1fd6f68f2d6ae67395c14d825c0ccd63e1538b2d1ac4e25),
(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2d2f53f2f85cacbc7c9faf849ab4cfc82583c8ab899d,0x7af369da36186e3f99b4418cb38783c15d8d742aad5368abcd1d6c9c9b81415b20af9d69456d394e30e427eb,0x22f180ab7d562feae430562842048e057652fb1375c5effdaae8a9de7f55eb482932bb0018bf64b8aff9893a),
(0x1fffffffffffffffffffffffffffffffffffffffffffeb39467192ca52b294752d8d904b46fd8a17c9e5c2fb9,0x1b3eae67b47083b856456b2a5f990db2b835d22ed0c25330cb9d95a0bf437fb992fc32ddc5661ab741b3603d4,0xa1ba467ede7a94783f53e25ef249cf0c03e9f46244facd6c95af95b8046000c4d5b217f99736a05f3191a9fb),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000001995169b,0x1c34c30c6e89b1f2808260a1ff9b9c693b84a57f536172ff2e5c937148917b46edd779279c182459764552465,0xe34207a765a530540e4ed8f87c7efdf183e8c808bfaa5248592b0219ec782ad7e492333bcc74c80873495cde),
(0x110bd0bfe9f9ad9add8c14505db466d9fa80b671402bc9be3f3,0x0,0x0),
(0x3323723fbded08d098a43cf11875546ce7b9de166f31841e2d4d,0x0,0x26028aa1f3b6d6efc2a858386b02877edc0a8768d7083808f704),
(0x15265cd9f54d4e35dc9268545dcbbc4cf998f7e596d48e33d30947fe43,0x0,0xddb8fff2b6138bb3cbe2dd27ff409c353c7729345f2b0d967fe7aef07),
(0x1332ba76badbc7db216b982a7bc37237842117f56c488529b769546073aae93,0x1a682e1411876356511e73726472d162b42e042a5b1b942cec1fedfc9921fc,0x8918e0e21375fc52b79b43a6b5cabd1dc9b97d4ec66ef2b5bb42c9c0c96f37),
(0x32ed328cf22cac531791f830a7f132523f0c2699a67edcf7e25fef58b23cf045570949,0x0,0x1a5d85d65626b6f8897514a43a7292737d805289e4351ebb6950142d52b5947552ecbb),
(0x1752d9cb6cb69c0976322e4ff80c48ae9cd75d9ce62bec077cccd191d021b6a521613452cc73b4ea09,0x0,0xc3b1e3c2cae546ea1fe08160cbda524d536dcfd68a66ce36cfb34316e95664cd48805dfd298b30059),
(0x800000000000000000000000000000000000000000000000000000000000000000000000000000019f1f4e1,0x6e21472c8d7c4a8d178d5db55f53af51b4c2e0129aad456ed979d4f6d7a2291a6912f56c7b16095fa3c3463,0x3f6b39b1d58b01de5f10a305a68cc4a8bd99419ba84fa65f2f93b22c13124b1bbc2deae53d07bf20fb84397),
(0x1141f2134b4028adf29068f00a0725edb4d44e5453,0x0,0x0),
(0xb5bd938fbe21fca89ea7721342f9d03d05d9a09f45b230a7ff1,0x0,0x56084ea8919f465db55d366119dff72ceea61aefba0bd3f5),
(0x173acbf7951a410fba6c38f88004d99981d7866e733351388a679168f6d,0x0,0xc60e4eb726d0c29aef4503a7d1bbe3b5dc305ce2b40acb22f8c9bb63f),
(0x4000000000000000000000000000000000000000000000000000000000000001ac2abdb,0x1da6e5ffdbf7584a48bb80282003d21b7644c2dfec74b2def75c75b3468b19b432a9610,0x389c1389e1b712227851a350701eb2a8806b00571ba35419991c2ef5166387c4e2d81ff),
(0x6965d5cdbc42c338ab1b11c9c3b08536f15a96af6117f077,0x0,0x0),
(0x130c6d5e4efa02a8dac2ce1212c5b3328824eb4296f5a34a3c57dc7faf,0x0,0xf1851a371b0918d351adac668fa59f5fbd9f236887c81ff1ec3f2e502),
(0x1232ad499495aebaeeea34eb1ba7c288da838a2dfc3c74a34395e62762e2cdce91299,0x0,0x31b407fe751c88cb4151ac53f3cf269d5f35c48f3aa9ebe41623cefe6c0a8367c9be),
(0x214e3d83e56efe5ce158263fb68a4519c5a3b0fcae1a6db45838da4e6587eeb91bf8f2557,0x0,0x1c2fb35977cfe504a1b690421941bcbee6c5f8e24eeb65ffdc189f663a10ef7632a2d24f2),
(0x9450709a2234aee02e79a413bd2fd6c23be813dc559e01964164a598251c8dc2985b6af9900655bd7,0x0,0x883be0248ea42abe54ab9bc90cb6ed882109f72bc7addc03947ea4df21f39ee3338433188ad4edb60),
(0x165d291a9dcc65a679c20387a1f4e8a805bc7c8ea7647b0fd5cac0c21c197383d219738ede9c21b416b49,0x1645f4387ba31ed433b5b263d72ab3b2c47bb9e026d89599c18809be8cd6bcaeeeedd7b74df283f2bb586,0x13316ef3314aa5022064bddf4f19266edfde802bc7c44e75fb09069c2f93fba6d279cf88d81140310c105),
(0x54e9b8110f2411f4164ca566faede35df5c7a8eda393d6a23aeade0ded1b22cd3f1c2e4cc04f594acc53141,0x3c18e59fa0f72a7df1f6c17b5916b3c663e0861995c87c1c175c2bb459edc8c2c00777a11ca4d1e76219950,0x4ee46e19519d0486899984d9fac89cf29bedf78dc6a234d836e5076f283935900be2c87717e58eb7afadaa4),
(0x344867f580f2958dea3af1578840b91eba750f6351d7e1920e8e3f86021b62910df1a05c13e765cbba15825175,0x3426434ec8fe5fab34f73fd03ebe15d5210962c727aae616c5e877a42cadce041aa2157a9b30f6c2ad22225101,0x228672112b4433c7ebbcb785c48ea59c6e7c82f2554efd5bb4f8a97b28e8cfd8116db4b9790e65ea4ed894639d),
(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afbf1f7,0x5e61c114b3c56c77c354f6a4027015246e055021eeb36b039459d51ca69707f5815a2855dfdf76e247d13dac676187e7866f0,0x52c01cc8913eb09a8929b4a694c6be5bdd71d7b7ef1b4cc0d7b90dd2841179009c493ab89a6bf16f1f65194693d9ac6fec93f),
(0x1a767a6ccafe5fd4d6213c8b279c76bfb9d9055e08ad2964973,0x0,0x0),
(0x79013ed784e0a36bfb8a1314385f4cbe3baae575ac1a543df353ab111e78cccf16d9,0x0,0x85d0c8f032c12c5ef926f007cd6267b064381854670e9c00f9f32563ed321bdee32),
(0x119a79c5d7741cc5518920f2a3f30adaaeb7221ce01f6523d0e35f14a0f8d8c0c6ac71b9646d2d,0x0,0xdf1304b2c7deec553aaf8722682b3761ec07ba78cf26b7525bbfb987a375f0996e40057d271a6),
(0x237b5d72c64609fdb85866691275e1e0c82920c19069119f867ddeb75039f677cbbd40135cd9fac7,0x0,0xc08bd8656e268fcc44a1995fcccb05977d2485931999506db25aa7b20b3bbb6c79e3beb068669e4),
(0x34c0c6c2279d7b1436befbf879087fbcc68f37b9907b998e646ccb83d820d22ec6f239c474d918d468273,0x2968feed9311b21cc183c45fa6ee4ca0881e9975d2b522c188a9744c84bd822ebeed8382e11a34d3934c,0x834e234f759a520446265ccdc67870a114d9c0af13544025e0d61da631194f06488f8e2f30389bbac397),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000001b1abdfb,0xbcbfaaf8441c848fb72cbd21377b54b38bac024a08f5de83a673a723e5ff80345afdd87acdd8ed95223bb02d17,0xff5e42ecd92ff9c89e0fd5c207e1bd3d286862e1ade64ca967ff4aa984ffe35aaff87afaa0ac6934bb20aeff88),
(0x10fb7553c12c0f948743f592a9ae989dc3747ed49f574389d3,0x0,0x0),
(0x1077839d2d70343f7a45028fad2ddf23708019c1aef34ce9b172af,0x635fa4f445815a3dc03cb4a0455be497c280bf92a5db9b44c178d,0x41b89af607c6abdb6a8458429e17b1717022c5f534183c398a6bc),
(0xfb1e971cf4ef1cc8089c670f10f469767b5a17dfa2387c7473136fb,0x0,0x2ff447c67ef702ad16e3d4c906c188961f29e160cab97308c3e8396),
(0x17c7ee5af5c0f9d78072c1b17900c8ce3fb330e824aaa5bd159ac77cc103,0x0,0x407fc581efae34166534d24e71f925bf671add7684c0ab3082a51286c38),
(0x2467f1ab6a44e146de8f05f9752d5139169bbf0509a95e8fd7b3a19e698ad0463,0x0,0x1347f098b31f081b4d585f32f503d5257d5ad271c74e513bd79a8b9ba55810c7b),
(0xeecd8d9fd14c9d089fd156bc67522990766492ee5ed011e8ec5b40f8829838e20cbb167,0x0,0x5daf6f8017af6cb7c4d09028bb9cca48a046bc5d3bf9245d3c8d2c68adda705355e9468),
(0xc2451ef79d6af32d764a96a74c60eb6d39ed6ca9535dd710f6e90ca13482dda72bd4ab998fe0e4d,0x22c36f73136f43bbf688bfacb7d66f24a7fea662510d233473dc48c120ad9aba6418a01dab944f0,0x5e8f1ca127d7cefccc0a12ba844d99fc615f6b8a800c6a36804f443e851de1ff7fbf187682056ee),
(0xd228a62ffddae270fe2750599b3018ae78da47bc8973460ae7be319d9e56e934d09d445973dae86a09,0x0,0xb8d224c37bf6819e214c88cd8de3fe2f487a2ca96e0587be59b2e0b4a99c1a24dae0bd1133cbcdef5b),
(0x17d05f417d05f417d05f417d05f417d05f417d05f417d05f45dec6b9cae458dbc13271dd383a3e10b5f4be367c396ac115,0x0,0xc7645971deee81c1c91a3767e78617928aefeb63e68de8d7da14663a39c443b156b5fc1443eedda16e3eb3c770516752c),
(0x5f417d05f417d05f417d05f417d05f417d05f417d05f417d03fafdfe2e83ba28f9a6e857a210278c4632c7f752e8ac8cff,0x3ad39769c7b2385ecb7b241f554e6b14d66db5098a364107d86b33e064dfc08b3d1291b904e4af1d54487b98daf911b1dc,0x5c9cf9411c9eb5ab2592213c46759d2191f8b445fd398b964337808f712d09cc6182df9e33297d350d17825cec26e90f1c),
(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2817e7,0x4f648b1efa455c214d1f09d2177619a1dc5afed687b11a5b1fab9f28c5e925547b3d81a0411ea6572a2a75838a0b4d2b04,0x3e5cb0510ece1f6383d710827a1108ce001616eb9dfadbd7dfe48ff31f593f708881875b69a8eb66bfe51726162c5427c72),
(0x1f20ece33e90a0d21d251217e1cc02e078e07ffc67040296c95,0x0,0x0),
(0x42fffcfe088c88b4dd8ce716791371e8c146491ea5d575d419098f9,0x0,0x10baa117b109fde5df611825c6d245d94008bd4ecb8541ce1df8146),
(0x9e556b146c0fcc5103e41aab800d83c23a5f41198d0f7c17f04e496ed1b3,0x8a2b6f8f56e74b833a4d197ea59e2e453e729bbc7b57e4dfb279916f91c8,0x5e0099b48ccf4f710d63cb497d867a03b20b8d61840803242f5cdf529c4b),
(0x461dfb62611bc88fadbb5ce76de0bc4ea9d75ffc2f8f3daa91ac7119b4091dd02371,0x151ace31d8b6ec2ab014e8ea6c02a7320771b345affb3ac165dfa68d508c1f91125,0x4235641aefd55871d3e1ef1529ddc5ba98654c237ba24a10c2ced991523d43b58c49),
(0x1a63d5329807a75b34015906bae16028a96afd6696bc1b8ca4b43fe406626e7bd4f450be51,0x0,0x62608448813d0356ef70eaa840d8ae33ceea786437307e56e3f480fbd2a9546ac95b185d1),
(0x1a00ded31a4d8aa79dfe53f8e1a4930010efac53d5959ff420d02444e02610d3cbfa321992609,0x0,0xe73161ce22430b9f78b037a81b9217b4c2794bf46efbf7c3cf851b9d63b5b7b7db54a78a5a6),
(0xb60617c5b81eca9551f44bce2b800500768db653e289e685429f0b0ac95c8ce71761060ceb31a1,0x0,0x15414c214fe1dafbde673c0425ce6aeef021b0723cf63270dffe7b912632c212df8b49cfc16c1e),
(0x2a0e6c6218c86d427c0d77bbc4a0f627d964420e651bc66977ea8c3b4ba0371391b611afd51c03a2a471,0xb6fb50cc574f59afe553856a644cd0d945ef11582b3e47e8bb89c4cc59bf86f9e406d02eea121b1e2d3,0x3d7bbcf7937c928c359165a92d77c8ce1de5f6e9263fb008a25d7d8c3ebda6da596a1c0ae4b3fbe6192),
(0xf9357fe8551b4a3f6ad882da2a5012a7db453a6efcfce34c9fabae5101c921b59e8ed04e67bf4c5426a5e89bd3,0x40f662e49b412c2d15d6dc02afe5decdff616712e8bea474e8f1c4e0dabba48f1b2882bf31b36f36caab23bce1,0xb49e185851b705944ceb1a705665f6b186c1a92fc3d7ee088f3ff2356494e2558f45b665aa7c4fc8000552de23),
(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8fc22b,0x42ff4f083c6e070ca36d60565a27a0b837377a54a14da186040fbab7bc9e5905e3bd6c3c7743a6acf21275f313fc2fa,0x30bcaecafcd1bb0404d2e63f13974944c99db8042db8d8c9a6a07801085f966419ac682189112fe06e2102e27888370),
(0x62f25440d6ef29c9758be7e0694b58cb38dcaf87b030365aed,0x0,0x0),
(0x645668a48854d5ef85cca686f22bb3de48bc0a1381dea2da86a94d73f,0x0,0x2c986133f8844aa070d3023d0190ff7c27722ba2f138a40a6669ee37),
(0x1ca9a5ca9bb49d80c92483f451acfb4a423e8e6949831313c597bb6892926f,0x1ae4e98b959b93b085688513f053bddf750888935478c761861109b6141ebd,0x90daa78eb7d74123f5b119ae2abd1196d6e0c9146c5a49c08379a214c5ce9),
(0x30c30c30c30c30c30c30c30c30c30c30c45b0c6b02bc986d5314caa41082e5e2d5,0x0,0x1078b3c772cc2509b200ecde3c9e6b1799cd54cdaada946ce81957356751d9376a),
(0x400000000000000000000000000000000000000000000000000000000001d264487,0x0,0x2f937acd774168b575845fe7a422f84dfb916b4de3a2fcf9d6bafec212eb834c67a),
(0xa9970c24547cc377abf9a95d1ea4368309831ac722b38b2c25,0x0,0x0),
(0x1b2441a1a21559f0c676860b21479d483e099b598ac54537e8203b951,0x750ef72270dc69854418c12cee891bb20e5de2cc7cb896c42f8370c6,0x9cd70053c6d774f3ed272522b3fc5f880906d7fe8a9c3c57ba198e52),
(0x145b31393990037494d8e48858f5ad782bd27f678eb8c17882166415ab,0x0,0xd970e116cd1a8d69aa339cdd45be01693cce86b9bc6bbb0a89f69c97c),
(0x12a09510151ad23fcee32f8e20e632ccd491be9da6357e005f7fe81a4be6e492fc3,0x0,0x529c612027c4ab475672dae1c8cad6a144420aefb1d9a650232a8ee54c88a5276a),
(0xa1b4b28c5f3f5f57cb6665e39c72fa64a2e9d17a39edc46d90a40ce34d1d2ae7c6383e8ee3,0x0,0x64f75fc6ee97e67b3afd205053a3dceb17b75782b6b699b1388fa1cc7c4132ba312c4ea624),
(0x2daa1edadc3b0150c10b858e27abc85df5207a01f0f4ce995cff32254a89abb85ec0179d8a3c602169ad,0x0,0x967ce2be10c23b5222b791980b89986fbd79eca158af16c570a373a49f4e7d00d2b4069ea9e5510cacc),
(0x1b01dcbfbb073c741a6d1442f21bc9889c301f329f0a0c92f735dc02cae96f2cb7607cf9855567e2eaafdbdcf,0x0,0x937581e65f311555c3332a299518aa9f86b8b355318eb11012dbcf95e8e80452d33414e4d917858c3541b6cd),
(0xd7b1a1c4727f53389779abac5b59d23d1d63910a0b70d9515d74d5ff50453a43f3113154b3ece28f03fad8e07ba1ae3,0xaedad6fbebe5d9591061744f922049fd7af0f807039cada6ef79d1d6ff01c6fe203221f59983c55ac4dfc1d039b66ca,0xb18d531267168a2fd11e75c30bf6d1f606d346384a0a996297fbea849c364ffd662f4aae81bddd3736e2bcbb0a3b933),
(0x33485f6c23a646a778fc1600b5521d4c18ea1801e016b18f2925afdc99161a6bf0375c75f8313f730265645c3876ad4843e8cf1,0x0,0x2b7ab18e812c8b6c9a1fde5e25b4c019158fe714aa6acc9f7d7ce7a866ae32305b7e2e52d56769a187497aa61c33b759f59a5e9),
(0x50211518f7b3ce65ad09e2611b504dc6e6edc582ee23756fb04a287554d171ed9ba07ab28b3a8aa89d5b1749e3eeb6415b79548f,0x0,0x11286c8cccb89527a28fbc695ebbfda650dabb7f3c70a2e7682f8c92f1c083073d119a3330696ad97108547b120b122a7ac7bb88),
(0x6cf92db8278628f6a8b6cc3d7dec52f63b3866b712aa7b0ab7a8a99fc4459cdb5754941f4ce76b823565c5f5a2b04753020af06d9a99,0x0,0x407f936fe64b5ed1501dce067c4b8bc6392299d8543b094f2be955c85b53ad1107039886d44aca9c12dee56833e64ef2ca3ed9a94f0e),
(0x24fced883043ea921bbd4c536dc0616a7a5ba73299245f27c77222e6e485dbb1b3e5d746883bf9229e19036b7e72b548def82a6f892030a7109,0xff77839f8115bc3f5ca404acadb14ad895ceb4d691ce2f2f6321c68aa01190fd0ad0d2c74b0e25b7b66ce20efeb5e985ec12fe6049e9e2a8ff,0x1a29acc011645ffc148c3fe8f20ceb637f4ffe7ed1b828b7cbdf3f269e5de2dbf4e81fb5172a084c54ead329d3883d0dc7ba167830e2ff208f),
(0x141554f8f234e05d550fc8714c9774e4d06fc3c87926bfaa994af8f35df0f3f863b1cbb687414bf826707f7e1d1f207121f3d0572bcbc086f5091,0x94192c16db16d3d9574f9f03b362d2c7442ba3d37899d6d0890e127ca5d046a1e9064877b7f76bbcc4fe4c9b84a3a80e55c9e48600c8f52f9584,0x533c40dd7ccda1809e4614aaa5ebb238b76dc6b0e65c1c0c49a53014fbf886c3d254e5e4adbee87c96e55d1f87a99ade19b40d9ceafcdef9472f),
(0xb916e252cd848c618fcbdcd9417e0549c960f82f361b3e7e8df8bb1f6851a2705b9a0e374e4c036db3fb31f3191bf1d7a6dc9ee62b37be3789907405617,0x88d7f3a93de2bbd1c17d2807520f71d891a36c7cc7e64a9376ef8b74d2e888059beaf810f63d726d19d844764c543d78d599c5040ac2a5b8bbff4c0607a,0xa59aeab856667d314e811bb3239d8a6b5d7d37051a8832e0a7a2e1603c564f7eacfc12f01947ab678b048d26674345e6b494c61ce89d00ab894da8a5b35),
(0x22b44a6f8688da524af63968bc47a0fdd5c22e88da251bb7ba9ea315e38f4e181ed5054a71e8a778cc517cff6af7181754313581cb615c0a4555f706859b,0x0,0xc4d0afd163682826299b2463bbda683d5d10e38f388faa3f80a885f61f5201af4f669c3ca93fac2684637d77735ceb0eaf6a2e1eae5832cc7f4bd2c1ba9),
(0x5bb36ca52870ac235534b456132be409c6afb5ac532bf0795a16b9a98823f723c9540b51401deb61f978b7b2bc16d8b94ba4a6348539338ab1be3b36c3b411cdf,0x0,0x30e2ecf81fb932bd599748eade25924b78b5c20e61bf219884c49ce215844f2243c89293e914a933c8391f6b4cbc0077f87c7b494646f0b9dc708c90847ebad8d),
(0xb44f69ef543722580237b79cfcb6b1f5a13fb23d22e2ce6973d5fdd10f2e04604ad414e1bda1392c604a62e4a9ff74a606b778156fe9740fbd8f5abe1cc6107f5a6a7d,0x0,0x326755f5031728d972be18151c10cce0843ae40e9aa3c949aa5b4da963be3514b2084fa95ab532261cbc6bd4d3e7260ce639e9c99ab78b6df9212c892cfbf34484d4ae),
(0x7859d8cb2c05ee18ce486e9aad0b451d8d2b1cecd78fd2d201ae99324d0dd8f0a1d8088bc05a0ada13c4d49474fb48ee33486c35c68bdadc85a80776dbbd9a087f052a53139,0x0,0x595c7241b0781e6467a5375d8be84ed69b77805329df94c2a0d46fa484edc69b088db248df0058af61e5c4e040c8d0c8a07ec67d3d59b8a11933c6e0f88ded6ab007166b62b),
(0x8c4725bfcf0dc3c6ae474bb7de84413cf00c4b29ec426ad7a96dbeaa684ebb9bea3258bc2bd4c841f0d07054d25859d0365e014f0b523f47873598470640a5d146bba10a96c3f4151b,0x2743082255ffa85e05ab46ef578ee91743d6232be0acd1f3f431e0c5caa69c03ff64aa05e1f5a6a40ac9be7d0df1b1ca3091524efd3eeeac261272ed42671a2659f9c269c3a5ac24cf,0x3b9f994538af264e9b56944cba586caf87ef9ddf971205a97fa69790ca221aa9c9bb20bb65c75fc267c0912f4277a3b755db8d72a1c192475de9c9ab32e9695dbb10fa951696c27de9),
(0x8c4725bfcf0dc3c6ae474bb7de84413cf00c4b29ec426ad7a96dbeaa684ebb9bea3258bc2eb5351e522255160a1d697f40d73ff3a8ab9a039530c86cc6a61fe0886f404280a65505c55,0x0,0x7ea098a53b5c72e74b1e72fa31adf8d1bf64338fcf61eb91cac51cd1e4c66e347d2eef702c10f84ad46e361f0d8831b0bcbcbff731995746c5e160c8461ca795b578714f47a9776ce7b),
(0x1b568d9755760abb644edcfda1597e46c4382555f78f219a6f80e73c6dbbf807eeb037d30c8c38a2f433a9047e291f723da5f293aed5c2d46d8fd1701a58faee1bbae92702db45fb4bfcea3,0x0,0xcc8be405c6f856910e0fd75a1ce17d40311256977df9f731c5a633e50ac5c57478b0eee3aa4dfbc64aa6d2d25f8b8e56ed2cfda9726cd07fe0e9c43c3433d8b28a349326ca1a8635960b79),
(0x6fbbb16edec5a423b41b2d67b4a131991bef0251bd5d379896579e6cef550fccd1196c4fc18b8f1881b79fd583ead12095facea52a45390dec8040b08e93315abee0025f55cf3712a4aa24d3b387,0x0,0x6dd7230b93a22fdc5eec4b7454f7a7637926a7f17a5d32eca635957b4c41bed0ae86aed8a8379936520e21963980bf3e2c359a4dbb8fcfe58c470dee1d87a5e782c913a2266ddef21263a45d103b),
(0x5ac8802a1500955d025614e442c2f84c66b231e269dbbd2bfa2730b882751cd669e4a800cd4163fb0e8e9524d8d6153ee31b1d9161b7df3d4b265714dc27461f9c52cb1ca9d7d5a73710ea9969623,0x0,0x4c6246765971c06408291ca68f954b2ca3c82bead70dd4a8515bfda7d2b4c4419ed3fc9aff6aebbabb5acc34bd81a2b40fa27af0d29842237dc5c7f237453228a89fe2f50356e62901b08b05016d8),
(0x1121f6aff116ac301d80ded153d96b7beb21810a0a9a48235ca58561d21eba0136dbf6f4a6bc672e795bb0351641ad2b141984c1b6175c36299414efd81e2d5e6708315cb9e4b961e7ccf295dd55d045,0x2a6d45fe4edbecc9497c9638b668ca313e97f4a215b6c48905e574003f934fa3366736573a5004113081bf0309098d372cc5d69308dffafe34f5d14cb02aed4f49d0fe8aa8af7754e056bbc6c8983e,0xbc1e9f35e81ce5aa8f155eda25ff55f3d3a7dfadbee31ec74286ef13a4e4d7434f1ef4147d39cbe69a1b2f0b5473ef56dbf2b2643a5e37989a4a51f6fbc01ebd5cb9b04650beeaf3e0e2244bc07a73f),
(0x2aca97f1d02798de9b45d97ca93c7d7469965f4be5d2f415ea7b3c37af380accf0fcbe90fee741d25b611fa25b357923900038e87bab1e75a892b76d0cd9aa0a6b230f631de809d0a6824739370005abc5dc73,0x3da067c289102bafdf23dfa7cd1b4cebf7aa9aa6485b94dc3585e20b5fe3c050aaace32d8730193ae3ae4b24b8a258e3d3063dd444adbccdec70a60bf95940dcdeddbfc3e16e1d66d05de6214fadc6576a932,0x445b9afd5a122f65c47f5596dd64523b78d32d4680cb2a58a538099c3b183e7809a674e4676b79bc941ba5028cd0fd21438cbbf2ec427f3602f25e520f5348386c0859d1e137bc9addb31d322b719f9c9bbb4),
(0x7544a93c070fb3b7f387008ed80d2c51d927bdf20fb807365b516ebb1de755e1385eb3017cfda26ac8ba07df17f59ef785382af1752756f428fc71a5bb1a7763484a2fe90d824e20dc739882da09224378f32faf1b,0x13af8d3f56f56f81d718194ca581fbc189b2a0a471d8d5c95ab063ef4b71eaff988fe84ec0b57ceff5c80fe1dd7aac74af3406e9cbfc69902f93111e9ffad091ac4b3252d80997dab7e70bfe478d7c720802a11a8e,0x2537cceaa4e464b2b80cd3e2898d9bb3a059286ffc979b2f082e1a8d72b0cf46866ecaae7e1c3e2a10248632d512ff40f51ca72ee7957ad9d88304ac23e0f37f0dc3661a45f17d5a1d52d814c42ee04a3bf6ffe6fd),
(0x972d01d344ecf97fba92f44f0e80298c7d2a418e5cd359223aae6da3cabb4ab6709275281b3695957b6ea1c8c9d095bc92c63a52cb7dd9ffd50b8fd474531bf83c8e27a7c1971303e205cb19167f6cf5638eff0e4d84bd2dd7,0x0,0x5c7b57a4b7c12c5156fa97978049dea1485f7727f77e4d75e30e2b060d8f614f5ca362c45a3d5a038406bf44b464158f4c820b95bdfee2c05f4625fb75ff9725f1587758416f10172b650960fa547c7a1421295473a8943d32),
(0x66bf8077ce4b4bb20acbc3199696fd56170e64e1e248a16259b02d2d93ecada4fb7878df37f8f046c3c42a83443b920f0ee18dca90866a9818f62de741d256f7263983ab01b44f679a030a6b52129d557be61b0cfb241f31a26bc2b4e569fb9,0x31e98150de39c108eb9441f1f6c47d4b53e511bc62033b29ffa4afbb2c45919dbd92e164f10ebb7a96ec6d8a81eb2099e95d3f1aeb3cceba8f4ce369a7b659e598ecfabe2ef0c8e391f22f4c830144bb36a941f3f5fd63869f38c907f28adf8,0x10abdc8df23fca5f34c6efda372b20fe5329a533957ba84f2c9f9aa7cf608cad1bb7020fb3edc6a91b7874999ef985177b749fe812a664d78e7d7910cb1da59ff3f0aea1d03cec37bb59004475da04a12941b476900f7994199184ebf1edde),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9cfdad,0x1319f29368e3498be656729423b3fc1f4884c4b8b73d71481a043b663030b2e1ab1c379f437904ab9a7211a25e649a1d6fd0e7032706ac96833c9973cec9c40ee7168d6822b5dc2431b387f4bd47204aef453d500bbfdb529d35534ab9998937c317,0x2dd7980f5d7d4cbb341471799d42bbc6649a3d50a3642828cdca099872aaaddd4e01aab9c7bae770f4fa72c9a65f5c448b15f67e258716edbd6c6c84044da83adaeb0a02551de15c0ab7cf4ba002e35b1e09832263a30183b931906c94a4c7748773),
(0x10fee57a06e3951122087755260817915cad1598dd9d9ca4d,0x0,0x0),
(0x6ebccf2f14e2d743a1bf2986d07a7848f2d4801a2db20b72639,0x0,0x1bb184f077bad1644120e1d6bc197e8ef5bc91ddea36e71e023),
(0x3d7df07a20938470e8846ad912159fe76d7f27a27cfe99e6e02c8f503e1,0x25a017cb2b7c15540b44b414a9f221a57a2e9074a7227943cb8371fdea7,0xa07cf893f2fdc827cfad6e6673e25310772154922add7a31cfdfa3bd0e),
(0x573baaa6a03a84ffd439e93b5441a14571054013dc27b72641d1efbabbeb8f1,0x1ee7c82aaea2a6a2659fdd6dcc64829c52848b13f1e0642d9ac33d5d81f62e6,0x13e9b1c8f22cef2985b02bf6a457ce1040183ccb07c2f9578f3f82217f6c6cd),
(0x1368e0aa6f2ac553c4429aab19715258292abfd5a7f45d5fba5c3645c97c9b307817,0x1560adce2ccd47107a26b5c5cad12a976c40f87934abb0e80c1eb82715a79e9b349,0x3e26ca49df562a61b07a017f95e2e50b4102819c1a14f1567f83bb53a4f18d3dd0b),
(0x7afd83a6a32ff1d302ce41410087217092910a094d3753e5829e0aa4678f9b744b9ff46007c1,0x0,0x18259c576309ea8b7b14651f161657a5b9224648995787e326bfec4f7cdcba2e185acba0c6ef),
(0x1abffab14dd80ff79b74f7cf9ff21e1712d4c8221a0c210c9cd5a66ff99d2e9bfb651ef14b85d74b59e09,0x11b859276f393be2f6a74a0d03485d2f5b4f785a5543fc2b437f4d95df9e94c94650440a7c8de994df8e,0x1ad95a17ef0345ff7740f078a388714119ed517bdbb95e32fc98777be7b01190444ca2c6403e0f29ef50),
(0x741728f778d4ad4b93a89f760f23c09622b9708bff0a02e4c1c075e6270c874d6ce2ebc6ad887525553fb21,0x4a9df5fd1dcf7c51eed7108b80f0827ea5f81c2853a4135a121da4f52990653817c07f20d7621c821c39f49,0x40d6dfc939606dda4f9f5c9548db86ec485f408aa4316feb8254335272cdd132b2982f1f7e4632577e963fb),
(0x1a45fdd581e8a1f84abaf996c80d2765fa7bd7e8af084a3c308224b32cfd10d99e0ae1861925a6755fab93f67f,0x1350d2c4564dc78516a2ca963b76167eddc697ce6c96c6e2f0e96b4ee1394feb2648fe33bb4b06df2f026fe8e8,0x123a608466a17621c7c31c00159d66d4830bb2af6ab52bd2fed484137e3a6da4fe81456332edf142231f9c7b71),
(0x6917f75607a287e12aebe65b20349d97e9ef5fa2bc213a32154abe04f0b43dd90032478df0727d972bf0dcb9d5,0x0,0x4da0f812cc0990a8142b88a56a4e70f4982aa72e54cc8e0ca01fa816324fd79f37189e36f3235846b74e12057),
(0xca952ffeb1398b98a9061eff766f1a7d32d7a515cfa4f7a1d4e2cf7005e4dc5aa03bd634ba81f1caea9b35d5541f2326e07d,0x868bc38f53855583502c4fd4a6a8c9afd94e589bf9fa97b1e9b664830a488a2b3d0b740a77be95327538857132414f1e3c4,0x1a1f8efe20dd566663385a015b03252cbbaaa5f184bc60f0edf4ac62c3ff6877cd78e6010128b72a5c648f25fbac5fdc29df),
(0x2e3157774bd133eaaf804d9482c60fec335b776311cc87f1aa7f8ee19c3b55396fcab6f4fc8af0dfef1d280e9b62d97908be29eb159,0x0,0x1c892a7b0ebeb2b6d955b6bbf83c443abf85992e7c4aa959d92428615b152f3fb231e85a65a15ff0f336c09fb180da43af4de88a60e),
(0x24bb9b873bbbd41c6ee913c0e79add627b458207086e9a535c753e47c89af0cdbf3202e46865b66694453682524dfaba50ae33c74e03231cb6b7,0x1cc3579a8a66ad959b8d3208659c29e65bcdc7cc931c5c0f62c699d1a22a1ef6c8daec3ac05a7c849d39f3fc3653e86127b43439c25dac2df446,0x12a7515c7eeaf967b4de995c79fa763afe6271a2294c04ec8e3f2b83b7038eb971eb9a62e7526947fe748e27a6af2aae54b3f22c1d890cba9ae6),
(0x153209eefc97956ac7717c02a0e99b072afafda9dee65eb73df8f30df78281b0062d71a91d9d1b19838120e78869efa690a07f45e0d3d2926b762961f7210051,0xb4c033f64276326d86567ab4832e6da1921febd54a0da3c0098077b1e97886732d244657ad2d45858c31017f5cad8a56ad074d35c04d5e9447c09e91a8d8c1,0x1349a7a8b0cae8d658b3fcda7eeca301d09c73f8b31b51f54070e372b4fbfee06d4f4cbdc59b17778255b01a24531609fce2112e93303d9acf381b11f8e99b03),
(0xdb66e9efa2d42c93b0cdf5de1910570886eddc70eb719a9ed40bc6195ac91fc7da576538aaafdfb6e9568a5153ac43db22f4f247b8aa196fdf0192b6866ef782ab8e9,0x7ea59ee8c0f95cb934e16b55b1e2976daad61644a845f93bdb382329fa8313387914e61070f88499e5be64552870ddb00d9617a9b2cdb794cd0bbed13aaba9a19c847,0xa70e9f121eceed1ab30aac7a93cad8d9ac9ef6fed1abc007cddc586d83dd4d45577dc3c2e3f95c4542643bb9fc5a694f8c17f8c64d688a1bc01e26a7e761e3d4584b9),
(0x1b6cdd3df45a85927619bebbc3220ae110ddbb8e1d6e3353da8178c32b5923f8fb41864495d4c5132839fae3a5fe525d7e0593630bb06407bcacc348a2277883b15e17,0x18f95bdc6e02f305de598a2ec503ac338624b238b9e571e7b6f15c9b1614d8c1bf288481811f9f097655da71e6d4115671d08d9dc22a637259bd5df68f460bfd1a3590,0x969e6a67aeb5dac09eb83b35a45da5aca02458edb35b0e122b697d705cbe3d14899627f63aafe0c2f55460f52fc6120cc39df88e341917f971a14d55b0a2b2a7c22f8),
(0x5514ca9ba37e93414dc1fe661e6c2c201882e149f1ed4fdbb36e88d3f90a9a48f9f86552f0bc1e02ab781b985cd835a4f630c1df2f420db24a8bb98392031dc17dc79efeb,0x64e6a79b4c4fc08befd2e5b959d06d5ec5d571b8e697f8bdbec92535a84d1149932ecf77fe4aaaef0c8feb5679ab5413da7b0deb7ac8f7a080979e352a6996a18209c7bf,0x3d94825223a5a8f9a82716b3d4ce9337030a6ae711a9ec027ea5b6417e29fded5d401157a61fcc37713bc47dfa2752101253472415988bb96e25e5b221a112d3ec0f5ef4),
(0xaa29953746fd26829b83fccc3cd858403105c293e3da9fb766dd11a7f2153491f3f0ec8bfb96766d703e167afeaf12ac832852b4527f35b1ef20c4f542934ef8c82bd40bb,0xa1d7840c64e7529a6f145fa4fd19a0ca3bc96f56be0d406704b67367574b696e9fb8d9d6fb685a7073885ca6090ea9162aef6056ea1f6c98a44eae80b3b0d072ebc5fdb1f,0x9365494a4154f8967ad27bc5a58855aed5d38c756915266cf5fa7786be0aedde70ac36d4c420f4e4bd1a3ec7cfb2244c9583868c971f718419dbe167bb4e3b604c4f2fc60),
(0x1c92aa29fbe6c4b5d3fc75e154477fa0f0048ff643d86fac1c3570ea6a378f18aa9c89cca6d2cb5fb3e9c6684043ef12f3c54bde80606ba6c46743aaa5cd8637b82aed558f809a4b65d,0x14a7319e7a3e83c8f132c40c9d6fd5d58cd93f9877f4fd348796e1895baa4cba3b2bf4537dbb9d8b49bba4a426d71b35b648ac18e3a986764d22a3a4bbf7393c326b8805f128607d879,0xf66e247e09ce18766d6b7e67e4fd4f95623162d2422475f13c153fb890bdb812a310ddb2911c4fe94ad945fe4041c90cd38b833cb36c8ab9d5702f8258ec18b0f02440e1b19405358d),
(0x1838523d96869cbe20b0ffec00709b2f6b73de07bf8276a8e3e94cb6b409184be89eb0ce797cc8d74f78a3579957856e2432e523d98dc8317b2f3070d6ffaf7ca61328c7f7fe3335ca0ab,0x0,0x340f9a8fbb0007183ed5b1b052c065651fde20a5f993c3937ba1352d8bcc15cd943720a57ec88d924c20cf30d204d01baf898990e336f8195c78661bff033e2306fb1f3d59abc33e61e6),
(0x1cb27ab036952c675dfa36eaa3f877e041e1ac5539e5f48e631f87580d4775a7d403e12e30bed5d3832d3e051a999c0023b6b9c246b204235ee2fff3cc797bdc6f0e828212f8c0d919d7a7c0435787,0x19fe071ce7e0a8d88045c5b81a14016ba0bb07050253220b8c5fae53a76260e912a59a3ea5bb96e1d3bc8a7a1e1edabf3293d7568f21302bfd6913858fd7e84b8d3eb6dd7e6274303904d8d9d19b24,0x118124fab30103605889f94b7d670b6f16b0fed315323e27c9e93e95cce4d0a9a3bddde938340f77b85950390bc84b995fa7f621e9b17aa6e1042677b767b417087d82a9bdc2c4d32e33b77f1f952f),
(0x24b81f1c18d73fa1032f78e49b6e9ce2e24c5211cce54cbb70b5079d9a7dbf7b8e3836d0aa3f2e798ad29f74b5558acfddcb72f3d55f9f86543606515d7ef380bf92ebd8cae6962341eb69c5f6febbaeb,0x0,0x1f3be21cdd5a8221918aface5191484d31fde879d11bdd5ba480aeea6fe6fc9024c546bd9640667ca3a9ff743cd5ec8db9a26bf816f2caf8d8ec69721f8ac2b716eb2c4a6846391c400e021d24a21bbb8),
(0x14a7917fcdf913ca91cab400976e383f9f4aee2a0340fb296f65d448a6e6bbb57fff9ed55fc38a2466a3acf3fa48cfb4e8313ecf89b5eb1fe2c227c0f5016aca124108018261bcae8716f03bb9301328fb,0xc265c9c5477152075a3aaee54c3539a6d561e5e0b20a067b71cb14bb98ec19b7530feaa84c0030970e30d924d9dbb7071a52e165f37f4f19451940ef446e9ec4ab30762d03beb4daccc2522d10ebd212c,0x1125f8850129b2759f692b0085ebd8e53f259c9d6f4687a32d4d21021911c7ab6134ac8f86dec07b28a3bee483d700f3589a5eb0479d1c194eeb4f19b7c664dc1d4365f7997a910a60dae795cde3cdbb63),
(0x79359c09526bbff4b2b0db73b8a80076dc7b68c4ec3845eb988a435499f1e96d8db5c5c98a8b319cbd3e827c2e44feccf026403253ea24af1bae0be78a47b7267a3adc2e4f460beb31fbe3fd2fee4c89540e5,0x0,0x671ff60328a416272b835626d01fb038108b9e765ae85134c846f7ef6820d4fcabc8509a963ebaea5078ac6115e4ec7f9d19e21bc316a67902ea29ac12c97a77569a4d301dc057ee663dd76257c2fb0a3dec8),
(0x20a9150277086ea234622db1e782acd8071af4d407d28dbf228349727cd73230f80e39c27567cfa746f24d37f0a876c7cb20f81dd50a80fee07c9245bf9d64382ab45bbb9b80f08e040f7078419d6fc482d7e90f5,0xd9a6dc47bfe75b72a3914edf329eb37e29fc80a372a809e1438f28379650e3c4e54fd4968da0d5ab26b0d0507b04b46d22a05e47bdb394a6f630305537351f591cb6ba16524ece6ccd04ea11d8e573d6463d8eaf,0x1c2c5290c1e3f4d3b33052dabf26edb6616ed7c1917b2a7db2a1a8057f86d26a441da006fe352398b95ec0eccaf8c7e16fb51b932999d73411ace9e02538ca6496ac7b5d7908e70b0c781325568f46009c78e0753),
(0x3011a8afce6b95e1b1637b31e4b0fda53530a9b7345508a569db9f5379c365b3ef57522cd776e966254bdb8281ed69a583d231bb828a0b57abc7a75ff7c7c4fc79b9385032b227341c05b378ed0f5befaa81dc3632c8d23,0xcc15faa54958f12a6cc9d086d71826de25b77960f97a45f7c0974db960a6ca052fff930d4338390ff48d2fbbb9ac39058c1210b7c4de076e151f91b11471411a11c9b0c352ea71d1d3879f9ef7cc96568ec979949b0982,0xfd950c9f29610522af31bbfb536d0118ae60d9b673289038598ddbfec086efebc766fce006ad3d9b4ef0b1f9104c24791067356fbb701e0b331e064edb3fc5734d4e79ea07fef590e1b90ac24c640c3b12035b8be7b709),
(0x2d47099f0f40869fd87a202ebedc25e8bc14bd099f4773f13e0a52428aa9acb4d34043072a1a30201b6c6415e16c2c39a8115ce15a13faf588b2defc5c48477e774b2d8bd9d10bc12c9cac66672b699f4a2e6994afccb6b428cf38e55,0x1269fa5f3e47238e11af74ccd82b822196e33e9cc9c1ac779d1f03c46eb3ac27d1e2a335b64ca9d46bae43df571820ebd25dd1babab0d00e94088d3f102118022f6a0808a8f7b15bd43ec513b0c87328293078e87fbbc3cf59907caa8,0x229534f221ea099b32cd209c447465136f556b5f4d6f3cc0989f113a8fa8789d8ab8011db85e30c37f38355b1658ee7c429e90f94aa3e37be95c054be6f74ee20333d78e4e6f629efe95e8d92c56d5212597e210ebbddab6f8dfd579c),
(0x10995cfcf9fd6ddab5c2b5b06324813dd483b255790e97f75ef894ac3909b83ac2ba3d12ae655dc8a54dbaa92d8642493a8e6bc945cf68716d25eadce1037cd01c0566dfe889aae9860902eb29db3c6d8afb56a1fd99b04cfec013843c0b9,0xc7ac290ff4fcf43fcf3ee9fceecb3f9fc75994ad6ffa8aa64db3a3ccfe189595e196f8bf81b64d204f11f3bf7ac6218e42663bb378b520ad5b83b143193a0cbdfa0b584eb68a487ea105e6a80e37b2dbb3b185c1c1f58d6ea2cdb77a4d69,0x51276b3cb8f4a5d24f3d6a5e2711926463cfc78e15c0e3676f0aa86cc6d245d9cae72256f843c9a0c16a868d41b37f7c6fbc2037ab2a51d09404acc4de956a510523fbfcfdc0a3463ee34e8ef0926a0441193d0bafb97e4f692c0c34f335),
(0x63982deddbf093204290422252db0772fb162e00d6578fcc39d37c09563a5160905d6e70166032b3dfd25ff711258dacf840dfda1705eac645bff0ac02073f5700c1a14bbf43cbb1698aed660bc5438ac608a59b5286188d0cb576b8483f3,0x2e77f6188610d137ced7a4a49c761ae0edc12dc4afbcbe93b264afa99cfe7a5667996a5f21813fb858d9294bface107122c7affd44c650e0dd22666dec0eab50ce2768134234b92c5ccbb4065ecda9e1ada72505b9ca5bdb166bcbf8821aa,0x271e2aceb509b117508cf53eefdd51e5f101a1ed0a556fe06103f84e0686e80767a0872209557073527bbcc14320fe11aa848354de184055f3da0f4d7380f5d47f56447a559e3489aec9b0a28cdbc7531acff8366143cee2e72a869efd441),
(0x50331a6e43b86998ccb98aa90a32ea429e50b77f0289c321f708c4a036fd7f5860670c5564fffd70816dcdfba4da69ec756bcd254f8cf23b163949c34c2164988ab2dc1af60be547674ed04497dec96738b8ee55dd2f19cb3c9c641ef50cf9054a0b9,0x19b36efd502ad1fa9fb87cb37406a382ca08d6cae8a393db2d08379d5424a840ceb285558134f6e16eaf0dec83323dfcda1c6711f401c06f6cf2804308cb08fe315b329bfd7397225a95fce3b1b1f20890f18ad9fccbc3bf8b5629e2c91109042a558,0x44e0c09d8b187c3dd4879592f5c10e57c93118698b3edabdf07c4a9a4349876f55e40ca73c1c36310a91486547009823cea18210ac3a50ebd0cc0c40fc2c599d4956a35c5d98494ff77489201bf1c350ed913c09e65f1569cd8cb789c9506ec4c4e56),
(0x5a0119cd76a7d921a6e0c988ac9e1bbe3b437daddd8d32a902082b09fd368505e250256b6594f9205e8086864485cd9789d688c0778fdc620f83ac5d37a27da315d2ead519c610aeaed1b73441816fd7c92bc03118add935753506d37278528a6b0f18331,0x28a6ba4138e8bc71d83d7271793bccb7752c612449edebef09202ee7280d554ae45c9770b47e4fc84ffd960175ec7c44b44d2fce8551b343e8f38efbd66788b3ee887aeb3159c372779816fe2c34b65e8e3d82c1d355dad74ff152c99c7d6cdb2e0f35d10,0x15e93a6c8439c5ac0c33669e62e03fdf66ce66c19605ffe8697c346475601553a4eac2fe40201215bd744f694dcd44af8cd2f1cf03dc05895253335bf5666c7df8e113e94e4673a6f81d20d0c87a22e4c8456b6decac8e25dec2a68abd20096e55d9dc2f3),
(0x1d9b58b2dc461aa6d7daf58b5b784a744592a5798f5f106824511bd85b314d25fd80092f21fc4f2b2bd61b406ece5baf1731782a3a7bbc8b4760d90432d377fdb7f02019e0c434ce47ca43a06d0d756dd2689a3353c438c8100d9c17c8f4a2e9c57700c6b38e7,0x14482f67a2d0acfd7a4d7fedbed0e6894706bcb428937b68af955e64ed6d9bdbc63d801c67ca3fa69c0b16183bc0e5edefbbc9425993895371025927fb0ea9a4468b64e80fe73021c65386ea0d3a8974bcfe6305612eaa23af071f5d3b8993cb253e7afc164dc,0x6f982eb95b2f2695c658b606c8f4a1ed3be6b4da9d738f486d82a6e59fabf7f89dbd7a19ea2ed54d43f172f097173289b998806b14da10b56f101bbfe19e5f1a3572f08eb8208c6f8b0b017bdcc5d50f139c95a541fd1a69644217ef7313420bb18ea42699e3),
(0x25022edf9357a1508dd1b2ee32565d1156f74ed7f336d4822d6562ce71fda06f7ce00b7aea7b62f5f6cba2108a81f29adcfdd62f2f1383215ba6c63b811b6bf6f7620f91501ba731bed0578d359a0d7518ae7126438014e06566ba333963ac0d10c397e18b7fd5,0x1647ffb5712277feb1a65148d51bb3ad744401fd66b524f95f2595311b5610d418499e8dec0bbdbb4429c1eead039f4d3002bbec4623562f5beab214b64fa6d0a0f0c0198df6b7cfebeec73ec36daf66ef08cd9e27a2d27fb7c73993fd7caac28952b4312285bd,0x161ccfae3414c1ca51f3d72c3dd68926db1db3271811fb46a39062ea3e3b1f3973bd527f82a8e86efdcfb1a6063b057b4dff612c6d1da5faa773ef8d14a27d04ed5d303fb220b60ddb80e0fd61b3719357f33d593d0e9c94a7fb3509bb7b942daa7474dcc2422a),
(0x1e11c615a7b73311733a616188e62b9e16a8f00f759c8ca9c4e26047bc9e125a95760953de844067d88573ad7089951dd38e3e03a29d458817786ca37f8269d89d56f77fe8ad66ce71675541c1e27e18f6682ada320449d274ecb3ea3dc0600e1928af7dd9799e5,0x1a2a95f238851215b3a59e3c4cc68483dba7dee86f1a90d73136794fa22900ce35d63b7191b5f19b20eaff7120f7fd5e7e82480235b5e4f4a397d7f55721fb15396c849c5bd8e1be65e23476988a7ab8b8912644390a2b5e84b946568318f8678c894cd9dbd7875,0x1b95a0fe213bba74f40d5ff2cacc60e4fa71cfccd631e186f31c41cbedf638026075dff017c759af9d90611d37eeff3b00234a6d25fdfde38a9d0de23681ad6c291ebbef51ff6bd18b6b2e922d0d8586e065f846296f2f3b5ba156b5d12ae249fa8057f567b8666),
(0x1a669ddb4f83cbd045de8b0925907e0dccf0258857f39b616e9145ac51230e30b1f72ec5941cbaf0eaf17103e67eadba0403dc680b00bceff93b78900b775eacb775294f7a2e1d305df96db97d6b4c0fe19e472b196c9db224812c0906ac86b4cb58c7e7a7ade61fe3b70fcd7af,0x103f5b512ccff5fe3929db2e3b1c1dbf7bee573c7612ece7dad6cac1921888974b306fe011bacc030ee190e405570e62c30fd6a56213664544ae60aa3aa58f5f508ee02895b255405ebc4bc66c77243bc98788eda865ecc19776ceb2d635372ed1827d75407f37f6e9a45df80a,0x3baf45a4def31b3c8f2996f4301dbdd35d4ae85b6d05420c9937f9b3d9ab5c3db058c056c41966972daee547fcb88a46d4ddf763eba2aad2b3499e6ba5a689c7bc315aae111f624ba004cdd18da2d54eacb22a6f0a07cabf97f8cf1b8013fc66225c6e1392527ec7382d14a5cb),
(0x840115488d92fb115d58b72dbbd2764500b0bba9b7c208e728d65c5d95af46f379d3e9dbe48fa6b496b73513807964a214134e083703afbe9d8c04f8893c960ca9ec1f3b04ddd26e23a32fb1132c30d3e5850469c216772e81680a87ee198c8f06518fe850171ad27ed45eb4a7d,0x3967a2016e9e3ffca37a193174aeae3f5ee29f45c6b6774870fa127aa7a324496fd7cbd7eaf96ee83d19eb23fb5a9cf7ca5174d3ab8c8d81b106a875968beaf697afee6c2214e223d038dcfa3996cc4aabd98710ac4922a170d72690dfc215abc0187a4bda2b53fa1de494d113d,0x1fa97501df3d33e4c2d1205124124022290702f2250892f25e4abf65d6c6a8eef542f170218c003adbb926b85d00e728a5df9fa7ee47c20accf763e9bde1e66de20a16b7508ec9b82367b7b0f2dded6c02238fecf0cdfc458a30610f3d1283a8d136210b767284d91aaa1d92cde),
(0x172b194f83f7c1707b53bb237535d57fec388c43c4564812b422b6b78b7f09ea09ea32af6c9a65db71d392292ff680f4a656b1cfde4e50a034c00eac646cf631b073fd5907830d0037dbd86a63e0861659c5987f37da776261b501e043b21826d6c7a03dd6c8448b16b72fb1f61ac85f01b,0x16ddf3c32f442f5a64a178d5eff1e1e58eb8c37d10e7627cfc4ee8bd766cd479b6aa04d6b0a32fe7d7ee9d73afb8521949c47fde076a78e5398bfd40fd30feb4596573e658de1b6b0f488e1ed7fb062868967a20bd3eba4baa1b3a81129057c981f5fb402cded90577c7b7da5c58e9710d4,0x10f7a4d3443a04a9e1c2bb0728f89e6c561424e873a872c87b6f5e07ede0c235099399608919167f06d2cb5284f2358b41b448abb9b043dbdb2fe792730bf81b8e2e793b9694390def4da4318f35db0fdb4a2297f3a036e25c5c4b660fbc87cd01f9f4137d40f590f40719b71b5c7bbcdd8),
(0x1cc52f95b12d30457045070b9d6e35098d9d608bf8d1673826fe173554a666f2738208a3e378cb96fcb41f7327687876270fcdac8c8b34e0ae7bc17c3b4a05c1a46adf91c8e43d1dcc8ba149a4d1180ac9537066fbdae43e6e9e81a98768af70ca1e0bc1bc558c7bb5f489ec0d72a1a6107ae82c5a7,0x1c4e0a92fb3652305a44b62b961b0b48637845e745ff8da07365dcb355290fa1ae0b38cd126af9d4b912fb1a70d07607b4eae092138b9945f165cf04a761bb329a6e8e8e0f7420b04ed0239e4ed9f161d17115766c4f15cd2db542339e5791f4b10f0bfa6a6ed9302fef9977051d6a10387018f6236,0xe6c8577397c0842e59ada2ef3659ed7d06ea7fb5867dba769f077b60a3d9c26036ca6cefa56aff7f07582ab9f817f644b0abf70e883caa6cae413bcaffc679f23f007fa135bf2c6f1063067ec828b0dfdf79883d540c970cf3c74921b1e927a6be9f1ee7c2bc34ffe086492356efe89876267710a6),
(0x1726ac4a74925cd7e0578bab58aeaeadaff4a3b0a238810f2f6076acea1de6d718f2a2f3e10b33d37f58f14ea9b610ef136eb780d918048ccc6795b95688354508cc323022667273b2b4a25b60f6bb49794bfc15c3f099ffb9565cdc5884d8f9ce083df0321fc57ed7d966956255682f33783cb9e8da71,0x1439b4c6ea0cb734c95909c69f52521084c841d2196a312a0ea4a8d935c63a9a710516b43f27347f5b5baeb5bf86e9227eaf07dc481864215d28551bddc4892297c6194950e39ab43fadc78633cce23a5e4e12499739061487319d30ab50c95838972511530aca251f13d8dbc6a65588862f2def5555c6,0x12b7595cc812491b1afa6e822109061f970c19f52bba2141f2abac4ead6b979a6f535e39a4d58e49fac7f56e5d09875f5825218224d2e242049efd8e467bf79be5c02ddc3c9ada630041b20aa806373162b98e4f56ce1fcf5f9b63805f3107f1b3ec6a6eb3965fdce2753eb52b406a7dc1b6fb0d9a4ab4),
(0x191808ba07a35bc09444743addaace4a7003b4da60cbbdc66e4e828333be3571663d6cec15be9345ddc53435e51fd2c2d25a4072b29b7cc3b0c398bd5fc415fad8d229962e81bf9d666c966334b5237a855934fd558af4e5d83e7f3c5b58c7d6b7eaa73f914d30d23d26b0229ff2d2efa7637eef1a8e23eff58cc5,0xa5d987c3ce5b2f335addb537be6b2744d0c3b74e17b06193667635358c067ee9296a1fb056b1bfcbf750e225e79a5bd2f64f2ae8f8d84382788283cdd947ba463d836a9183d13e69c5aec5d0f9264a09af6ca9392fd94518eb7c21cb0dfd82b80bcf7927e9b3e5184cc9d099e8c0150537cb37245effaa9d4cc88,0x879664573d8d875c29ae978b2e85f765127625a82214ce332338656d5c91313c83fa730ecb84bc3fc9e330fec5be730223cb7b0bd7b1e97865fc4fb1b0cafcef574081625b7f1c95f52fe207d1e84b44e893fab67d544af8bff188de93cdc59776093a568404907596fa068c37ae47a68830f1bdaffbab62ac3c8),
(0xf11471f695d95b3d856c1552780d2f94095adbbdebe5ddd51542a8c1515ddf96cce72729a876bd063aaecbb3b69556e244b9a720e9fee10455755ea776c4c92cf44fa503a9e6f267551f97408993086badeae728f421bfc6ead676a49dae7dbedfcc528119fe53b8aae22936e96c4b87616d0029aae641bbbeb4b89e79,0x773e6ecb5a45c7bfcebe2db95130afd957cf92cce94489361f5365c31999a8eaa5a549d6c6b15237f6b24db39d28aa15bb6deec8e0456fcd0d1197874c6bdb449daa5ec16efe95618702f2df1bf660a794fbf7f6b25040688dbf436c0037c1f03ca9a3323596d11a7c31c8471da679c249c10c0886dc06b0ed93b38db8,0x5e2384beecb7b101daecaaab841e6a34d09fcc0980889aa2a07d3be69dfd140fca253b250831233376357cd006af64253f49e62f3d08bd6ed6da7ba3c547e1c3b8b1559b59610ccaac1bbba4ce5bd9fa36c8059fc2afdf3427c26dd2a81661c50e2cb44eb1830d4c3551e0896b21a7785ca2aa890e1d7b47203354976a),
(0x879b801ab44a43529b0ccbfe63876ac345431b9ad4b14cc7dbf57eecbdc4cdc4d34206076ec2ca538102529516b400df46a86e02839f5e927012053e32ceacbbacd3abe4bcedaa6e91ef39a6e20e156b905afaefbae0b5e590a44abd591957052d6c4101ae1cec629cf921849bfa5f52995048de8a9c8368952e43351f3,0x4c946625908586bd96848c4f36f497288815bda2946ed429bead87e86741ee116e7a328ddc642f386899998391b2db46016e016fbdf017eeda848a67c9d6b949c87ae7a8a11f9e34c45a51db9863425b3ee2f842bbf7da45452057f219e621ba44cbd0bd6ed4b5cc8655aee38b14850cf7468af20196a9e685c98a30510,0x85a789d99c317906ca14f8ea81987c796c88d1d6558eeb8ff1b4b61de82b8cb57413a225690a255a37639f30ea45dc1c048fed0a704440497873f151faba002a86e87f062c83120d328e07a4c12ff72e9a76f0aaedc1230d8d45f4ad29bc23ef89e59e58de053c2b9b352177ee8beb4741aebb9c2977ce60985c1c004f6),
(0xc0d11a25f85997b97476320db5848bcda67b6b40266c192c2cc110789dd3d493dc61e092917cf7aebb6f4d6bfc47f13d78777c6b93269a7837599f74703dde062b15162dd705a0723b2bebfb78e7966e321d388e783eb6e1b9f4bbc7d79bfe1146748bfe6a204b24ecf2557ab1b42cffa4d632d3c9a02edcd891c9b5bf12b,0x1c5079579471fddf031493dc1209da149ff6f4b36d71599abc7d97947fe34f86ed0ca523eb14a9c14180ebe81f51951aee0bae2e8ccb1d8f2993eebd1df1a909d60afebb6022a1e280cfda881c29ae2960f8b3c58616c4fdc20348c7c28bf807b59b9bc789c58fee2a8de983b99c3062c1e12a5c1cfe69690023cf93e80e3,0x6ea249e89b1a3525fdfe077e90a74360f4100aacf0c01ae5e86d65d21de8c07be7f4f00d4c1435c9c6ab5ca2f936b92644acd242881a1a80f5906fff23cd134e30f0bd28206ae5fc412a573b3d1c3e3381430d0f79ab3e5a1de52e6c3c914e1ee616593645630f5c01f56a689a3f373783ebf12143ee7e7979e62a548d5ea),
(0x4593d38e47daebaaff5ffb6050b933d54b97566e2d50ca50424a0274c47e31fc303cb1344770ba796f3e6e1dbe95f149cb0c69128775e0f2affe73320af20c004113219e78574ce0e48f605fdb7f3d550ba00188bb5ba8110f2d3729a56270d5e3e29bbfcff65a12bee30ccfb87da2c79458b4827957da986797ee52c1d083ce8610e8301,0x3d40eb0364e602d01af168a30364d29e48433cd100447d8b8d9421bf3e4746fdf8034c3d7b551d46192a0d72775671fa70f2316d836b54c0a10532911572db7091b94eed7759cd31d9282960f89b48fb54876ef10d203dd5b40cd611c3aa075ed3b9a510261b549d4f116c0070cfd3f42835f1fcb923a6ae94c5b76bdc0cb14c959116034,0x2b5909549d27d63f0dbec18ebe8c3e4b7ed67021b9efac232bdbde8d528b06c49dbc928d1d0903b571791060eadf3f9cc4d5fea66e76c228c752820144e3601da4ff892bf84cb53d046606313e6071e0e0ef0adc4155d336c58097b6b0f8329eaff47573b0ac51408e459dd40909850d474e4d0e53dabadabb20cb24abe3a506e03e45c59),
(0x3e6821a2ca17f99a19d481598af0fc6e037c3cb5c786c387e424ac5736a32016a571ce130d51b4287af74d24c541192c8ff687e1f3c93182d0486c396039455aa66b4bcd954cfc77cd1106a72e9d11cea022813c49ad65dda58e490c86132e70774cde856bba49d8f58b311f22e774e30f2338a9af484d699624fd50e82d8401208fcadb49b11308f,0x0,0x6a7ceda89b66cca94190b44095aeafaede8126797899e4175d4b79d5a1d79586a2c90a4871baac9a8e4e9bf2b70781b0ad33ca579a5b24109016b030b5b42c33c139da86f18f7d9d622f6061ca111efdd43bf346cd47e9e80fbf8b65ea6690e7b33bb19829769b0573af342ae47e31cf73ea720db0372f9e0969b3f51abfa4cb51f9188ce3e55edd),
(0x1f3410d1650bfccd0cea40acc5787e3701be1e5ae3c361c3f212562b9b51900b52b8e70986a8da143d7ba69262a08c9647fb43f0f9e498c16824361cb01ca2ad5335a5e6c9aaeb3ad834b5bcfee0def12eabbb5672767e8610794105ec1522ca96f2b161259bce237654d56ff3960dadd6874f105688b52751898d6a0b1632a14c41fda3684bd6f9ab,0xc3c07ed3d0262c14436ff145937c373a8a8afe2be0b2a3c6baa7c5b738e552bb3635bd9bb5d21d185b749ddeb0e38388b78e363f7a644a3a2e4f691e95f7408e02a59c9353f4f8b1d47f85624c437a14f07409fa840a6f73565d9827473bd94c9bfdd8eee09c8a5ac05019c03092f1184bca526fb3f68f05c4b49e4989f4050274607247ae8e3e220,0x1c23a1178dc321e02142cecb000b605b9b391f09776087acdfc08c551701d15b31b8312b7663f5a11e1e71227250cdc591709a61b0368296070d4cf45e33f9fcc41478a61992e1bcbc021ddd607fbedea6b29f2c8b489e12385502f90ca07af511d1284d79f2570994be2fc7c7e840e5ee41660d1968231294b08c9171c154bd2e4bc61c65c44595f2),
(0xede726797b38755c1c07c1394151bbcbc2f953cf57a714d3c10e6d9c5820cb0b54a25efd50fe3f3171034eecf495b1df88ae66f0b44031e615d095d09979530b19f976f0a613fae959ce479d6e83ae0503f5960a3973282c97a56ef1cba024ebf5f4b9441baf9687a3997c5297aec9a45e30b59ad1b16dc4fb9a7552988dccc2813f3e0f4c224c60bc13d,0x60dd99e66e653b6271652af65c1ce0bd7c0043d106af4e0c04a44ec95f698922d6b849ac0e06730d0b1f82744b2bf4fff6e97e759905ed69bdc5d2db59e9eb43283991ca757f76fe4841309170e316c15616b30fcd8ee5d16cd441ea14e131bde07df0f6754491e5de1c621124161d7cd86bf5bde2acffd48f00b4169d4001872a6ddbb77fb1406350f07,0x464022bbf07502c7e8324b4f5ea4a1bc874079949f49b950a43ad5d531c77fdf029756be74ec072c2f45d4b2c4aedeabe271553d69cd6bacd798c76140a373d2f156ede7b029519794446e2b4fa875db77bd75dc48fc6e2faa7fff1faa724d175643398184b56d26d6dfdb9fea4d2ca1b57dbc0fee748dc95185c5e59dafab4cf3149c19199bea417f2d0),
(0x35506721a516bddfe36996638b54f7a6689a7511c507f9c538c1725d1389605492e84faac36aac0c1dd0226bcecb3c6fa4aeba6264daeb56ac874194d266bdf5cac305512badd8f4d0e186d1ec28d21c7690b18daec00b2069780294441f06d6bab61eeafb99526b59d990178594128cc59fc2af5722b2cd52ee59db046642f57b2f9c892251552ae40e75e22e9,0x1dbbd8d7383c017bc07b454eab97f240e01ffcd4d33cb3aee403a69ad9c194bdf639802e7e330ae2e45fdfa92f04127bff48b955faa5fbe9c431a595fe6becc503b4a3c7c57fe559403808411139381c6fb3b3b40b20328b16ba18de0262ef63ece88a5995ebe68c9ec97426af3df3615ae9d06c9fa2e3f1abb1b6ecc839cc7a8187f5ff4cf23669b833d4cd26d,0x835480083c359f7610c2e4a9d85dca9427fa8bfe8b011124d4f0e8b9464178c6a30b4873287e55f010827b84f554661591005d350a40c63658bd4bf1625fe140342d7eadaa57a596011be584256c283ca1b65a289f18162854a508a7453c230a0581c5854f2c2420d668b61054118b88973d35ac6e9485bf4c81e804bd79c192d99e6919747ddd5430a085c93a),
(0x21524075072e36abee21fdfe37151ac80160892b1b24fc1b4378e77a2c35dc34dbd131caba22ab8792a21583613f05c5c6ed347d7f08d3162bd488fd038036b99eb9e352bb4ca6e8e4276ac94426c6f995241dc29c897376d79cdc3776f515de6f9254aadf35787aca2b8a3167b13d9f2e1535335726fe960469d2f16f57f6e448f387e16d4b8a717e6b2dcdce75,0x1b17caeff61b2c23505fe07b2d45d02c1fe0458d79947fc1ec21d00f5978fbdc8d79c73e7b208956953906bc7f91283719d7ed954406f9b12a2ec737e026fd8b213c5511098accd593eabfa1a86e3be1db903ae855fe4d6e794302485ab9b7679c2216bf8d43e7cddcc95fea2ceddeb175d2d5b65c10fc887fe63e4bea6c8c879447c84b0f95ccbfc9a0dcae8576,0x19ba9b7f4a8443e79f4f6a892ad9da000a8b5273dea3c634fec1bdfd2d55d93d5351f73af9756e6232533e41ee329a7676b436aab43da461a53dac1cd4eb9817373e8b4aefc466e50a7f75d05448b388f2965d19e8963d2b55db8cffc8126d7460194056076d4fe989bb4d79a944cddea8c8a1d15b05e253ac51c03ea8a60a2a4d50be0d4df9936151c561491e60),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d42ed85,0x3382a92e5a7ab40c8957d1b84a71d21528df3cd7f27bca40f4f43ef24cf86f3e839763da02f6e64308db595a51e11e27b7929c1dbbf34e92205ce92bae9939b9795014f46ecf2c5c8240211a22b55ab0c86a80e1811641ff95085c6d039fab8c03bd0caf60f29de393b5f8479caee5dba193b89da8f32f0d71a4efdaa10cf2d94412b8629e13457bcf6c7a16f682047ba98,0x3f84f4e368a178d1d1ac8097a6b65bad7de637b50c3350d39d3f70dfd7c750c0166cc44e0eb7b2e9a6f991542d3c3b7b8bfc17412758224a88697bfc384677bfea887f38684037f470e27bf44f90a0c610bc865ae3d2d21fdd1c7e06d072959bd40f643b2028bd90331c869d1ee664e1d7dcfcb968012d60fcbb27c39e3f10ed50fa27d1e4c13e6eb26ebbb893124472d26),
(0x33f1b1f6fbb1ee5f50fdfdf7af0dd2e0e3a3d79b30ea1e4e3,0x0,0x0),
(0x200000000000000000000000000000000000000000000001f6204e3,0x108c760ab2d2aa91ba901c5e7cf1f25877f2452e1fa46dc9305672d,0x1190a60644d4cf81d5b4c955d9b21afefb38227abf96c702ce5e047),
(0x1815a636d1327d9e07246ccb8cddc322f9b8efa5d17bd9b03,0x0,0x0),
(0x15555555555555555555555555562bd6398e28de8ba99a6c3886b1f,0x0,0x112693ccfa7faf06f8904c51c16ea044159571c7041ceaa05f98166),
(0x4000000000000000000000000000000000000000000000022b4cf3b,0x0,0xcb6a178adeb44b87f4e94df87f3d6995883d1cd5cf33723966daaf),
(0x153afb5fd3250225eac52f162398e417e6caebd5bec03c6dc1,0x0,0x0),
(0xc0c0c0c0c0c0c0c0c0c0c0c0c0cbd18d11117397974e1da94efe9,0x0,0x6c9893cd423ae65f9a92e465310bdb3fbb73792de333a2ad70a4d),
(0x400000000000000000000000000000000000000000000002411ed5f,0x18e065fea5bbe6f62b8d6fd50ae5db202f8e8d73a63a9e60ec895ef,0xadea70309e3b140fcd557e537f4c2bda19f2e046ac98f82cb9bb34),
(0x78787878787878787878787875dc00417687e5e29fcec42db9,0x0,0x0),
(0x2000000000000000000000000000000000000000000026b4daf5,0x7dbe4771a8fe1441cff1e3369a2a79381f2a56552d29b6f9c4a,0x105e60d264aac43e365f646dc28cbc8595bbee67456509b31517),
(0x13cc3853669437ff6c2f240196972e2962287e22690c8ad09,0x0,0x0),
(0x356f020e5097644fc8ec6674aa6d6b5b7e612c6ad274199f2ad79e9,0x0,0x28a34b858ac0807e2b985791df2b78e2cb4afaac7d9ad4b8a4a1de3),
(0x4621b2b2c9c6b3a8b7b646791faf62aec9cff79002f0ff1e6f550d63d,0x0,0x3cb36225416aacc41ab79b81ba30167d6251852af21d698109f67da0),
(0x9bc7d0c1e8685a305e4bed81a2ba6d405046267f12ddf12367fecdc7f0b2bd,0x0,0x5e71369b366368ba0ee50c2dd99c47958038bf0da6e5f07037c6edd61a64b7),
(0x1d1e149efc11d7cbe4cabaca36b4c91813d46e457b34a262570b756366116f7c07b11,0xd0a5806b58d9ca14c94b9e7f3d434129f0cf91c8cf954625714ab4e4fbd1db1e5b71,0xbe6d4ddcf1412284a7597f90d3b831e82783c1f17c523e3f865db19149b4cf9aaf8c),
(0x2a3b6f16761b303f5bafc1e887d15f8dbb16540783ccb56baa280398573f7bebcebb7850261,0x248727b60fa63823db23185e52992e1b00c713ec465fef1c9f29d2361d88527fe21485d9fb5,0x7f12bcf7841b37292e4e348b0cb89f58207359e8c283cee3a363eeb667ae945cb8221ffda7),
(0x3b38d79227fea7ce2a359fa7986feb7469c1ed2e85ec0ea2c95cc5f2f65b125f2932196bd809a0bb13,0x0,0x7fb96fe40c3f80fa6c51b8641aac061526e470b0a3584f96f87f38b3dd286229863bdc17d23343975),
(0x7671af244ffd4f9c546b3f4f30dfd6e8d383da5cff308e8cd1083e4e91614d9937fd2881195b8c8b75,0x758d2fd83eefb118205461c7d12394faac3c0ba0886038bffa0a03d1a280b700e2fb2437babd802cca,0x33003528e092ef99d5def8b863caa75086b5088be4037d93077dd083fc8cf190521f8052a795eff46),
(0x100000000000000000000000000000000000000000000000000000000000000000000000000000000029ac8dab,0xf936f712ce6e3d2ef95bf64fb3e35fca7f6ab28a807753b728d9cf650318f0a8f7c3523aec8716f669243c8c,0x8c20f4df5dfb1c8e7394f774012cb6ab679d7ad76a64c55ae26683c875b27414ba78f5cb38206c4a6c2fc317f),
(0x1cab7ad44b5de4be46190413fa63f583b1ba6144080c9,0x0,0x0),
(0xbe27e681ff8f022074bd8604b607c28dd394cb6455531e4e46ee5,0x40c83594b6021cb81adc5a46410b90535775953bf3d487b7d9390,0xb7f9196321855f92369637001d3b73840a0e625582cee15d79323),
(0x17c4fcd03ff1e0440e97b0c096b74e5eac14270cbc04b60b3722d3,0x16e330f28646c52aa443f3c721c50405a0cad4a788777534bf53d1,0x2eb68391a3665e686948a6b1eccd7062a68930d6dbe768e350d21),
(0x5d97a373fbc8630bf97547f6516d390a81730a840a53f2918239ce7,0x0,0x13c539160cc7d38121c5c0fccebd2af1037fee2043594857417a9ec),
(0xb2c6a7388bf1c531df81067581896f55c26363ca8a4946e41084e9ce7,0x0,0x4039719e0ab8b0ad55b13e4e25f88a00b724a1f4d989e5ebec99c0acb),
(0x1d36a71ccc0472c839b60e32d358efe117ec4727e69da68dfbb4f23ab5f06031,0x338176cd996a37eac1f7a8a8ac82e4239218d359b258fd38694dae21774bbd4,0x18e13f267a8a3f49260cc9d0b237bd37cf5976e44fa23977690fb1b5fbe74c1b),
(0x881add2ceefe5aa302d070584ab038a5e6621fcabd27a3d36d198d7d7b25d9d92d677ad,0x450048969544ccebfb78238be1ac62fb4930adca0a0d16bd15703f932ba811a7199f927,0x731727ddad8b75005ece6d9f5f70f673aceccdb45c4fb5388cde5566c71a6b03eb50cfe),
(0x490579ade1bad60ecc9ead4dc26bedd630a6516fec1e70d2376a85781350f37fc22bad7ddae0059,0x4641139aaa38f38e08bf29b79451d65188dd1b7b94269cec7bcec9997717d23ffaae19c811a5541,0x3faddedf540a552cb6cf96401fea51b54f790f42eb0caf622c9c2693a9fe8b56bcb597d56048df1),
(0xb7b1c6196bda027d3abf2bf79d17824ed26264ddc22e691d75e97fd8504122407dc9a930768b7c511,0x74c67794738cf965b412cbd11bd90a11ea4e061622918230342dae9d69072321745543b999670b306,0x6465ec8eaf57c7e1c42c3277add017f2ef4b894abf8bbf8415b2dadcdcf523e3a97ea51265729b0ec),
(0x3333333333333333333333333333333333333333333333333328fe1f9db95d8d48dedd865fcd80f7564cf6cf1f6a46ad350d,0x2ba61f5baf3f73576c6af042a854bb2aac32f21c688f06f152389dfd26e897a6912ffe5a518f5b786c80ac1cfcfe6035806c,0x174fe97cb0ed22f3bf6b030ec4ce2a50d8a3b710b4ca29e8b683ad3214a2de32246c69c7a03422df0ddc9aa408be71875ae8),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aab66c9,0x25ffac1fb9763e18fc19d0f739585f33f55dc74a248e79509cd4f70b86db58264ae1d1f14d057ba355a3debd24f136c3c151,0x174c2218e0499121715c943b4aba7c50f99f133a6d29b438e7d4cf071b13815e23c941088d117f57bca7e3448e5c62babe50f),
(0xc145fee2375eeba44d1393ca72f088c951cf4db9eb0333745b,0x0,0x0),
(0x1a0528e8d65a2ea041b78f2e3587f118db83c855270ed4da1b13e0bef,0x119358969ac32baba74151f5e9923e759d33bd2ff68fde8f3e532cc5a,0x1402eebc24ea99f38e2dcf3e278792c2c76d8fd8393fe7175b972e594),
(0x108899b1686fbc585f39ebb4e01abf1d4aca32758d321bb57308fbfef9bf1d55c5,0xbe231f596034bb4b23050ac90005c6c3a5d104d14755d6452f1102233eeef7ace,0xa0156709cd334e118fc97af265fe7de7220b015cc18772beb89e4e1aa93d46a2c),
(0x33db7053bc17ca0d22322ba85327772af3940a8a0d57ea8d8b67664401a38bf5d7a48d3d,0x0,0x1d40c114b1a267d91dcc1b751b4fbdb26ea36b668476968c242f5f56b553d89fd464b228),
(0x264901edd1dd902bb23f0a3b456422fab5d44b96835db86fbb47cb073932f846d9e675672e281,0x0,0x748e3576c6f40505f1dc6ca961edefa68adf4903179eacb39fea567588037474c229f9b99889),
(0x6c3930fb1b8f8cae1e13e01fc6c14da9226df299448518ae488350632a56e6415785c8082006738b3fbd27,0x0,0xa44cd3069e6ae58b073b35e960457351099f4b9690078b9c3c18bcc080f3571e3a9409bd8404899a9eefa),
(0x247d0853a9bad61e74841380b6b30c7f166bb1db4ce9efc3f060cc1934a78eb04d637699ba83907d0ff4b8f25,0x0,0xa3b88f6c4c1ddfdf1b3a033b4b806ecb29345f4aa965bf8717d8f9f81455411ce5f7ef47ce77c3de9f6915f2),
(0x4df728cac3aa378312f635ac066093b38ce81d079557d7c358ed0c7650ad51fc629f4af79426e368a3a9d815355,0x0,0x95085a2ce68c50cb9c8dc2828a3d10b554086161411b6564b648c36fc0d11804b9a23c5e7a45be6eb7d7af61ea),
(0x6d59c7d606c31ca37d153fd497e0f2ce9a757b05c1524d710b268570278056b83a71652198670422d877cce2de87f2d9221,0x455cd3c9b41f7f9b23f6f5fee09fbc301e863280b5e13fe55214f90e1676de0a10bbd2ccf742466fa6de20258aeb148a44c,0x384dc8d02fc3f563d47f81e553f6a62ded3930d55f425b52339d42f030ce816526c724c5468dfa69afd0c6312d7646fea39),
(0x2e36d255b2d821aa5011a764a70271d48b3e63d11afbed3868107440fdfccd9aad0859416a80d2263553d69db77916ab53e5b1adb,0x4e80b78eb3a028e3174413bb57bffe3c8f48bf912744b1122b2a8ed53bf8984f4a82db3c6ee3384f6facd14923dc5d154bad580e,0xad5d5348b2b092497dc267f3b3b5de68d4b69cb1e9a08e0b9a1cb43509c6ebf9e9c9fe792ea30cdf9858f47b209bc395a26997b4),
(0x7ee88b99561f8472b1e07aad669fb696aa60541b3919d06de5c5303f88f3105390d5382e69de0c6d3a0c8815f30bba398cb77fc7c3f,0x24bacc7bf26c13a3fa7efd04629adc26bab20503fb4de9ff76e3d1e33c17be622b83cf01e86708eeff47d44594b56f9451a9512f001,0xa9c89e08474a005a252becac9e07ec4928b3777390dc51fb410e8b3b3d9d35dd0e7f980c4ed0ada98155a64ea877c6ac9f2ae6a148),
(0x2cbf76d8fd01f4ef81002ac18c23689d77eb1f27e94e3e21fff85b552b74248eee8bb950ea4ae5d8a64155159d2a41627068435ccb4226b,0x16c7cb789deb5895b623442a13fe5e26c06f7058ecd3d864a6b8732be59e98915d83ad07349dad6c0436941978b845e52c8c26c427f0b32,0x1462173ad5904b5f882e23286822db035cdb1f5d403fd34398c39ea8e62beea924e0b1321d387ab977c293d4d8b435baa70fc655168c271),
(0x2f8b6e468cd2143e79102d6da4e59f274f69d11a67e322041ff7e10aa28137f383203cef98bbeba498e181e7a467dcc29f9f7f553f991733,0x27de0c06cd103f152b7a4729331cb0fa012e1a1e583504a925680b5ff993eb85432dd46fac615e917284ded1dafe0400fc832ae90744825d,0x15082c2dc91fb8e422177566f16c87b63f2fbc4c76fbd65240893d96ce22c66ef5aa6c594ad0472bb1f99890e9f25aa394be2c017e90f9b9),
(0x7ef8189b9944492ddcc00e7864f35273fe7868c8229f1924ada1ec458409b5fc6c3bbeae3bc2d5826f1b84a8f95afc04bbb88e57bb01bd9b41bd8359,0x21192033b477fb310c530efa5ebba4ac9deb3a241106ceff67447acd216accb087888c8565ae48757af6d8bd3f10c9372ada67d0eede3f478d7ae249,0x5b68c3b124004bcf6a4337d74df48a21de318719325e9548d1917f2778a7d0d8abee9205fddd93ed9496ad56048fa0c4df9816a9443ee243deabb1db),
(0x34647abff4d17f369e5f13d4ad2653aeea2eb4db1b11250efcc787db2dc7e7bff663b04e4afc9888055b76c1e9a1c7bfeed2436c882729e62c37c43161080a8dfce3,0x3423759749a86c90b81843d1d235fbcd1c8a9fa43edb27ce9f7b7e5ac288a988af0e534746d4a2748414a64ad7db521a3a6522e7033a870497f2b73e55a3a2aad6f9,0x26306f9862e0a0e28ca2ff3c0fd1ef54c7ea878c41a3676b07e9ff1958e3bff7c71591c90a14481aa41578ecb33e4176274ad30ad8df61b7c0ec151428e74db480c0),
(0x883fddf00883fddf00883fddf00883fddf00883fddf00883fddf00883fddf00883fddf009b6c9abbad161ad01ea619118245bb012a288d6e19f63d594165621fbb504c2f8e413,0x0,0x54196c8d4dfd0201b6e2ec25b3ecb738861e0ca8576803532ea446696ea1d53967207e8676409fb476a85bfbd61d164e0b6829222262a372922c2fd01a11553622df400cdf3c4),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ad7535f,0x0,0xdfe11d5492b68c982acc93c14e456a766dfe2155eb228bc63994abae83b6665f26bd4030fe9800c7a9cb71dd4a900e9637b4e999d85ff2563496939e5791f9fdcfcf25e0a585bdd),
(0x82abecf1cc812c0f6706cfb987ff0c6fc504798bf6f22fad9,0x0,0x0),
(0x164ed204b4fbb6c9b6a4828f1243ccb3f15939821f632902fb5ba5,0x27dc7ca1c5a9963bc942d69e755f9cdff333efd4479b9f4ac3dd3,0x58feaa2192ed7579df091f8147f96567e8c99ecdeeea6a7ae5d63),
(0xb2769025a7ddb64db5241478923445feb017779382c764cf67eebb,0x3f72d87f1a87974757e25736467c1e77bb0c6a08755f7ffaf25037,0x1ad22dfba05440dd94516905a1fd421cfce8d5953fc8cd8d063838),
(0x87bb04507a674745dccebfe1b407cac52fd34bf3d89517ee6428ff7ca7406ef,0x5775b0c4336b3ecdbce12a9d47b35c9ba915f0f55022512772b8d89a2985900,0x7d87c32254f3a247542267f0322babe0c81c9a2837fe8757bef43236dbff34b),
(0x197310cf16f35d5d1966c3fa51c176045da5ef8ae22afb6128783c4547fcd253,0x16c4444ddc1b7e1ec873be9502b68fcdb6064982e479d2f6ed1e12358fac8795,0x11ee40ea0754f6ee30c9332c8b87ae3d5d3e95cacbb3eadca332c4ca9aa0ad08),
(0x43bda15bd9cce421511ee3e209217d0c7aae8faf4343487782a7e071f1f319d31762b,0x2357fcd9cc5d95b7b73fd442976d73e96fd9c62ecd8fd824018c66af89623b3fad14f,0xaf272b7a21ed6f461924b40b99a4a53e85eca1e2a53d0ed79d7b1699624b997080ac),
(0x2bccd7c002bccd7c002bccd7c002bccd7c002bca8881f00be42901c34a23368ae77ad7949d703c1,0xb9521480d5ab30ea0f0f9c2f4d4d3711bd491fb91d57fad2e363b74adb77e19084513a028ff2ba,0x137b628a192d1924ed0de9456b953fe7d1d756a138ae02b5515e0a736c29e647d7be8a3e3b7c318),
(0x5799af8005799af8005799af8005799af8005799b3f34772fedfbbbf1dba527eb6442fca903a90b,0x85a0995dae11af1b376745c8631a69f7ead0d9e5d96598b8b80617667b64991e0894d1181d2fdb,0x21f1ab73f96f338d60828ce08aa5d29a2496a5460e6fd213b7c1c62113cf605477b83ca6c65db8a),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000002bd9b25d,0x10158dadd4350bc818c93f7d851fa6f9f74a8adcc525a0699c96f05278970c28d781d1435526c7b10f6,0x6467df9f7791a35070d03bfc2974c6c0f7d72c8adb30a8cea7e1726529ed787d3dfd1013c119e91f97),
(0x88ef38216587f2b4eff4b64e1c957d71476f8490835a19c5,0x0,0x0),
(0x185a0adeccb4404ba506692c8a1383fa6b669bd6b31e03d89812484f0d,0x0,0x29c70f383c9c278fca6344bf136892fe7d7387de2e9ad344e0eae9609),
(0x29fd014e3925abfc6e0315c873f3b652eb25cf4b027959bc26c6ed1fe46955,0x212e139312f73f1860c1bbccf11a3c648dbc241f2ead7c2cfdbd09bc51b82b,0x2460314bd253e5f51f2dbb18825e18b13545cea867bb29fc5477c1ca207348),
(0x7dcd06e95d37de494d9b3e4393672f41dd5643adc8e88459bc0451843805631d,0x10a615ebc4c106af96e14fca114c9f7022a9cfb30afc98508bd52433d8f93cb5,0xf7ae4321120b71034f0243783470fa44f47275d3123ab066af50869e7799285),
(0x2103ff7bf002103ff7bf002103ff7bf002103ff96bde7cde53791d2e2ade47ab7b6af26dba7d,0x1fb446af8950d45ce5bf987e78260c84942c0cad572d715838508a3c867431cd4c9348d43da3,0x137cd3e2111d74f54191982ad7a20c624b0a3abf6303e485d0607f378e8ded2ced7e1d9e32a4),
(0x200000000000000000000000000000000000000000000000000000000000000000000002c9f3865,0x906449e4cd03d0b13be822125d20b8dc3eb5175299d40c23bf21fcc124462dcf147d6f0c9f3eba,0xb59688490ee4b9323f111df2ca3836e38412b997d68988732308f31faf0fa50b6a49fbd2d2f764),
(0x4e94e699a8845b51e3c12a1ae3346ac87603f69fc558f21f31,0x0,0x0),
(0x2c67b9f4087d8416acfef598c66119c0409ac2f14da63df205852cf5,0x64c849537320a46259f6be40c8a54ca49a810d524953a64fe5ea277,0x25a429320a3b3165ff7205c148567894b2654e248c63a2be5f0a70f1),
(0x59cf79f433fbfbdaecbb59319199fc7cc7200d771b4f176dbb5ec45945ad,0x5306071d3c9301fb995b653dec269b79ce274e18fec7dba157153c0e619d,0x1b59ccedc27d382661e83c426b22031f0296a4979c59f89c5c004415a80d),
(0x14e1f8d7228a65b562ef16cb9d4442ddc7bf2c76e343788dc86f85685ff1dcbc840824935,0xa2cf210c92884b7e1a08bd94b80f958eb83664c217fd582c0ff90c9b43d6c809b27aeb04,0xef6e66375d6f1675e6ab121b1ed5ea5246df7f0e3456c4531531ca95a19b1b20b5adb397),
(0x40000000000000000000000000000000000000000000000000000000000000000000002ce33885,0xbe0c2237b7d29eb1e9046905525f44b1f1d78be41b3820c482eb539e54378bc86bb870cb937f9,0x383267b96ec4becdfbb451c9a570085afe28e8a31fe09c85071ce9a5620b7c748c7b6e8af3689a),
(0x1833ddf728104da03ae6facb6a59a24279289feca6e7885fd,0x0,0x0),
(0xf4898d5f85bb39503d226357e14701b9162ce11b793b49909b91,0x68d7ca55fe2d13380bca8f549983228678f6e353886cf3335802,0xa035d5bbe73df61c7f3156d93a279c7021d27a8ab75bc3d99f6c),
(0x40000000000000000000000000000000000000000000002e49e15b,0x278893896944ee740c2376854860b671bb3f4cf7b1994c1144580f,0x20b62f426bb4f2ddc70108c78e880746a8add50d4abc004d72e41e),
(0x71c71c71c71c71c71c71c71c789ff202d828ec50f2e9f53c9,0x0,0x0),
(0x40000000000000000000000000000000000000000002e8313f9,0x2842ed03581699bc43e906adaf9ce78007f6e039831820fbb95,0x1ba2fdb3ae30d2ffad92d11a24b59854be34a51270582cf727e),
(0x41da6a2eb119272a52aa93691c7fadae5d9099a974e9,0x0,0x0),
(0x40000000000000000000000000000000000000000002ea7461b,0x1d4f8eb88dab781e623fde29c3c5ffe93c6cee67983a5a1b8b8,0x1374e3fccd254eed0f0d177060fb25d6be590f251f2691ac9a4),
(0x546733809d69290e662a9eeb982b5775e6093a3e1b17970da1,0x0,0x0),
(0x4688fe9a4b8c11bf78813e2f026dff5b8bfd628d861a313764c13,0x0,0x2b3c2b9efb29a481b344d1f0032bcd494dbe94ff655618a79a3bd),
(0x1724f38aa0c9f5d2d38a68676cce794bfb92a64c6b0c15569e92395,0x0,0x7f7c8372d704bb414eb5a8c7e3d5bbc59983c8c1898c03ba9d0be7),
(0x98fd5ded94281022dd5cb12ec7cd8d57c19b51ad7609ede5aa4527e50f2ab2d,0x4b594e4b8100de9acb5aaa572cbbdae0ed6006b240402158ea33879bad03e5a,0x726e43451b03c0bf68c330c8f321a443cb2398526f8ced47a2280daa74ebd9c),
(0x5bb34c07bfd903de31beb29d65b295ce819733b80ad12dbf995d8c283463b8240f5ed6d,0x1a0215dbb356fd44fc1c3c0feb157c7a83ed5fc2d6010a53d10cd5735c21bc24e3d2ecf,0x12c1eeeaf7f87f7cd70286dae851339f9625b67ed478d48eac4218f8a9391f396d4f39),
(0x5875b1f3e9bd648f3394a9657dbe8a2b395ad483fa095c470175d6533e64f02c7ce12013e11,0x308e213cb8c99a3538716c30b40c4abb2e2028a9616f721f4cb96882475820cf681719f5405,0x4dba3ea0ebee7dfb3fba7d9ad6e374c6d4fa9a6ca48f7eb55a25cc23d5a50c4f95e341af81f),
(0x1146fcc1a3a6fda3f8130915d28f36fc7133bd9980cc6a0a8fb63862ba2a984c81fc95788fbb9,0x5b009c5637a6ec3afaa6bb49179f0373909e1dbce1f4ff25ca564a8ae57a9f1cb11677eb7dd1,0x3999b6334ae4de91f179bedcfc567487b1304dd9530896c57bb34743988b02af351f565aa5b5),
(0x2d26828608ab64d57f49bebe074042b1b3d43676e4d3dbe06252bddc151122021682f9850c8c12b,0xd6083db210f5d26cde241a6e5ed4141c4199bb6314a5ef500efc848645f89cdb49a8e822730025,0x1f458a0986fc4e86bd01f6ce8592ca129829afc64869b5ac3e3829defdcd67962acf7c8d171488d),
(0x1837b2fa52e838256d926931227114913a3fd7e32297ec10efa17bc2ae86096f08996ac25834890fc5e2952fe7,0x14b4d4f7cdbfa2460077780acebe4ed356041475c0475976c5c0cb1bf90ca88733690ea7347755809d1b89b00a,0x76d39ac156b792ba1a7a46869081281b7ed01e5b196be74804fa6fef1a8f72745844469c8e8adad36a422f491),
(0x15919b66f1d6d201559665afc2acb65157e0dc464acf4db1f317e4c91e1f4c4aca4deac9a3bf69fe8f19b5c6f02f,0x0,0x7bf04b4975959b5023e99a85eda47bd68c6aaf27d7fc8db043177b5c358eabc24f4d975441635e97fda48febc8f),
(0x4e8c400763fad5f93982ee161caa3bb81afdbd0715d1391894320fd5a547eb6355513c0ea77fb0192a90b9c98158c36e09,0x2a0eda55bb9cd37c9458c4f59a359881ffaa741c042e1ded5650926fc90e8252804749fc3e07300ce7edb716e92cfc8598,0x2a0a3366b03ca77e1dea91281e6af2b4e7440cc63becee7ff6a21625bd64bbfe73c95b2583b7ccee3c0db7ecac5b2c0da4),
(0x67181409b33938d71b7bd87d059f6e61a36d08194ca29af03f6a050a597c90bf82f6eccaf01bbfd557c273f88c2b5bb9e79,0x0,0x60970b27cd32aa8e36077937142c92455a5e876991881c99f56ec9f83f8ed6c360c1c4b1f92f017cf1591f522fd8299111b),
(0x39fd8b4574d02ff8ff75a9c65329ae16ebed548e3b1b772723e7a5a346b76539ceb316a1b676dfdecb93c578b73ba5bd43d19,0x1a31d9dc132185dfd741b83f7f43210619496c792df670eeb8470ec5c0fc6b4d6f0feb74fdd688453567c1d5bbbb60e18a4e4,0x127db0416e36850ca478fd54b1957cae991dccb8b36d4888e9430c4b7b3ec1a33a15c47daef58f2f7fcc18761a9e719d01cc),
(0x638a05b0596a71f80419ceb9b64cf36067571b8ee28d4ae076f6b87537f9f4850e36b5b698021391e0ac82ad1a57da33ed271bc9a4be9,0xcddce0240687a0d82e80bf4aadd6e5a165ea390933f7d837103bc6dcc05503aff660e781332eb8f19830eb256127d4cd475648f49b6f,0x6698dabf695b4dd14db5a9348adf73b464191b28eee0f2699213f3f0dc68788d624022d3b6a9c75f171ca808c8e79fd3e9ba6db79600),
(0x22dc67708c3cc5d4a0adaad4adeed0af78093394896b84647f61f5c78212583ff33c312952735639f1fee74b1aa6cd64c9b6d483cda15d8f31,0x1c83891bcb3cea67e2cd1b4a8789c4c827aa2eabb740eae850ebfa05521bddd8b8c704a7fb90278ec93cda329605709d318c541dc85c5418d7,0xa9b3bfce0d65f318a256bbea1c807f84942ab9c88e38f79a923e882fefa458b8998624895af1b3a95ab0e4f203e00a72529b762eda87770d8),
(0xcf0ee2d1b8ef113b78d1bbfb256b0fcf23fd047017cb83f1c0468835910f26c47b437b63354813b027b3039d722fbab13db2166896ebac82a122c1fbf9,0x97990b59ab3c6734ff8615743ec64a5ff63cfc0e60c5b26ac4531e74ce41c411336d98bbd11431254bf4204872ee0820bc4e26af8bcaed10f40da07946,0x6f901df7910ffa0ecf850f851a1976423ff3de0ab76992916a4bc198f91ccbb21b4fdb6b730b05abef05f689dc8299c98730d40cbfa1c2db5b342ff769),
(0x1fbfdc3e72c93d680ab83be7669eea20b5f9a653a9fafc36c6138229ead9f8eb5122df920cb31e16dcfc7f16a56343aaef9256afe535e987d6171ee81079856d2d,0x1e9183cc3eb58d6860fa749dd8585ae3a39f29437e8b5b6540bf569b52682dbe8bab12ad77c3cbdb10938bfa1b2c1bb7a29c76bfe5edd1b3468b0af7e5f7e8a9eb,0x48bb1f12145331c2670bc7586754ab87d6c734f071137160779fa14b7f29790b316839d05b32a25c3277d4dbcf714e2b2c81657503b35cc3f5522648d2671240d),
(0x13d7e9a707bdc66106b32570a023525471bc07f44a3cdda23bcc315a32c83b93140937d3b1e3cdb9809b354ba7400ebbf5cd1e9dd61d999ef093aac739d4dd0a71d,0x12d5f580958119d503c34ea08f0e5ca400273c3c1ce16b8ae175ffce0e4489bbaf1cff2f9140d3737362931a4476ed8d31ff2c26da3fdc5f44ff6a669317f662d37,0x911e8c81a5afcf194d4703356318aa838e1a681f276c67aa27ccf52a770ba7654483fd80a258ca39bea155bc44f5cbe45b2cc03b245c531d8d48d4792bf710d796),
(0x1db00690e494ebcb290605037f94d82c56284fe67b110f95b7767dd5f1f991210b067445d4476471d3328ba8c06c5b76c112ca0133211f56541401285e151d231dfc3,0x4b78303d40ffb31958419719f44432ca03c0d24e01ec41b33980ecce37086977618bb21bce0b9dd7bd42e1acaeeeec8f5e536aa55d2d826cf7768eb0415546ff0e71,0x13abed507ab0c4f02a743051067b33449fa957f921c2a7556b623986ae93181a0b256908062ae92f8cfcea1da6a6321a9a7db471f48d392788e8118f5e78757157dd1),
(0x2c8809d956df61b0bd8907853f5f4442813c77d9b89997609331bcc0eaf659b1908772d92fad756775d858dff13fa6be1673583c2a3c7ff13fd167fd4a5fd8bc3cd67f9,0xf29203f7b166c21aea16ac0db3dfe8428d8b4562eb0505cc194e660041bf0846d796fd8b8184551e3c50149f0490953247a4b1a785676cbd33686c2d854e33de1f4ccc,0x12ca0eb094d80dacd7fdf1cd5815ac6b63a6f4a8b324bb4a6ad48da9f01409c16840a41a667de32dcbcb7aa9fe3ecf9ee424e8b30fac3bba3884632a1648ad90c3c97a),
(0x3bb56734a9bb03bc3a21fb5569387c462bc853b2acc3f0383d5c7055ab0acfc35509a90a5671b69ab648e0e24ae56015552fad267c9a12ffe3cc38197c196bc6d635902631,0xdb31b006f5b75c449f8c48cc56d7430945fc3ef16f07d2da520023c39a4f1041dd9950e37ec0abbb9c8c7fbc567a8bc4c90d9b3ba52157d5321faef2931c79b0041841b78,0x3b7680076c67e9dccc0429e546f2836eb6df3051bfef284b1f03c05001b3e8a463f21d443a3dce2e7083031234eae1bcd3baf2cf91e7226246db14c93958d224c02616bb1c),
(0x11e92002cdfc6f0b57cc4a99927cd8dd741b4d6b92ac635645f5c1a2dc11e5f6b65f169b54d6060b287727f6c6d99a0f2dbea5d2773de633f8fd15c68715628bb767270abaaa6f6d5,0x111adbd2f96c54cb385f7ecc8dec9bd207f23d6947a5e03880527a3be0df1899e22fbe6e7509197432e9d30fce5a2bc98b5b9ed793a8636313afa05c7c5597651220d6501f56df6a,0x991c81d876b788388f5d1f755b91ce1f7a785c5ab563aa144df29f55d7fc51b94c5fc0e050cbfd0ca73d8732bb3da7f22743ba67f21572058c1f2ea3b6fdd3f2bd2e2e5a5a3332d),
(0x6575cb05e33e6c4b116b94d7d4829bbefd2869a1d0efeaf9486f18d8c106a3e28338c7e00c02bf46a2dd3d82f0458ac3e4898ec652891c8dbc3e98e51060d425b8b25b15c1bf3218ffd9,0x0,0x597f8a3de7a9baa72d484cc77d017726b3c53baaef7268d7e173d492b95e9208b2a21634dfe505592f6d9223810077ae458d4b071abbfe7c0b2bd1f0741cc1a0961c9a651ab504667019),
(0x3c2530fb58d993be31fa793e50a9fde275c5c8fefd7e4c67ec81dc48ffd9976f29994f71aecf587f66d9a23bcbf7493505ffe4c9ba83737f06f0001c3389b56145b0a5bd334b5f3bfedc6ede181ebf129,0x37b93fa35d7b22fc307332fda9bfd7326e8c39471b5d73b0b914ba8bd955d35006221b94919ef9d40e18154152d27c2b7c9e73d82e81419f5f98b009b8fc29cb10834bab8bff03990f907cc8605ee8ff8,0x171e221596bdff185659176865b4f86e205d32dc6f8f72af920dd38d6b0edfd1e12ce922b5b072e8a7135e38df9175deef851713096779ed7f8bf873543e1310a00a1629136ba27ccd42443c7e9689a43),
(0x220207721e7d0649cac2600dfc1c1e4dcc1795662dd529b3c2fa6d4e46aa48601ac56fab8797bd4a08b5ec7f7fec103765fb555fef55c5b7e81b4e0ba4f05c47c1de32be90cb8933569956618183b7c8ef6d,0x0,0x140b54b428eb0b0916a5a79fafaa17e2cf81a3b645bb8b0b6b97314df98961cadd7c9a3c45f84fa0804b23e97dbdd72c0963bc97befc129348228819c4f21678fd7484e75a05d93192713fef10f7ec4b9936),
(0x7b2558f63c66b9c53535d9d2a3e9d1bbb60965fcfff6e201ef08d1ce71e29c1400f0ef5e1ffe766f158760bacf1df8f0b1e1c9d8e46a9f03903eb6629083a76037879dd57c5b0df257228d9dc308cb8a1b11bfd,0x480cd7820ddac68a3e068fe76d393db4042121c2ea12872e05af8e86c37eb4889dece190ec1ee97c07b57604485150f4f8d3b21b015d837b921bcaf904debe536671ab590ab89d6429894c12d55e355f12e2683,0x1fe2c11ad30e3ed15dc594025e532ec5277f3a7d04b2f33b04175a56ab7e045c58ac75be48b665ee5843555ef02099c03df29aafe15576c9326726936c53f34a856c78bf79b5a522a5ddde76cad61fde9f23faf),
(0x8bbaf5a57081cca4bb69ffbeb475a701f36639a026127f5e8ef0a3fac5ae72ab0c282ea93abe3e3c63dd30013a848bd92cc3bf74ec949a2e947235aac588bb87006e10e351fbbfb28201a195cfc55cd81ed90fc2be988d,0x14a834670e375a4d326dcf8de223cacb2cf0c83db76d215c1b83960784347bb72735cd99b16ec85600e17e8a8aa7c8e19e895e82a595a4edb378ff312ecbcf30a108507db5b8a158d61012f31bd7a5547814fb34549702,0x7632666ba3e07e1668878a2bbdbc3ce25b7a5f8da255f6801268edaa5f3295da773ee50fce2268c67dd71e1b89922d81f30c583b78c3501a5ceb8071cb449f633c7eaca73de2ee3b5c6d0962c69e1d0768d76c4cd1e13c),
(0x2baa6cc3b3288ff37a911feb9864c4309c0ff2020be5c7cd8cab333e5dc683d573cc8e94e25b7372df351f014b4ecd5e5a99497e864f1d3d88f906bde82cbbd529f80aa5345250050342bb49f6bd478030ca2dc331a0cfb,0x28cd27edf2b37f943185f66df6ab1c38623e561a197140810f93133c7c7f630ac39a646d3ffef0a58dddc6923b5c9fcebf84eb3ad09fcfb94cccee167dabdac490a5cfd26aa73eab54e4059711a7d3143a56b2be9e6c10a,0x2b7ff8339d265e21b28843dad53c05c0177d5ee647209d6ea7410402a849e3c95c38b58cd13e133eaec04b3b7badb83ac8331ce577e3f4e0ff58a5997680906d233a3f3ab7e3b8f21a03a5ecc23b4ea76843ebabf28e5e0),
(0x84f6170af4a2d128bc6478af17f7eab7b1e688eae51e13e4fc80308676b5251223ecd1f766a13965ef1c7b17df05d34ef2dceb4c576de9ec60abfb46a1c026b26213f600e043af1a4cecf1aac5621a4cda974b3c4c7970898640d,0x81f60ae4eafe893ebcdaa3f04d70e579353772978329fda6919d7080eb2b9ea1b659b99f3aaffbe95377a9ad86232a8272dcc8399c575d813cacf9b125a32e7ddc9bd2dca4d0ae8011b4b5705f01a5adcf79be1e7962d741d1907,0x12ddb20ad62e85967b0036d1bea59b619a89340d1be81e88a88d94bbea1ce30281227f208f946531ad89972e3da1436155029a215f0f2fa890a8535c7f9edc78218dab57608520925e0a370e984152ef2ebbcde9e57b446b66bad),
(0x2adba848282c63bb1093518907319716bc1ec43a45e1d4fded54f84866e84890569d6aa0190f60626bab828090df725ae63303a1e224fbcc25fabc953322881e448d21d8c275fa745db993db8660aefd64a985c072be38cbca5e2fa5e9a95,0x19fcb4117a2cb7ff0a3101a9f5ca666e7c0cb1cf12ed88a9e08df7aacfa15c7118a81ce8f28f9f6cc483ac5c535b010c0598e8af7543a9a8098c32cd4b4a5bd61e4a8593edd4997ed7261ec92117b6500d1914dc180bc148ba540c1857ca,0x121d5a2057d21cf7fe17ffa1584a621109b297d35a09374812fb96e7f21a125f26c8d1a7f9398634cfe1760a810f8f9dd5f8743774ee39eb56e82425a4d94a3977ee29f27e2cb8e6d7d3b8a33194f443af393d06a48900fd1c8b57bae4f3d),
(0xa2e0c8fae282c8f82314984bd602a720bd398b0eaf85aebd1f7b0ed05b50772be2e8df29e3113af7e321236c8c1089400f05e9d3ee76bbc1311a6c2ecca1d1b0599de8d8b231e4397b48f55622a94c8e2c9c0403e2009f551b583c7c329346e4081361,0x29133f42de156f91d055e1b007cc3466ca19dc4bc78e2d951633b911d070a3a4a08ea81374d4fc6f002b46e68acbf9af3a5729ac7f76bf68bbcf6c8adddbec57785d62e3b28e65960f1e45883fef29faf9fb8f7a7a146ff62d1629e66fae007a26fe5,0x548eadc605160de1e52bbe9b89cb7d7ade0b4b69d85bf28ed9efae8b338ff9b30398da1c4ba8b08f16655bd6ff9a106f9830725b5acba133bdae02c0dc46505a8c79459ee33c0fd12f61954be27ba2c906716b7b7096442a8d6e1a89194d38dbaff37e),
(0x383abf2e198eb3b266b752000d30903395c733a528c0f3e616f44eea16c8203610f091dba13d40a617e37e8f4efe0cebd2f7b0527588f1a7171305b1afd1f235fadb1f95b94fea9d44710a5788a920e3f390e91e91a813c3c904ea4cfaa11a5d5bb85572de3,0x119bfd145036c1dc6ff322c829917ea7a9ae669e99a8173ee7f8aa10fd175ab396d9ad66e6499927f9832fdf08275081648209d3f62f012c7b9941f5713eb43027d7d7d4eef7914db9973ac91ab152c65c6d5a96abc0272419d262bf12d758c9d95e514b78b,0x12c87f236d5e0250d7d45a49d56af14eb122ffe37c282384ad8856b26b3efe8b386a9dfcf972eb8b1df47f3652726f48e1597c13381b13e9384d5fd6b422ec95cbc70a8ce84ab33334c22e6d828a1b0f0d2ca5800a82e99dd3094dfc787ab8fbe2e778787a3),
(0x2a9711af47b64a08671c577f675d86021d8100c4777035a0b9a80a3f7f3353235998ca374d16da3e0a01352be598adcb154450fc22a1d961129340fe271d3bd7539fadf0d6ccef3d6df42688eca97c3fb28b121ff582e29fe79691fd2ab1a62170ac5f3588700397,0x227f0583619451f78a61c1b103aa3413f67e88a02b372e21c3eaf27770197337e8f239e0d7fc3806b0125315654474c3fe8272848fabfa277cebf19edbbd9988a3f89a82c5993f0c14ccb51f3274a3a1f62cf0bf901817de347042ea2d13e2447ea753261fc7a189,0x126a589dece68062ac94c13a53c088addb1a2f2d3e077f49b8e39ba32032f6824fa546cb8352c1c4cd7ca5f3d20d5ec34d87f3c5e46392ff16b8c81d6f823240f362016cc438d8a93dc1455f8a840eff6193a97f74ffd56e805a1eeec1a48e22fe6a769b342f30de),
(0x1009d39318aad875d3f515551ff630db1d87129ec728e6cac1b12af63e0724d7684738230a1e26d2802e3713b35d53c74719c598e059ba3b06e581795fe929a63636746f25d448b0968176779c6030f9103a5b4e2f21a2442289584b9f587ccc20401ac728246d1576f84047b6915c0b5,0x498361435e6d4b9d9c9cc9f009f54b9cd88daa4f4435ff6777cde0617ff59f6265b73fb00ddf31bafa061752a86059f8f26a034f49b05740ea552a4b2fe23286604489ee578c4288be1b55802a3ed5d2b099ba19e4a28d5d10b2dc114d664c375198b047efbf485106febcf26c1edc14,0xf0064992626f0429aa6f3c21c2fa79c3fda13fd20cb7de640233b3f532f9dc7f6c58bff8dc06a34b33ec86b4ca21810de9bf6add15eaa6146efffba0aaf1c8c06d55452135370f1ee6468097d3ad41d7e9382d45683bd5f0fafc8aedf83b73583e24c006b3d05f8b84fd86fd6bbd02a4),
(0x20650bf0901ef89538d433ba8082db865850fd4574a4e0ff525cb2c896237fc28f8ee7f2ef890abd0013c9915040a31ff56df7335c4386ba6a1177b43099ea04231ff75b7fec9ae4bdcee721a0d33368b6ccc44b44f2acb53ed849a7161ed240bdc74dfc2b6ab80534d630b547c98faeac0f79f7,0xc51a31a4b7592167c75ca20b1a029444131161054b9336319b43b186fed35fa4bcee68640faa429af1ac78eacb4c24c66335deffc77b3556ebaad391fa9cd0f7335868104b9e23c1bcbe57dbf0eb336a77dd5ec2d18f94547aa576606433c21f2126aab654fab13f8cf9653678aa4bdb8465617,0x1796a51eaf003d9cc878c653e819a94b8b84bb4be4f39dd718f4468d746ad8f801ee15cf2a7db8e5ec6c6c6a97259ee881b6289c2014cdbe25eb2eb7ad1ea9deb21882bda130b9f575d71d3e35c8e6978b78ad0ef18217f492f2724cef57167ab80829ae4a0e3d10ec9687f25d222fc05cf91e97),
(0x1808f6857b2ef18d47509d93ec7d6eb7cf6e3164a866bd65211bb1bfe7b86d383266ee3ee0198e6f0992de5c03e1e0037bf64741cbd12401b6a6af04454af500bf8ae030fa33d5b6bf241882f2c8a802d3997dcb2bcbc60f476b9143e37b9161799f974969e99addfc11e9f0b234ae314cd55b174ccc7,0xf3fe409fd3956de6ee1beb4bae6b47e149497eb1a0879dc81dd9bcef9fa5f867bc977b654418f403ff6aaa664f576743c6a912cc6781f433c6ce5a8b8e1e4a5b1513d77739f5a91361b90fdce751829968eb1505ed041e795399af5008aa394b4cddc1bdfaebd394b3724f75cd1d6b117ae7dfe2bf68,0x17f0628c5b8040f1f523b9fd293c72396306dc0ad7cf15b7c6d47b625f3fa5b1cee42cacc4574e478e7e7fb854e560e40232c47dd50c1d41ddcd1c2c00da5f227e2000cafcfda993fedb2ee57458cf14700a6c19dc7043be3df0d13eca13ab77d41c1633e4f908f7dd4632300e133d0e1c84cbdae8d54),
(0x1605b660adae333302a7cd61d95fadc24aff6721ca8ca2e8f925f00d65c0eb92cdae6fab7c356a919d35a1dd2f4ea5d13144d7aa394fd08dd1eb19bc2721e3758079be29ea65e3227e76382a63949446bc9ad6bdd46ce314aa4f62e01677fc7aa9d76eb6e1c0415b8e80ccada3f75c0eaff017369218aef7,0x2d2fa6e0451df78f55f006efa5bcb3562ae39ae424f7444d88719fd84d04b7fc561d25b4e0e01edc49eff8653012e568ccc88ce116c23e2819753e18dab1390d15fd248e6f58d6d9339a44bff6b0966a4d5c1871e4d772d6c17156ad5674e9908fa5820c09ecfc07170d2563820de8b96d4d96a0c36897d,0x254cfd9ad600acf06776f9ed0a40371838d05e341f9601725fd3b5ec5bf6ef9e4213793cac3c2bf04e0ea3d6fe523af6c11d144e68d7a4cf8fe543dd4547f6f7deabe627832193d6999e9633d0f561874646827abbd01fc25a0b9ba2c7865779203050826419bcc907ad26293f69ba9d0e2ff4a6672593b),
(0x5d98471ae2245998cb4928dfdbd6a279bebd764f9cd5b45e22e13c38f073e92fea255a98cfe304eadc23efec090e40b9116494937393365abc272d5fa1dd2a6003bd4941b29531203c3a84e844cea44a522681ad4b53336b76dc161ec4f19e0ffb44f715c8bc4e66544630427a4ea6ffd11007ea88e83d84861,0x506499ac5d74b1b72aa5c72c6e2e16935daecd8b77b619241c954c86d5c0f5a3541d0f7bce28217b817805e4c97bf6e33a95d644d292696536d0f597603c7796a06c8af712367276856a3668bda595238637be01006ac23cd6f85969a3da6d420fa6d0d8f6d4c22e568e9b1346ea50a232418a64e45c4ac1096,0x2025260d7ae610285a6ceecf3e6a2bf15a819c83f9a488cfbe092e79e1d4fa5be344b37e856fd5b375bf8b122ee996e9a7ae9a976542c193f558c10c1f1b23f5dc9b6ae34bf3d022c55eeb07e9418335fea3eba71a1e351be4d90e0a8807dbdb52c3780a8092b28d16bc6a464076fcc5d345d938a4d8338401d),
(0x21a2b98da9451032e90e4ab073012263c08c16849c5cccd1d488f1a47669a7cd38256c8eeab595c4671cea38d3411f4282402564fd88e7889b9e144e5e4f8c8f784439d22e15dcedc3961be5a47252155109833a329133ed936e7e93fa66e8aa0cb600fde4acbc96d6f4f097dc312271abd54aa0d0ab38e917fb3,0x10bc66fe759176e2c2c390a1ce2076e858fbfdd0fcc354f3d5368d17a989200ef851479808f1e72d7ea73d912a7ff6f90f7c219a987f5aec87bc244a17babf203c2e717d91ebffbbdf5b2376a071e46dac53a3af1320ee11320f841d91588f2408579e65207f51ab647d1272242c655b546c151f6e8ca4542cc4c,0x2813f1a947e2e270d7f5ff1503dbc8ef246c587ea2959aa5db0008e6fb248ba4e9e6220981c0d1920a68aee344fda7c4da0c1e1c11460f49ca3672dd3ca6f6ae1dbbd180779d8bc52cac3da51e73e7eaac378a51e696969e1944868ffe6fae6e5d741621325948f66d99c2c4c7e6c1b36d38a146bc50f6c4b86c),
(0xc9d05951f79e61317655c022b206ce568348871baa2ccceafb35a9dac679eecf50e08b598041829a6aad7d54f386bb8f0d80e05df1356d33a5b479d635cba3a32aedc00aad3fe084b14036dbd27b5ecdb46ad3d1b58696b9985da1b05c57ed2826e453efcd5dedc86d2581f5d9cdffa0febcac520323deb016115,0x3a16d675deba15a5f45811fd589e801fc84a1de36ccd74b0c4fc1377e1968a48a973c8c1a63f889cfbc7f3a91ce5406a9b60fdf6c95ab55bd313e253f5ef47a37a29bddc9befe17afa212acd0133d43392558aca6aa37d7d16add040ea663100e1c34ab603bbad76f87e1a5f3fffc52e482380890d45c51d1c61e,0xb9e701d80ea6eda7693f83c13cd46f203768ffc41b7e60f750b4ec40b9a9f046265087e4490d980c1ad25023a1896a6934f8da6cbe7bb9282cb86d07c8770cb24d5cdcca3e3eb904079a2d03c7cc3d7816c9855117824c99afb6894c69225465eb947ebe984ceda5bda39289b104a87de569f68ccdcc58fc41f31),
(0x614f661175d56dfd497ef8d4bab7281dd6ed48a566ddfa0e8d80b0166d136b16168f4530f7c7966954d0071ea62c470fca12d42f4bfe32d79736357f399173d1756376850ffcae877719c8146003524325fd1b8f2d0922ab0d39f26efbc257aeed8b836ff7b4b5ed05f3fdb3e6955f9a4a11c99e3cf7e20d1594d047,0xa14c50da9b720aa0b7696d9cb0b0bdb6813e19d0e171005320ae4ee8e826e47eb102ea5e7481d544776a465551570f4acdc2558435aee71b6628933d75603ca9b494f10215e80e9752ea9660b346712786b734a0d668b64571012dd5525e4b2ee1c853f67c4f69794d94884b44b65b0807c6701f9517cf7d32b6efa,0x29b334f780377a8f50dc43b0a3d28eaacca630debfc063833c75bb5f1765caaddd3a27e9d21c67298d9f5933db70024ed5fe0eaed186af28cab7fc728e03b78663bc940c93f717f4030612402c518f699dc717ae9bcc7bb9dd3f29739ecd60d291cb30bf755b9043ca306d1f3bf6c65c7f6e3415d55e5f761e28970d),
(0x29d3652850f84d93aa3d28d28a657da88c5b52f5a4c5f8accd8ad01f919fc4caf950124ebf3e1bbab3bdde9168cf5fc6adbc460eb8bf2949197cc3303825d062838022a14d84de11b22338b0ab0e1fb924f0d3e7c623c604d45b583fea874a1681d8d46aaac5f2f2741bb2d70ff854281b8afb4dbc3e0fbfd3a1130891c21,0x23416ea41ee389b39639432b2b85ef33fa671042dcf821ca0cd036037c7628a6ead2b67c0d17a6de9e411c396ac1e0ef1d3dd62b8e1da3b530d5f6b1f0eb66942f60bc5820718da3b69de2b89d721b216c83c59e8055fb59e86e90a695d4f01aced2b03697615da1804b50f11a7941a6f31361ce5a5e29efaae121d962c2b,0x40052edf845956b06a8de5f30fccb61e5298d2120817324011ed34eec279a29c1983d1a55dff5ebbd746d28cc7ff54f3f96ca56eda08bc88b98a67c2096504271ff4274fb79dd1af362ff18335999c557a6c30c8cad715e12a52825ded4dd8c8ebd490ae5a7e1c8e21804c4dec7c4656aea7c91a521d10c1a88af546f399),
(0x32d9d1b7ee4305a6f364c7b9ca80e870131686a204722d77ad0bd04ca576af8c6a706ca60babb54bf2c72a90269e40f80758ca67a575eee46eb3ea39477f5f33bbd4674a95e2d7ccdb46640661b0828b85dcf5aa7ad771212ac0713ded6272fb80882fb57f8732310167bdf150b2c42fbb500c5c1a524574193412d6a47dfdfaa1,0xbcf100eeeab128345ddb3ceb5ba615b5a35d3ecd7ac239e03f1de4fe95416a04194dadb08df40d2de63f399189458d4704a59c87dd8cee5e67c467d71601a34657899bb35c0c930015b2149c2d2f3a0091fd5663f50c8fa70c31ac9c40da3ee1e6a93572e055fa960df84d50872bea13668ac174b83f1f793398932004b52bb0c,0x4525408b740554cf2e031b8a9cf052f3b7ff6e5ac57545a056d3fab79bc894c1014b10c6597916b1e7a97926f2ff05d4112c7eba21dfcdcb810b917efae97ff0329b0c3922ad70187b6aae1cc126912532a61bd521650fc49d7f968394696e457e9965d34031e1bb2cb00b3c790ae4d57ad4189bbd791df69b0abc75329f220f1),
(0x12328b9e9ef2e318652c1b3843d4ada7134ed39789ae7e43b4fc4bc2b4b5aeef40a2215e1af4437e470a562e3b69ea23d7806c28a15a7548067ab0c412dcef6b649e4b2f0455bef81b2ec5fc258c7e04a7cc6e55e42315e9392def7fc0c4f8f8212c3b6f593248864fca70e9a6c5d7f0c62c52b878fb00f586eb4bf730b4d5b5b7a9009b8651,0xb196d1a2c5513df73f0de4b871bf38bb9dc5dbc7ebde32a0d1cba8607adc07315909a2b9e95ac507f85106b860372367105eae82a904140763c72cf07e33a1f536d6bb45c59d8af78f83d9b5aaa7ac761b44e55a4f8491a78b1efde0091b140548c746feed46c9a1b587b074ca47f4091c9fd20b5eb0f87cc252575611070a15a05fffc907e,0x114f590d2aed3e662d55e970d2a05849645ad34ae590491a1cdf08294c5347fe42653955914851018d9b3d50c58b6b7aefd26dc7a93cf4b85b53a7515d2582500799d1b49be31bed140db377d1354ed84ddbb8fc7a2c6747accbdb05b6cbc86e4c00c5631cfb9a9aa5ba4339fed5f08eab865f69c8dc5cdc3c867a2f9d1bb10903d900cc7d6b),
(0x1737292fdc6b971fd4e4b2a58aa2bfad851da4e0e59f07927742622cae192d116af38574f4e9db86f6829abf257b7104bdd7a4f0f935d2f8419d6a429d1df513fd163304c0844cac694495f40a0d9acd7a9797600fccc09dd737e3c7737529e8fa8dbcd1ab7abc2f901240bb540ca2516896f651beb55283b41f34bd047ace257e73f68b95f710022d46135,0x11e06adfd647b6648165c63b87377a79f75338a3c7115814c2f03ff9eeb28bf74192b19658db40443005c719fc52c2a9878ef5fbdeb4b80dd55f55cd2a1181e33b70ad6ec68d67a61eab5f5ff2052fb50312add163c222a5f3bdab9f8d09db8b7be77d3597b207fb402e697723fc4eaf5c3496362b27732d12328bd2a25bd292d1356ecd041bb9353e25686,0x9ebe2728a3504052d7d84ec3d61ef1b8315647bff8f5cae9685ab5f5e22a2d3feb6a0baf47e7b3735afc300f2b9d6164ec656f65faf739ff31a08a8702706f9fa99935515df43d75fe8105fd061ace4809199b019b3ea0add95e5cb8ed5f939f8913b46e77100876f595b66ef5b818f43f70a9aecc2bf0a57cfda37e3c2c9379c4a72cc86a820e528b68df),
(0x73146f2a3fa15420ca51a98e9838c02724dbf24ed23d5089092c10a77b02cc675729248cc20b3d3403f5691584cce73c810df49e8357cec89d414fbc34d57fdc158f0ae68e4fe4460e9c9b197fb25df64a96359f8ca90628809bbf21d1dc76eb10aaa994d9a82b15fef76944a76719e48887bdc0cd05dc66e11ea36d8c990b7000d7116ea41449301f401bc67,0x20fe584b955237a3c1923c9edd72aeb93e8e8db710b75db10044a3adc54fe423b7124622b16eb65ffa2ead9cbed333a8144a5cf428dfbc3f9701e64794d893e18b804424a2fb8e1808fff5983765e2fc432c15c19d5fd47c8a636f26f98ef21bcd1705d3764cf073f3285d283d275f69227c3aa1d668ca76a63c992e1bbfe698b1981a1ce4bcafd11ec7362d,0x5a32282a0cc52dbf6aaf5daa2c24be1774a81f18fc89c13a05c678e37979c13a673351c92577045c71aafadf449b9b1ad932a1dfdcd8137ecc43fe246819099d1eaa6589f80489e3c5364b28ce643c7f3769a303511060cc37f4779d1715b3dd61f99ef1ebae904a807353e178d2a70008e8bd64635e61e3a994e6d54fac8ffd2006df1ba88f5d1b3c4afda0c),
(0x1672cc6f4dc9885925774e0340d191fba2c0a7944022d5e5bb3a087fab8edbbf68909691351a11405585af2fa297b85b5d6ca8e7abbef0e6422ced7dc68e65a0fe7497305962b54ea04912be29b841aaba57a2cfa7c2925d34ca67470d47295c7c95dcd0ddb0816f19401a60fc331f8aa5d02eef8e0bc1d4e9c78cab1527a724327ed3107b6a867de1181d622b95,0xc1fa4c618c694205052ff20b85010902405e1f873e3a3d99db8326e20dc8bc924d1c64670f26e0abf5f795084a337f21b2f25ab36e161e967629e11edb2dd8def34985e481f3b625209a08e39213bce4e6421189ca7821a7b408edb496fe3a74126061e54bfbd8cdc63d7a6e7a322a1ce75a6720f0e86509fc0d5741ecd8922985d3867ab7714b9910156e0c508,0xac33eba44d73a099cd8edaa1b53f2f925f4da9a7b9407fcaef63876c43f06bcc96fe0876e3d0ad577136917bb8d852dc8c8649e895e490a17115ad711aea2e4825f8691d6ee1c79bf02e187f6b726cca0b89d6021cf14d23d95cd6a85f39a1e04d0dd9a19fa3728aae4627625d6d53d87ecb126a83b727abda7f81ec350bde9710ea38a2bd31ea96d10047fbc94),
(0xb396637a6e4c42c92bba701a068c8fdd16053ca20116af2dd9d043fd5c76ddfb4484b489a8d08a02ac2d797d14bdc2daeb65473d5df7873211676bee34732d07f3a4b982cb15a94a8aa42a123668a883167c7b851561556bc687a711e98583018cac78199c2c32ef192d910e2bde663ade4049f26885446a2769e8648f617d2302d708337774f853f592de63cf87,0x96ce23af255a160c68e94a2dafc3be8423d0a9aa5acf677cb26f15ab97e23133888eb9647af831e0f9e0e43d136eb1500989a2401c103a0cc5b031605cf55b0a9ff965bcb65fa966713d842ed5ed1ee0fff746e5eec0b51e9f81ce59ba55b1b6bc7e713a6394a194ddaeab697d555d51f6d6b039496906366360f5e21a53adc444e80fcfdb55679549df6720362e,0x81993a27f2e92ad84291431de1df977ae21e7b7919a24769dd8d18e4726e8bdd3e1f054c7ed31d7d3d50664791edbcff0515152ea93e395ca90e675734bea2ec05d495d3388bdb8ff7d18adf968432d949bc682ce7e393cd6347660d74f69dd3231ba8c7630f3fcf2429fb30175c93852f85033472d713cf6aeadd9928175b1e51ba5407cbcaf88a45f08f329dd5),
(0x12f0dc7de9a20b0b379ca9d2beb0d32c51528d65161d6479d5f8f72bb8c089698039ff0a84cdfe8e4828cbd03130038d16d3ae8378e91b4247d5e8621f8825bfd6b25f90cb6b48da40387f817c4beb6463bda8967570cd9ecfd1bfc6fcb72aa373cc6321721f887d422973c0f86d763abb9b63f1ad06e02c48eadd308c2e9bf20ec4655e6cb8bbca9bd029e9fd3b809,0x9f42b72e2f9577ae4e0b5200b7cb3fc553a4cc3a4c06b650ff2d7d4cda9da86b84b1b8c3fa4e16e941e38272b23259ec3aa912056732a1c39fd3709bb260c502843b56ac9e8e2dde7844a20622a2820e80db79434a0d9b38bd442750d4c44aa5ef9119cf3099ff8b6207cbc9d06eadc0357f628e3fad26df3c05541a7a7f8cc9cfb4783b3287fb70705d933662cf20,0xb23b3fe9ae751b2b6105db8b1fc8dd3df3500d655db5694bbe4283394f0e58357dba6e7d1f75b45bc34847d4510b33b519759ab3d5c28e50b719c2d9ee78fc946ef1cb8b1150053d0b7ee1486ea4930b976dc7817d090ea07dd9639ac0bee64835284116afa04434ba489ebb0eba684c8e40fbf0445ef145673a93dba1a5f23441e0d4abdcbd7e6b785e33118283cb),
(0x25e1b8fbd34416166f3953a57d61a658a2a51aca2c3ac8f3abf1ee57718112d30073fe15099bfd1c905197a06260071a2da75d06f1d236848fabd0c43f104b7fad64bf2196d691b1d5b76f5919271167d3acfa2138bd0dde61c7b3d5fa3866525e911615bea99c9f5b3ed0330c38f78f9d4788eb4f0796ec8853a5e30ab15d044e064d2e8abf119a32dcef387b4ce81,0x4e009ab508dfc347a42179c533fa049c98fb9de5fd90c95babfa2a45262c97099df65b4c080ea804ac6e2dd2bb9d9e1b148f7f92d5c945e094406d1f2d9da001ba3ee055abf8b7ce2e56c1389aef7bba3570bc88e529e3e9a34b6813c99df2db6dcebb947d3ea4eb040c784d0e8534bf608c98f75a08335aea683c05ab7efa3018b47ee2e58e808140a9a37ed57aaf,0x1193fc038a61edea9d9039f038ea23d26bc3d3461813cff9283fedd7a1231c80c0a734bf014a9b80772af08ff45e87b7fff2892dcdee52138583daed856ebc6590c3fe4d140936dda20472064352d2801bf38a495f1211205b0436c24ff22355350a001646d4d6b25825d1397b8cc1be324f7742a3b136f7b189e0391b6ee582a57442bd8d7a5e72b3805f43db0d271),
(0x1f038a183097d4fd4052d8c2adc1813b09b6286c5b3d1fd7664cd6d233aa9dd77f35b9b8b26f9885e86f1dfd548f0c035a384aef07a5d20db0eaaa0a3e8077bbfbdacb4c9f7e41c743eea1511b968b257a01b72c76f931ad45e4cf793528884aefbc8b1a0e99fd2389bb6e209aeb2d5f9111f3a55857224cd0f8642faf7fc3ebbe3fbb85fdebef40f043c908a13ab400d775a37dce3595558ad66e6b,0x0,0x1e0a81af9f2c7d9c03708b7531287711c785c45619c156b541f972fb2cfa91dbdb0c9bcc4c42cd540b1dc5353af2c06ecc7101a36237262f24364bad13090162ac48f167317d99f7b7c021fba273dd099fad25b944b152c12d994a20aec71e97f8e525b4933792969332207ddd06ce8539d4a11a7ecbf3104ff992a742e5ecf7ec7a5c3c2e7b6d77b28bb4884e267cb314db3e1b8560e3230dd64bcc),
(0x4b013fe7dbdbea82036a8dbe6f98eb2c37e6303a43429bf9bb6566ec8c8ef4ec179d0fc6e47a01e5e1686a39c108baca8f7a640e198ed573d57c7a0553afc63e76d6ab554984f56cf8590651e3339d706933aba353a2b8fac4db97af3e3ff91ac180b57ad11350c30ead1ec1410a739fe8365296c456257282660867273bd125acdfc1547a676c613e1ca330ea8942bfa8b6ad727b51142e60a7af016ca4b52c67,0x2431e2265fb8873486686d8f9f2900b61a40faa87bafaa662aa2eb06f2ec7eddd1af9bbec93d7d6ee9d6fdae88dd76c58468909668df66ea416bc80c989f25c6f95fb786c875106fe22aacc66854c75f93fe4238818a7a805c550bb38f1ea838cf4b391e721fc0169f24a5c51c6a0d004692ed08962b5db58de7a3e5e2e2cafdf83fe62140a98824ba5ac62458c0d0749a1a99beb443258415dee0fd29cc551fd5,0x3d45585eee3081f8f7c4bb76a822d88720a98b234e9f98ddc732b078290c7327ee8a0de53f9c2a870a82dc3649e27a797fae98fe15a1e65ae73b5fe7b1276c64ed6fb950b38bc3875df4e68f41711b07e06db09b46922075ba9a4b6c780351e79476545eacd1265bffe4eb9ab5fadbab66cdc1699d005df81c5bad6f4a749d05f6f15224a0c98c73edb25f26f09c5be293035fe8e5460714c34ad2993ff0a7c629),
(0x32d1d4c0a4a33d201f388e11ebb4e83771cfe2e539da7d9670cc70807e2c4c4a86efd6d48e85fa91357db319299e5e2f86beb912dda91af7ffc1dadce3f7b49e0a9ceb0e45542a19d934b19c33a4d4c84df99a11e9bde16fb2f10b9c98b156117292672de1005d64d004099e0c769c115b261ac0bde98019ed8ee5eb70392826f91ea927be07e37797db8e6b32a8723aca78ed9b805ab92e07482b78214207de8e0fb3,0x265de11dce60ea2109dda4eac8f7f5f54dc656ec6ccea9ef1b20c6daa13a1b2cf15f7e9bd2a9aea53466543c262d1c90430b906b75cdf59b000db9dd8d9263c7b3cd0b4b0f992a3b9b632e8c83caac82e12d3a10dca97d896ecb1f9b8a827e0236aaacb103ed1f0ab6310a6f180e2f754a19853cad71d1cbb0ab084303fd5727c1943afd7ecc2a524cffbf1783f0f3751b7da2780ca3df0e339fc6a2b2ea445c8433e1,0xfc1ba0de102d1631fa7d4571045efd30c333ed422da316dcbc54888f0e7b2dab79a5d88cfb535ee3f7edead9e31720495f5e1b6868c77fd209b621b098ad244a9df1584c1aae02a4257e2fc2e8a9839ae84cee68596624de0d5ad43c0b4afddd6a6202d551967036b532b32c21d055fb66933475009796e033be83af81484459dc50c5972e6db0f7c494c26f0eec3867a42b792241383d954bd9c7e44ec56ecd6451b),
(0x1d3e56997faa54be672d1640a131ab206e7d0f063c83d420a3ab8c6c329649718a8df3b2c6db6dec39f6a38e4913e9e85c24034b1f8959d4c00a854b2fe1199c858e1c4f849fb55f850efeaac205c56c1d4a9c4f2f387d97be87c8c22e4aca8b6cd4710854d0b391b2b8da0ac8004ff84c42321b7f5e9b01246185fa24988b99a8eabceeb866fcf0ac8968260c1dc74721e652fe6269e6690e2ca4d4e9845d6ab3ec7aac8b15,0x0,0xbf15f804095faf68f2e18a92d284bc610bf5652eaa1011609b2159a5b9b8c0ae4ad8e5d1b73170d32f68a8027f9f017cb1617c4fdb742fe23ac01c8f1e73c616e88db81546cd86b7f7d45852c6972e58658f233352008efca6404e9153b818fd1a26d64610d8c1119b318ab4a9ca00ad804c24cb5a3a42fb0b944a2dd37941972ff33c91c7f80620b333b1b77da0594eb8eece3ad540872079af4062ea377ccaceb5c46ca80),
(0x758b9216fe27a6a154b83a71c7eca4d95c1cad64113de3a731e08b6ee756153561ec948d995000d684fc5f6aebbd0b32fa5cc13cf5c3161427ea49c73773cbf224d437cba015f408f1d545a45de1328b91bce64c88eaebc97a9d46d077a64eaa0d7efe6c6fb9129da85e5639c9586d231b1cb42da147bf8bb0973c3b4decfcca3fe0bd5dc02054cd190c0cf3ce6250ab69f9a2b2e9d7af4310b6cef3b5459bc9fcbe1306eaaabe5,0x0,0x5745681e9241b1f5f00aece91083ed14329e35126d5b3731be34f448dc8d0d103da44f98dd5ee5c52259b8b0389741b898423b65d82353c50265dbbd4d30e6212b0035359acb91149a81e1e0650c5cfa256106f2fa34b4e3b33a9ccee14865a05e27e0835b49cb5080b354d20141d63666dbaef3d0ada22e2ba788c349485e5dd3372fcebda5e474c82fba6d8c637d2ea0310d875d5b9bdf2663b5f7f62aa481d580217190a7f54),
(0x165038618f7b45bf7d6797ffa9eb13dfbf0e5559d82e212154adc385e3a7e13705fc8767d461ade5b8c6f28aa95b8ef28b82b82256f8ca369fdef764f22eb22fa165dd2eae4db4d6ebec9bb8225e6bfedaa0755159305568f00fe9e984ed2dafa61e5551422d0550d0f6761e0187d857ccfbd6428217cf2c82a4f7cd6d0d5074c2a0de7315cbdb897e2b4db6dbe1f2e5a38ba420a83bf1402f02f9dc05dd1f5e922970f52dfeb07d78f1,0x106c6c6a7e266d9f48d50c5d8f4664b57cdd9eb50b85f604b7203df61f5092b49c0494aa672fda37532caad37c001fe65f322b89a3adbd5736a59a3587dfe28f79f91a115623cd103a5c15d40f8fb24b38e32cdf2b37de1a2d8f95eb7925ae34529e359822d298df70b6c9909136463d98dc9a57f7b629d7aa6c97f7c1b6b90edff1e8b32741908e2271ad160c20b31146507e957a95a753a776bbd20f74c727c75d340d4a106a4ff395,0xc4bd0c85d85b4de91b3f77ecc3d0ad351206a0af0d84be4da01c684e9173841d15b98cf7426464ee1e42137a8859c76a28273f912c4e106c2ca4778b558cfaa21e307e81e110febc521696fea1464cb455b37a0364b0d3a6b0d9d44b32a34fb4c7f0a0db86c12c3fdb13d7c3be7cb00ff705aac12d2a03e9927f732540570d634c8f4d93005c49b2900cead31fd8a3b0ce86e3bec04bd35f7f5de917d8378d274f95b6678a87709c280),
(0x1761391ee5c626271670a49e28222f30997d1d5edf3da009485e3b793ecacac2d7cdf314bf7300304403b71972f0c129ee3ba0bd42e5f8348597804f885e4fb74174bc144e59ee48df0593844e09d2536a31f519c682a9f55261feccd45c75af2e462a59c4e1fcf0bd42af8dbf2650017f6410a2e702e9ae3dc1f8bfe0fd190adca090f940c4f028769b5b699cec8e223ba1eadd59d5560ac8064d4e09a42b457ea54e25d720bedeb4809babe54a9,0x153ae407d51031a92aa41981704607d11ebc480a623c94a72f84f1934a926a9e8b14f8ec8f7dc3f91b85324b11c20e979b988c56472e48d7456dbec720627bbf40c45db09321430f3f63fd11754667f441adef1f661d83275524f779a198b07cef50e654b113f88aefc556b0b092a8b1c44d08c3d68a179fa3f71d82784025915d208cee3b50b23471a5ffbe57fdda296a18bea7584afea7d16a0932a28770adebfc3b4fff1a338fed50e321e7d50,0x22b544b68defe0b5ef598a6bd66b0b1d76113e3af72fde7bd2fe9476ea00515d70454244489af9ad304fe9f5dbecacd93ca49d454417c7852bf86e609ec3ced6b6b2b90e1ccc2bcd0881319d8389f51f335dffc9e36fde1a33e7646747d3889999b3daaff032ae1562b9f12cbecaea5009e691b6b5e8e76b6c948a88c2cee29eb41cabf6d49955c00eda90b412d2759b605a55839aa98ffeda2670980a400d58ca918a700c92272cea3570248f1),
(0x45991151e6eba7dd70315b0531e6de9bf924e683bfde09b20b0d6f9b4d2bb60752d61c671c9cf2bda7954ea1881925808bb70d1eb266364149dc3a3bc8ab17de54c8fef58d04fac22c351e51102cc58a99d6e2abf0c72aee4b305bcb522711d7ba66b3df5d3e519cd0090ff6974e367f6962de7485c8b4c7bc15d5e2c2db9f7cdd8e668e2f3fcdb34b5b8b33c9fb3a8b3a369fcefc2e71a34e06d53fca935b11582ad1b51b4debb0553ec664b535a02b3cb5b1,0x11b1a03c63a187410c108f6f08ffcc1c079b9036ddd71952e8cdf48525577a16b9b7da6088192f8fcb447b56bd1f610062b1f6028b9b78787f50b7daf355688d85ad84457b174d987e8dba0cc1902f3d0135dab9e20e0ff5d05e8a3692941e4b407ca0d3903990cf4f07b323dc4c54f43aef1a7d01cc2db385b30152b63df245c30588ad41a393b47ed73a57f0c51d8a5e95d33274481f49e718ad84696cb102b7f8e3b5b6b1b78eb6ad302b63043aadab5728,0x42394862b644c8624348b79f6056cf6c88011f4a640fdce027d76316886e0a9280d700372e11b7c63322eac83d9d32d721f6a0c901482ddda70e104343d64c4331c6ba02ddc6b63b68e989029e7962b9f000f60e23e94bca2272d5bd2f656bf8bdb324368ed5e21f44bc177f9594c56072acfadce600c7bba367289f37d1be330086d3c4f77a7613e1cc3ef24d17797b51309deeb66046c4fa73fabc3fed0976095342721178ff8e3a05f72b5849963f51a5ae),
(0x1d5c934e8d6b6ad16b54d266310d65e9cd1b913f94f1ac171ca9ab15848e70cb16f253fb8012366802b2fd2c256a9bd23af13988f3431ee38b28e89138a82e11cbc4cb8f977e19c9eaa668ca32d2e35678e6a7a08994061c87b7c676e303f06d39002360160dc1de70b9b61e2cb1573db05a37a4f775363a86baaacd17e4ca6bc33d76d3a5ed32f77d5ed714c95e918af79e379f25d413285ddb25aa9527b0afcb678ca8f1f6e89ceb49efb64360f00ea958bdbd,0x144f236784a93d4a844f0b2e8a6e4873148c88ca0e585235c43d5a63535de39d94f36ee7773e19bdc1388051122ed7489b039588df23137e051107a02f4e5078a6840cd77c5de3fcffd0e7899b4c2fe2aa8e483375bef8b89359d3d9d5b9b4a5625964e984d354d572e15fe22c4838bd7f9569b92f506c055ef38ab3503eef437a08e504c5d28c828583cca9fd2e16ca6a249fb109784baf58297df76e651b5e916cdb63f8b78cf6435015c836cba4287bfaa859,0xd5e4d6a417558a1e792d9668b516c762e0cbd8874c281eb237f4a74dff72ee7c6c54b857cd33b9dba3178e6f773b50f39513fb7eedcd620d54f6e6b9e8abb31a1d294f3ac058805f773fe0db46c0d2986ed1dc7e580c7d3b03a452eb0fe25e076696a0d31ea60f183a9ddca8a97b9f637b5cd0bbfaa465ec590a1607d3798d5d87c60150e20b70e6218d186ff043191d1b300b6930e689bb4b55b2c3013921f6e2ed3b62a92aa21789b1c093b444111dbb2f204),
(0xa94af0c46ac869f0560ae4191448e50c3a9804fa3f2441c9ed8e1ae2942ae50a0e84189d01dd808be9596d97dfc1aa1aa7bec86426ee1e32ded4045b543c84eabcfb1159043e509babee010722879d819618ce7b6824d91a10a8efeabf5d6bfef4a979737dd1cc8dbee015345d778305fc569ec699cac5fd60663f111e60af492f2e5ea2b90cd6962399931d5e763e77c574a78b5cc5acd5485c838a1a359b6c4fd0990233d8b36d79b31afb0e63f9ae823b9af5158c8fb,0x52e3faa5a2b54e75ac27dd7e65dcc53530e8c71b1ecf13caca64f0541e62ad1e31e71d9e6c42675a4bca79af4eef4db2e4f60b4079d7e93de3c959bdd051cd926b08b2cdcb72873f167a27ffa60acfec145e8550d91b2493698102431004f6c2797e800437f1721290572fc5e2abfd2019b48fcfb760edf8e09e14d82441420bd13f914985d2d9aa8fe99bbcbb333512b6ac4d4eb1e63e83213d8bb2c0068df1a4c70c6d20066b7e6fa9c55cff2fe3a805594956002c9e0,0x466f584f668f233f172faa59f1a423ab87fe3d423c576936f5be139c4713d340eca2c2fbe4258c4dc66ab1f84711ab6e19498a58c480817098a934bfe412b7bf7f2ef973f07300eefeae8da0a75a3505faab7c0e36da61334cdb91b7ab10da5d99ef83e4ec8dfd431f80c363e465efb5a7cf13c7976cda6c47b3de0c305f7484c9cc463f87a2078a86fe224d10a9c6e54e324ed28561041942a2e6bd7e9f79fd76d8df0c8512fb9448c9ebb3f7cc5ca3699358ccd2cd55b),
(0xce92f97952ebb2f90b6eb9813e76bec83ce307449baef6044ae1087fb48290c7eaa3948c959ccff58d65a8698fb0c0db93f802ddc802a1d2144ecb067ed333d54fe002f8fce17c4aa6e29e924b396da1d341f0e82de7fe1ec8d8c0448a702696cfe128b23238dd2049369ccfaa1fc23c90c0f206188cde3052569312bb2f3c527129575c571214317a4ad0bd615cbde879c579d058dd41da57c026a8809945fc1a04d011520803047c6be7d9fca89f1d5c05a6f4810765a2c1dae82a9,0x9bc502eef48db970e2beda97fe127c58c401b49ac6271c18fe6652266ff0fd93bb4fc3864595879e690f5ac99bf0be69c11ace54690c9bd7c9b37f779156c1de7710a732a83b652791dcfea1e3c01875f21d253f12a86484d8713d6396ac1b8d7190270783cf3ef2715068ab5c28eddc29dd1893c71edfc01e443a89febe3dbd22dab0f7f160d21655891b243a9e6f4993f48278d44925bc2d9e6b2c6bdc50c8aa7dcdc0949c848e98eba8d94d485bca9b85a006beec110fa916a9ade,0x1682daaa62c756ff21f44347ef0f233d04bbebcfa670c52bb4865577124638e5e2c29fbbf8831873ecb79dd596e6d4c84b72fad8fd92d742f22ffd3a51c25b0041d46898777f587f73ea09ed56c940075a1314f4f59d9487464c73f8df2b9e8b260726f533743a7104aa91af08a0c61d31775fb1c155ae4290239086ce25a0f3d9bc70c86b2a5d1e849b66ac8db8929dd5e8368fb4dcb889384b2b6e6abf22b73eb71a607abd72f5285112240f8aa41e8a87c8052296d834e7c6c9cad),
(0xd6969403c2b4a7c0ea2d11b7a9a23ae73325d3a2f5cda54118d6e1f0ccf03fc05ecb632c5295863f22c72721f3b77b69b0b65c37f37ae1988ac807287dafbaa6a5b75ee416ee0933976a6f17d91be859c927064e8c76f7321e86ee2242d534409f1d1f764b8d2b3312a34a88eb7f557768eb06d6a01801e375f456898a50114258a2c8a9120070c52fcdf13434d66aa2dee17469fdf59ac385a51207dbe9416235f41618f9625b08a47889b205663c6e3a94a70eb6533f74e51d9abb074bb0429b5d,0x2036b99844479cfc1e47888629b37e399693e8b86dffdd44043c78478ae43740642bacc41d7ad9927ce1a1b0548679f066c25ebf5898284e56194224a507411e9dea5f9a842e5c8de1baa2e95b5278565166967fcf1e63aacadc1c69f40c997cf52478ea104b692f04b4f5d1fdadb7dca2033749cbd3fa51075c4eeda0766357c97888093dd8a25b66296cd77d2f6054a20d0be64e286680209396f322417dbc3ced4203b2b94e3b6dc6bb01b131e1f24fa07cca61a6e40bc3f5f82c6d1745912d2a,0x539a11beea91095e2db75af7e68e7e1c85dd5821e986878b6ecdb82c59c8d143c3802182b9cf026ba70ad693bb96d1aeac9e6f8891e29d7fdb7a3d04f77e1c7960359150a0dcb537f17be83de792155d9ab296b9a6689a35bac05349ed99f954f3d9ef7ab41814f7eb5f9577f68801166e3b492bc49283ba14ff75379f8f03d48aeeea647c74888c5c1e51e63c030b0c06ae301cf23cd150ea6c720c214e1e915835b56dfc91007a3249683f7fd631975dee20198bfd5c3dfe3a58d0ce9fca495d57),
(0x8c20939a6d2f4dab33950c7ddc242cd8ca2c80b0f89e86123dbf289f946e4673f4fce897ab0aa7e52344ef27416eba5fb0dc4a4f54a3ae7e6dad41f6cad55c5fcf4b6b1eb96c1a1279863d0796d3a8b1f6543c4871cfe41a01f864f8af0438c8b94827502bb8aa11eae48e0595a506c42273f33d01b18201d21061856a2c14a47cf6acc40a8e6ab1212054bf5bfd4ece6696270a25a29e0943d52461d13beafd477a6a3d10080e52f19636581594e5da4dcb3fa57cdf9057fc029dfca155d0fec91542e83d9f4f,0x66700ab8770f1ad90f27165945e85f8335431145e37339db16a8d042435d4627cf58e210e5580e2988bbbf0453528d23f00cab3e3097bd4b8e510fcf9283dcdf43b80ece4c79991556d1e1f59855692a7ac63801643efd22bea0ab36f0e85131e3ac351339568a0fd9878bcb48e3528314403504df122227b005c160058c38d33fd8e38af3db3ae8406ae2947c5bf8a572f70c7293ec9076b251d5a11c228716acc0746f96d581797db0589515d80704b92cdc12fa899b734359728d060ca8136a41e74a62827b,0xb29c9f5e57ef57fbf604b44a0c3e005f43c10d317cfd49bf94c9ce6984eff3054206fc950f5704b7dba936369eaf3f8379a03cba1cb5df688f2d6fbffec764ae7d8d61d5a1d8148dd94e8c1650141419239a8b05ba35fdf40d98938dbb07f1c2443a4178a46d93bede29f175161c2c010171a4e7965eb7697a7a8c7791ad593cae90e4985c23233791da3b9426b659ed6d91bbbbf0cf3a02fedf7f723ea7279faecad29db409245780783246b9d696fc7f18ddbb8302aed955f49cd3216954f664bcbb36af7d),
(0xb492f7e2dd2717153f8bc935f7e3e01a799aa8609002a06c2971b5778d41cf8281ed16195e009077e0e0352b69c6332cf42b541b775b6ea60aa8fa7d57cdc774ea9d51026da8fde980fdecec0b35866187fba92b2ffd6ffc14544e1356054521dc294cd5c7c5f5b0e3035d1d962730088d8196a03934b3c196304a41dc1f5106f7354a42b1319f83ac33f198bf2307ccd7d2f48453240b5b27c258b1198e1c9846cbbab86ad38660ebd4d1c6e2b1a990377f730f7c8368aebe30300dea357cd44a15f22d13a1c06910ef,0x41e8c7748dddfe41c72e5ed0e9d0eb79965275cd2bc013e95546ca61675e4da251d8ca47d8a26876e64a36d00a8e2becdb645b827f1d10f934a98b5efb7298d68a3dc1097194d2cf2a6f924c08167d2c33ab34374e5b82a275f5ab73a053f66cf540b1c248c60b191e35103573a637c04d775e2e6af4a0475083a2e71445ddaff1e60b2f2050140cea8a294a347ab848950f11243175c43a029dd7a2f0f8b8cba54267c24b4a2003487180b6985c2b8b106d7216ac8f8a6631a8615924b1ccd67400b4e1fe84a58fcb3e,0xd5dfb5f773d2bde6248b37d40dcc66adb4d53f58d084a5cfe2dc32e47eda033ee51526fd17b6de7f4114cb831861fbad4050fbf3fe9ba6ba669af34e71ff54a1f5928bbc0a9259092075e6c961477d57254c5d774c16eda28bbf2c9717606773a75b885d13ef27d5d91d8c55aafcc2a5db39b8cac174ffb5d3a22d5030883b71c310b044d1d35d667b79e5f1f54897a1d796a3063c1b71e3ac692b9aea70951ca6568e97da1e47622e0db27bda0f3a6688cbdb4547d386ea453d0e5b3d6f77b4857284ae0a21207795b),
(0x6b5e0ec1f50cb91a934ba68045c78f04dde3f43382407fd0afd86b2cf88e6c59122eaf0ecf4387e637466fbd332167f7afa22f3f60c4ee575c009f083d100ba3456bcfe5d8a1e61131c17b3a0d5e3049c7b1a382fcc5c9f0bb3a6c78413a9c2df4fed27e708bc615cb0ee6d3c28f072c06eb91faadfb0ddf5ea51560e34ce26ddbe0bc73ed50e5d41d2b5dee6bc3e3a0148035e73e6c956bf1b86b0615968603077fa927549ea4e19eccb9d7fb89445ad027615c0f00f2276c8aa2d72d26e36a40e58a049c95f0e14815cc3b5,0x360c90a6a7cd93e81adf8ceed1194012b7ac1130933d524dab16c2811a5132deb629c0465b87ea5339609365086eeec46416f571b614e2435a0a7e0cee474b0a375381e3ed49e21d23e2cd7c01e41d60dbd248ed939819284e23f9c194c7d7c39a2b895d716ac49eb805a25807784ddb79b9edb5dd59ab66d4b5185e6aea2a664c7954f1047f51e9382d0ae3b29638bba6c652009bcc101b84fd281f5123ac32a423a8657ca896b99892475d1c0fdf4fd5366deea853b60ab72b8b01ff405763358252c03c8257f14d278c8af,0x5457cebe0d38519ee01fa4ae34bb1caca32120953c6a4f7f172cb00c5428bd8e0c1eed478bd64c48ef3e9234938f09ccf674475db42f910ce165e9f87543ca671693371b5082920ca75bfa1d5548fab95e3cd0e1f66a1e8cc30817bcb6ada36bf9e1671ef7fcba7966110b766ed85293611d59fdd5c851821ec8b46b142454bfce58f24854a5ac6f581875fb459b5b601c63a0e00914fc613c3f1f946624e49cb80f91b89dc36e089b284d3fe0618b038eb97b3a19499e04f12d2305a0474878be74517ecde9661dfffa23d6d),
(0x20d91c71bdf38bb79344c951f9df24ea63e44d8121cc0a1e6114fa5153bf023b975d17b91b6d11ead7dde9f6e14113c8d1a976ee11acab963f89e741be752bd3b515f0890da7f3ce6ed42e8c32cffbc97c100b57949be99a655155ffcacf8c0c8a04888bbe53c58f9db2c0a7b926a64a777238cd1cd3ed263fcb533518a373e5be8f249401ab5cd240a2b2aaf27b43a4d8351a17c378b7f67072617ccacea6eb8d215b972718f7ff1db8a025263232b8844b0f3f6aea3569fcfc01e065c690fa984d17dfb50b31190da4f5af89bea199dc1,0x1d082e6c84663eb4a906ea246bd01f38f8b3d9fe9cdf08ad9ab3c3065e2369d6e0c68df5dd155e27204ab74645ca4f02ce3d7f3d92ad1e8f347c66783188f9a21ef7ad6ec517f1608d17bedeb7b8a9c00a99f7f5504b31d5d565eff9521a46eacc1383919b3766a261e236401f3f49d42c11568501723a28a2bfe8478652b281a8332611227f3bcf89a29e5d78f89f29ab9c920c1130838728d6af27b894a6e53189d087b8287ddc4a82848f0edd0c709eead4e89b656be85cc3a83979f680799482bf0e59fd0d40d3604ff9bb342c474e1,0x1e2f50983abd9a1a4a8c8ab23dcbaff2c074719df6f0c80ee02083275d3f0e7dca7aca8c269121e0861ee28b98f5198436cde9e30bbf9f9a2c225a656ff67dd7f91aa23ae73095cd338a9b6f1abe358cf178b1d43c23c5ae2505b3b421f25933f3bd01c38f9fa91ea80ed2db68d3445f4cf080b19760eb04283f0733ebd2127b21da46a440553c8223090cf25cf8d11499dbee104bacb8d6af39a3f09902c9c79656c465c092f46af64a2674153cc6a84a966cb8ab0f97be2df03a694b49e0e7ea860be5616a94c7862847e0fd44a9a51b3),
(0x3cdbd995f6a3f848d87dbb93b82fa428fa083642ca5b1cc9e3eca36c0be08c8fa37fd0428818f9e6c5186d7f1c1c84ee62028f6ee37842b47f7dffd13cba35a0e6b3b286190372892aaad5f7da34a1e1e0219df7744c1c4bd6635181ecfdd41281da785d6ee632c18e8ac12cd7609f2a3f47f32dd2343fb25463ec4236cd0df0147aeb659e4997e9b999bd63b4878a654708da9fd22c6dc9ec6d70519ecd3df5bc42055156d99c4dad6aef0d6b4017ca1b713f17c9d5313e496d4a8e1e807015dafe5b93545ebef4cbd8c4da7117db83142b04f071,0x1e4469fd4db354dda4447dbf4d3c017accf4f780d6f57eaeaf48fd0c4040acbc91300354ff36e8c86d8a58cb3bab5d7fd71479a45826e45523f9ccb739024e45904f6b9d9fccdd7a5daa0cd15488524b4f63d84468a70cd765a5647b4773111253f801ab8e4472b6fa77f35b5217c36ab3dc483e03c2c02d47108079ee9d49accec4eaf158642a49ce72f05bbeb870233f59919d4ce622a14a173373e0362e3fcbfd4aad2ced642fabecb943bfd92d382dd8cf48334ef62328e558025d8b1370fb46931ed120355ba68a88427f2903475b39cd5fe7,0x2ccd719e11378a5eabdcbc1b3b3a84054c5075deafe3cb3ea62c473cb7c8cf852f79bfb1968380389bb05467819a82d49906a2a812ba7d812daedd958e8a5425df2e8cc1aedd67dd55b361d8fab589ba7e2c783057abbb2d398a1b89f9ce990f87bcc1f4e61efc796bde688b571dd97c6e2055f1fd21943cbc3e079c9b1526c3c935584df8e59c8cecf2476b624af81cdd04eefd406a695152d64bc3d17cd7311f6694573525045adfe9cb12a2957ae138b0add1dc37dcdce70fee3b208781af75a8d7d68a9cbba58014999fe479beb16675edca9a),
(0x86dbd114c91c8034678bf18da7937c66375a555723c539fbeb5f46094076bed481b53ce79cf45d13ea6b46245fa771e167c9824e6e5d9c899fbcf407d6875a9be1a420bf0714311fa2c7e31ea235ee67343907928a4ba90d4d6bea424f8674bbc3e140b796e36f6d4561a21e3f961cb6113ca1191ca35ec4e9c12f5fa261b81e1f98495ee0ba9ad6a49679dc1d752d8f44a1ea886010a8e0f81b559b756811ed1f135ac04afe6e7a1b125d778f523a53fde6d4efddc3baa9a2e2c0e95af08ae3e5fbcfe6117f189fb133a13986cbd54b82f7e3433ede1726d,0x5197fb5684a1715586e4892da771bb0f585f5c9f9a37dee062d2f28eaea5c35abdd4d8e8c0fbd231931a4ab4c54d032561dc5db4ad10b87a7926422cfe7f8e152fc94325e712cad40b8afc401ca92b17536d9f5f39d09815d88d0f631bea4fc9cf4fb3aac70a6fa19644212bb57d43e0bc8b4c4644429003c958aad35a044372fe95ddb3bc55cd17178a7f11985dcb068eafb415228cbf349e8d2c5cf21d4f5cf5e5e7cc35b06cfffd2b7a233007f92f7913f94f69d11c8b44b21993052d22d19a6a3057c5054d9c936da45007a0d8dc45a4e668679c0c1f7,0x7526e99778f0369097ba75fb8d80036cf2a3054c32412d83c093e2651fed43305840b11c0ea8010ca68f635f76880dc3ed6ff36173dbfcdbe7f2f2c1bdb80fab248bf84386c61603fbd9d5f70dce5379c48f0a44670c203d190bf1a0126ccbccee536bea9b4d3f1b93b223308781a076de709040a7d0189736c4ae70995e36b3f7baa4898fba51e0e59b4754dc8e408e1ea61ed5801653c452ed8ca780b903b9ae9313e95aaba43415036c74c205ce1e6f1a3215c095cad40ddb7997196c44531641fb55c52d34ead0f0c86a04c6c4686a2c6347180422df7),
(0x11cfdae1d14facc5d8cc1be25d7f1343f440cfc419a7cdd7cd44445569dda9fc07cc7c4f4494f9e989e0d0ddbaff88ca3fa1787d160ea2dbcf154f7a64f6df3ff1259545144f8d58c92f3632a17e3a127301710c4ce81ae02350382a341b26744704d1a26f8aedcb6383cd039793641a091ae00c245c88d074746f82611ca149500d30172216156ec2fa4955b5a76ca59d7d50dc8136a109253ff40b3d9e08fc7ede716e905456584165f024401555fbbfa9c963547056176d26e2d0070e00588d5ac48f1516b8515eb1ab79c0e8921041efa06c0ddb32fbb0d308f167,0x45bfcce3662548aba4f166161aec1f47836ec263970bf1b3398052509425d0f23e151bb8986288a09c121d21b9c035d5b8d5c6022febdba8ec1a2d3fd934997df12a76616e1522838f7b0e8629a395c6166852561958936e37e9920c24d1dd90fb5c1f75e535f21704f50ef940b133e945ce6f96666d3a64a1e5102c6ef0c138ae2a974c337930050541590741d89aa598cc3861c44cfc68ed7556dcf56212a4c05649284351929c76eb033f56efa25c6c1cb415abc8c0c9d30f20f9dfa18865fa7eda2e4e1762fd82ef7b7015121ee32054b921e24bccacb78fcda9c,0x993912d0ef1625443cdeacd9c3719a4ec04e45cb247a042c4bfb264f6b6549212b94e7deb42ee5a8c5ad59afe25e96a2d95e7a2447d1c81d257e5f77acc52b0d7849150015e4b27ce81d98f69530e47fe900be228825bb2b637728e5987522a1665fce1e9eb2828d9863b1809f613e84fb03f82beb6bc211538652cfe109f9b0ddf870ddd622bf983fca71913dfe0f77fdc49bb3fa59d1721139e014177d6f6e88fd59784eaf33bb1a1a9afdf5e33f521e2bc7631364c78abdffc90c63e3e91aa6930c8f50e80fb6eba9db52d85e3924d54e3d364b75824de4632c06b),
(0x37397c90c33af1a4f102c7fed28a1f5539dc6468f1956f3277117b56f66bdb5a44ba3ff7806ab7ac8ca052a73df52e050358487d6a113138453a046f67213916074124a2865032bcd6284aed421fbee4f404a22ba50f981a214de4bb9928e97fef93a60570a061534f503b9f325c43d3475b2d958f658a16f84da075eeaaf4c818eaf5591f1c7e7f861721e64c4fc065efcdefecf8c636b09484fc4ab242f5c690d4505e4110f71718e5668cba8b9049f81ce32b9046c0604249139e9dc55a1b4d909b2b4223cd5b2593ba4c3ae34255c0a1ae2489cb15bb1b104d167e338d25,0x124c4dbf456a21ed3e65ad9641d24b95304aa1e577e0dbe50d7ebcc318d33a807b48e075deec41327a2f50f650791569b2f4478d41d320a2256d3c3c61a89d2906307303b4352fb639edbc6b60f5283b9790604af53f5ed134db0da7e1f6c0ce9d01c30b1421527a8783ba06202928e0d37ee1acc9dabb7de6a24c2c050add296e87b77c7a6c20bb8ca2ddfe47a0e9dd26da7abc9babb98a0ed96146a21608101eb54169f8f6dd88900ae130ab2044193466d526297c4f7e7feb12fef72308ddce742ee12d4c34761af695b6f698df2f5a6f9122aa8fe4ee1ea1a552fc2a261a,0x174a9827dfe3c799148d97e16a0c4d3b872981f6a6310a78ec577c043301fea4dcaf907c06174fd2ee86fa0cb6211645e014fe5b1d41677589210a8c0e1095ed6dc87ed31542c15d34d92cd142e95c3a9f1c77dbdafaf0e0fe5ad6c2fb06dbba57d3ee4a57f9f5b022c3dfa439fcd97073242296e6ac804a5a63a0bc7adcce54ed63a1a724fdcdea26876478ccab13180e71c09212fc20bfc0be32dcb109430a5b050f826654905ca5a14dc69ea1548cc168773e37a695da0ca65ff76a11050e556e05a65db942fdbdf663cfdd5767670ca6194dd7b0700d8142ff4d6b7431e6),
(0xe764836c46a33b94abd6b172f0906a22a056ce73d5fed9e2431ba2f1700d56ddf8fb646d21c32b00f45629a479169feb772e35a305b4aca3dc0c879155743062c685417a67f333c6261be3072844b5c89ac9cf1987c0429c5f0ed89e853f417826a87df23c2c4655daac2b686219aff1528c07cd55e5157bac666536e66da6816fc45285d29b23cc40908c3364f634332414e1862dab1c1de8a34284523b304c84e8341248df129f4a289db273ed980ed5d837f51ea3e19d517777330b91a40c0815f5cd5b574b77f81de5a45cbf5c3cffa18c6505c6ae35f355621515e16239872698813e5189d950991,0x78ce3490197b30bfee49a04a669697ab2c0d9c4aef4d5acee442f7205548f003b9d1028a8cfda5dd488ab13c76789f3ab18e9856d74040c09e28338d93697fe0670f1e9c694ed1c3b97250d4a018998ac82b9f105766442a58523f7699b19af3619495caaf074e4ca4a522bf51cd4c33a52b01d7c50cc9d62c2beb01bb79d0f56a70ba465170b7f80cbbe82005226806d1aa157bd221664f004e552ec6a10f94bac4eda96800c45d8498b73df70db5e95c849d9bf378a0167a9aa0d16316e9d8af6408919c1aa9c58c64d35b732c544c748aed6fd61b0621972f7b8bf77369d8d0407064171f980291326,0x495c16c3829558e2b40130c3c9cf7aad722b0b1c40bb05edc02fd1fb76982640e1cb80ae27980416285640cda4eca68d49e7974df75ae60b3e28927197cd35dcbe01d4bb1f594a54df55dee073d56b23fb113a0ee5c2c854f7f9f94222a24734f2b9d76c5237b5b5ff3c237c9c9ac4245e625145096f4e986d8b1af0207eb7021d30e16815fe839bdffe6ff1cb0569497efda8de1632dfa5884a28ceb43992b492445ff47eae293679c707e930858cdce7acc75e75780417ada23538e091627f9e7a40fdf0f2a216e66b8fc3dd4520fe5df5615a8b3919eef3b81223d8bc8880a76e9bc78bb8c05634f3),
(0x36755d158576d77616a64f353ccc99b3e142ce92b16fccbf8e14a5f406fbd2711dc6c2b6e67d1149d37d3bd8eb8bdd761b4d96897394215d187244975e01c861ccf43b5acfe5400ffc0ac6652095d5e53de897bc4c7dcd504a3fea069cb4b4e9900785d45cc210bba16afef73f0da70f576e24f783198cbed20466c7cf2186ecadb266e8f24a893471d3e9373495884b8288ac132a78547f3eecaa7b772268c14d390794dbbc2efbb6db9963b390fc3c538e684b9e97ac261508dfd17e3c888b51ac2ce7048f3c256a9541e06765e622fcd8d1e6034592af8b824b302a4ffd2e059d08d1641f6cb1eb0b254705b,0x1ae6b66c835471b54057aa14cded8affcfd49f97f155f87ab533d41398b6458238f30b3bafd2521263fc9cd914f774d176456678ec0b27750fa14b28d2ff4c430ce9d0878162eee1d87a2159deafd9d55a562e948f93392ae55228fe926dc4a67d0f377b30963e04686204e66d5172e05b8c295a86e77962bbf059c54abd5b1739415763752d57fc0427859a4d023a6407b5da967411d01a2db269603bdc9b234ab3acbde34f4e7d4911c38af5959269529e000240646b81441ea83e552a12667d8c4934868b39f21a083d5f5fb5fd6fab73357bb82fe01672ca9068c331e0a60ba34cffee8f3f6baf0c32ac99d,0x6806715db63eaa971d5579254c38e76529ac74e1e489a0b08a297fcc5fcf0197c777fe4f1a3c7c780536167be139e2d55c399ce2515be393f9ca3188a036090a8e65269045134e54f00056f11ca96b6931f98e9efedcaca769c149bf51140a4d9c328c5bf63c812d22ad88e24e9aea5e6cf802f93e6202e67c3b8a44d6906d1b0235a2c1b810f5e59b190faf2da5911a050f824eb432f8e75e1565470ef66fb70ec71afdb7dd86b104deca97b39cb1792c6ec06b5d69f1c2e9f18ab41c37890334808c56fe221caf7597f2b7a26b84bd612b4904e738cbfa5e8421968373872c1c05a7cd99b07b184cb5927de6),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b3d6217,0x1026e008c678af2b7371cd87e8d419ccb0f34319d1b85fb3e011df1aa8fa7af57fd4ac09be9af2145a24191c7d92827bda3fe522a96e0c811f2e7e2e46c258310d09884b7001ab32c174dd4a16b086fa4a8ef359061a116d9c1972ad52ddc4f3556d32328d9655d0c07d7d3e107598bcd25c9c287c8a6d58ffa31ff80b3c160899ee3c35855ebc5f5ea190611155a2594b5b96cb22e04e50ba68b6a092e904de7b7633206c53597bfb8251573da7001fa4ad6688826257ee4a5a2f945107070c7f6797a9408fbeede9ce3f14e8d4d148aae816b27f363ee66820d5c05dbf1cb7676ed1d9a68f2c25076602796c7efd9fb,0xca8d5be842d3a9c47e7a71687988ca96ef24662feee0134ec398beeff45a536c769515276606793aa39a7dee24d4e48c0e8836a32c0d0f9feec1e993cf39389c41d7a0625428b6582bfe5c9804008e9c0fe359d27e6f99f9d34e7b3ea3349b16f15c5157a9151ac162341a6fa0ec3140c1f6675d004ec1cebec38fb91dc9dab4beab758d9fcc7bbab0f4029e01e9c205a9b4930f797984cb3a227aca9636fb3e2c2fade72c56b2fc60598422457e1fb9c03c6209a96259fc171893e49b6aa03f50122013c5c2814adc226395d98db2742d4c9626ac17fb0f183e1a37a5911a95c3583ac8e08eab70cd7f8bb94ea48165)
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e0 : PLift (validTo 15) := more beginTable 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e1 : PLift (validTo 31) := more e0 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e2 : PLift (validTo 45) := more e1 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e3 : PLift (validTo 52) := more e2 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e4 : PLift (validTo 61) := more e3 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e5 : PLift (validTo 72) := more e4 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e6 : PLift (validTo 82) := more e5 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e7 : PLift (validTo 90) := more e6 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e8 : PLift (validTo 104) := more e7 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e9 : PLift (validTo 117) := more e8 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e10 : PLift (validTo 128) := more e9 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e11 : PLift (validTo 135) := more e10 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e12 : PLift (validTo 144) := more e11 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e13 : PLift (validTo 157) := more e12 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e14 : PLift (validTo 165) := more e13 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e15 : PLift (validTo 182) := more e14 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e16 : PLift (validTo 194) := more e15 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e17 : PLift (validTo 211) := more e16 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e18 : PLift (validTo 218) := more e17 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e19 : PLift (validTo 228) := more e18 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e20 : PLift (validTo 239) := more e19 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e21 : PLift (validTo 249) := more e20 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e22 : PLift (validTo 257) := more e21 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e23 : PLift (validTo 267) := more e22 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e24 : PLift (validTo 277) := more e23 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e25 : PLift (validTo 288) := more e24 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e26 : PLift (validTo 303) := more e25 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e27 : PLift (validTo 315) := more e26 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e28 : PLift (validTo 327) := more e27 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e29 : PLift (validTo 340) := more e28 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e30 : PLift (validTo 352) := more e29 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e31 : PLift (validTo 359) := more e30 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e32 : PLift (validTo 365) := more e31 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e33 : PLift (validTo 370) := more e32 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e34 : PLift (validTo 380) := more e33 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e35 : PLift (validTo 387) := more e34 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e36 : PLift (validTo 393) := more e35 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e37 : PLift (validTo 398) := more e36 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e38 : PLift (validTo 402) := more e37 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e39 : PLift (validTo 406) := more e38 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e40 : PLift (validTo 409) := more e39 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e41 : PLift (validTo 412) := more e40 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e42 : PLift (validTo 415) := more e41 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e43 : PLift (validTo 418) := more e42 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e44 : PLift (validTo 421) := more e43 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e45 : PLift (validTo 437) := more e44 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e46 : PLift (validTo 450) := more e45 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e47 : PLift (validTo 461) := more e46 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e48 : PLift (validTo 468) := more e47 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e49 : PLift (validTo 482) := more e48 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e50 : PLift (validTo 501) := more e49 19 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e51 : PLift (validTo 510) := more e50 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e52 : PLift (validTo 516) := more e51 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e53 : PLift (validTo 521) := more e52 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e54 : PLift (validTo 525) := more e53 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e55 : PLift (validTo 529) := more e54 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e56 : PLift (validTo 532) := more e55 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e57 : PLift (validTo 535) := more e56 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e58 : PLift (validTo 538) := more e57 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e59 : PLift (validTo 541) := more e58 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e60 : PLift (validTo 544) := more e59 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e61 : PLift (validTo 546) := more e60 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e62 : PLift (validTo 548) := more e61 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e63 : PLift (validTo 550) := more e62 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e64 : PLift (validTo 552) := more e63 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e65 : PLift (validTo 554) := more e64 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e66 : PLift (validTo 556) := more e65 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e67 : PLift (validTo 558) := more e66 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e68 : PLift (validTo 560) := more e67 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e69 : PLift (validTo 562) := more e68 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e70 : PLift (validTo 564) := more e69 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e71 : PLift (validTo 565) := more e70 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e72 : PLift (validTo 566) := more e71 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e73 : PLift (validTo 567) := more e72 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e74 : PLift (validTo 568) := more e73 1 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e75 : PLift (validTo 569) := more e74 1 ⟨by decide +kernel⟩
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
  ⟨join u.down (fun _ hl hh => scan_sound e75.down v.down hl hh)⟩

private def init20005 : PLift (Valid 20005 20005) := ⟨fun _ h h' => by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w0 : PLift (Valid 20005 20233) := extend init20005 228
  0x4a886061820a93a0521021347c5104229758a23860b0422bd019d615d7346d1c260854197f342625eea8307668b1050c16085680862600c260309131b49520709ada4a4366962ce482c108ce508794292e0ec9242650239410220c908606182605464f5d1e8c0b840b0422cb65898258e18c210432085f901a4183612ea0395cc131450c6108219547cd09820dd500c708103048642d21eb244e902628c205821904f5e7ed6173cb05c2104224c106a65284106be28820d062fc83036c9ee6add1924b18420846a1910d77812c504081835b94a136c5f90286308410a8b84208350b55444451840b042a2c104826ed134c6296708289a0b840b042ae7cfdc2ef8f9bae98b5c4e10c711144110808030697e38504185035cfc4b2d0ca38c210422c207820d7a30c210422cc44d2b8f7f30749020855a20820d0eccace1ca40a4605c20b821561491b47178c3e28821d09efcc1061501c24482130884075481c214d2ca05031a7841cb35021224821e3810ca08450769820a38810b28c3cb8601c70904cf2885d308421f4450cf1880c70d9253a43edf9e2f648e185c10ae240e78c086532a98304c1810a5fd13625d13146104c108b08160836a15d10f28c10228c5038480cf0d209e8094658da38a638ac61620c2104439025846b83bc53a1ae91a22ea8881c482986a56bdaa389e68e183c108ce70219408a204ab23b60c05840d0e37216462045b5c421e290d1922518610821d1f08410682b7e0a81301b501154b1e8c2c4143184208768 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w1 : PLift (Valid 20005 20461) := extend w0 228
  0xd1609ec6631018441902e282e102c10ab92482fc518413042a095f8a1ae3854528fd63c02302688bd304108bd186882084410bf20c08d24b4dd10c6c554f14131e3ea6210a68a1882114104c60a020c90a63c108196090386d0300611260ae49230480594605c209821588921309a8202c11207862071c510f5da04328d5537c910338570418a6043d504328530f1c914c1c259d9b59dd1a3244590218e0bc310433c88c2429280495dc5219a942e28c21042b124a8e384e061258b97ec8db920b041b186e58f1575e11d940f041b5025844aa824288384510214282793ec665d195134445a50e18821571e50e69238620854147f7181d13082cd24318e31808634f08130b3820409beaedb55f13b35a434418420855935793df00d4268eb88799a208554324f1c305821108dfc540204a71e0d610573444106b08160836a0852956948431c4c51620e182d0c410ea18e13840b0423b387b651840caba59e28820669a21431820e10818630241a082af35748160184fa80bc61042283f3a2234960b0422094298803bc24f53850c6102c10a825736500d310d64a1041a2f0c50c6106c10e830070b1fe6884248821bcd0221413020c50841410818eb71cffa6e21dd32d3184130423d0460811c1035418ac797c4c505a18c21042ae18a188211c035c110c59910c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w2 : PLift (Valid 20005 20689) := extend w1 228
  0x1aa41078c0883bc40e1a20a6104096f92a9af962ff3ef88365404106de1b461830281871440ef0460e72c08810c496312620304eeb375048250f4605821194430a0451c72851ca1812070448072540de0426b100a832928611c4108ca18e54212196c894be240962f52849491042bd8a9f69a303963e28b8a0bc3104333a48083046a09b2210b0a086d9a2085924a09ac69810ab15678bcf30763088a2085654030d38fe80d3a58ac61d146880f043358c28e1948101bd9368885db401e0836314d2d228c1d6141030415c63b2aee0e18c209821116860b84208458e40e8a26283c10ab6eef75870c6102c10a8b702498fef0eab2caed8e18a18c210432db4d9d6122cb16202e103c10e820270857e42019c8105a420e30304c5db2f12f8cc0e78a18c21042abf09a39481714610821943f6690f8a2e2888a0bc31043a0e7f8c6987824901122963c240631a40611ca263922107021821ecb17404932c70c1f081e0855855cf161242f081608558420834123f31218450e194694265284165092382e10821998110264811a0482024412023413c70951024b0a74c70491c305c21042b1069147a2301284c5098211881097d7dd2b431c811146880b042b59429a6340848741f1ad85e102c106c8ba6d020a09748b4753c42628820d67650d320431c1f082608642aff19e2c99622481a8c38620865af9425f28523098a3862860b044ad42f404a902860b840f0432100542d5fa818613b684a6cbe2e28c21042330859692a13e9962f9284c5111470c50c1608764 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w3 : PLift (Valid 20005 20917) := extend w2 228
  0x214c30b34410e342040c3020e87cb0b606832c5230c21042ac205820d4e903084108bf5284c51a20a18c21043a8952baa2c096286208543a81f3879c918a409e3888a0b431841f0442c210422151f983926a8596df20611c471c7630c20d82198892062444d36906030609e4d558ee095206102c108b084106ade482e108211d9d343094b82a4278668c5206880b042b59a88e3146a0582e181057c5270a1658dc4a0bc2078215160826f081057140eab0262888a3081e0855a42e80a46184208543ac6f4a175887494ad51a2082115e54d1042210bf9268254b6bf5c7ef2a0254f3850c410ab2f99e386308160854133f1821030c631b4e18040906afa3b43e5f688820dad510428220f1c21071d13070ce20c5c12c60b475f08971301786286308160865f4cb1f145c51431043209ff8a1527d9c38f96238e3441042aeec9404a308211e5410238131748120a3481c3098088acf34a06e86e103c1068b041358628244ddf95c7a303d0c4108a082653504c12474d130709d35078210b6da11328505048130b38e2042c504c2da950412508e38c21042ae32070c4108e2208bb2e16504230103469a8096c58a50d1061082155880b431042398269839a81890a690bb269651a8903242a051a13d7538428980fc31842085642ca4adf0116c491c6104c108cc0860c18b40696cd91391344106970412d101e083478209d070c520408d30c18262da3e0ef0a638820d94831624c3de28d08325619e2d94c1a20e18c21043294efa98f8a20847b08114b1c243ecd01dd14c71f146108215a810cf4486c74891c709a8e8f255f1349420836920c2c53034c6304 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w4 : PLift (Valid 20005 21145) := extend w3 228
  0xe2a0fb651aa049106241281860c5b5371486b233c470982084548c0b041a0943fa69b43f6960b041ace5302608441abf28c1173492ca7450d66883cb19c1d05272a08489a22a48e188215acf4410cf1410d724810f1850c20813127840977734779013c314305821590244c6da6483c74847c35416d278d302344092645b9dbc2c409c21042340cb1838c32a604b1261ca9022e3a38668fb9227a48c207821588810a0c1a87668836583d0c2e084594711820dc441077410cb6892035fdde2b0ac611820d8c914b0c24917290b8a0b31470c410ac40a838a5988d5b026fa06ae32a9627481d8c3081e08746ab1b1d0b63c8c993687da982084565cc935b1042214ff84696b040d4834631bc0b4305820d4104ca4103aa80633a64038cabe31c29011409090c426384098b9a60c09a180ef647eeb935c48c4d13fcb1c305c205821d5ce50f5923e28e18c205821d06cfd15514433dd100c4f1840b042370460ee8b16d8f862da148c0b84208452029c29c814c71042ae5205230c2098215052fc510f0c51031824080c10754859f5c42f982628c2078215160825a203c106e670300ef8ce78ae92298e218e2e28b1017081e0887208182712951124cb1de40a1882156075fd36c6882860b8420865c305c2104220a5fc020408c87b225b2262888a30816085644c25846c350c189b030e26888a0f43098215cc2043396aad72c0f461840f0423112a88194e867824b65040d72d54476650b14a17146108219160826d1083c90486cd3031c1208 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w5 : PLift (Valid 20005 21373) := extend w4 228
  0x4b08606108404121181e5818b99c3a4816208215c450e093ac3d315aa4a43861384208541027a8c14c5a902c8e2c418420865c31840b042298a30816085532ce3ac37648ec61042a111f881922b6d820b81036cd89ced0adf69a5a179294478f4d1620c21043aa8b301618e291874517141608741fff5441c329950318c3d224c1d64410c378c1cf76c69e53c52304c108e609486f55feba2f7bfb584451620e188219f481c244c3c50542c13044c3537fa75c63aad11c305c21042b71238e710c1eb20184fba2e98bb49a22c8e20846b25020a0844021813c718c2035484d61487035055511c24b107245630e18c21043b712290d24686f0a81839261812552bcd8178c2e28d1016085677424e33511ece60da382c108ca20c6b2a26092b950821275da88e8f307a30a18c2058219a0b0880ce14128696f1cbe39eb3870c4108a0827144c0ce3080854030d4843a42cc8058e38e8a17042b784e6880855e05c21041b10a38649a39689a19653a20ca8261612b393c97be308160836220449610729d44368a25709a60c4a174c68254c08e2084c5097cc4d2b746e3ae90c7dca20b0422083f881bc098584488786cea97dda1e34b1c318420856a15039105828170409511308d04b182204 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w6 : PLift (Valid 20005 21601) := extend w5 228
  0x724c30e2825e8bd306d1c5c5131450c17081e0875afa28088a2084783121836be9d11114cf148c25186108219b080d181308314a7a4e194cb14c705c207821554bcacad03c106820fe1a2a96313284c51620e183e10821d90369914c4c53082c10487d520429180878a344189150e94308e278e2c41c307c207821d90849a14f5c60492ad521c92453900b0422c21041b328784318c2470a18c89a404aa083e10881e689014b0860ca8220430213bde7fec8e8a262882118c60982161415026c83200dd131416083630840ce1c1820a8a6b2622e210412a4605820d4b21561d7c464da90a183c10a83061d0faa46c08638a4613141e86208654309820d742506c106bb61288b1061082190bafc92c214820340db7c6cc00f0413102210b92628392208182086384ac79a218e3b184c51c31842087627441a12103da34f48914c08206aee5401e228d101e0845809420836d74f2811413f4dcfcb631be689461840b042ac205820dd0f1c15544c934868530a4582036d0b101f860b0423384d08394a8a41ee987be3121a083c30998870c17084108d018a2201b2096f024161ad747dd81064b16202c108ce91a3842981ae090b841d6ebbe6b423248e1882115d07c15c160837e1811c30503175512ce081215b50135260d461a202c10aa5c8ad968160834107f0437822444ca408 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w7 : PLift (Valid 20005 21829) := extend w6 228
  0x1a50185220883028089a441e79a2101035b6a70d6b9a2c41431842086588ef441f08160847a09f2cd5fae083920b041b30a711b766d71836a53128c2628a18c207821d6d3eb4c42d5511be66098a0fc31840b04420f1fb03b481878a6381026b9287a6395754850c4108d02050a820cf0222e73040ea88d86091f002c0b0098a0b041a86923d186108215d992174d55481ca60f0875681881dd18413041b11018c0a8384e8a184884081b4e804d68491c2608350412b5206102c108e01a611862c18571e1e90d0658ca38e183c10a970413718224327f9d6caf08d2e3e98a638f8a2c405c21043a08df981b448a624b221862ae3c34ae26648946104232aa12a4925f686ec91c30582119ca3481cf5480812499625f28563088a2c41431043a99e678820dcc244c10b04930724c6161413c654c4024810ca582061dfe9a3ab74591c5883083e085566405c106a0827d5c728c40e6841d704860705541e1980c33480df68460f25020f0441d1af98e5bc29dc9e2b187c51114410cf638c238394086b8c090322b3e9fbf884eb2c6108211b8d6173cb22c489e98a72016860f842085578660c238e8a3082e086410bf14c0824d081d51ce3e80b049a2e2888a38620877d2085d531f0c904318e3040951440c21c6820aad9e366d84e102c106a54962083504128209c1338d10f086114 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w8 : PLift (Valid 20005 22057) := extend w7 228
  0xc18504142825609b3d911b37441786308160855679420835a8c0f841f042286f5404e49111450c1608658420835e2cb18094386308410c8457e40611a0901824bf81e5af0e8a34410422902463b229187451c307821904ffd50d723d444cc913c714318420866410a1881c30480ce04c2c24501c30aaff2ad6185244a3082116a304c106dc68ab4fd267af88c2b1d2d89b9b69888a20854143f3c225d20f14c0c20c6bac66a4d7847f2c4106be283c106e261850c20e1d3a3298ddf16709c3082608452149c316cc194705c2098219058fc62841c24813130447c745c10244706a0729507cae708bd301708410ab441c314318420867c15f239d2b42c418417042320e131d912ed708a457404106e21a796fa6234cd4827862860f042ba0e1a28b01bb0041c3309268d46158c0b11470c410cb095b06c8d69d404432c79c91ac7111450c6106c114b2fb75ab624be689e330591c2708410e8104b0787ed12283728031b03f9894861082116102c106e03ac29080694060e4b020611a1ac8981a6d0a3a650279e688b860d2b4d1f647f1c6b1c360845620c21042391a4901b409e10c0989bb69fff6be2e28c210423304a2618c61828353dabf2d09461c31430782156fe93c4fa53c471c410a825feb1263e90a584308f966881840c1076e705111c71a20a182e103c10cb3feafeabe3440582111e082412a94a6a8ca38e8a2228c2058219527745513193474c91464088a308160894201c852ff2441c30880c304120285d1d208c7d738171234550f18d1030903cb4ad36856c4a30c21042312c6187928a0904418382e8e18c2901826d792ce5d11c7158c20845a314f13a402d0c1e085411ff0860e1c3860aed1a819705630820d74b1a00b4318420855c3184208455907f57111470c610821953253a83a29626e48d10410c835d9ec632e1111450c61082157c51840b042a060c41e9f86392e08fba206302ab610e0ae9e55216ccb14e402e105c10aa0439e3a28e182d0c610821d5d2dd2c5e11c7cb1ac71620c205821d082fc1404 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w9 : PLift (Valid 20005 22285) := extend w8 228
  0x8945018220c1557d9c36d285630e18c21043310609c32b4444650bf922c41840b0432ec617144c51c3058219f4c1ca18c1ce08841e24810358349409d5146942c40782119080c265c6955c61573c4692c6108215c95405040c138a18b5868bc690f8a0ba20c210432a32050c3e0845d41345952c41088b620c20d821106efcd2101de0530d134b18224c6853040cd30b18d0d2e6ccdb4303963b18688308410ce0bbed107940887b4512b9e285691f21e5d158c3a2882114104d229812e446722e8dd25a2214cc1af246880b840b043a095f826061040dd7b34711c17e28e18c2104322c104cb00852c406706da1dd25a158c3860f042329818413838648278610214848dbd61852450c610821517081608351a20b47bc22fdd0104220abf9a8141108043532b19571a5245880b840f042ae18c21042370aa0618208838509878aa2833261670241839c08832462011221050463610c49e982e161848536950719030481714160856940c0c30415206ca42c8e35185c51042ad53986b2309aa5584451620a18821d04cc115f35e14305c210422d4609821108afc96d70601c744350bc14c4c507e185c108c87ac0a860e09840e29aba5cc3c6c8e8a2863081e085643c22040933856a0df658f44a058211a891071c50aa8d66b85e21fa9420835247158c208479087a9edfced708824a1841304222c104e282452a41469838ee8c1453551548515aa90a182c108b171fd8ee8d104108bf5812a8b519698b3a9a2628b106102c1108447e404898c1411060709a794306341024adf3b657c44198298e3d18410aacc814e40c21042aa18820d2609b67709db13b070d71430582115883862860b840f043280260ae5e118211110a2278fc3789107 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w10 : PLift (Valid 20005 22513) := extend w9 228
  0x78ac08184086122b46205c14309c35b286f9020857b0c6bdb2107f785bc916a408320410a8f0413c90ba613040c2b81a632898693281e3b9cb405819652808d2584e102c10af408832a43e78a15b02edac2c409c20d821157232bb6c4106820fe0987848183aa210192282697ad11d3de8088a2862085504134a019469011308ef9a353ecc531682680a72070c410aa0826e6033ca302069c1bfdfde14318420845c305820d9c249c20a2450ce0c12a20e5410763446102c108b860b8420846e20f1c221f0ca1432cd60f18225c3c930c2c20e9aa58d638d461620a186c10ca019501d994308410afc606304418fa46b6bac610112ab850c20619ae281121a18f9e3f1284451a202e10821990c7c22031852031428548bae5eb8389962083581875ea300820d41398298e2084416bf1df4169d37469416909f5e788211f8c1ce25840f1840c214d04eab5a117a7d318420845840b041b91300e10c0987ac40aa9b199da185244106c69a4406ef113d619e9a809d205c518420867438580c1820488be1b358067a509460582114104e28069a50162826a9f495c652051185244108a082723943c30c1020494c75505524d1e8c3b181e628821979fc5825d1c314305c2058219633faf5c50c610821558830841088417e0883841553d680eca9a0bc310422883ce1041b898c24518184e9a81708863610a18412c6cc1049435184a30c210433128616518386e8a6241ab333848ce70a7201e08465048181148 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w11 : PLift (Valid 20005 22741) := extend w10 228
  0xe2883ae50240eb1040e1adae6eae38097541c471d141e085792180dd70f4704e0b02628d1050c610821990255f5290c008a220836304c40e54206c919c3fde1b284f1842084458209c470c3737b0ff6f02e10820d88c10685808123213a63e3338160835431840b04234041b658f2eb636d285881b042370878cb08e04308604d0eb93e14eba20ce50ae332483e104c10a8227e98681e9736ba1b041311a086b1c40e102482f02b0832582d0c160845112280ec49a0b842085411bf58560b4427a2a66d91c0ccf11141708410ae0804ce53c5f18050c4106c611820e106a3d30671c491c70c1e860b043320eba22085122a818c08610301868275cbd1115244a30e1882154104c6b0a414d0262469279c3301a2380f16851902f182e0846b08231369220f2863080d620c3816431cd4073910473cd3031c9313086142854482d8b02a52879c910422f9c9a3081e08445035ba670aaca1d142f08410ab44184130422e4582fed88f2dd2b22b071a6218e0b8420884083a8373f5030480d32841c256783a824a48e18c20582158853070c56081c522496233285bc905e182e102c10cac41041b582a98534230182e0694658fe923f8e3862b042b38e5a0fcfa63860b842b0423108394108d9ef401ae0b80d810f29c2b181e860b042b99431221e120216718c3e0a06064882147126260882044a040aafbf4e5706446a02228e188215cc134f1c1247 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w12 : PLift (Valid 20005 22969) := extend w11 228
  0x1c206092be21febc37098eb681608357a92d317144451620c21043a193abcf1d240bc605a184c10aaa7c8e82b082c108850fe68850a0c1b7df611d782e0825551b44611c531c70c1e08650d87a433a29e278668caca1620e183c110842fe20818666954d2b83b18588308160855c318420846e2836ef011db822c81114360846d4c224420f0812a424c968500ad4c50c4108be28820dd416c705011344270688d513b2e80ecc6782c108ea23611219609821e2822346aa21492081ea86c82f7997052304c106ca53b44c18a40c1205230f8a308410ed05ba69e51c214090fdd760384492982cc807a182c10a857fcdf4c53902c8e2b18410a82646ebd514640d105880b042afcca783dc2332960b8417043a179f8c49040671a1a64b83a6908f9e282a0c6a060508223410276318ad4e11e8c34405821159900b041bb1081c50840e10280c9101946a038cfc11a9ddc2344143098211ac53530ca20f7cb2ea945950493670c20782116dc91912470c6107c10c8217e8a672a60e11a09882b27888a2c405e182d0c1708410ec830420838a21850220691a40ef8a61e30a2049af3a9b23f3e9e358e20846f3812041c22031df62ec5abc2548148c3860b43104339a26365b4c20384898d0241e102a161842987b26c039222030ae08b0ca183948269862d9f39531cdf3a4326962863081e086413e901541e4b9c0b041a3c10682efe3adf268a6389238bc60be18a18821dc072812034d511c0c60484820aaeefdf2580491c5e30821158d06f9f7c5092708211059fc12c719cdf12c9bc0b84208362107 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w13 : PLift (Valid 20005 23197) := extend w12 228
  0x10aca090c528a8688d7c278a18c21042b2163828a639684fb5bf7806c4ca908b6ce1f145c518417043a09dfa8404e3c6f94cc20b840b041b33a4103bbbdfa62084c11144108c692863c29020609a6044928342a15bda92e8a06582f0c4108da20e10a088932408706086bfd4baa8b101e86308410aab3cc1c12470c50c16086542cb1a20c21042a09df88204318406865feaa3d7282e083631dc3a60b8a2384170423108226488a060a8184a5604077079f2c68820846b2455078480cf2880c2248141070699323cd1e21a640c210422d28c7cad8c5206883862863084110a40edaa8fb201608443856053faad0f992208358413041acb53046c91840b0432041ec1d1f9428239ee9a5bc32021e4849b6a8d61049434405821190309912009c772325b14640e2382c108d610861e102060d119e80a354e1c30982116274d0b820d6f311a8388e2c41840b0432b0552b85e05820d076fc840a1441060901061981cb181103688cd133cb1612461082158815531c605b0c131b38630b4c2143459dd116b4b128c0b8420856468a54808d3074c206097e032b15f11ba60f5923441c3104322e10820d73994896c508a34c69491be40f8a2087420bf20c442a9af26a8d709404106a6fe7a63082e0847e342b9aad016640ec613141708410cbed963863082e0857a04b1412150fa637fa34866b1a035187451c305c210442ed29a2083414ff042594d283e710ce3898a308160857040e2410c33412c67942064412020482c628c1df1411c33502162452c70880c334c10e1410d75253c67a50b8a28617841b043215a07d447fed3c688308410aac1c3a63081608545ae9c8a6251963a9284108a083424bf10428a3070855044d514c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w14 : PLift (Valid 20005 23425) := extend w13 228
  0x1a25eff6c89aca128c3e28b101e086723811d234c1022882d319140f0818314b63ecceb8050c1608356783531f84b0982116880f041a820904dfcc70a6485c6091861446674a0398b3874250b320160864107f10f2d124c08124438304f8c469b22507387324d10422fe99a3fa483c108826fe0a818a09e592a0e314e040812e34c104943048158c0b042a82095630820daca04931209353281b4351962083656080863100c110f19e1080d114c0d12d694b6a09461c314305c20782199045824cfecc95d12ec69ac24e963441842086410bf20b1d531009e04808d24718235058e34b2821171c65070868206bfdde34af884e58f461430782154104830abca1064ba2659386103c108a8630841088e41cc3d512a4b194707a182e104c10cab18410ab300b484cc9128c308410c868810fdfe08242e68a151939c22481e8c3e28b10410c8fc31041b6a01042c12ec3ea62bb962860f84208549c207820d674dedcef0ee094016084417bf40c0cd2031821c0c3b06f7484b900b4305c2078215729a703c106a4531b5684ee306b082e3ad61431840f043af676789433066a5098a0b0432153fb04048bd009606fd5a02518745058215cd144738a10b4488fff2f0a18c207821191348c1db74c0c628410b18c4db2981c3410153fef05c104c46a060d0b05862902062a018e1202141283b0ea8e9e4e1bdcb1042372818ce9820c13ad07ed8116d9c20836614c3d530c2c215fe13444dba70d46104232885840dce8d07db16a40a32070c6108219570f3a83c481ac71c3104320abfb8321b24b58471c5882860f042b2145286a8a2f91687ae50e18a18c20d8219c0318c3c234766152242f0d638c20d8211b0c0d134c39a34448175d6024955c719022283f0c50c1f081608774 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w15 : PLift (Valid 20005 23653) := extend w14 228
  0xdb409e794098586cb2ce16e1344f1c563088a0f043369238d0881865106b31c3f7b62abe68a18c21042b62e308e1c10819c1a04b93877860a1dfb0386308410af448858501878a098902086384a8870c6983024109a428839c1355e8d410199c2ef286880b042b8387040c38346ee6a80b114688286308410cba28820d17084106a0ef38160837d34328954b0c234f08160c4cd1483e1181027182c4d91620e18a182c10aa0825840b041b4261a261e39489030c1418306c0cca22fd4c178c308410ab3224a622288c108a93960bc309821163fd55b6c4e90208454af2680ac88638e18c21042ab47304192c4a2502e10821d0f13a236fcd30b34c21324c20e4410ca64d10248420f19031728c3c34afcadf6c4a30c21042311a20e1848640047ba3e28820d88c2020948ae2ac2c4f32a82e108211b880c76882c354204e6e2a224a488e38e182c10aa0826550f1442d224851a1411d765c0cb04820f494905892016e28c21042b10a08699e9e95a131450c1708410ac86827afdf5d912a402c106b939620836e083618763add18524591c6a30c210433a361287db2917860f270859304108eea8a41e3281b4b1040509820610841e1837553035c6605d109820d772d3c471c7630b8a0f043209dfc019610204d624e560517a70820d610820d5b94d1c310423ca82064827846927b412840c904159af9e964591c6107c108a1fa682e108211e070822431c130b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w16 : PLift (Valid 20005 23881) := extend w15 228
  0x3c778a97d513b9438620846215018253cf6d51223944591c7c51042b88818e33a22448a4509e4982e0c52e1d6143104228209d43382162968d8fcb430846083531450c4108ad125019c7178c0bc305821904efc10cb04810679c8035890de2759ac326668b8a286308410cd830489638c09e5ad0161040c1361c80b6e8bc605a182e10821562119f591947178c0f042ad6389e382c1088317e20e3b4208314610104185a83ff9bae88413404106a0e48c2104222c104f2c1638a41818c2049e37c160494916a408211a0b0442c684831b4416c547337c3ef0e8a20836354c4c72d548f0638c4301cc1041b70241412a5961185a75e68b9ca1847131450c410cc898c086d824c0105049455f26fe21d8c3081608451c705c2104222c104ee492984a8ae908eaa284268e1882119473c210428610448230c3ca0832d7285bc914640b8a0b431840b043a8638e182c108e262610aba509a43c34020c0b8834d02784b22d89bee217144106ce89260c90a236482206726d76c698a13fa224a48ca38ec611146883863082608a4123f0c724580759d6120dc1682b6453903860b0423282626d106062b019c51aa04c79703606d92c6102c108cc3183a6882c146821b4a9081e92020429843468a38609c0e2ea0b474e1a4d34610821570c6108211d9a44f183656d08b034c805e185c108d463010ae7e2943dc2262888a38620856d10c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w17 : PLift (Valid 20005 24109) := extend w16 228
  0x51a0810204b04d5219a942860b840b042aa18820d6102c1068ba202c106a628c21042209b10b7ac0b8a3861384208552079445c92c5bc911b2456308221092fd66440c27230e4b0358e2b184108ca81830228a0c10204e57ca22c0cc19e94308410aa7c07485e1982228c210432fc2ce1041aeef303e0835867345e3098a308160864223f154c26098e58e18c21182158890470c164b6815534e18033c130319254448e1442c3824235adf6c549982860b84208543b9a73843491620a184e104c10ca054c10422820905ffc23080893043c220f15d5f6d546f629a8281284108e6d0219608840e50a41e1076aed1d510640fe38c238f8a2863081608850c8d819744c516208215059fcc19d45c0c9b8470c50c4108ce384141030afb03a2358e1b840f0422d54b4560b820d77cb3f7c310ce3898a0bc31840b043aaba58c20d8211040c1ab6a68c5e58f3920f0422e8a13041abc605820d6102c10885f7e20810d01833fbf386286708920688308160866a44187619c1636e11420b53135894470c1f08410c8242893c5fda70d461430582151e0834134a19e2e07384514d11640b10410cb1b4c1431042a042f41edfaa60e13021e29a2145055f214776f0d461041ad104106d218271a50a8275e68a7204108ba97f485c51a20e18c21043a091f9072422078c41878280839a48e98a6b670a216104081024ede3476c531c50c4108ac54c1431840b042ae32050c1f08410ab4c19e20834157f40b18205b58610f18114c0c604f2c220f4c1081ba655aae2ec668c2104222c104d05864883bc11a62caaa20e288806182060dba3c2ac3e52861082115ae2708bf30614911141e0865e844f171450c1f08410cb8613041a0dbfaaa04183bacc94846a670a18821159c91840b0422c205820dc891071c341107fe17c260826214c2c560bc9cb02a6e68820d9412d33456024501b81b7109ce9a2d6963441c31840b043a085fba08e58a690f0460899460619a610b82e307b480651a4083024981bbf4a88d128a222c81620e184c10ce6310102705bca823c5688b3205c505821540e4d1041a07ff86eb7a0e7ef89238f46098211bc1303399708 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w18 : PLift (Valid 20005 24337) := extend w17 228
  0x30ad5e02f5a199246102c108cc086d5d49aa2e11e889992238e3b1816e28e18c21044a091f84b2858ca9021e10304c3a4a223ea68b5204451a20e18c210442bad1d2b22b1861082150cea0e78c9a589461620a18c205821d76308211081fcd3ca0483064844c2385412082b712148754cd1fc71c3078215719e274561138b9ea0b238f8a0b04320dbf90784282557670e8730688386308410cac405c20b8211b8c10a54840f09761fa6c08643a229c8058211c4411668840f54130f34c3130d1f99c349a68bc61842085622070891070d904f3813040ce20f6c206ea0ba220b7688949ce17141708410c820c1d226949b40bc3143104228e38a18c21042ad1061082116a308211071fc90c224440784c1037582cb24810784410318420b6492032511ca14145c64e809854e1af2417081e0856c4d514418a3603c640b4c25086c60aa11dd36067f4d1f1470c17081608650d51218b00a66a7fd6f8c2058215072fcc3d70443cb0441c21451c304421618c31f2591c60411020442da58120a14130b0493071e8af47507630d1070c1708410ca862083676883cf041213044402069457698e84ce1a20c21042aacca128c0b0423b8c122c44eec8ec2582c106ca18610820c2b6cb01ae2f0e4a620c80588a2c410433e8a8041022340881a6910a1a1d387ff5710e260a182c108b5186108211b9630709d40f4c2548 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w19 : PLift (Valid 20005 24565) := extend w18 228
  0x428206ae2ecc3af8a183c106a082558c38620846e1140c51077c6cd1a7a608e38a461c31043340c09840410ac6c1afb22b2268ce3898a2085711c3408f44bd7c2e0826304440b3844d314540f6480d60950d1916554471c6a303c108c61aa2b0124c2e91a62612408e1b2090baa2b0992606c60baeb8a3206882860f042b38c0840838756f138b0269f235850c6105c10aa3222a6383268e3ca1042a95e19560588286208558825cdae088a286308410c820c3084fe60e102041d758a32cbc358e208353d5345c514305c205821972491620e18c20582196880b041a0adf8881eab01866c0426cb0236e9018c292194318386b0a19e90863e688e0c52102e10860c10a9b0b4765e164713144108d2c0429a806e869f699b970671c1e083652d318810755eea02149385bc910423304088714608392e30d04c7dec04862113faa42605384108820fea1e1856b66adf2f1083258820d614905e184c10881ffed1818e690a1e1835955a9cdd18b4504ee0c68995055fcd13141e0865842083418bf04308d0470c9c1f50cef8e18c210422a18820d9c6050142866a31a0207d3870c50c6108219420d94c6103c108a87287c51714445104320a7f84e8a7a42821a38135ae88581e617cd71673680ab53070c160865620c20782115c15a0223284cc91042ad6c74047c67095f3017081608654c71041a15bfb0204fa3b7504766b4c5359a9088a58c12070c16087413bf54c1c315a12208ae09d1c4fb22083751073c120f19b12df54633ed11be40e187c10aee310f8ed20606110594d1280e4881b4e8221410a58409cc9ad31247128c0f84208545820998240c0991081c2113 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w20 : PLift (Valid 20005 24793) := extend w19 228
  0x125850c671e0a90b18e78ac4ce11d94236483d0c410e823fe110b96f0b3de2980425bb45915e260c21042a08df8c48e1bc82013a086b0c618984a385a4206aaa24aa2aacf5405c2104236260a263431018428301613020e7181a43a4916dae2628c20d821189030e0492020d730d30ebc201cfa62c4058211d450c605c70204d2905211053444901384208547c21041b935040904290782098984208fac086b1c6181ab8c097f785630e18a183c10ad6f3a99c4a8a1e8b081c08af9ee9820612b60f756874e55a8347284dc911524610821d04afc43c60555c71410c279c89c6b7c6b1c671c16860b042b9828083868db0d212e4098a386308410cc441692a29e102604b96ac6bba2fe48e18a183e108219c0b0465e3c6e2b83d8a77ae22c8128c0b840b0432089f983841336cf63ab08a18820d90c28d1187d50c1385d91a69884d31061f7c160835e2403c106826fe604882604eea66d6198b9a42b18160846f3815df09bdb1a2c0c41278c2058211a981df14c50328d2d365411b38160e0980d338830338d2021890c21942c70858214b977950550934c5630b1050c1708160875a20e18c21042a98a2228a18c210432be93406d1c160844197f10f28505b1c1443062d1e49c2fd2688b2070c50c6104c10ea3ad3861082114c3fa55c5652c260844183f1837d26511d5d34634917141e0856e20c2c24101c140c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w21 : PLift (Valid 20005 25021) := extend w20 228
  0xf14470b4580d238851a4a04023982130d8d2be4b7470c61082118885071883ca0413c659030f18130b47ec2a83e648d1017081e0856634c3d70c32280e88f9923a2888a2c40782195c509820dc4421208110e3412cb0d27a9c39248e09231481714160866d21c2961d0b70cd71ec5344106c81b450259413081c49860692a40c10abbe8b060428a865b0aa3dba682c451c31042b698984ab89b408609a97f75710640e182c108ab181e0836b5ca50439515c1c52043c23100893071d54430c130f4cd3071964430c1b9b500ac886384c106aae6fa84f0881f355063a503c10a831fe69258e0986343181ac13af3ea620c538445104232a0216088b9470299409018c30a584308384a5d0d620621c3b22a0e182c108f4f021946a061451038609822e0a040496cb405f5d3c491c16084665443022d1a29c2104c12c943081e0856605b1812456f12c61f2c75a50ba920b8420866c08a2030cd2432ca3083c5049353064d2c57a50a46171470c410ea0826e44828124f59a308 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w22 : PLift (Valid 20005 25249) := extend w21 228
  0x18a04c0c53022ee7ace1b1244451c305c207821950c4106ce1835204e35c531c6a30f8a13042ac21041b72b00e125d6f6bbf08d8920b041b5aa61e904a1030222670e8e50e9b2218e38620846240f3d925b0898081c50441813441c9302410c25ed0fbe340160836b0c94070d140c48220c1c220409e2ffb54538cd1a202c108ced1a62e891ff4da1a8c26285e103c10adc1083a62882060826170a2614918616288e0450a38e302606ba4c94b7c225079e26288c108f65101a88d4dae2e32870c50c1e0856809587c531025346102c108c43285a4490e1c0b06041082063876bc64d6d08c46a20b4310422c2b6788439a388e2085414bf0530827b35c99ac03574e907786ec91714160854137f343282308085047096b77dac335286149128c0b042b7ac49638221619269ed8a80638308818a23819a61610eca5626b8a22278820d9882cf0903cf48411258940328c3d618c0dc1e4f1f649c25f285390308410ce051a60e13a133295758471c58838628630816087680d54dd9a5a77c5849128c2c41842086721810c20a35d95d1cb4286308360845620c20582110e151c2adb85f12e40820d17084106b088501252470c1608641cbf48830225810f34c3cb68420f184356319fdb4209287d902918588386286308160897c68140c09b37c6d9700ac61c3058211a8e24c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w23 : PLift (Valid 20005 25291) := extend w22 42
  0x13df0481c21441da0892c7298402084306584106040c73bea688e4a1a8c0b431840b0432ef201e083573942e28d10170816086453e09faae268a689c7301f08410aa77286108215086fcd1044823431853200835c9982759624128360846524b ⟨by decide +kernel⟩
private def init25292 : PLift (Valid 25292 25292) := ⟨fun _ h h' => by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w24 : PLift (Valid 25292 25520) := extend init25292 228
  0x10d4be73a83a282d883860b840b04322c104d2cb0386094761dbf745c33a022bd3841088f0413e849caa5127c231db385990308410af020e102406b384049103a62a8f9b3e260135e680cb44e1a208215041fc510214c3cb68c40608431e1502062582064443cf3413120581d10a0db5243546883860b430782154b9020835e0c53ec0ec0ce15da60ac605c21043a0cdfa2c0619a416d0cc2612eabacb5616640d1070c6105c10cd5018d020a071aa0879240e5b2688b94ec1a727705e30e183e108215a915020609678254a5f05c205820d4880425dd12b94308e2860b8420874122f7385309835184c51042af910dd8ef8e1939ab8c210432165f8408658d09650429878a288102c183928901a5c89cae3e2898a308410ac432219652041c32a2061212926a8a933068c9148c3e28b8a0b043bc86d06f5aa3c47b4878e50ca38e183c10cfa63411ac266982048cb7a332f8e9204106ce3874b11d110a66094614305821556303e103c108e4826123a06bec8d3207c505c2058215a8620c2c23100d530339204b4c23040c50540c16503891171c94437827f33d4c4dc907c20582118940c25501d21586034413024a25290c1154049491042350c4907ac28ed0243010c80e9840a63830a80c278d2923ec805c2058215610820d491c52308211cc506c374bd6174fe80944a158c2c40582194452c7c51a20821504dfcd0d704c3064851c3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w25 : PLift (Valid 25292 25748) := extend w24 228
  0x1a0885121362ebac6e8f130d2142368088a286308160874123f1034afbe5515d9d4450c260846b0840cb2883c75553077a6a5a957c431c4106cc13061e70263e5183b44826242b12be93ae8a7204106ca6369c26101342181869281a233a9d019304f16203c10aea2063860812e9a0f07b08a4605c2104220984ba8099a58b8ca0582114061eb1dd10422881ef5056ad3c1e0844247f14c0951086c110c28620c28e20309c30c2ac24acc05820d8c53031c16044d534408d1081d53074c604f29a0442c28306092aa60e92053903860b840b043280923084108b91a6888a0b842085557b5ed5744d24d16203e105c10c8204876634da18240c210422a10d5505190208453d246103c10a838cd0a97e08a6044a07945187bec929b62c023408263e4a839e284d658d21a3246b1c70c410aca38409260e10898eeb880631a1b45108343021b67182340a020e2857540690a314a20bc31840f042abf204106ea08eb8421a1d4a5bd31e03a80d104108a2282f0c50c410ae8112c0e10c436922614869231c814c7128c38628630816088647923070ca14c181102043418276641ab0e182d0c270816085548c3084108ac41c31840f042a2c1049d5cd13c67650e18a182e103c10ca083417ff08e10c0c304b69ffb604241a0389e68d1070c50c410e82450eab2d0ab59a0b041aae73070c1608541d7f30f0d74957d8b00b1026083670810351ee70cf4a17145880f042a82ca1d1450c6102c10c8b8420837a04c1c115e05e805b18d2458820846840244420a08131e0fef68694916202c108a450e731308820d049fd530b56998551f91cf18420846608480748d6cf ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w26 : PLift (Valid 25292 25976) := extend w25 228
  0x29a1967121a27fde0b7853903441c30b8215c037411ce7410c604c10244c4c24443c60841c21683de788a92286138417042aabc42155e151ca80c61a78824a13a40d46148c2860b04520fff8c09018a10359f17f16c16860b84208459e836a02c106f2226a8a204c7234c6d8a4ca05820d99615e30ec85f0088a2083656c71aba6d1504cc9128c2084504131942185c241078409746b9b2fc40b0412b10160836910c0818604ce7999e2f89461a2082114066703e102c108b03c9e13041ab106102c10882b7e31a6162820e8325882ca194705b1050c410cbe648a182c108b5d9620837d144143a48422b6be36248e8a0b840f042ab5205c51042207ff84430b226109aa81073ae1078460638509010206a4bbe5dba2cc809820d50e50ac6058211567983e28821104afc630f0c10852483b2b6847bf3c5b2982c41840b0432da38a188211044fd731c513445e30f8a0ba20b1070c160876b6495cf14253b4dab0a3205230a18c2058219a031820425aefa036696358e0b04231be7303bc2a0404288204684fb14e17f244451620a18c205821d904685041d5e5ab16e0de55d2184130422154c1e3c0f00fa658b106103c10aaa973850e50a182c10ca0d8be9ee011b245c51042a15bfb082c31818c08a80e102060945c8ed714ae60820d57bb9ab029186880f042afd43de2d82c106834e3cba2d0e0920b8420845e3d344b902918160864297f7443c224c68130709d3030ca10f0891474952933ba3acbc35c39e3b185880b43058219f0f0c1a58a6d414c705bc61a20c2104324c104de0b018492af8cb08c0432860e5b4b749587790218e35186103c10cdc420712286d968bc1d21332474507c207821599c21a1518d1ea0bbca1f3246bc91e240ce38821df9130229d30b6895172484c718d1cf39840228421b0850d2 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w27 : PLift (Valid 25292 26204) := extend w26 228
  0x342645a739ef08836cd6188cb05a182c10a8227e1a408a62c49813cd5f1585a3983084108c810a4903944261397a0cd81be4088a2c41c31043359aece74076ccd13144108c441ed8a216b3222eb0c6401bc21811260e19261818a410b0c61692a08678ca8850283810cc8650209e58a9905a23d9cc1be40821195120f24d0c634421a0dd452f0db1752b446108211b892d614831b28410224c19fa9d79db1a20a183c108c838408125a7e6a881168aa0b041a84bfa23440582114104820fe43e1048da95aa26999e3081608466103081b5696315962628e18a184c10cbae1384a302e108215e951443d204408525c1d91131dcdcceac0a832783e103c108dceb863c28240681432c50c20f0413194288b420885028083bc40878cc067821a14f2aa8946131450c1708410cc8794123d006ae26e48c205821189120314d1c664930a3911c308d0c13333b3f69884104a861b041b586318a240a038c50238469858c6ab01e2ab07a15853993c6a30b10410adc8861ba60830220e19c12cde9e3ab96338e262888a0bc305821dc031c339b96251963a6489e38a18c21043ae8a20836f4810c734c31b0880c6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w28 : PLift (Valid 25292 26432) := extend w27 228
  0x6a01a668a594d063d2b8e5e5300a4ca1c305c20982150488c11aa27248bc610422a182e10821505cfc72823440926074863040d205728630829d1430c53ba37aa88b4aa22abb387bb2c50c6102c10eba82b35ae88e77a5b23a9284190248e30841108497e1258b1ea8a179a2b48104234827a411840e8a2784e84f7567f5a1c38a1ac200c2882d0c6102c10c8247e60c730e0631a184082b9c508e2cd1020c086b76ed7d5804492c74517142e085781027892c309d20457574425af5d5d1a9244ac335414873598315963ec817146880b0452113f9021e89a6144a061509882e09078e1a2bc363d7875ecd07820db5810e0843033c3bd34f225786b73f15c54f4d1e240e18821906ff3c3d60660fb4c651c26084410604a147cbfba37c805820d610820d4e4905820d4c514318420874186e856bf21c2820409b11fd2db11d940b8420844582094a92fba5c02e282e108215052fd01c72414c241af1d5c76eba030a4880922c410433d8a0885aa2060c1b10f10ae2918588308410aac40f820d640f2ab0e32b521a8c2861304320c1f842b838c1060408282488670d1923e282cc518420865651f445c505c21042aec61041ac21041ad6c663cf80445184208541a0fdc1585cd9826283e1082155635aa8208442bbf31b081224d1158591c70c1f08410aa206501b593416084410bf1881071810ce04204b8672bee6210412d96678f8a0f8420857c3c355a982592862900f842085620c1877a0baa591514cf1ca4082116bae3c0b82628c21042a1412fe39a06e88f3278ce385e102c10ab081e08341057edadb5c6aa50c2078211160824782110bdfc44032d1d73442c4d1c1244108c43830a34eaf3c36a89991405025082114104be7963084108ad728471c1e0845406a41b4286208441b3f2021412130891062480cb68d4070441d31850c204845db2863db1e5a9c2f185880b840f0433c0c09840449a20c1294eacfc60150ed071bc323a6a6308410a8297e208302a9010481010752b3e6b09014298820d5880b041b71a12dfc35ec8929239481d146108219c0b29a24c68258e358d6c5e302c106c4890332696584a898b715e1bc4b1c3058211b446034811cb ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w29 : PLift (Valid 25292 26660) := extend w28 228
  0x69218ea8aa1e128daeccb6266cc14e408211b8520f0840c219f04eb977458080cad0c2058211e883061932896ac380c7541f1470c1708160867614758610329654438a050093451445e8ba02cb4c19c71042b9ba488126d89e26b285c50bc205821598a466ea0388f3868813840f042b5122068826220c2a9ba72ae20e48d4605e1882155c293c6832c41900b842086505134491c6103c10a8337e28240c08a98e3023b6ec083492a9bc11821e0a062208102641ca02f74c1012416084504129aca17e40a18c210432d1050c4108821fe68354b11ab0c7a54070c1f08410ab8630826084762441823442c535708610b4c91530c3ab7da888e38b8a286308260865c305c210423516caa588638ec613141708260866204f4896041c53600c24031813080827dc0e42ae11dac9c232482c108f208678249072a2a01b9f860d8178de80c21042350c40e1a26963841513cfa4db1c9ad1d644106a81f9e35184108824fe41830441e30b010f9a28e304098f0a4b631a4a61140a018c4063826087a4208d04f34a29998051d3d11a56608211f486c224262caa75c7f1c70c6102c10ac8e068826061030cead678b499a2c41c30d821517084106acc813145880b042bea878e4aa42ac65df45a10853450c1e0846b25020e2890ca5913070a010a1442d70451c724460f ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w30 : PLift (Valid 25292 26888) := extend w29 228
  0x901bc338806a8a1965305a4122586cfa9fa3ba278e0f041b30461e51a8ce8e98c574e10c705c20b8215b8204d829cccba2a248bc6058211771d3c4ae4d05c21042a099f889022b0125f89e2939626282e102c10ac4508c2e7a6b8416c83e105c106c408830420ed9c20653a22072ae08186e6ab40508da02b1870c6108219a843c2040dfb4c795746882860f042282095b7982c8e20847a28420a3504c308510f1411d3ca33c974651c4f1c44505a188219cde05c4024cb2703ea30c205821188a04f39d10b1e176b4c4ba90a365888a2862085631851d00a7c2c08833050c6106c10ad838408240e853ce15e9428c805c21042b10e296d6d5ac23566898a3081e08556cb5d31041bf08e0629841eb0840ea8a38671038c5a5b610ca5884868f4591840f0423f184049103b62a0384888816092434110184fef100fba3cab53d818a7345882085411bf14c21e044502485453286b5d111470c4108c82146b0bbe0b843e29714e1141aa21c73868c91c31841b043297204c507c2078215040c1056785bbfaf0f392208358420835d1450c1708410ab084106b14810422113f824066887a65102042a0a9ae0cb884104c48183026a050c22e10204096b1537646f3c89b031d2841c91842086564f9c308e20845d69428c80582114605290820d07ffc24070888367892ed9165a60ce382e1082155a903441620e18c207821d50773c6108211056fca0481c611c4c250414123ac5016f24f149cb1114688308410eb08560837e44d0cb08861a14830b04151284430a1940c6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w31 : PLift (Valid 25292 27116) := extend w30 228
  0x412c255111a44c1161601067881d318130b42f207b028d963081e084661553cb4830a081b54e688d9a58b1070c1686170432dd39a3860b04228ff15aa3d79384f3a70d101e08656ede873b00a36583c1088507e20612efba88b2134016083623032830408103687983e648ec6128c2c4184208758420835a20b1041088347cb3c5652c52a50a189c10aa0677d4110c280b238ac61a202c110bb9286d1c471c6883863084110841170cd7ec0810c8189ac20631a09651aa84f8175aa215f384106c67c228e104a731ce3ba259daabb6344234816c407c2058219056fcc10366cd11d6c568f3c4dc91847078215ec21170d130c0cd10c18d20c4c60445c180838d0d2957ef646b1c7451314178628613043ba04dc87afb23bc81431042320e702f96e986161b60e13ec897ca09820d98940b7d1347ed0c7a58e18c21042b50460678409010c216186082860a94658e4922d4813146102c10c8b840b041a142b1e7abfd784c51041a82094106a7bda6a8d10160845293daa0afb9a21d285d4914305c2104422a3ac4f3f8a18c882139dc70ae24897a63e288211bd334510f5723421cc03084106c48b062c28262611838c31a1840d924b1594b1ac713141e0855e6ca8c5b1041a07ff84a283022207baa0ea754e122cb13b943862862086670c120368130c5852073ca04b7892040de20819130c1cd0810206e4a4a160656e703c106b1313481608350412a1ed32b8f8a308160854173f30728c0c265410304d6f619e78043c91840b0422c21041b70248ac06e2ab234e96338e20846b0c921c4853033813080824d6b9ccd710d3a582c106dc6883a05ba5cb60ba20c207821198a8034c610729a10434328fd08a6e8a9cce18e40c2058215565c1a82c173845902085417bf ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w32 : PLift (Valid 25292 27344) := extend w31 228
  0xa41831480870a083b28a084ee8d10610821170c1608353144106da6061a98ff53f788628d3c1e083731410de46f5ac2232826083631c50ae1ea37e1804b56f2f6c7d2cd128c2c41840f043ab14a1c92458491f14410c83afe61851209078260658220492af3561becd2a02c106d612a08e1ac086512a88fbd00e114a88331cdb87cb08bc61c310423532416992c0e122608982408d8c69078a61098440e542c0690a8a7d851706090298e0b6208215c4c3c204bdefe989f44e178c20845c8593cee08d39a30816085414bf54c2c209010b0443c224c10a84810e18c0c70943065441cf0dd3564ec0bf2061082118893060846021811c20483da0842ca48140304c10b5cfa6ab0c326f5047250d10410aee2ab3489bb6283d384349148c38620867924b1c52041a9651f53cdd184c4a42da814858a503e104c10c8297e122529e3b23384a30e18821594339224b3ce60f0857041c10858204143a517fbf6862d9834405c207821566e50c2104228acd3f6016083504120810504cf0ff5611c7111450c6102c10ca462682e102c1088b0412b1c9a286308160855174b10422f8a30816084408948387f2db5480de1501054916b4c74f2c7c5104231aca10992098321b405414b244c51431042b1b44b0994610124218d04e799a2ca9628c81a202f0c160866a20c1925470c54070cd05c1c654b441a3be76a8c7204451842085528c28620846b288203 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w33 : PLift (Valid 25292 27572) := extend w32 228
  0x10218e0d1639a2c094611141e08458420836604830f74130618382048d9ee4f7c2274805820d5883084108ac51ed4160f345c51431840f043a3563fcf125245c513145880f840f043a0dd9d1510d84610820d5fd4d1f7246882863084112809530697e6b6b0ce0ebe4a173942b1874505e18821990354562b73d3f310a638820da44150e7347d698248e3e28e1882199c13481c641728a34c18a31408e15348d57da54d914c705c20982119880c274d1020e083b96e14d81252461082111608257588ccee0b106108c10a874a61a02748158c2e282e10bc10c8bc305c21042a0253c197faa4a63a4c0659a08839ac0c8b8e78874a1a20b1016862086640ce34f2c2103089304192e375b65f1f1470c4108ce10239e2bf6ac3adc15391f571a5665ac38f284c51c31043a0b5f981964886062b218450278e09821e90a184682424088b8e29041668840c2bffbb33685ede70acca10423908586298e04ccc47cb222b01f5849d2c160847a34240f7c7590588a3860b04232869941396d6f581444b1a8c22288215b4c1c5143094be6a42748178c3862085624502138441c309c5030828544f85fb029184a3082114686855c49a983518410aa62b9e2083416bf34f0993081ca04f3cd34c1cd2070921030c250349e55c08930c18111b1812530863082c134408620c4c50aaee27265e1cd37a420835a20820dd481d71446070c3a401d6a89eda7888a2862085413e4635412e409460582116881b04220adf88a1c90261a081201d3847798291870c50c160865559425184c51114410c8504d5a0966d82d88286308410aa1a4898a308410aa8d2a33687470a02de48b8a2860f84208943c97883ff ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w34 : PLift (Valid 25292 27800) := extend w33 228
  0x973575fd58458491041b520e04a75ce17e40d4609c21042b1024a03a260e30365555057f10d892278e308410abce963e28e185c10a825fe1337287dc91ac71e8c25185882087698031cd25f19d35f5312899c28596308160856e848106154ecc5318897a420836551b2d54041c221378253e347d7e11869e80820dc4111764440e7501cb088094088485b111458838628620866818d1445910534820e2d50b7a42232853900b840b042ab8a30836084533246108211f892c326c0e58ce38b238b8a0ba20a18821d1e0826a04940315820e7812d609db2a73645e30c205821188c20f5840c264921208930f08d3c21810d30885c61881c218120b3517ce84c4d7154c999ab433b287a308211a8d10256120a0934ae7c2e09292351870c160856e3136c254f1c322e0f9407d453c7f1c1686308410c9304138b0614ea2b854185a148c251850c6104c10cd821c51022431060ca9861430223e51240ee8861e1206265185ac482394092434c8cbc4db15a16c882a0c389a28613042a081fa050c08630a0984022157467aaa9bb826b2850c6102c10cae28820d04dfc10c748411228c10204d50704c40e2853c34810c70582034413db ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w35 : PLift (Valid 25292 28028) := extend w34 228
  0x2a0610cd8f2334ba3259386102c108dc1bb3967ae3cb28614918420856c20754531628d20284c1060810ca3900d75427047b116c45b07d5919b5344e902228821904cfcc0892030818206f2bede5a1a8c17041a83520e97016860b84208554307820d04b534232962112052a3b00820d0c9290b2b70671c7451431042aa1ca1a202c10c80969073fe11858a1418a751a46357c56ff3c6106c1088252534b5b825a19e238e308410ab86130422ce38d104108837402afb6c531c61082116103c1088315b0c57e086c4dd1f604cc91d240f46143098219d0c0c1a2678ce97887db2c671c76303c10ab1a7fd587cd53c1f08410a8337e8a240668878e31238488b016088406a5db298e9204a30c21042b12460e52a69830c68a08fa4e126d816471d144108ac41c3184208556987444a30e8a2c418413043a0a1fac6a060c102d9e89a58e10204809f12b225184451c31840b04329e382c106a0827110459a20f0cd40f4c130c0a109438cf57144b9c248e3862862086700c30420a09ec03ea0fb205883863081608654640d461c3184208651146883860b840b0432091f9010228e104098d9460651a60eaa6074da185244106c61960810204e6289eb8ef2070c50c1608550412816f52128940b0422e18a182c108ab18270826084416bf3085dd0584812443d61420684bddceef8b1050c2608457f246102c108e812269e39c288131dcaedae8e18c21042310a090102606702620512c0e1a6f0306eb8f8a0b840f0423130204a8a20e2ba21e89040e6c240e53260c29219609858611a382565b3cd5d19a1e2a09dcce1f6660f120410cb441041a0aff9c3ae800a63a2962f18588308360866e04c08587061ddc439ec0a897baa30a48e188215611c610821175054d5c4a30a1882155a7015d6c47aa708320531c410caa410f584d6502d883862862087404ab837ff05840314c30364c0d22887cf181103 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w36 : PLift (Valid 25292 28256) := extend w35 228
  0xafefce1d259c2364882119416d72d099eebdbc2f1870c6103c10ad4339e668ca3898a28617840b0433228712335e7a2a8ac61a20e18a1882199141412494a9a5c1672451903a282c10aa9181f08160847e34931335d19bc79c964491c7a30f8a3862862087700891070861041c16070d105c79e2431830aded09ab8a2803eb89f66298d3205c507c205821d04ce1ad210c705b1017860b042ae552298f9c9a38c81b4707821d0a2da1aefc58073905067500c71c2861a91f4aaa237a42a8c209821150c4106a08247c207820de9c6038441c304440b34530f8603cb18d21a0493062410d20493c24fd7e85b8334d9e20836b24c4c748d0ca141a8fa9a7cb08b102e0835d73ec99744efb3c410882afe81e38248e9624baad8db922083640826cc8f4c5ae509238f8a308410cd42101205f61ae368e2628821188a202409ed01b82228a18c21042b226712836128f7384e1cd1dccb16208215a601c22883070828204a229e952f8e87306102c108a8620835b92bd547451042298a20834147f30b0d2082820aa7fa6a9de16b9434405c207821543e73c44516202c10aaf84c158c3441620c209821d7451041a0d9f8851a49690229483c5f5044902f1850c410ac63855f65967b82bdfd005d10588308160865714410681ffe2821bc8881a410a40f09839e08879c092315563f3c4a3088a2c405a18c209821d610820da0254830648c60239811b0844ce1883c70441c204b02ee560591c50c6102c10ab19f385c510423b94c8811a6ae31a40e18cc0a097b6dc96462b4d05820d70c4106d691a420704c18f3421818a8161025a1777758611c5e30b1050c410cd0386102184081020ab6aaf960491c6103c1088b840b041ab5205e30a182c10ab71f02a8e238b1016085413912a60378544905820d6880b842085422bf ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w37 : PLift (Valid 25292 28348) := extend w36 92
  0xb0a41ee829860983b6c4aea895af521041b396498206b2261cb1878431840ce8af396b5059b6d11840b0423418184e76e906ba238e0b041b28258e183061d3af7a5bdf1fc7128c0bc3143184208741b6a5e888c922c41430b82151e08347820904e0eae0a6f8ae81a98d4658a638c210432c36b298b8a0f042a0460c1dbfa0384097e4c3d4700d63ce1c9244451840b04322e10820d042fc904c2856508511f2a60a7204108ca8101821ac268bd6057491620a18c209821949216909e3888a0b042a5c1048277e0c058e4888042a0634088b840d0d7272c094611145880b042a2e10820da8204aa721955e205820960250820db8206f2f43aa2d39630841088b041320e18a60612941feae20fc4158431c5c51042bbb228e904c983a75962964883205c51c31043311a420984b9d1e7b7804c516203e102c10adc490d142061024d9c0812f0e52076302c108a0826e ⟨by decide +kernel⟩
private def init28349 : PLift (Valid 28349 28349) := ⟨fun _ h h' => by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w38 : PLift (Valid 28349 28570) := extend init28349 221
  0x207840963660acca166402f0c160855041329079709281e131e8102ed887b3b066d0f8a2c4058215046fd90d64810ca3444df4813c265830b7a0aab0b310b3206103c108dca8838618132b8ea63f239e2c41042295452e6d801ee2888a0b620821904813000e2f82d0c4106a684d018e943518688286130442046fc1bff8a6881326063a421051c09ca2c5cb6d8a184e10821190d0a15305ca697845561e4cdd10b2cf137245c5104322c451a20821104b8d9dab8a719a34407a182c10aab079e3082e08542abf08809dbaa86b42275384106d0b8c60878c286524c3748421f3c1f08160846644140268420324821a04910708810724121719c82979fbc22328749031481840b0433d18c0cc84093d7caa09d94d2124705e18c2104322c104ea426a8839acf35c8578050c4106c610d666114faf088a3862860b840f0432c604a98d320610821504afc42c70445c209761ad3137e4f05c20582119811060443c60832deb1ac5c130aa83db161c35571939bd54471fa90e18821d56a41f6d0c218a228ef9e26533858830841108799f136fe220186081b46c5016af344f1c26084413290eb23785880b84208453146880b84208645a519ea7b787526a03862860b842086488651292c95d1024b18420845431041ab1061082190332e0fefc1703168cfad55a178d4d54640ae9090acd2177734410c8369787f3ce112bca3571620c21042af4f63501e08442cbf45980a09085853104e60f46058211951112143580c74b02ea960f041b28658a0838b65650824a1d8c2e28c209821944f93c6108c1088622fb7a78964a1c31431841304322e102c106826b650a1ca1f724454918420865f5d34470b983081608756c4fb5444518413042a0863422bfb822e098e06327e81e7b7865d982b186102c10ae461e10504ade67e0e620582095b94d07c210422e626f6b8ad99a20b04220bff8a48651281612218706b2c4dc198050ed3c7324d05e18c2104328320431c5e30a183e10821d040c2ab553879c9112409461620e18821d58813041a8d59a2c410422e2f305932c6882c41431842089404c48373f1de6500cb04244173c5e19838f285c51042b4a010682ff8b57801e08262344182651388b5d1444b05820da4c5d668b6ff51562e110a7b447a30ec614310432081f901aa2189044185a5fad01e789c2932858820856b34910f14d2062810c204c5032880c349c0c72c126441b82e8db7304a30c21042a2e103c106ec42670a28a8d8ccaa2118501c310423384892122e6288d244e1a20b101608567 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w39 : PLift (Valid 28349 28798) := extend w38 228
  0x79c542b84093fb3ec53845230a182c108a0826b0491c32881024442d23442c2068f0535b2f8d1061082115e30820dac620c08d31b4ca3131c904328210f089510085623d90b6c62650f8a38620856d09090cf925f1f1416083653ce08c0d718811b54d1020480cb04420348120f3416138481c349011714c6070850946f9c21d2845902b186882860b043b58e4b04063867c199bd910be60f461842085561244106ed0065a421650481e5a269870c20e3122981a46ae102620196e1d5dd6182f680c2078211a991024186ddb5e1058209882495c64d2710e18820d94c3cb06030e1413c21811958e0aa09814e1430b8211a1a0441021600c24d9d8f5dd1844b1064088a2085730420ab08ea22fc814c718417042abe4caced888ca1ca40a182e102c10e82c7e42609898e104d309d21f7244b90218e208569202045d6d3347dc9158c2228b1050c6103c110b89962cc962228c210432c94da22083415ff3410c78614132513c244c3120857cf141308bd0113f9c2228b1050c160865a640d104108ea6885b409851228818c408d820909a481619aaaeb6cbef8c20d820d98120a05870b060712159 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w40 : PLift (Valid 28349 29026) := extend w39 228
  0x207a480cbffc0e5a161159545882860b8420867828d1443863032c22442c110b44536c436a8dd6575058830836085412476d2a8f2ccd217e4082116882084419ff09bf7344834d131470c160856204c18d34c4c120c0911504538b9c263962cf284108c4118bbc31098e70822c52a1a468a5a651840693040c1123861b0b61a6262c50192260b39213042bd0218c0942cb17b24584914c7171444505c205822149491a20c21042bf2280858429078a41e584606a6ece98b520651c58813042b40490a3861282061875061e90a12588e4a16f2459c9148c28620884103788aa02e2888a3862861f0432a18c20582114a1f53b03c4edaa8a574e1d1461082210aafc81022430681b3406399822284c108bef5385d7887cae70e186e108219060fcc0d510359921b28220819514838a5b40eee97c4647b4c6d1c6108215e8c2c746ccaeb0d754e11c71f14410ade110c048c7812b8814340588386308410cdc2850cf40075607a30f8a2c407821541198344104228209e8c4c309252e2a0a15c52162a4f058211d4820704cea8d21848d444049128c286308410eb08260837a04c3527cdda6df1629428620846b09033b4a25f171458820846774d1db081298483584492c6102c108be282e88308410ae46083163545364205f11aa1447c37a0288960f84130432b10410682b7e29618ccbe31a686bb241830420e13249e92a21093a28eb1a6863822a61041c102762a8a82bccc19e943e2888a2086522cb1c30582114634d1c31431042a9450a22c405821106afcd60267a2c056c028620836304841224440a84c0cf0442ce060d8423528bc221c1ce378491c1e0845bf2aa27b00ef2041900f042ace8875611cc680d46e78a2258bc613144451431840f045a1671432ff8abc9e456d8a4611144108ca4083acc26184216285430ccd5c4fccd1041a2f0c4106d490ecd09880ba27f962083682c7088 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w41 : PLift (Valid 28349 29254) := extend w40 228
  0xf08b2359d5ad6018413041aa52cf1d704fd2c6102c10a8277e130796134d4dc926013079c25481c3058215e444cf1411030490cb68c11e14110b41966ad3710820988a10328e3043c911f2c11030815470c234809a3434c910b2d4bceb297456302f0c6108215a8520f0c121038262d9f1937c531c4106cc60e11220658a620582e08504c8e78e8cb8e988b20671c5230d10410cd4086107400f68b02fd092a8a182e104c10aa9184c5143058215043fc910c3d630859d41b7812137d615c38706cccb37d5e1ad2672c088a02960628c1a834414307821d4c29822c81d8c3081e086421bf293d0a9f2e0a72017441431840b0433810994898794210122c063922981b4086685421ab4c54598262882115a9038620846e64d0987cc55717ea60e182c108ce58229012742347b625f08a62c4058211c85156c1fea0ca9d405fc91314410ae2784f369a3be48a8923862085624812072581024160f4c58f2c491c76303f0c1608673284081875398060ac038620835c30b820d4104d8b0c40aba532395e16206c106ce102a169a26a012f6a32d1e011473450c4108ded181a016f2ae2a248c2383c108d059260831301e1042201b8107462e8a72070c260846b3554025fabd75c4835d5516f2416c41c305821903ffc26d65ed51bdd0a42b18160846e50818220818124b1d6d61f12bc2ce48820d9c25083d234c1c6414183069fb5d6b89461a20a185c10aa39c6889d201e0844107f4481506445b55c420826204c2020881cf081 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w42 : PLift (Valid 28349 29482) := extend w41 228
  0x2630a0dd641aac2c13e88ffd3050c1708410c8b840b041bf0858e088384290616502324669e304811640b1016860f043340433a584090e071ab42b94135810f91d31840b042ae182c106825fe2b01860825ae68a0499260aa3320e88a2c9a3e282c10a824749c2b0832678c20582112708360845fabfce9f008eb9a298e0b840f04321e80c3dbf9058ca907ac290217098986de5306290238e3b1861082198820ca1f678b7e58bf9229184c51c314305c21044a15ca39de2b00ecca1840f0422948007605e6c1b5c455f94c5752702c10e8597e20658c0ae13733aa632b668c21042310261819269851a496b124a65040953d738dbc2c8e2e2882111f860b84208476043098349dac32248c2923441c305a18821dcc11032861070d530708204f809a2716688ba58a720410aa628820dc411121851d324120f3442117817a028a5501bb943e288215bc114b0c275ca7084d4e16640c20582159813c20c1b48b6e35c11c93a43084108a228b10360847d3201821442d8cb582c0a3467891ca789c923e28c207821d046fd24430c5604089250083060952188d715bf9d31442608d922f181608652f6e809b923c4805e186c10c8a4d205a82228b101e863081608651b20a433719e2c41842087448ee88b7f043560b52b0be930360836768350c2fd51e1a603e10821199c107191458d6a8308e2f185630e18a182e103c110e041e1308a842d0188cb11640e8a2e283d0c6108221d0247289a16c76302c106c408278e12060d0b0614742a1610e0813a55ac2c8d1050c6102c10ab1d15ea8c20582115a3a70e18821104cfc43893030c50aef8ce19c7124717146882086504132a020e1082141030a2d7c260ee658e23888a0bc31840b043ad19220835a203c106af1858820844117f05b0c110308110c0c26424b89839728724910f24410ace1821027689839d4c1947178c2c41840b043a2c104dac2628306bf57b4b2278e3861704225c1048b78c0bc318413042a085f9259410a606863765b707a12a00f041b72242011b016394c8e50d006f126087861c121f39e2b29620e48c20582156bb2c61082115c507820de44 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w43 : PLift (Valid 28349 29710) := extend w42 228
  0x18609843c920404095eb63bb745c51a202c108a860b041b5844301315c6a6c884e58a182c108ced1021608860c488386288184f930b5042973c4106c654021ca8a3bcb18d9612098a08135d401bf6016184da05f185b1cec098a3081608645820974f90ad6c513b690e92058838617043a13ff926207824085a4204d21f4059c91a8c222882158d30c282040d272a552e08ac020ed898a1b042295201608350412d104106b6ca79edc118f72a0fffa698ffed52100a607c10e842370b0fe2981a443899aa26184c1e5826282b39f8a62c353872e508211acd2077c220358273bf6a46f08e38820d9502068484021ac274a25a1c9dcf14305c21042a86382c106eed021a433841c48a98458506c44a4ab89a1e78ce383c108b115d01041ab35552139ae80d6ca1a20c207821d072fcd1c20409e3516a21845e72c4be502e10821545a4d1c92450c6108219061574736a087fdd50711c1786208554309820d4a48852d0c21042a1288c32df844865b429012a29030461638d0860d7453bd7102f9c3a28c21042a4c104de1bc2881326a858ca883a208613e57543dc157b4f1d141f081608576345049ce8136d8d1922083504132981875c3395c77c71ba702d0c4108970413b9a298106a34882d5e10c71842084665086c10481a140b0c53535ce1030955441c544c0c23480998080c214c0c12102c204fe4b5605e157a60820d6102c106dc618184ca975492f84e10820d9841ce14111328c2061810ca0482d308c20f684 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w44 : PLift (Valid 28349 29938) := extend w43 228
  0x7962afc86550be2b184106ca608307509234c44507a186c1088bc31041b534288184c1078c4063aa20e13a086124380fd8166404e10821198240b19e313190a039da700a9ace1e5940bc307821503ffda3032c220f18114b08204c0c104808d0c127fa95ae222963ec8104228289a3084108f038610882e2aa6150a239ca82c066b078e155b1467f9c4275e68b1070c6104c10cad69622481c31042a09ff86a957f4b23502148591c70c6108219d851d319c69ee585f149943860f0423702786081827a8f6c82c02a8df7581073fbac0e62c2aa3862501b749c0b84208843825ff5690f0c54070c50c410a8bc31041aa18c21042ae182c1068f4305c2104220c9242b7faca307123a1b1501b7a6098a286308410cc82044b818409361d8f644c51a20c205821555265a591b72416084411ff29471319030a5a010f08410724c5c3060c121039e316cc059e382c108b084106a91a68a0d9a308410a824ee08112f08e38a460582117a30d461c31842087420bf38421745521e1851122883027602d70481030de73fb76477c905c21042331a98432a40ef0a61ed10e1629a7d69fa340711c6a302e103c10ac449858610818610216192e70877746c52c50c1708410aa8620834283462f6b5c428982b18260845c31041af7c217601f08410ab1a48ad207f1c410a84afe622c705e98ca38e18a18c209821990e34c11314125ecd24fe0110e94f644590286308410cae9de8883b94075a508638b8a308411083d7e6b0782c06104618da2228506e2f306ad2c4252c539027042b890b8c4baabc652169cb14307c2138215b0418970c08d54348d4530dcfaafec092922628d101e0856b1885037890c62441d6684 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w45 : PLift (Valid 28349 30166) := extend w44 228
  0x308d155593552df158fcf10c71114410af060ec0b340761cd1512470c50c410cd64a8b86c1cd406412c4a30c21042b1220985028189a4a087920b8784097d3e80b384e138e602d0c410a82576c29083567888a0b0422c5071d610e943518410c83cfe80610a355fe9c278e351870c50c27085608750739c20837d10b6c62070ca5201d210c0d2552ea0a2a58b1036084671453cf68c0956e90b644c509c210423204b3841e1b15eb52c8a301a221a48f8a13042bd10236d1220c088a1cf0a214b101960a860e49841e6a219d2cb15994251850c1f08160865a20e18a18c2078219c031c62442863082ca0443a11137c50ec5658f1ca17b24471c74514318420885f7f5531041a083f90616d0280ec925a4488394f2687555806e0e70ac61a202e104c10cfc30260c4a038e3081841024169183843049719cad704ee50b104108d23961081b892e158405bb4c17084108d8b9221812c28878240638ca84af3d27a7e211145880b042359ea88384520194690226918216682226108804510da488260c1082261a47d1aeee01adea7955f101eda4304816203c10c82efe20818221812a420527b96a63a4811c7158c26288219ace4430c20810259e10096c5fc911b2417862862086571444510422153fc1cd71a5307ac26282f0c1708410c826c73f65b83e28e18c20582154709b64ac0286308160874313f30306cf9a7aa3ec8171470c1e085478209a82060c105435e4c6b82c405e183e1082151f860b8420845f8943862861f042aa40165da1ba5d3547450b821570c610821108afc91c328c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w46 : PLift (Valid 28349 30394) := extend w45 228
  0x1e1840d810d4468c919820d68820836a10b4de2046c53083c13482c30608526c9655cb082e10820d7b59838630816085428667193c7929834a48bc605c21043288a30826084428249598251286ec91847143104328209179481c3078219760cf36d04c106864fec1078c09878423611a4909ac40e18249e10cc0e30408e1025fda708519a2024883201608554305820dbcd05b2c16080856430964025f8115515bb3416083631893130c58073c1350195082850a8a74e10124431c4c5162082197e12c4106ae28c209821151902228c21042a091f9618409033a8181a1d8d39e601834b143078211bc92570e13174492c7a25095205230e18c207821da0674c7070500941ffc95b19714f05820dad21c52771f9586552c6106c108b1fa9e38620847a3470c6bef69e25be68a34a1c318420865dfa9c232cc11821104bfc504f29510b68504f84b44f4c2308160835620820da440d26842072851d909248b436e488e38ac61042b78e3a58b485abe38620836220728210c09e30428e0a0917ed1c5b1de4098a0b04229d2044505b101708160865df0e2cf5f10426083923441840f043a0f5f8218619d041944a474b1844c63251bc02228b10410aa54d4646e8f4605e18821550c17081e0845104135f5f15d241708410a81a5708d7e098384081be3523fb6257281e0835671fa43084108a346f54184334160844177f10718a1080c37bf99296c58491842084660544e13041c22080c63430d75ea8ac230e50143098211ad62474c54030c60432d5148282041517d4d2c095205880b842085458209410980b041baa0216aeeca22da49e20d59e20846e04809766ba390c43fa668b104108e6302488f049fbf4aa389938745058211a5d1c63413cb8542c3095f4cf15629c2e896308160856a1433c124c08110c1c50a82648bf5806c50a0224811146104c10c8b5fb75876c16863082608446bf1284f1c7c505e183e104c10cb16dd9d684f0ba031c8162082210bdfd8 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w47 : PLift (Valid 28349 30622) := extend w46 228
  0x20e9205a98ec258f3922084670882065f15aad91d8c30816084625581c30910c30c1820a888fd5070ab3c7c518417042a88b1baa3cb287a308215637caf1ef0bc61842085549acd4b42c12683c108850fec06134ab03bae06132e0ed5ae8db4a178c0b042370a0ae1024889a2204bd5ee760539cd15a402f0c16085730c2041d648112574423c796d0b8a2c407c20782195026511a20821106a194a22ea4898a38628617043295107202f8cd168d61c7cb1c31043a149f431bf882340a0bb648a6040825a409058410306f10b4ab8dac9a218e0f04220999ccf1d8c2f184a3088a2c405821d5aa4d11c705e18c21043ab8a208341dbf04728267e3e7b0395cc16202c108d26062ad3cb81b63e28c21042313228e91c09018abd7352f7c22b481041b488d84c8840e1101ac0921034dfc94c5630b8a2c40782155c1de38fe1142fd6a0f04a78e8f30445184208841e3f4811446c2053757b9b9ac2c54c1041b11a41e3040d67811389c438a73877902861f042af9fd4c8de10c29d74bc2e86a11ee8f50f35050865113c71620c2104520a9c42d5f881343c9d568689983084108d0124e7cb55c1bbf9c0b041b5aa08e904636903008512e18d0410504090897422bc0b4305820d7c5111461082156103c106a3ecf72dc1e7cb05821105cfcc1413365c654e016c4f44160835c31041bb0408130984541ac69c2083537246d1c523082154c51041bea01860492dbd213eecf104942084537dba4313285f9020c81840b043a4df7ddea08c43179620835de33531781cf10779c3d1858830841128425f0c9fe10c606b9a098b2440e18a6101bae06384a16304c0e1056c0e70b79229648e8a208550e8f816471e50c205821504afc530348a20b4c604c78230818944b1c55aba6eb4310b4954e06f8820d041fc551f8d10595204a3082119430c13481811084835e5fcb777c73c918420846a1471960ef9efbc3e28c20582119812030866086953043c10431c26f39836d284e900b840b042b110406102042939aef16e0b106105c1088b0412d4611144108a6648c2058211f8120245570604c1c3148 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w48 : PLift (Valid 28349 30850) := extend w47 228
  0x143cd4042921041dd4480d1b3fdd71a4260bc618420856a1883ca3547cf250103196217444874d1c31842085622440962448982c4251850c160846b3451d31841ca14431a0482c715415b16c0cbeff561041b70878ce9a196082ad609422b885883081e0845cb26276461082114b374d5175244c51042a0cff922961037508ecad310e18a183c108a0826b54530b09285c2227846e91a020837104808910818e6446ca0430815040d640839104f464e1d0940b7b24449020855c305c2078211e8c40708c31a18120f0975459eb42be73816083694d818d1ec086923a2888a3863081e0877081a4944025e19a027c1381708160846219820a3480c72886073944c604d40a64841b1481c649104d3bb698da3898a286308160865fc71a20a184e105c10cf860408a58d082986282804837c298fdb6a225d4501df09c2ef287c5143058221053fcd24c0951045850431d4a9c4c9745990386138420856e050402081afdab21ff08a638c210422b104106dc89078a091d00033bc35187c516202c10ab41d9e20837d70f5892470c20c09eade42c0bbed404106b2cdd52b6291870c1708160865c4e60d461f141608541a7f1441561e7a4298cc11d9420846774c0d34942035601c60d32815b64445602b02c8e0b8420857a20c7c124c0c934408d30b4dae514477867094f306852c56308219ec94171850530c15500950db0e6bc23648b10160846b08530a18c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w49 : PLift (Valid 28349 31078) := extend w48 228
  0x38182a965a23e6962e8ce47404a393c4108f611058a097d54bac22673850c4108a0826724120f7413c60966ded545ae503f0c6102c10ad4488b0c22079a21833cf9629648d46158c30816086622454c714d0c26f72c6e650bc605d105880b043338269811220e504e0630460811220891221e125479e2e3284e4905821188630b08654819d0435cd20f1a12080c6148482048093994b5469f4d05820d8d61440d23040c279c4388fc021a3688820dc490c6545707061d231435441b2c5c511145880f8413043accf5298b1070c16085412956ae6c8d98e78c6922518168620865199426288215097fda4032c104b28d70c3c240308a04409525709091daddb1ee6cf05820dac50edb4a1372451902863084e08652471d8c0bc31042bc88c062a95772f6846c91de40c2078215b8c0c738c4c22413ca081be5058f4d882f084106a719f487c51a202e102c10c8257e2213adfc2a63e28e183e103c10ac4aa0e0e29860c69818ccb89b6ab23866861986e5aa09c92308e2918168620865e20e80c210422081f863c2896125853bd815124531c4108ce2888048982a98f3923f8e20846368910a09f04a15385604f1c588386308160865a640ec61431840f0433e18320c81b4705d6383e102c10ac494038668840c130b9e2850cb76116fef8d32070c17081608556a40b238e1882154104820fe09812c2abe88df68604cd1f144108d8426504afb6baa2eb39e2f187451842086701d618c0c67947022451c7084 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w50 : PLift (Valid 28349 31306) := extend w49 228
  0xc248d1065480c12a97d9ae246268f5920b0422d72a3960491c5c5078215053fd30810a068391ad615a409461d14260855620a18c21042ad3d9a28613840b042a0d4dbf4446d9830481430782154ca50821107dfc170f08150624c5c21900c304c5c76441c34410cb41279f5c5077d6b02d0c1e0847305c2c218821f54c3db7880cb18911b0812b76bdae35184c50582116102c106cc69811a828d04844f74ade14a4b18420846a40c0c904f0cd0dc2f9c29a13816860b842085645d3081830cbe33858de110c280a182e108215409a70b0922548184705c21043a0d3e785314e4088a344098215771832b0f3923860b0432df3305880b042216bf909b9219e397287c51620a18c207821da1b1410d704c20b0491030609598add71b1244f1c5c51314410c8f0412a6233f4dc229181e084416ff08c10f0c1a5e8dad6e8e8a3860b842085542fa80c210423d0222618506868cc4b225baa889a4a11141e08558393582f009797626d8de0572b8d4611145880bc31044ae185c106852fec1853a6060de70b2b644349817041a3c104d8d8a40658262031429e1834ed3dfaaf0c86294da131461082154a893c36083414bf3503ca04430218d3c33592c50af663b6c6e21041298a38620846b2954cf74e45b175c77c5a902628e18a188219c200cd420681281a7472492e89c92278e0f0422ab8749605880b4318420864143f3020d507ba6db103b9c3084108d42387226ae13d3e154146403e102c108c46985840d25327cf7416228c210422b106102c108dc10878629840413040c1babaffca708f8a0b8420846a30c2c3595d3c78903b186a303c10aca12125fc3ae01f144106ca4041d8ceba2c0e8a0f840f0422d7ee4b15e1041a087f8223e11412dfb33586ae4d1aab3416084711030843c628430a09cf8d8ec091b94561f640c12070c610821d042fc110f34c3025444df14c21a08723be9e2cf963f8e2863081e0865b920cec094616202c10a824fe086f0c6103820ad6a70151807a30b104108ba28a18c21042ada38b8a3862085410ff14d ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w51 : PLift (Valid 28349 31534) := extend w50 228
  0x203a1dc054114c14470c4108ce7081b11d21f5be3863084108c831ae0e846296b221e482d6902084706c919667cf128c34405e187c10ac818c092816f2a23633020a15c5ee01ee09938d21f146104c10aa98e208340fff34d0c77319cd514560d31c3104235c212120a2d81eeccf05820da040c50a8189404b90291844507c2058219469ed4f97c5499820844147f31869d0c1867b8fd459101241f081608456203c106b8ec9482e0834117f30709009563b0f646072c4106c89042b18014841250b3923a288215a48091050487488d511e62608bd30431c6882086727044c63430856101c11071c641378150c18114b7d510f682042545c8f96c629020836308630c0d56032c5b813d485b6ba02f1858828620865b0260c2078211f922432c22130c910f09934c48130808930308264815b4f1465b178c2b184c51042b59aa26122210b8ac161142ae3848065aca9651221630aa36182090b0c488121175b5cf08f8a20836629961b64c617258098c17ea09f59a2a8960b431042b81aaad48aa2248148c38628620866774841604c3070884162581ca2883c20a0813554192c8b04d82b88b201f08160855a9eaf9f744cd2c160844328c60856871650b1050c610821970c6103c10abf759e2f52841c9171444507c20582210952617bfc11103ce10818a1d6bd9a6c0ce39a2d4817145882860b043bc06984a536a236479e33f960b8420856e7073d52075c130328d24265cdb859141e4a420836b0c21cef82baa396950119a9c224814307c205821d7acc92b0820d059fc1 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w52 : PLift (Valid 28349 31762) := extend w51 228
  0x19e11a6264aaf8673040c50219471838e108d8418304a6c515614b244c5104223c1048f041348818471822691880429a224f103a65283966987a608a41c31879609218cf2882508a19c688b9469222708879a977aa9885930531c50c410acee901a6c8840c90899669078c11061e482da408240ca754bc82f89720531c1e0846f05140709235336c0e7920b041b13ae0c69819c08a38ea88196118a04d123a670aa342b71bc5ae2c2483e102c108cc6869822963a4c867b2418b8249010c6907840981821c9f4031076219471c310422d101686308410aa72484c106821fe48880e30298608842cd10204110396082b8c9412e04f807877636d09fb9315a1b1247c5171450c2608841aff0c1051aef1a5aa346488b20168620855602faf647cc910422a84a1c3104223c10482efe884a1dc16b8d461f1416084630c3048d38e2fba2a9859584e8b3c5a900b042a5580f6135b13a69c30841088761bb94c5c51620a182e103c10ca22b992fe00782150b9fd80c605c20a15ac7cbaae099922083650dbd586ac28b39a629233850c1708410cf841eb0301e6a06040d0738efb42d2893584bd3f4c405b94c6b1c44505c2104420c12ac90f581af260a182c108b08e3a282c108a27acea8a54a1152470c50c17081608941153842bf251207181 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w53 : PLift (Valid 28349 31990) := extend w52 228
  0x143911081d95571ce34708305636d14c75bba90e18821170c1e0835a202e108211d8531428140439530728304bd92aaa2b48184710422b2868d605b1016084410bf2042c13100850ce53bbab224ff92a898a3862860f8420875e2ea5544e1d2902f0c410a834fe2a6129d5aa8de005e182c106ce112b8e4890049027b469019648841e12b6f385ab9822480582118813c634810b188203150107752300bb611c314310423394ab090428e63b10e35873efa00bc305a183c10ae648686bc42b82f0c50c36084641024810c7158e8f444d1b3c6883863081e0866a3170d914280e692298e3862860f04333940861a965385f32c671c17860f8420866a6a02c504094ad69546b2de9098a22282d0c6102c10ea86208350413d9a2207a460e58241810c2b098c42059a0a2facec25de1bb244b9020846f4c909e0ee809265881258e18a183e102c10ee0e0ea8a40489040f2d8bf922860b04233948165048c1e42b8d6382e102c108c44101b55be8d819967ea0c21042372a09079a0965846205a92b3feb625e96386308410ad432821e0aa784a581b2b8935678f7658b2388215dc24130c571b3de10b0892444822073813031d21081961030a8ee111ed8e8a0b620821173ca70ecca143078215044fcb05030768c1c608860b14c0c20408138007b6a7881608255f73eac2cda682c108abd8a63abe24fe2bb68446270f8a20865020a80b8a2084429ff58c20744121b18c2df0888204899806eaf8b101e860f8420855441cf12471714610821906b134d9606c9a70f8a3441620e183c10ea2d3c4eb629184a308219427e208af0c20582111c56230efc410e0de4acf13cb4f124718420856609a5c9eac26fc9e208365 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w54 : PLift (Valid 28349 32218) := extend w53 228
  0x396510d96b0858ef023943104160b06042a422ea46be38b284106d220e502088f84e0810a098d02206fb2e8e18a81019a4167246167bc20e78cb1736ae5e12f09c3441840b042b918a0e71838c8840832f41ce1687451840b04222c104a082650d738d2c20a8c481f56f897a588e3882114f1c17084108f412020cd3218431060c92241449a3a4aa6866e8dafe78d4f304e90208540fff1432d98a86abe2863084108b084106ccc90404d048a042aa388e22282d0c2708160866c4c209ce260ecca0598a3862085621141d9813456650d46128c20856204d0818e647574c5992c170826084511450c61082156880b041b9bc4988065062df16f44610cd148c3e28a18821970c1e083710c2060d041807ebc3863084108930412c205820da813041ce25c0de1500de915cf2e088a0f041b1b242051a2b07aa410504b900698944a133244108ca60830240e12b5e620dc1f907445fc9058211dc2507bbf5c7453d4c70c4108da21e18280638241058579d42240310dc73017082608451240a461f144c51620821d04ffc514c2ca1080891080ce41b282a5cfb1b4e01b8334610821170c6103c108ec1b4879484e44d0f820d94870b083a1375977be2228a188211459026282e102c10aec62031429838b06e129404fe983e282e10821550c41068b28c2083732c1030ab2dbd21c679c3148184208558420835bd8e61cfc433b281f08410aa180fd41841304220edf88ba6514c56ca22c173840491431840b043361018a28e5a5fae88a461f145c505b10410cce0aa1be139e7979f78471c4106ca41010c840d82418304c08ce120e60ad2070c1608565210081321cfd16e82d880f84208450118d314ae9c259284349104320b7f84eaadeab8b8ca158c0b8420856a0dcc9e531fd247630b8a0f8420866c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w55 : PLift (Valid 28349 32446) := extend w54 228
  0x1ac2921a609842c2b82041293342a8fb0ce1f319c344058215d813cb04c20248d0cf75c2df0541c70843c328c2133611c7298098911559bc386308160846409d04b08314a68a78c11306bc907a18c210432d394cf602e0834127f20468204f181b91d98bb632c93878900f0422c21041bb0a60ee71205610f244451042318e900c3dda1bbe6d545fc91e8c2e288219042fc94070891470c1243414c75513c6ad31d1470c2e085731c16070c935c3c13035c62070951035c25042a13174ca6062d2d76110be60ecca12471620e183c10e822fe6067220861afdaebae22214a6358e308410ae40905a611a38469260f0906065181b62882340a239c2826161a0417b0dc1fc711820da8910b09d2c5531049422a48821194560f141820cf32445615d2416e28a18c210432e7922c41c314305821953902b1826084556734410682f7e28ed026903928185042d690ddf5b1f640820d7b6b4d5c6102c108fc2883b7fde88d79228c81a20e18c21043b5020ae1048bfdfc698042e092b0e182c108f248ed2409873249839a49030c6885820b0f8260810a0a85ba121282876be3e282c106ca80412b112f5816f0cc16202c108e460609435f46c0da5d407f49833d2870c6102c10ea2be9e27733870c6108219064fc50cdb7cfe9662172f4f1d8c2e28c2058219168109a226cc1f1470c50c3e0865040be764175528410a849fe2a0184a8c18aa2b48128c2084623410de4951c6090 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w56 : PLift (Valid 28349 32674) := extend w55 228
  0xc25883060c103148f801585e1a20b104108b175d018da60d10610821955ba70b1070c6102c10c834f370f50e119934f1a14b17141f08410cbf3a16a89461c31842087405a78367f3104c530428160458151328244319240b79221f1ce35c0ca5542cd1480c91580ce04818a4040c20a0d49cbbac2ea9620e48b1070c1e0865840f041af79e6aa26282c108828fe28692c6383849dd7a9f8c234405820d9a02024841c30843c768920a3900d704150a8482c328c20214940204930204b59dca7de1314160835a6c77545c505821103ffd121009821225b43e3993ae2df9629648bc605821904bfc640a55158faaf09e38d106107c10ae0306a36b52176cb18a40b2387c10ae2818d04d27a5cdd6210f8e40d5f19471f14610821904efc83030460adafcebd5c20f840f041ae32016860f0423c185822be10493e9e98b8bc52133244108da208504688383040d8a80a8b052f8feca1041b49018c18206ca434561d144c50b8211168620835d1470c2f08410af4096f1c2287aa610b04c951fec58046db192d0a60dd560617270aa258e182c10e836fe208f044303aa2a61b21b04e9e358e2c8e0bc31842086645df58440704146a5367484d1982c41c305c209821906f2ca1f72471902e28e184c10ca628d106102c10cb4405820d04081855bb31d51fe94308e222882154a33b4c6883860b84208657144106a2c8178c0b0422c2058211315d648afc90472c130c18a4c8c7556c44dc455181ccf1620c2098219046fd41c304092ada639b00fd8ed2182943518160855e718d31180cf14f19c3f5281608658c0ca425c805c21042a135f8c61012d6427585e12d11eb2608211ccd3502c38275ece17ef0a18c210422ceca16f244108a0827765031b0884cf04820e48c1cf141820a98f1225cc22fb3386104c108aaaae889d658fe382c10abbc8124707c21042acad9a296488211081fc80c60410c204511b481 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w57 : PLift (Valid 28349 32902) := extend w56 228
  0xc160a818c4886247187860a878695bd4059c913d241e0846324411a0880c61481c1a6a9a0c0b08e92061082115a30ba83abca88a18c2104320a9f8470882488a61431020aa240d210dcda430816084660482032411c215eebc531fa44f10c7104234b8d8e129cc3bd686232c160836621309150206cfaf25604f5fa909238e8a3860b842087413263f4856c918240a1882154451a202e10821906cfc218e4e522b22228a182e108215610820d98a2054fb98308e22283f0c6104c10cc830c4a07840a8da4088143088f1281e1940a039a490904098f117ec0dab3045e982c40582154104ea08e10a0903122963940861840883942161a2c18d84e0611440810a29e304216f0cc2630a610302c8638480899460e524488d1a49638c69e50e081a09f8aec88b201e08355a246a09558a98b8a0b042a093e79aa0f120491c5882860b0432cbb35746f8bc61314410c850fe08612280f971be20c81d144108d6522594718c1e130226498604320816b0240448820c1a4b2843491fc7184713144451c3078221b4811b1810ca5485062854c21882c504f43cb89706a7982518160845f1417081e0847a09d4c718c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w58 : PLift (Valid 28349 33130) := extend w57 228
  0x2659482018349b5c7a8c0307b796c887b9a227279e3861304321dd213d3b7461b2a03e28c20782151e083425bf18c2037880df137aac0f8a0b6202e108215a1b0490d2358203282060832fdfb02c8a1258c205821150c4106ba28a183c108a082751027cd5f156c41b2c160836738130a0584c24446cf0902c708c2c3657ebab0b392254811640bc61f143e0877e0c1bd77fa6209285e30a183c10aa2a48e2389e382d880b043208bf82206292434488b8630220c09a214922f860d0300bac37c811146883860b4307821d794fad5c45bf290c833063900bc307821d073fca15bda397b424d4c178c3a28c2078219d205812541d524818304a15c3f6041900b1144108b2396386130423c82604095e56b86e0d638820d70c4106ce28280c2d3fb280b1846d1c7451841f042aadb1a5b23a282e108215056fc11483ca04f093b5487b422d268bf20160846f14440724830374c50304810b18920f854296c44d3ff8450c170816084685c160459254c1c970c3d10434812de70b657104943e28d1070c6103c10ee0824108404d02404954db66ba20215d410629c20396351816086413bf3451c71480c251bcd10724531c431c1708160866608131a5512c718180304c5c349f1aeb0d46171461082158868024781ad82f10e5203aa2083770a10471812187ce1086de1d034f44491cd1d8c286308360866c0c22883ca08910e241089b3a83bae3168d4840cdd118417042a9d658b1050c410a8287e13232328175854553c7dc914305c2058219d0478a11c083a24e68cfe589d206104c10aa8620836768110b5840d2084116241 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w59 : PLift (Valid 28349 33358) := extend w58 228
  0x60c1280a3b5866b6702c106cac86f82e0eda408811a090f1c620287049f1cb04de13fa8ad71041ae8a0f84170422341875f08966d08c7278820d1e0825c9246104c108a205ea63e28c209821909afd520408104b18a1474c58030c150809241779631019265f3d71297346102c108cc102604d123a6510816302184be1efe26f8c52070c4108d434059c110194c8219674021e18240433c44b4d19471c31042aac607820db410c209b12b35441b2c4a3082119482d309b1f4f1552609e38b8a20856621f4dd3476c504b7491e56621840b041aee658820dc482c70452c31413489dd3684e373c48e980b0422e18820de5931778c21718881e0880db1540df343228f96698f46178c3e288215702f3bcef0c210422089fa61b242c4c360146404c106d6a8861e71060e50a20412d65f0ae2a2488d923e288215b410c33503d324560344820a34d5c229511b8440c304130a49820f85940b6412d20470c862f7aa2819634418420855431041b41879221810c69050409b03e8d716640ca38b2389238b1070c170841128b0413f0a60483d45cb226283e10821188370a5e3b03094c1842084668072c140206fb1f043707698ef5c7c507821148b2c16083411ff18a40c385047782208091216809dae78c22582c108d409240e883305d49167245230b8a208667081 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w60 : PLift (Valid 28349 33586) := extend w59 228
  0x103cd0db1c6354611c431c610821590309292e8092ca17144450582158c90d838f1ddb14e409e38e18a18c21043b84018af3a58e4e5886382e107c10acce9010260a8f4972b22e28d1017862085674811533c64503c120c08160262e8e31b829c81041b2243023861037c6670ca38d10178628627043289258bd92238e3d18410c824fe41098ca90912288794a969aa4be71410b64d144777c70c6103c108a9291aae2889626282c10a826fe214682b8e10838490a614882a0ea8a814d1038c0921b4a882a2db51584e90308e3e28e8a0b8413043ba040d8fd967ee097ca13c71c30782154104e470241668220e12107da621c4c1d8c0b04232ba3950b2204d186160a2a0e4b838691278c68a40e508c1e1022240b041c2824b9069bdd1274b178c20845041370881409822c0a8386726ebb5dbda1d01eea0972068828620867c1c32883020aa6ff407552c6108c108b2e7da637c819c7058215047fc620b1c23442de6a9d314a9435184108c609240411a2e3903148128c28630826086642c628c3c25c21e90a8923d1870c2708410cd412126688a92314812a402c10aca086ce12e20ba224a344dc10d8c486e0e2a9a28c807a182c10e8387e50a849540570b3c67d9838620856d6183ca1070912082c11575a120f6816041891500951593afc3974519020836530e0d2a4aa5717c07aa0946058211c595d3684203284 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w61 : PLift (Valid 28349 33814) := extend w60 228
  0x1160583c7098d8b44491c7c517146880b043330823e32019629840491840e455a8d9bae0bd92208350413304086302c8811281079229078221651a6209aac085bac1810b547401ad0827306882860b840b0432e7d1a22e282c108823fec84b5d7a2330e9e388e0b042340429b26ddd646995a022284e103c10aa228820dec348c1cf35840e582801cfc03084106c5084987fad61becb13c7131470c610821dc072898030c110b18d4cb5d8b6c6aca995c4106e418506eaa58b2658df20688308410cbd648e18c209821516863084108f839e10a206690804ca040a0d5cc50e91846b6505c106b8620837328c6032810c31c15d97d985b18e40ce38d106102c10cad3963f8e0b8420855b2fe9e9300877ba6b83c10883ffea8820611061c90821411860e49898432a59608838428219669a41c520206282786e9a5ac32260c108806d0818a1c1ae81f4ec8fa84e05c210422a18820d4104de18245533c68f982e28d1070c410caf186108211b8960d4ffd16fb8335284106cc50213fecc1fd9422a48a18c205821990214911228c11f54d3d618120504aac3c2b8e2f3050c1608455ac4f1ff6608211042fc951c1dd45b08105501a035c6883860b8413042a2c104a082676482c204d4092194621a202c106af184a30e182c10aee5203a618e4b1be4d1f10813d10da153260d0a58b1050c6103c110afa48cc5c1161c7545ffcd07821509afc44c304d6c25adae90acca171461082158864503de4032d12027d39827acc1f89439248a18c205821dc0708811f584 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w62 : PLift (Valid 28349 34042) := extend w61 228
  0xc609560a6a37453473c7c51314410aea2181824cd01eb0bd14e1247148c286308410eb6ba0a63a2888a13042a0a7f82c10f8c18304833bfe20c22548131444505a18c205821d71902628e18c210432b51c3504a32c3608441b7f0db04110b65d4030a95816dbba3c55ea60b840f04229a858d605265098a3861b04320c7f8ac081828203c22081a221871ac0e995d02b8e9205e30a1882159c624860349020318c0c62513161810ca28c09a0778e0df14305820d8c26615c35410db0440c269010f7843c3469610b03b1836083631412c21951ce4502037490de2581c218c10f34440608c40f24d1c659c40304e232295707a302c106a6283c106d61021408136bb385fd983d648d32062900b04328ef8b6b898a208445c20b820d5379822283e10821506d93c622d898a2860f04229a5f298f8a208542a7f10c4ce4470d11433b6e0aa8810e7886922628c21043215e47b2ac32248b238c21042ae183e103c10a8327e18491260ea9878e15747e4db4255d81586104c1088647fb690e09228613840b042ace38a188215063fc10445d915c182220181b586a88f6e9a26283c108ad481c307c2058215d8e40f1c951308a34748d3172ca2103c910328230358b4f907b5c44a41a83081e0846e2047ce3032c21087ce1070dd20419a0431c23070ca04316a6df0d61a202d880b431042a88a2c41c3078215ccf1440c724521618c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w63 : PLift (Valid 28349 34270) := extend w62 228
  0x20184240f1a6055f2925519f660bc6162082150419ea38f46e0a182e102c1088b842083528c286308410c82e7e38e11842c29300410a20c10239c688596088836d0261e11882e918604081856e8b4659111417082e0845faf9c0f041a9648521b4710422a7206102c10882d7e48484b0d70af8f8a0b041b28ef042303a1f69e2cfcc15d244108c64aa2041020ea5fb903ef8aae58b8a2860b840b04320d69f97d7173942e282e108215546ba0385cc1b12474517144110a7a8ad41fc59c386208542c7f60f18d2040893074c91443991042c25465b73043b823d53850c260846f3d530309d20c68d1103ca10f2961044e1157fba8081e58ea4a1714410ad280631818c2b042608a2141383848c8ecb37074b2c4106ce2824a5196a5d1d09420834bc207820dc813ce18430658d0c61485de64b5552290a54a05a18c20782159130813117aaa8b5e9a27e96362489e38f8a2e282c1108563314eb0ca389238e18c20582196da50994a17146102c10e8457e1083841c128abd3584e900b28c3081608545c207820d1ec41c31042207ff8a42059a408faa185624b3c5a0e70f8a3441042aac61c3078211c603ce11018120428e10c3c209a90ed1d745428a908638e182c10af220c31038418504ca3ea22baf9e36d285fc905821570c6102c1089176edf3cdd1c4710c71431840f043291b98cb22c41c309821908dfc11c328c303160c1ace88d6e5885ffdc695d14318420855eaa55316154f1e8c2628a182e1082217451041a88a13041a107f9c23018a4048ea4c561612470c6102c10ac8b246b0584c0830462612242051a21012a10263c195b02eaa7f5850ce708eb4e184208641bcc7385292c4a302d88308410cbcb39e38620854213f80329a80eb54471c170826084623104cd30204142b3ffd9ab6391d2f584106ae5962e283e103c10ab081608350c705820d054fd3741 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w64 : PLift (Valid 28349 34498) := extend w63 228
  0x6022a110269409f197c688308160846604540f081824539d95c7b0829094fa78da330610821974f2c4c505c21042a14731666883201768e2228a182e103c10eae28820d545983f8e3e28e8a30841108557ea1852685b740485b3c57491a8c308410cdc21852c610304150657cc918447650820d70c4106dc6040d3195aa08db307c5078211168620836c28220418910408921b2852427db5fa8350962860b042319690843e1a1ed2936878bb5eb013041baa019e0981be32ae0eaa0404e8220a09abcc754526502e1082117a309461840f042b91c2a69940901bace9e23248ad205e303c10ace288226c84081baeb437fe01981dea0ee6584c1088657370551c4717141e08453799a9478477ab12b0e52074505821d68b13c47c9820844317f1c64481c2342040c10506f9d115615e940b8420845d144106b084106a3b89e13041a8209703da00b041a0a3f98582e103a420859d01830c21819c098d22c881854e12c4072c78e505e103c10aa9cf68888fd404c72c45a503c10c82ffe49830306b019a239335014318420855431842084518614ac2c9f62a889dea20b84208641a3f4c97470d96214441250fe38a184c10ace298135626d41382cf1041b18e11038c888194c98138dbd541c4714c70582118c246dfb2b6c739614c160836f196d882ac2b185c518420856230709a0473c104318d14c0830c08127f61d412c942f186102c10ab9248c20582114eef30a5e113ad295450c6102c10c9360b775dac03862863081e085501750d3bc3441620a182e108221026a60dafd430f14d31329471b0813f561b2c88157a982c106a0826e1040c10481e12131830609509ff1647f491c4705821150c61082117a250f8a0f0422083f8a204c82404d085a4a9b00490921a2ba3e28d101708160856a1903de3941022884db3880df5502021413060442df04810a581 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w65 : PLift (Valid 28349 34726) := extend w64 228
  0x23c728b944c041c49021431058e90883e284b9f3510980581c0a80b041ba86182498984d7617d61319cf1041b298404d029ae088b946903a44b862e8825a6d2da2bf584252c5883860b84170433718e04ee5fe2b8aff455605a182c108e68821846825a60925b429018742c9826e4898a0b620a18c207821d610820da1208c10b2981c254db1275d14e40946058211ace40c0c12431c96057e249a839c2682e104c108d09042a83bd9668882ca1d141708260856648c0c5061554d0cec0a04a1842084595f699b43e5284ca506c10a82568719b6c7cdcf4c6102c108b862084422ff3481c609f91332db103828f64160837534c35207c96c02d630820d8c12183de6c5753745ca6c2b0f8a308410af409020689ae1469a60e10ac29882da163e280b894e1c318420867c1992fed318a40ac61431042b184d18224285481a455c6d1c431c4108a082653044961447c62074b3fe90e1ada22628d10410ad61b22834d43290b0923f8e28613042af8a20836d6072882c258898241cc13a4086382c10acc10a18485114561490cf18420846608110234c81d4a00a035413841903441431043359c2a6d941024d2c3b36c027ef385f250e182d0c1608654380d73300d461431042a0d1f8652cc167aa08871a49eb9222018af5d4e15e260ff4a171444510433688384c883955e06511137280fa658d101f08410ca506ed6c8a72050c410a82bfe5a4606350d3760b42f928531c6a3082157a30a184c108f8d841d4cbed6cac43205396c82e103c108b860b041a08bf8898ce9220c1110cdc8a78ae0e7888a0b431840b043298a308360845e2c453131458820854147f2040834f97d0317c7a303e108211a8c31b4a00c550e8bb4b8338e2083631884c724d ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w66 : PLift (Valid 28349 34954) := extend w65 228
  0x30b1c408d1440838c098182e169822081ace9019a6ae14249690a890182a183821b47914ab63862860b8420856441a54c60f1413cb6447072410d219920e48520e7444cf5885c21881c319c0d215482045574fa3b8bc3441c310422cd49a233284108a8682dae3d184108bdfad00588a308260855bb660a4610422113f9adbe10f72a047b0281963f8e2c41c314307821d7490386308410a8217e61a8f1e0c6d8e9204106c678a2187041c1ad894d58434916204c108b8620835cb5ea47744891e2ed0ba92308410c8357ec1890421890440e51a13e9b8f56e8b106102c108c81be70a386d1098470223418b6dbab5d9112402e103c108a1354f3eb885719b8cb82585e889292278e3518360884237f547385049c9bf5079898291816084558c20836d30c2c28040872ffa288d597404a9e70b8a2863081e087504942083410ff78c2ca0dcbd43cb437b9622c810c705c210433b02386972baefba3e28e183c108ce0c0e2631858c122de68bbca17b2470c410ac43b00899586880b620e18821590318204ed2267b2264b38495e70e182d0c16086526b6042e0820d059fc42cb1904075441c2081065c8bfd5c55e98278e386286208651c302a02c106ac405820d049fc110b35020228c3175987133481c238c1dabc5aa0cc6278c2098211a0b28d30e5441d608c198069c358e2628b1070c17081608764082a5c4bbd684f7cd1041aa3019506a3a70a54a058215053fdd153dbf2ec0ecca1c310423298b9ac081b44aeaa5c13a403c106cc129d99a968414270c2058211a850cf04c081026ef5edd7611431041ac21041ae18a182e108215c02049613284 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w67 : PLift (Valid 28349 35182) := extend w66 228
  0xe18ac901b4b4faa89b72a217041b50260e38a9b6bf1604fd8da8357d387cf2c76650e18821d051fd920f0501050efe08ddcba31b4c109cb1431042a8209dc251545d51a8c3860b840b042b1083a4a9061e0a02250c05b410281428a1d24f5b0b4298e2863081e08557144106d85830e145ab64da636e668ef9220845ca40820d40491431840b042ae992322484c108a0e596ac89461a20a184e105c10e8427e1229ecd25c1d240d1050c160856b0813942245811e2455705820d4104e260408128346435c111c0531c3058211069dd4a23fe668af13070c610821966491d8c0b042a94f305c51431042a109f8649a41408280e4909849cd4e152e60da38c21042b142098d040d620fdb7d8450c610821168817842084720d0c6291bcc40fc30dc210423a08fb421078ac8678420870c2060c2bd291aa8c31ce1620e1882157493c70af0a18c21042aab14e0b820d05ffc27b237bd916acb1947111470c16086730841c305860a08c1130810d72d18a34ac09c09a3084108cc686592322498775c1fdb4f1431840b042b80ce4327d6063a50a4605c2058215b1f4814ca34121a0819365b4d11d240e18a18c20b82194e759d5907820d5880b041a08bf886042820c81f4e1b6942e3285c518420865bf34f07c210422a5f7405880b8413042a0adf9818c6c078e4a0404b087a46905be93a23449880451021609038254be708e38f8a2e28a182e10821d591c4106d67226a85b20862a4cd8a6252e688c205821198140b589114094ad51ff1c424b550133241708160857e1412178818204081834b64fd51b3f4f11141e0845ca40da383c108a91816083594705820d4104a7a48bf20491c5880b8420874121c20a26e01feb346880b8420855554d58b42c405c20d8219026b20dafd02c32410c30dec3c1544296a903c106d2a06112a8e79aa1ca717ef89acce1cd247c51840f0433f221860aa404c9609075b7fcf84610820d5739835181786308410cf85a652060653220412c2eb1b3be30816083623181cd5585d086f10c207820d99120f38940a5501da44c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w68 : PLift (Valid 28349 35410) := extend w67 228
  0x3cb34c2030415188e80a0ca1d32468820855fee62bad8447650c892308e2086531450c2608441aff3441120825df01acdc02c41041b208d1408610c8081824199cc1af0cb658c1204590208558420837a2416ca18c2d208441a14d0d60490d204821e0db269c2716688c106c40a651babb222aae224805bc61431840f0433810304de543ab8acca1419431481c4710433c902042904248b0626310626140404191d5b6d719ca280e799a2860b840b0432e182c10681ffe882a14b08a0e110c06123a45a627b268c20582118882062454c224c40b15020b24510e4811cf0882d704830a09b4b376c09b920b041b10260cb0219431080e508386f1a584f0da78824a146409720591c160866f685313093724f14909c248e0b8420856680c0c508d26106a6240963082e0844582099445c130c6c65040d6de60ab5306d1c50c1e0856338480625021e1811c30a011f0d92afa5db1b1ff446108211b901d60984e0575b1352280de9a78d638c210432085f8a6160aa80a9c75e98d535404106c6720c1410408132584f5814b246102c108a228820d4ef6a902c106f81868d9234c81a8c25184c507821988150c0815070c910c3cd10419e1071926430c346488059171470c61082158812d20554c7244 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w69 : PLift (Valid 28349 35638) := extend w68 228
  0xf18120c48d04ecddd21ebe14461082116107c106dc420792c101040d331daa03f0c50c3608450413282794098b8428222e108226118606d4020c2a429b485beb3c4ee508211a8c2d32845ca58160f29520248420f0910d7083a21676ae2aecfea8820d43ae745917279447512c160854187f21408d4131953470c55034de3073d50443c13032c23080d211c0ca1036893181c615418104206d2322d61fc71430782114104c6384096f299a77471385fb00bc31042209397b4478d67098a308410aa0834187f40c28a50f2c50441c11531e13580c2060c13ee6cdc5786f902f184108bb347cbb60f041ac21041ad9b40df2f889bd7eb8ce3edd615a8f5305e18c210442165f9819668a99e1026cfd8a823d538599030816085458209b8430f344093c9bb3ee0bc1380b22e282f0c410a81ffebc22981841413b319e31db3850c6102c10aac41041a9d8278e188211e420481441fad89e5f40523088a3862086558c20837d31e1440c27826a41305912d5435441902084751c7091f6680f392238e38620856204438104c08624419544309920b4d92070812edaa8892530591c5882860b04328209ad130409d40348a44b085807481242638dc9b020ef3850c4108d030418275fb78baf0a5767894fa789f59a29396308410ea66488c1068327e584939b005707f1c70c160846744d0cb04420b044207084 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w70 : PLift (Valid 28349 35866) := extend w69 228
  0x143cd2031821571c2516c26b0eeb9a3e28b102708410ce442010c620982228386df9fdbda1314260836240714283650f97b37c17084106a89374cb6379de88e183c10aba8e948471c7c51314410c83b7e1265fff5849d2c61082118874137a021a48d105880f842086640cb0427acf29086383f0c6102c10ac89b62860812617c2b4be22a482c106b51850c4108b084106e819e50304a777ae8ba236cc1a3246102c10ab084106b08160837a6045c63060a1d015b531c949c248e238e286208650e92cf8df1940882c02e102c10ab59164ab634769e3862860f0432139f8e45b7ecf91700d64a1647104228209c9d14458134276a639b028c81f1470c410ad038c80831228e517577fd118904f11144108ad59d009c2098211f8d0431c10d391b5e9700c520445058211b4808504728e30f18130204892d3980e205e18c20582116880b041b81428881611a5af70a4b6601332417084108d813f1a9e26d268da3882118c60c1391e1541094b1d240ac61314410ca9234fd5c18b69c308410a82e7e1ab0f8a63bf79e285b385c51c30d8219f0265130eb02f2dd018a40fe382e108219e950442ca043085459de5fef097204c51c318420866e2570ca64808540b09ad49f1644cf2c7f1c4108d608ee51225b22c41c314318420866420e5487026896d364420f2414ca44441f5452022480c63842d66884c254206a7517ccd8026082573660a183e102c10af01a451a90219aa2c8e2c41431840b04332183a4490f8a6861a74a9e37ccc1f141e084622813c2149aef9ab8c238e8a2c41042ae18820da952071c204c39a04f1c11470c510f28d2d11396c8cc42863081e084680d0e46bac3048171470c1e0856718d10738e2103ca24c0867040a1093e7eea0f2ca1b471042328e182aa0124324566888ca13c7131468838628613842089704cf084 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w71 : PLift (Valid 28349 36094) := extend w70 228
  0x1d70552075844c71512176d4f00b5f86aa2e28d1017081e086410bf34f09a7446a0db4a16a402c108ce10821c08afb61025293a54861491620c20b82159060840c718c0d78640fb42cef387c5078211bc30981ce0482c268820e2451c22c1ac72bd5852578ab0bf201e0845840f041bd1ae1669020e282206890834910b946b905dc34e005c207820d9883030490c20555ca5882020a0c320f58a63e675014640a638e8a3441430782211e0825c31041a15ab3886c083258c23882111aa56ca239248ac61840f042afe922085426ff04c30250b7e90f9a583e10821188504907307a30b8a0b31450c1608654e402e108211b9110f5591026813020810250293c46650a6382e1082151608250413292586099a901cf300a18820d1e0826655c3cd57364fd91094b1e39430826085720d7c5bd547732c61082118895ca24560645820a3543c724c1c76810c339c3cb09a6b207646129b159158c26282c10afa43812a29028b04beca78cbb3040491c31042afa87698b104108a51874505d1058830816087415bf58d0ce18910f08c1c6a12e9aa8f72ba2208350413386288604092204ec3306ea982518170816085620811021410d70982ce2880c208182727d432ef0a4875360465d3c4108b694a1581c479c3b186a303c10cac405820d07efc908131153aa8c039a24a482f0c50c610821d53a982e282e108215048fc70a877da2373a68e492208453a40820dbc11530835079a0335284cc905b1070c1e0866e20f78280308258d3155172a280820d9541c355861b3440ca18c2075452020446130917c3790 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w72 : PLift (Valid 28349 36322) := extend w71 228
  0x3127882035ff57d51e8c3e28c21042b1148081841511599f75f1fa9429185c51a20821950f9d8d905820d051fc140e3416c22447cf14c4020492cb08c20654549848d5c48c52902f0c1e084700ca7490c60451c31412021500d20832194b339b887035ba8dd1e194a42c405c20582190a0ded0e53b4386286130422b709a262882117630e8a20854267f1474e10483cd3084c91071e1803081020681a352180e60bc6184208556c3345ee980b84208557b8ec505f15b2416084504120d7fa209e10c0c1025215a90c61304f1c688308410cb76cc75ae8e36c5d61354b05821516993002cde162fdaa0d104108bec80782116916dcd9143078211016be0cdfd82062481c628170a56030204081244a688a8922c8e2c405821542d2c4106b9481a20e188215068b4f4d1704dc909820d04c5a9a23be482ca308211502502e880b043213df92c881026d844775d1314610821170c6102c108d450745eaa95c4f1c16860b840b042a3e103c106dc240504820192206786f16ce18a40d638d4607821594111a0481d368c3034f37a0284962f1870c2e085670d413a80e0922e28e18c21043311a804a1774537065786876c4106ee3040c38562025116db344c51840f042a9461431842085548c0f041a899cfe9705880b04220b3f8838d43def4c78fca90820d4104cc29039c1241dc12b622e96344104234b8604129b0f486f94d11c2d34160847140b0c530f1810c1369d45ce788168630841089304136a8504a42a78d4658f1ca05821194411328580f18d093f5fd5b746699e90820dbc304f60e11607c8fb4c5e302c108beb4c178c251870c1e086413ff3501c71851c30443c63425540d11f72459c91f141708160866c1c32411025c53d1169a54416083633942cb6891035a010f34b4144d16b4b1fc714305c21043320638e9464aaa3755e88820d98306292803f547a30e182e102c10aa58cd2581a204c108af74c1d240a3201708410c8307e2065081840b05a410a3868984068981034ed0d914611a203c106a082687812101c54c560dc97c6c80e9a2f08a9234405c207821904efc4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w73 : PLift (Valid 28349 36550) := extend w72 228
  0x187bc830f061df4e344ee0e8a2863081e0855620e183c108e2e8e312e10d8220c081036456c8b6c4a903860f0422820974c91b471431042aed64e100e9c3a3cc1a20a18c205822106cfca09620deac21e48f8a0b314160856d1813146d016079c2c8e208453c709e18a18c2058219f0b3c20810567ba511f6a60ae9238620855922602e102c108bd12850c160844123f30e34c4130481064410d904cbd7129a60ce38e182d0c1e086736c561b5c211f78510328524408a1444ce3030c121c1ce55319635838124f0827034c815117394254807821191b4441c30858a44876b98611840f041aece4e128c3e2882154eee70b9ca178c34405c21043a0c5fa0196333827d0d7856fed11a202e108215d8440324c0ca09e2fd7ac0bfe995616a408211d812132d757b1395846880f8420846a54408304a66d3c81c23d648a182e108215491c260837a4073d630809520c4c621f1965081cd2470d1b17957103dcf1647148c0f042b99c626b06083037336709149a34c81314260855c47128c38630816086581334160835fc07a413041a0c3f849966f05a1ab37b571041b898582c087922a05b4608502296784933bc375e11240d104108d2414b97ca98d1920f8423042341e692596804ad2155660c211821198121f28630718230c1d92080953103826031cd20709abb1d31438cf18471431042b58a19d0a6086bc3b1817084108a228820db583160410c56088fb5915377a420836b5951070a00c274130a0841d628c312049213244103748 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w74 : PLift (Valid 28349 36778) := extend w73 228
  0xe182216384296384127af948556509b920b0423290d9ca865844b0314088502804b2257ab885f305880b042338e904ebd8d50651ba02c41042341018c420304810102810984eec115614640e182c108c408e30d040903a9e16459903084108b38e238e3862085548c3081e0845fd3346134d11b246102c10c8317e528796692406e8a2062d744b1594b16471431840f0432a035d5050c1e0847b28141f0514ce7826b1812b091305aa298e3441042ba90da443850240899240810c0863bc616f8a820dba606994eb090481e9224102b35b69d81454b1041b18c8101922201b44885350083124168d25886922228e18a18c20f821d90304ae15f22d8ad367aa35c5501f6a60e6e58821944516205c108831fe2827bc096087297fb778be2c414305c2058215414d25d91ac7111470c1f08160875d50a8083207c51c31840b043a0f1f8e98a220182438d06092ed4f17d534491c41088f0413284f62c28c2f8851c2561041baa010435893241644252c4f1c6103c10aa5be924ee88aa67888a20854177f3070c12080830251aa70b3204b9025481840b0432a18820d6f72c4106ec090384ab060c1b281454112fdea097201e0847170c0894410556bc67ed09814e1840f042289205630c21042a871ce148c3e282d0c6104c10e82e7e9b42883840aa194b1062709822c69812bb86c1b62ed7d7d81041b98cb1241c508206088d962df1db4ac2a2594855650c7204451431043aa5e58e18821104efc930b0834bfbc39dd1c307820d88830a04c6cb1840c2b7bb6bd68178630836084498209aca144 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w75 : PLift (Valid 28349 37006) := extend w74 228
  0x653a41033ce2e32a61890409099a208f3a13786b85ee8bcd9a0b43058211c0f28280c5813104a110748a65428d20819e1472d90440c6aaed9dd81445346108211445f7bd9178c0f042208ff9a4303a4a10524618d2a82e394e8e582606584097de4992bc2ae6f481608350413904091462a426b28711c6102c10aa77f3850c6102c10af022628880669a79c30899eaa8fb6b0242e32098eaa078c086e79497bde211b241e0836d3c26eb4a0223938671c56308215a816081c76e447a83ab59e138420846a3436036663b83e28b101e0846738684b68a2070d20502c26410da83352682d880f840b042b72018eb52c2eb8f1ca1841304233022b2219e3bb4c13c711c71042b40812261030a48698241819c40ea8e42988c922228e18c21043321651818418251bcd10d247630ac616202c10cb8617041b6aa40c718604f18d84d792706d8f8a28620846334930f78130a6413df5842022443d26810cb29810224c3d228811318c71b45820f0445df64411e284 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w76 : PLift (Valid 28349 37234) := extend w75 228
  0x650a2363a697b60ab8b14a1a20c20b8215a982024d1819ea0d29225184108c468651460810204804d9504454d138e60832050c410ca228c210422c21041bf1262e38a60691a81e70ca0e78443e2b3c4c151244b903518410ac42b3004108fa611a80430260c49040ea88196712f3b47d01924cf10c71c31841f043380cb18f844901bc2c018c09863ca8241e10262657236c5230d1050c1608550413498606f9d1a9170419980f041b51c6049f36b209621647128c0b042379eaa01868be3faa3ce960f041b1322289b26081ac28e5040dfbf1257146cb13146108215719020837124348e10206c5fcaaa211a94850c16084504135a649878488262610858648819e2b0584a8a40e10838ca1f57b60439cd18420846628420b2494ca8425cf6c195d16471041b21e18a4305822827c867beef0c1aef505b5f2902cc51042a094be055c7c43e28b1070c50c410cadbcc10422113f8e18468e2ba709e21c4c10f244108c6292214712604d1a98408878c49039c888c0c11080e93d5d3605a902628b106106c10cdc90af86286b9af5b604e6f5105c21042360859480811a416d14c08db4610986145827990814731098a2c410422820943c915a40c21042aa9d0caa1c239fb0a61304220ebf9220e1a42c633870897206108211a8c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w77 : PLift (Valid 28349 37462) := extend w76 228
  0x6db0482130500810b5093d2b0b238ec605c20582157f1c1608342bba4982c8bbd9a208359f98cf95f058211077fc2142a17b195848acd15a4082115249690f8a20844107f31b3c263d3f636c52133c4106d4618f0c628fc2e10b1421610ac7331aa3084501f1470c410ada21630440e50a40831a29810c23619a404ac1827070af6b8332482c106a9416ab68668574c6c0a703e1082197704a0272483d0c410aa203386072c7c505c20582190a8fd30612c309117a0777c425f88a8b63fa48e992218e25185c5104420bdf9a61e10d795afab0b402f506104c1088b0413898204df1e01b2347287790308160856e6542031844030854501eb3b82d39501c31842085700d33441c75454032812c3743174c7f1c7451430582158d62530813bf27b65c112402c106a082662811024842c62442c71810ca0465a0275516e2b4463903f8e2c414318420887c11205820a4840c308c20b1852c239c0c62815ce19530608d31b04d1071843067852033903cb385678b72b0cdca18a408211a07095108082081bc75710fbe21e485c106a0826d3d20d97c0355b1b5b88ac2f181e08479802708c87591c471620a18c21043343c310204db316989883404106c6084982a9f0ba2548128c28620856c41a0420cd11291ed8f8a2e28e18c2104323f0c16083742c308240c29eb0cc73050c4108c8196831ff06bc237889e0b84130423b0ab1eca238f2872491d14410ad209039248e38408687576fa786f0f6fca22083527f4a60ec4386308410a8b04128209059fc83cf1592021842c384d70b3885d955332c08d64e151660da38d461c314305c2078225048fd354420f284 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w78 : PLift (Valid 28349 37690) := extend w77 228
  0x39c89a1077f78c551b72450c6103c10aa862083681c704d1e3a3605b32c44903860b042ad1017084108ec48c0d8a0a0fcdf145e2a413041abe4369885f3070c6102c10c82c7e98463e58c09810609aad6ed6e0e18c20582116880b8420846a6071c93107850432c1094a81825b14df9c26288211b5069104c7820a0943faf2fbc3dffd01a2082114104a02482c106fa6183a42148c7feb607451a20a182c10ac838c6067826061a0ea40ae2b328610821189240408514318d095412126e09c2589e388211b4c4d23104853503810440814070ca2032c50431c214755ba70b3258df2050c410ac632a09e584ca058220e7124181399c3779e01c707c5ee0a18821103ffc50486807aa3c9a68c2104229d6ba222de688211041fc90c61952028513ce04d3d3159b14f1959423b28166283c10ada2107ac2981216957fef08f5330160836e1883070501ce2416020d65b9c204a68e183e10821588b5e313c7cd2c4451c31841b043340651ac089a2418dac6068439a0b58c3a2888a0b842086641c10838204ad6b857be21c31041ae8a2c410422f38da85a1bf4b18417042a1813eaad2ac8f461840b0422c039a2628a1882157023ba832d97541042a173f9819c40e1025e6db7c97c5690278e0b0422d104106e628840c28346368b5c7d9013041a88a386130423688826c4130456983ab96386308260866a1451c367226596c4590358e3860b43078219cca2082c204b66d9a1fc23084106bbe48820db491035943c304120235820708110f6443ca04d8db045a192260b1050c610821963903081e0847a2480810d50e33c4f54d1620c20d821573c918420845d34b444106821fe78a8957ca5eeedd1e8c251816860b840b0432c12050c1708410a8207e12ab79e2ad4c18240c21042b23c6aa18c128882612039b030326a638620845041378e6b908a91c6005c207820d98d ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w79 : PLift (Valid 28349 37918) := extend w78 228
  0xc2c16031cd3041952047862101ca24809540758121b2c20adb44e1847128c26282e103c10c8b04133082b7db7b58412f5105c2078211b070ac07f521252462902b481620821968820837214440a0480d65442c7090aaab4bec42082621026bbd3c4f798358e2f184c51c31842088702cd104083069b9b102f806dc91f147450b82155d491842084410bf20748534308107646cd1a3e60c5206d1c6880b8413043aa18820d73283816c438270e18a188219063fc63437d514c3d24440cd2144812540ca207096ff1551746b11d1109334611c7c51c314310442097f9ae0615d666fec0f8a0b840f04224c104ce3242a038494e05560419038620846260468257893c475cd1e8942c41042b49012ee0ed418ff280e1882119d654909ebe3f32bc2228820d8c754c1031c19575e116591a20c209821150650e183e1082155230c2078211fa110a4881c339c184554711c5630821188c3022810d30482c33537775d64491c52302e103c10ad440e58418ea40ba7adc14305c2098211594d3c17441620c20582191cf824e101f344c12c17081e0855b6e6098a0b042a0fdf9a40c69258c2a01bc0a860c11039e330796124a8e88b7e584e1082118a030b56051e09150fb571bca66a0833304272c160854107f1410304b7f109605bf2c6a30c20582154b898291826084412c2870d811236809399a0f842085514eb2ac2bb405418420865117231646103c108843630b27e80e83cbd5077902c8e3081e085662840d4889c28596262888a0f042b19c0d6e5c405b1c12461082114451041b59a60e314418d8e3c12ba2d01eb260a461a20c210432c209820d465d51131441088217e48810280870371de4375d13079c27a48e182e108219716e70e18821104bfc914838e50348231008a1072c504085b53d8ea8fb9217840f04222c104a86308160845620820dd481130882de19c10664c3022484c3084 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w80 : PLift (Valid 28349 38146) := extend w79 228
  0x6b3a60638283018a090104206304a0811300890a206b0220810543b1fb76c6be5098a30826085515244a9020847e0941ce3464ae139a22c81620e18a182e103c10eb51844514305c2058219d0328665a328fdd1c31842084622071953420cfd554071902b4805c20582156102c106d01220b61348903ac28e1b441031ac0e182040d0449f1647ae50c2104228320688208451146102c108b11962b181e084412ff44420f04110754820a4414177492c76881035411cf28d0d088e85718161d31520b4466491a20c21043a091f8c81a9aaa0ba8c3084108c4708586718a0429a7860dfdcb1d2cb110cb09821169e53c50c16084770491df0951934a0bc34a5bea8ec610423c9038490c1945c196b746d1c17084108b86286308160857020609d20f1456025f96555130c4a40b8420846a0976bfeac2bf338160836504f38a30b28e20769d77e717c7c514310423386b1040c0a0206884e5163d61a69347630bc6058215c0418110c08316b6658d1ca15124431c410aa18e26283c108e2c1018b040106088abeaccfd5884baf2cb02860f840f042aa83e4aa0b041aca49a0b84208441abf04b08128d7425686dc91c6402c108bbe48bc61840b042bf3421a090cf7545745e304e102c108b08e291850c1f081e0864103f0e10442cf73bdd4c40491d14688308410ccc410502ea09a4228582616714a16aab65561e1c68088a308410ad839208e1a2e962f18262283c108c673219648843eb02fa41027e913c5a9035187450582157a30820da952024892c3244 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w81 : PLift (Valid 28349 38374) := extend w80 228
  0x9ae326cbb305fb2c74514318417043320670280810a6922709299a29fcc1b12470c50c61082215c51a20821103ffc30e141b6a992eb635d9617041af3922083564705d106102c10aa2283c106826fe12c4693cb62228b10160846410f1543065584024ad5690c034e12470582119c257d1fd51655347c505e8a386308160877604c0c204f386098ad720b744eb2c50c1f08160857011b38470348c0c734420e1438204954ce11a5b11b244451431042ad5c278a7fe7898a0b042a8209698bdcf6c4192c69902085528c2083420bf4480d7374f61df100a60b1036084734812d304240a4714b83f6960b041b420104ce01137706a0b14c6102c108e408e102098d04426992686194438384bc504eb88e19a2628b106102c10cdca2e906d49340505ba00f041b138386502584c9220c11819652a63ea8861ea8818469820cb42da36d8a8b305c51840b042b7022881ba086f9df11b23fa48b106108215a0e06840a3517051b270e18a184c10aa78e0b840f0423f04220594a26386edee17fba26a89a62628c21042bb1a39e183161412d6bbe2b63441620c21042a88a208342a790b484a1982c418413042a98a308260854138265dbae8a8b304cf2c7451042a3c106af13ea625480782110a6ea191fcd1162821cfc20a220a4c11146103c10aa862083681025411c3081807090e7af9645c505d1016084661130de30458760013125d1c719c308160846e3431d94074c24067e12c4765086382d0c170816086640c630f7c35fd6a0300e68ad92386308410cd48281b468653262039288e9b42181ba8109860d1f2d446e4983440f821151900f041b8a0384130c59e2decc1e8c0b0423102606086096114aa0d54a1c30582111e0826511719410f09556f554470982b48058211a5081609fcbe9edb128c3860b0423290596c984040d185115473491a20a183c10aa08267281 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w82 : PLift (Valid 28349 38602) := extend w81 228
  0xc1596ac82b42e0b115870c4108e66b26160c058470298a083034ecd3c61f4d10e943441620a185c10eb38e3081608451144106bd3164c2e8cda278f94a1841704320fdfbc08611a1a722876c8d179a0f041b40818412d1189bb62b184451042329e30209e3a72668e8f304e3983a7960fa20c207821df826041d204f0d93504824025996a03d373869903a288215adb14140334810659861618d4ca0492d61d3200b42e0a5a4e14b244108e462890440619a20611a80878ac0e594088138a5e06c8ff4ce126a60e182e102c10cf4d0a41e1188067207bc4c080c5037870ad5131470c26860f042ad10588308410ae4298782496102060c3a6e872e6e8b101f86208453141e083472c81ca62624c184130422845cf2b885b7d5041cb3c46650863888a3863084116bb9ed01a8c0bc31042a9461842084441c588fbf34c30724551e0e73f7c72598386130423886d1a498302c26b04142854c3a54c551ca034648e238821516c41041ab699a2c410422c56b337707c51314445104320ebf8860c11019471221ea8898428862f090386f183963b024ab677850267087e588211d8c21735d31a082824a4ed67bc026672888092308410aa077384e3983a2882154b313c64491d8c208541dbf14308140c68970728b62c46ced0ad204106c4eb6502e101126081044107826ae11222079221e10c2061b1f5a67d18852303c106d41101020c091f7f0ac3d1856302c108b71a1485e30b1061082195f63e9088e4e1aa943b18610821d6da5f75c4147690bbca1d14410c8547e306e13117d38070590b5c51b27081e584c10a8297e090b8a091481f571e8c0f4310422820994160a3454df194 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w83 : PLift (Valid 28349 38830) := extend w82 228
  0x1e90460610204ff0af886f883b93d9ba39a482c108a59d5541349cf184208555bec9546102c1088417e2bce523ae340668a59220846d10718530338a5577822571ca3442cd04b0810b56f72b5c523098a2c414310432c305698f12050c6102c10ca957f4a1be39e568885ba78b999a227963e28e8a0b044a14ff8420e10c6a052cc08984a2018a8061379f501faf344c50582118ca4034c1147b1979e2cda68b74a14305c210432c25304d2508211041fd42852103c140c28624b0ca10f0ca21c0865101921487862032962071851040826bae92b09834298820da4831209a4e8218bc2c7c9e3860b0423884192824325b17145883860f042a8209a442867081854ed6690961a78b14a1042351a63490a0ddc01befdf09820944d6e90820dd573ce30f0950c37544e9029187c51042b38220651a80890a62613260839ca4a06c2d889207c51840b042b530b9c1820c0d0a3f2eb3007c104b760ed96850c61082155d3e5d513b62b5464f6d115789c0f431043aab5d34da11d0d4470c1e085421d68527f1500c51041c13107d540c2828041ca31408920828252a83a417c7a30d10160846a10309a8074f55a056c69902083631c605c5c254b3b4c7e12c70491c31042b50213ddbf4c2e8f71bcd2d8af9ce05a182c10a8267e5124883bc6101b16129e2e885cce1de4088a2860f0433db26869869a650561274b1842084622583d2081ac3e954128c2e28e184c10aa082653c351350d51a5242e083623502c60854c64480c3458206050213190 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w84 : PLift (Valid 28349 38891) := extend w83 61
  0x461208d3ca0812b65c75853e5e902e108211160826d402412d12b0cb53050c4108c8912e86297f76132b00878896b8b1070c2708260865a8c0f041a09ff84d3022430a986195cb72a09f730671c50c6108219168613041b98420611c220394c0872a61ef0a40891261870c10516f217521452b4450c4108a0825f145880b04238a6d04406102210504fff5672de124a60e188211b45 ⟨by decide +kernel⟩
private def init38892 : PLift (Valid 38892 38892) := ⟨fun _ h h' => by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w85 : PLift (Valid 38892 39120) := extend init38892 228
  0x1831a0c18d58b15116207d0c1708410ab863084108b99ea8a8e01f141e0845d7e9c27f9628620855a8c2c418420855652cf4b43daf9e21f59e3f8e2628d1026088411e584dbf6440993445c210c68a15008d248081270c6c581c724f1d8c0b04228209bd51081c206897fa312621f6404c106bcc4c1041bd1a3867021a6f2b00409938226c0aa0e78a3206102c10a8b04139a480e9024983a4218b0a606b84b02589aa58e6922b18160856504b2c62181890d2ff461db1b4707820d9032c35299afd6c031969292be0f041a083faa1a431821e10251d19fb0224817144108ada9385272c47f2c70c170816087413bf20379151b96c43c909820d9c21490d20855aaedd5185244cc9128c0fc310433a16102719270a54a199245fc91620821944505820dcca51328110b19e156502e36468f983862084682c24b04d113e60d1923e282c10ace30261e08840430697ccaa5a184705c21042321691c2a018c3412cbccd6ee888a0b041ae925eaa224ef48611c4c505a18c210442141a73c9e248e218e251850c1708410ea9399e239285630c20982196f33c2b0a18c20582190577e139fd55c3749f4600c0232483c106d670a956669895207f1c6102c10ac840c11a41e30259411280c49821ee82614508124e4c91f784c511145880b042b58e28243cb3078e1229941076b1807fb8323b12a8d4613145883862087549940b041a09bfa83b629878c090226d10196ea880e48ac9f3a2326268bff9a2ce482f0c410cf258e0c1292b64ac88d92286308410a930412c207820db83060c1826dff520cc03aa960b041a09a728aa0ad923862860b8420865c313821158a503c106aa8963a2888a308410cb0a832ae313e54856a6510982150bdfc54d728920b0495c32911c2717740d91ce11d31431042378a086f14610112c981a12a9e3d128471c6880b84208666343afb14483be2228820d79d2c4b900b8417042bf08824488384d183b6084143ad5d5f58719e74c70c50c410abe28c205821116082793da048103 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w86 : PLift (Valid 38892 39348) := extend w85 228
  0x26440c531b1961083c204d2a1d211e58a433c09e2b181608550413d0283c0987a610acd839c058074516208211a473d240728137605a6202489e3898a3441c31043ae80ce1a20c2058215042fcd40304ad36788b207451620e18a18821d1e082672ca51308204ac9e76b890c9a221766889c922b186880b043af072521041a0bbfb240c50a9c07fab2368e3e28821194458d092624a9644ca50c692286308160867030a14d7c344921e5441c644109f2c07ac0b0258bf20160846c0dd3547c21471862202c604839e44b08e0430c25034d51905acf18ae9c28c8111450c610821db0b0d14046c120458d7530ca30f69d04b78e8101dd04309120c1ddec680ae922cc805c207821598121709564c3c510206d1b4e12b94358e2861b042a82099ce0450c502402d16b03b181f084108a7bcc131450c61082195bbb00fb82a74e88c5207630b101e08741dff293cf4bd3741f084106c44c01966c028376d045a0c02724e88c12061082150619ea299ac2918745111450c1708410eac407820d422ce5513d93416c405c20d821d09cfce2983070813c253dca02949634c81714410ace10d040d7344276463902860b8420855340e5311d9423928519013840b043ad6cdcaa3a9014876df3c4a30821961491a20b106102c10c8557ea9051b004f2dc07eef8fe3888a20846b48965f58510316dea4451d8045bcd05a188211470f6909720588308410c8287e10c63e19442071a48850222679260690408c89b9baa255e68a32050c2e0856f18d3107893082d640c1519b26ac178417041b10ce0e104190b9504fbc0b431840b042298a2c4104237281349092eb638c8162082119db5990c2189113 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w87 : PLift (Valid 38892 39576) := extend w86 228
  0xa14c08304b9330591c5e30a461114410c8f04132aab8c1225218f9e2b4814e40e18a182c10cc813a09831a1064fee1596c0293285882863081608659453452c905b10160854143f306045102082489dbd5c4490351816084651c30412c2083b00f7b7bbe0b840f041af319405a9020c805e182e102c10e8277e498d3c40e10a099becbe318450c4106a0826580b0d8ad4867300a6385c106d611020eb02c043021b8ff387490262888a17042b18490f4e1d54b1f8942084630491ce0932a95bdb1509ba42e72870c410af2204ec21a2301284a903f8e28620866c6c248225a822296358e20846515b60c916e0a320671c491c410ae2ba649820e382557894c1ef185880b4309c210432b238820de82482e0d5c4df93c43c916208215c4f28a50b5c171329540c09bfb9c22f738449020846328d3d638470324c20678d20a0903120c1359ccd416794218e3860b042aa1ca178c0f0423d0842e6c060c0a05ac1bc4f0d6c8fa214079e27092384c10a820fe09010b0103a480e3b408693c40eb9d5aeb8904a14310423184518a0e31020612a81cc88214f0878c2885841d0b6705270089204c51c31042aac6148c0b0423d82c0e1928b818c0883044881b43e57ae2e2898a308410ac410752d67bed082542aa251870c6108219160827a50c0cd2480812e9a86a8b269405882862085525940b041bb1aa1613451d300f08904a13146880b8420867618410b75020619d1120c282169a5c110ba344184130422f3923a2898a208553c71c310422cd4a10640c21042a0adf98c0651a18491680fb2274818420846224415b5c2d55b178c2228c2058215a06585060d0a2609c258b8a2228a182c10cb4c807820d4aa4856f7c5b189d3b8245f384450b821907dfcf1d19d5cc5f845f65f4c688308360857e04851705110e ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w88 : PLift (Valid 38892 39804) := extend w87 228
  0x8829ae098404318a262a2216870a9d610640f8a2084623440d319bfa60b74a14640e18c21043310697bfad6115a60ec607c21042b61051c43079440a093420afb422c805e1882114104d059a48878a0810214a17d698ab39a29186880b4307c205821d5b6cd1842084584208352f75a420c807e1882151419646cf1d8c0fa20e18a185c10cb9e48c2382d0c1708160865840f042202f7c195f98a2c2827a649840450241e1021a408821c2a221e12858e49821e2c041e8b820e692386e88604d0220e10a102049d1678c4d9a2d396308410a8b04128209ac71c10304093c0eb544a73a0208355094af6445902b18160854782090480093d619ac6808d39a38620855df244a902228821946591d9ef0952017081e085405ed832bf6036ce3482c114b6c50e9d2365610c705a46131450c410ca248178c344078215041fcc41704470b06010f0de8d1ecee0c7be7aa3bf49e2b1868838630841108277e334581ed8178c2b187451c305a18821dc042ca20809a54729104b05639ad8f4614310422d106108211a841c2061c3adc83634be386286208456202e107c108b96c0d3f7863902628e18c21043ad92fd5072add11042210ff8440651ae183946881041597f3c55b128c34405c20982154c505820dc4110a0885c654c217354fe608e38ec6131470c6102c10ec4096f84849ed91af8a4ca18420846a1073de21408726ab6a5dda17e64f1041a8209a8c2d384a629670ceca128c2860b840b04332181020c19c4fa1546412c6108211733d3c496508cca131450c6108221468f2df50671c5882860b840f043298a286208543273e82aae8b663406102c108abf79e3f8e0b042a04f541adfb410661f2c43a50fb920b431042a92b3050c1708410ae840c29a18ea88c2628221612a214306bd6040da1af94248e2860b842086704120853c31813d704808f404bb53c5c51c318420865647124705c2078215e813131c23433c5706ba03e54c158c38620856510b181393b9e3aa96298e30816085563ea80f992278e30816086411bf050113 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w89 : PLift (Valid 38892 40013) := extend w88 209
  0xa2c2820aa00f9d619fcb184208450640820d56902e28e1882156390218e2860b840f0432143b4c5533c308bc6184130422d984a98b8a20845c5968085f166404e105c10ca43e33c17e09840e8bfd406bc918471840b042b14240e50c8185821237f0bae2bc4c05a183e108215b100953430c304c330e6b229fcc05820d1e082696431d376ba46bc349c688820dbc220808e8142cd10b093e94f18e9437648bc61a208219ac615c0c24072d64033862131823080d50c29f0a21ac2e19d014bcb1c309c207821960ad4f8e6105c20582114076690ac6128c3081e086420bf3030c12e5daf587425098a0b0422a4609820dbc224b1824b2ee4b3b10da38820da440c3344312359fe9c2e4962628c209821588c2020c120cd5681784585d11c310422ababdcda17a0353647eb2c5d491714360874207f0432823041c15184c909453d0f64642a70ce38a188215c0c2813042c924769e982fd960b78c3082e085680a141838204c1d95bbb8073491c31840b042aa206ed61c4705821104dfc10c72501c71441cf7426e414799f10f59305ec916a4094610432089f9e3b24081aa09010c08899489631208611ca8858240872423028c0483a60155e11b2416860b04229ce51aa2628b1061082196102c1068277e0a078c0b038630239618254b07f3b826979158531c50c6102c10ca0fc195681e0834167f1d8b89531700e80e69220846c40224f79d2c6c491a20b101708360866411309c96bf2c08f534016083691433830ecb66d76de1ca69c204962084564bbea03c106826fe6981a38eff1687336703c106d431820649a60628550b7f4c67485116203e10821564f82595d16e9430816085415bf24c1822040db95178fb0084002982e108211d863470cd10c182220d1a22d959844a902c4184208545c21041aac605820de4c2c7 ⟨by decide +kernel⟩

end TriangularPrimeCheck

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro n hn hu he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  by_cases a : n < 25291
  · exact TriangularPrimeCheck.w23.down n (by omega) a
  by_cases b : n < 28348
  · exact TriangularPrimeCheck.w37.down n (by omega) b
  by_cases c : n < 38891
  · exact TriangularPrimeCheck.w84.down n (by omega) c
  exact TriangularPrimeCheck.w89.down n (by omega) (by omega)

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
