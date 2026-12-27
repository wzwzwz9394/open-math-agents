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
(0x19179b2d3df317630f7ecd2723395b706037e48c13e7a97cf,0x0,0x0),
(0x39a87e52b599d67d605b1ee92eff16fb028ccf29b4a45cdcfa85,0x0,0x24d047510bad3fc3cff0d80948a851b67751f4e89be6a8e6b6f3),
(0x14e0e7abb1d1d571457bb0a15d01c31780e99a69a5f89aea6e012894d9,0x2d7f6117422860885f713790c4028fe9c080c2d3de78fc40aabad7f34,0x5a8d116f9e9b7fb9654f2cd6e28edd938ad8a719e3e2124b2b9e3b635),
(0x398de8561e2c5715acdb4fac26a9f748c68659d503cf542f9ab65ff46e156859b51,0x3420e4a5257dcfe507a59cfee61fa5b09f86ccb6243355b31aab65b76855411c22a,0xce0e2940a13c2b5333f43de0d7ed95c58fc191de51986c5271f5a30e4606f3bb2),
(0x22011784e153b2738e6092d275d7eb59bf4d8c90aa778804807fdad03475943b4f653d1,0xb6475a317f6b3d77c3e573bf791ce0634915e90c3c3a073b98bfb7fcce4ce446598b63,0x1cb399f72cd0b5570e17bbf47b45811d8adb086b5eed057cc82998a7041c64b7149f76d),
(0xecc1faad2a6ce3d49671325b15cb54cffe58f6c7cd9098851038fa490afacaf8150fe0cceb29,0x0,0x57784dbc146ca4d9095c39d28637e07cf41069f9e590196a947006e8e1c7550aa356867214cb),
(0x4338dd7c0da535b9fa8cf8c3a392a0bf241fe3654e2e24c32e4be311011224378511c323700155d5d,0x6c62d69b84f5137cf4d4b55bdb8f4b7722a087acd6bafb1352fd744c17b147218436f44dab82f563,0x16dd29158dd164f9666842a47b9fd2fe3a2c8f2f17565edc8e37dcdd2fef01ffc2f469f3dcb7bb663),
(0xd211b423aaa447e52ef889635f2a365550e3a69c996e0099e84aca7ad3dc31202ec1f9581900eb57f5,0x77f0636bc5d734b5d28a3857e8e17914a6cda7a77eb2273495067f94aa63844c4f52dd21f5509649b1,0x85b0a7e4621179e7ac43d115a2ca8612e1bd15564b13db0e6969621a12630e2f7a65a75fbc5b8fdb6e),
(0x22dff067ebd445ef8c4c42ceff4c820529edcb28ff8ab161a6f7218e34c6b5891a89e87eb686c01da063d,0x13f34c06410b63fc329d3c10f66ae942786b4938b2f08c5d354c4a0195c8bae99a43c77008b04b26f2acc,0x21354e9c17970b56f124e519cdf57cd338f353660de5d06be278dccfdc305502463c785a3e1a870cae262),
(0x55bfbd97e66c369180bda6c40226079c38195f7a31e919f3f58183b793ff0fbdee54e1c2ebb03801fc8a888630d,0x34be3851f7181a2dece247461009d1902f7aded9a68072c384c60d008f2e96e5b5ac774a3e939a202da3ac4bbee,0x37e4aff76332bc862a879c9a2003e06d24b47ab9287012e8162fabe4b2412fd14b07189e9d3897a5df099769fb3),
(0x303bdaa5719cdeb1d86aadce41356447df8e45b4bc131e61c367b568d5a8da6c216c458a3200593647f47205489b5,0x20cc5663b615fcab395dd54c1eae1ead2df640340c045cfa83bf86aa0c3fad60f1183661598fe8d426fadd9f224c3,0x2c1116e931a06a73e281d07104a76e90af9b9453f62b8cd38a490879f913ab7d4721b89c62126198a4fef9417bcef),
(0x1b1896b8d7e3ea8cdea2152f6d6b222b9d78a29dead59a3db66dbf100e160ad5ed2083383bcc5c909784e8d2459e1a68adb,0x781d06aa628eb03fb6d04c1d8854d4009a1541cfe7ce4962362aca1d9bde6dd1a8b082a6dd8c197409ed2f4232fdcb148f,0x609ee2a7e8ad520815532e633cafb85abd84f85129bd161e019ea078b15af6eb9ae49d61d0e4dd18296b3bb4ab312db2f0),
(0x68e42f758bbb48f751d570029891b946d695fd815010e014e56aceaf5da8c351e6be250f71a16296fceac25b126e3c0af15b3,0x1bc07e7f5362b857c1e2c7f6c800ddbb43153cb70ecac4814324ce3546e1a5d6918eb8b3f29ff657c001bd89df459593619c4,0x63406cdb65edf29929d38a9a90d8baf89db507179cf0cb4628829e49ba94719c29d0bfe2424bd57b0b5a17c176a8f7d673ea4),
(0x46794fe2f9e1d5062afb6741be81e87b982cc652e1cb568e0a24caa8377627caaaabce2035241950278b0aa3d5539c25891b143,0x43e7d4059048863cbc625123150be15f7f08ef821bbe9c03ca4f4f99a6b78d5c76b07b5e51a8d9697fbf5991cdc4d5b6219c88e,0x15eb812a6cac150c7d80093eb815e6f541fb6882eb9f71a32979a3333f79b7e226c69bf5112516c50bfd29364c39d9f69ffcadf),
(0xe6926b2f9c95054a6587914b6f5cd97fe5b581c2f71dbb285138ecb50ffd715a767910b25ae76e8c2c688ef8ec774387b9fa859fcbcfb239,0x9064657d3b5ba00391880fd1d9b4b9a14ce307ab827edae563fc4a4243e1397d78d5ffca1340e457b44288f27705319df49b861e7257337b,0xa4ec31540a2ebb162079c9fc35e933bc3e68028ce2c3e2068d737b85f0fee0555a3d496897f1a275ca0af77f0d9ddefddabbfcec5611c7e0),
(0x22878b07e31150b53763750d2341a521da864df63a84d8ecf59941894703e47059a35dfc47f4945073be127f9c738b9eb8c70d923aad38592d1c2e6ef59,0x1fdb9422dbb0c12a7145418b8501676f7f350429321932f4b06f2189d10e4946770a9b16c219a09d5393ed1338685aaf3542d975b6e88fd8726afa0c01c,0x9f2e6c1712536de29a4c007232a83fae38aad90df9014a869413ead9eccecf3109c01d4d1c5b27587975bb2886c1690f3363aec8697320b3cdc49263df),
(0x13fcb34315b8b2d6954aaaee15cb6c84e38cc3baaa098bccd17db106654249c7d28151dc6ac8b2985e7f6269df2cd214add933d093e96df3dc0f33e818b019f,0x7b7be165e176a6d97cb56885df8fc1ed5e2e07c9f26dfc50ddc01b88026d18aa09d51272a721cbf2a7274ba81bcfea1ec140b8384e6fe4f6ef443c67e1215b,0x72b5f1a61e0a83fc1d59c18acf710d35aaff479718e2ffb85d079f8a540a7e7322cf74ecfa28180fd2bba2b42294d5fad562cc3c551ebda37dfd7baabb8ddc),
(0x1a3bab480c826ab9a3f200587c9afe6e6aa8c0e4ff2c877cd2f4f85864e700d6be1da128374069bb70c98932e73943b76a64b11d6fb5655c7712f76438b7ccf1,0x999d3d3879c7119fb0ea534f00a178ff5629a71ca530080e434f2d8ddcc782c1f36474e829bc122560b961103ffc8ba3f6ca1f5328cc5aa9450cc6aff35e94,0x175717363d9570b487057d960cc4c08294582ab6abe2a0bec35c05a57018a58a74cf54ae3bf013a7ed7f1e33da9be894d676f0bf8634c2db31f75956a57e3d88),
(0x1858cc68757d2ef2d87de97340528ba2a49ce2f97b7be729df0040f778c5f4e74821646784e91bd3c88c7ef5ad29cdcbb7b28ebd2dd07ccd3a15448918549bf85a36bb19df5,0x1f3ca133059d59db75e06cf655aea11a1cfffb7ae782566c82168997c5c2a3b4787263f4db7404f61bd0cd4adcf45f215233e23fdb1e8a7486aaf6a1f859a418fa03f8bba4,0xd0e431246a1b653bae8575d5a01de048af2f5922c281a1a5a6a51f790127279197ed7f306ac533323270e260bebf5ba996e8c0ce255a5a360b9cd48c9d8b3ae82e46fd71e),
(0x39d027f995879659e9760cc5e27b5e57efb6742839920f217d3a31146efbddddab078032db27a96b94b2fcd35c0dddf607f83f8ec9cfab89e34e5c1ef71b4fdff0e5c88a2583d851,0x0,0x260218548dfcc358e9f2cb565dda367ce451e30e1e89fe0a7726023156140a8ff06aafc620a1ad3c9c9416df5ffed9e08a9ef7d2ea1303d216352eb6135ee1b786b94c2cf5386c50),
(0x2b5c1dfb3025b0c36f18899469dc86c1f3c8d71e2b2d8b591deba4cf533ce6664045a0261fb61c99401852a088f0f77c4ac4a057b2615f5943de72aecdb9961762e942b37ccc7292f9,0x0,0x208fd3d28bf8290c58727124b46912c1c7cbcdeece40454480bb26e0937a14ddb6bebc53151ecc6ce2aac1a2849500f217ce3de5156d3fcd4029cf6ee1ef003554bceb713e200b769a),
(0x20c1311df408d8884fd131cc9e301df49ab928816d9c1d07bf860c323a50a1aad01cf608f93796d51df13161e547c05fe66f0a09f7a675361b5f38008b80d48b9fee5de819f94c5fe0e23a236ab,0x0,0x5cef4ad4025d8f12534b4bbf99e73191f1548ab984c1990c49e652033102a2fa7fdd164a21489494254fb6ce0de276f69057e5af4da9ab2fee268472358db8d2e6f2e44cf49c76118e2fa17c5e),
(0xf73822e7435083cd53edbb0d9030cb179d8a60685f7ab85beadb8d2d598373336aa19639da7e40c0a4ec21a48a6cbe20b7e40b11588ac1dd7b7d67525fe9dd47ed1f064f5985de60d03afc3681daa5,0x4916dc2c4166b03bb87688cb7366bc593eea825a7038834e7aed00d3eff86257b2370ab8d5fad34ae07f486e7123bcbdfb092abe5abf6fa21fc37854bcaa65c1224dcf7b2e4104c9a0f98d2dcdd4f7,0xc3b0b6c9f094001031f8fb6b508e51027e0973124fa64c294f6b2cca1f7e1d6e7eb62dfcbd99d2d26859241c35861b631ef12491b1e6929cd3fcbd6c83a83ee859d1bff1010eb40aaa898c12c3f69d),
(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f14cc23,0x0,0xa8f56b9956fbe688a3faeb6198f5f46c43124d56c3aac60b7a6a2ea4ecc77c8e1e82480f0776eaff7364d0be6ee95617083a0c0fecede849849f11a0f0c83cf5d471f06ed1ef543559f206187453ae6425ab),
(0x35eaec55d582bb4f7462a593cd70be3818d95b23c8bd59,0x0,0x0),
(0x1633f4f9664daf30bb7aef83a81e587fdaade1e3baecb8b7e2cd,0x0,0xa1d7cb343fe101240362bc405cd583f2695b0ec054b6abde45c),
(0x24c60dbd1170aa28b6839cb20e6e85b37a933eeabd1cedb59761f5,0x6efc84d6debed010e99b91025acefd4c1af951428ad68c4d88f1f,0x20cc7ed20f3c7fc90b7906f9555f0875973132c5d94d99d6e82283),
(0x3e0e372f0d6e1f24b3fe186c785e66d973d7011e2670da0a4c771ff,0xf1ed17692afa4d3e8176a3a512fa2c4b6ea80891b513a22de1bb6b,0x1363aaa07f93335d911e9042aab6d1e5607cda0d1d085d762c40e67),
(0xba2aa58d284a5d6e1bfa49456921e6f0cef4e353ac094f92fe95b65,0x0,0xacac0b1537d49edbffacd87a343d1d08db61d62f20bfc9fc110ad33),
(0x1bc5ad0d2fc58f01714e2d5fa6742298bf01b1dd231a1e29a5aace1ec184dc8d1,0x0,0x91320541dc6607742f16b2ac578af531b83596023ef9e528f73a4fd88c9d1ded),
(0x644b5f721f04f2f0b5aed2dbec9e66f09d2a7d5564f012451ca9883af6541271a413,0x499afa3c771d14282d0d56627ca79e5debd77e514586cff46873d5fcd52b905c1e70,0xea0e1a689e7e0d084d111212c4928166870f288d68b07380ba18b6e13639a3cc2e),
(0x15d76a091a4153e7eb90d26b64c77eeae63bf0f3be58f671727879d63b291c84864dc79,0x1129113f04e2bc0a43dd5c9582f9e6e0e986dc44233f26042b790b193191ab71ad3d798,0x1020520938f4013adc398088caba858fa4bf01c9e3ec09d126764dba8bbcf063e2fbbe7),
(0x23c687999a34efab73fdf518527c9fd7bbe017748a9542583eb772cca14cdba026b148a1d618bf,0x22b430112241db30359eb11f360160d27115fff24e975a5961261045022d2ee2ba029608657d7,0x1a7c5e5af920fabf42cc8eb9dec53ab5ee9c700af05c17349d3440d16ae00173c2dfc5fcf3cbb9),
(0x3629a9fd115192b5cfcc845781a9c332e9e4a522b3d6e664cd21ea3a0b463dcc6b301b38a84880249d,0x0,0x12dbaade5b9945062cbf12c62b07e7b79325526e6dddd68212b7d55fe7a40689118bb7c0d319d77969),
(0x32c98bc6cd9a0508eea805b51c935a8a70dc970f1cf0d4627c7c171a390b24d69fe2455a48c9ded83d1bfa0d,0x21fc935320b685aea22aecd53cf4a60d345494325f7607c15e030f6605efdc96507a5ed38cf8ea7427e35e33,0x2755aae7ba734c1105557026581af21563169a858a66fb09f6694d48e2e697dd6f498ea590d0f3cc132421fa),
(0xbe53fb8c256e131fcb87a4c1e7de36f07575d729439d7930fc55dd14b9882cf36bda1f20581f133596d8431e6f51f5,0x6a2c8cf653a2aace39ab0ae5f2e337789d3d6919d36671e130c1a417977ffb72c8dfe81d92ecca1629d4733bea2b73,0x9d00c7e624f4a31721fc48a46bc826812bf5f3df5643cf0f4b7679570b5b007593d6c0c35c3182b48d1e9824e00a9c),
(0xb0f57248d69f5f6255e02d6ae81f39ba7625224653cf610d17a8e26d01d4b0da633c83698a941e67e5a7e5b3dca6b804a7ad,0x394b2313dcb2028d417ae1521ca35bdae4a4079e43dd5b2e56a570eece8da2965a8e0cdc869b326f907855c23b26d9f797f8,0xaaafe56e918d80614236efab019c5c51d153f8629076c3c63fd9de0c8997a1992a6dbcb5493afa479fcfcd78cb331c51996),
(0xe84225ff99b12d3110b63b9c50a8fbc4bb10bcfc4e002f612f8792452c6adac0658700bfa2972f7f6827f21d456eb65512361,0x0,0x45a271c38f0aed118b8e20d69b6c56390a378a70112ec53694e875a5cc6fcffb9cf51b6e6dafedbead1ef07a324c55feaabb),
(0x383c642b4f3a822d2d47df96ed17aa55b63b218226f2d378cbfe4bf86ad5cb02e4afee32769d5b805dab015cf0cb58e1f2b2ce297,0xc819b460bee44ecc84e5f9a64008598ace2f82e0653b96cc8d02519ebd50344bbe4eaf86b5ec47f3fe350a9230ac6a3f13f42b48,0x32e843b7bb8f3c518edc2c2857d1f96ef53111de09c155a322fdf987eb4550c3c4bbec7de6b477c5c94fd5e2f60c0c8e584438e2c),
(0x412067443e1f409f9f2a9f9cc91b7a8126e3d4222be5a286e1d51711280242f822d7f23daf39cd94c9acb3e08574d3a06f995879c34ce67,0x33bee5cdabeabc5ad4329dc1bfbcbbf8eba8370286495331e3b5eecc63075639bf69d0f2d45cf0935c7bde426fd6aaee48ced7e6b4ed348,0x113c49dfb11ba0a7e34f3bc6c00898a6b7961f779df94a1fe7acdb2a3f57f8209920e53c8cce642e7e3e63a739ce1060e524f465ff853b2),
(0x77bd71abe6651d097fe0a44271478eea20ffa7db8a20081fb94423075b145da5e8d48339a009e3fdfd385b4226a5e0f0b53159271991b18ae93fb68ec73,0x2ab7934a50cc621696558776c386d024e1938309a0c373292838e6169f33b76a2daa66025f74c62d8035bbf673a92fad0799817c897e27112eadeed5439,0x55e8957fe80b08ba35599317ad866db603221952d922ad42cd0bc2f47e6a9c9e536f12042dc0ae5ebcb36f0620460d935005311352c45f020562a7073c4),
(0x21906e3d1cb1f8453aba8c98ea1a1c14990c616e8b9870b8c902e6d05b3eb35cab0fd505ca5f0da6334c85c6370956251f5cc5a2363e779a7bc768c4d67e872af3,0x14cced3a16f3966897e5dce6ba9ea310f491c78b41c1bb44868527f99240826244e49b6b364730faaaddce8275baa757ed77925047c515dbe03a749418c23e5fe1,0x10a6af38bfab50ec481dbb19d50df0478b149a3a024401c124c7254a106dca292f987a316d45d4b5c175daa664e1009d12b76cc294afb6dd227ee5af0c28a4dc34),
(0x1010cad41e612b8edb0954d61d65b95ad7f5ce0ed2af5a4c62aef48cd0fcb6082624db87ef56050bf0ef8f79dead5559438267f10ba3ff4ef1171d0f268e2c1cb14bc9,0x0,0xbc087b4f7a18a58da48220b245e8dbedb023b00c42c401d766129ac25be5dda6f5c4ed98d71af48411bd5f79ec96a83f8923855af903b356334b43aea11f5dec15449),
(0x2f480af6e2c1665200f171fd2dc8393847febbeaade4fb7f45c8139ca98221e90ea0c730c5ddc627a77ba3944fcc99f3e3c2005e56fed527e62c7bc1c5b9375082cb190de9d150f26fd,0x18f0e3b53b9158347da9d38b22298753aa550db901642ff715387dc5e0b7924db99cffdba5af9032f400a756545b7ac2c9f09779ab265a2d50fe536093481dc26cb9513d121f503fa99,0x243332651b661065471cd9f02fc584888bc4ee183b11da25e65b72e413779739d59375adb63c98cc526151f077fb98febf548b518266e41c3c50c9918bfe06021fb53e3e5887bcf392b),
(0x6a6218ab7e332638821f4079a70280bea1fd26d0074335de5d022c207d64cc4c60e9c02dbe3b7e5079fe2eced53b537465163b0fbf569e5bee71de0cc116d53701e7722f1809b422c3e7,0x358a630c190fcd41dc98d5b35dc1488eaf16ea48967165c326d1bc536b117c32116af7c326c44db7672ed01f41df06e1e37d1c92f76498d0ba36f93c03851e4c4ce4112e7f2b887ba586,0x140ee6dd6a8fd3b745eb2ebbffb756a2e2c9debff1395dd89a96e3435bc24e83147e008da6f79fc3e8967f25cb46a95d2de4be0482adf5e2203fa71b13f358c6b95b2a3ed557b4482ab7),
(0x4db5a805452f5ceb470cd418dcfed40b4053eb59f54e18596df0963bbb98a13bcacabf6169f33a5e58d04a545c36ac672886bc3c72b8eb1ecaca60d8fcfa594fefb8be60bcfb5043474b5d,0xbb8d887b73bf4444102b6af9844d8e74b71dff645ffec19d1c8ac80809a1bc6b498af73b6aeadfd65a75f484be8f9ce85ee3b9675e04e276a8b53874cf0cfb3406acc5d0a0589f77aed4c,0x51a15a830aa323c2acc5e19b1402b2df723e61af627cfe0be827ca9575a8882a006d07872a276d5eedfc3cb1ba11da1b4fb4efa491307f095e463b2b5e44ac2a8d5886967c0703062e6b0),
(0x39664968f1670254c0ac16c471feee69ee3316148567a7de4f716ff9bead9c54245833adb1610157e3bd7799ebabc193c402bc90656220be995c6f50362ef0a22ea26ec6d5e73eb82dbdc05502216d,0x0,0x1b0213df6232c3f8327e9fa7590106b47f076a5f08c3673af847bfafa6c0689e470d3cfaabfbf79a19925ec3dec1cb40841307b4a0b6c14f4df18210d92a3bb6d211cb14963709d3c7257946eb47fb),
(0x4ec7df6944b2fd370aa1310f86e58080eba9a5a21249106a22d1154baa308fbb8c11fe8db89fbfb40e90e25a39bfb59f6133e1c8dda61bf2d9c205e27692b72ffe981c909cb2745d4270a70b66e3c18aad,0xb5ff14be3ad79ad4ae38ca760dd5beb14e73b3e148460214f6afd5305facd4c6b21a88093f45cacf378e30613d24430c655bdf40b8722342bdee3c5ad4417b92a88e026064600cacf23eaa1244559e44a,0x3103d2f0b0b5db5435278ddcb30cc2b459e85bb998fa54143d84d88dc546281265e9ce6fd7ee9838ea140fbbf2207a371fa7d7be20fdfd1c0f90761cb3fd4a9109041ecd63c0a906e7cd75882a67c542bb),
(0x12ab7fcdb09f0cb2df527c15ea11e9f4f25367315d153681c0cf4e79b505dad28f1b48631b01311e63f0dc9e0ef0255186d967ccf3914d6eaed4532ee14aeb976b62d43c8ecbca93cffd51ba5a6631010b4db2a59a260f,0xfea559b1f6db348ad645ca8780b17ed59bd3757d06de705eec4c9a2dc96ec6ebec7f7229ed841676e4b099e0077dcf19fc39944efd0de5823b03732256596944bd7593c716406040b2ff9fa7b0d4a4cd147e32e1f8d8,0x55c1d41b28e554ea788a6990e5bb121a8606056b6bc8b0a9a9996fffd4607844abfd274afe096b122b2df6479c585e22a442d55f2e09bd427ae7c81942452e3e489f21e1bca4f81e60901eec4e97a6ed1f7a58d4c13c8),
(0x12ab7fcdb09f0cb2df527c15ea11e9f4f25367315d153681c0cf4e79b505dad28f1b48631b01311e63f0dca037f02f8c9ec3d5a3a5d9fe83e0238c0668977151e58cd29098e2940729432ec7a6223001685b60cf186a4d5,0x12135b6edf4b34e52a0e7b22a4e9cbc2d64b6ba02fb51455b469d6a427431d01463a776d3494d81ee62bf3dc7b1e69a09c5b0b46766e8bb2f09c7523fc980dfae8b457b9f2532ff58f20e2fe57b479ee415738b5058efaa,0x9a06ebaf43a5b97ff3fcaa311707b0e04a12155e9fd77b7feae0c5d2fb0e9e41d01200e4018573cf29c8c6be9cb5841cd8b15b1d9c6fe7d0811b6890787f5711a71b226f1a4fcd1425eba82b807b1c0dbfe7c35574f3bb),
(0xb39e8060125b05529be62bdc6ffcff990f7518b687c1e1c3866e3f444d2d8366aff38ced174e38eabb65a722a5921dd8f5b911ff81c12aede507c25c1a94ff6d01f48c4328fd7cc31641b537bd4db454124e94a2a838490c55b85,0x4a2be7181dff0ca402cb3a502fc9250d3c09d87e4c803b9f30725f9159b80cd4e0f507231b91374b3b8279022e738924f80ec2bd8e3f017ad9d3a98426865ee4c396132cbe27ca68ebaa3ec41bdd4aa79d3b74ad95c860f429e72,0x2b485a6ad73a3485d19f1c884ea80ee5544011b8618b55e37baeaed75ad6548ba53eabcef8a39a486608c76cd3278081deb2bd6b75d6619c4422f8669841aac6c8c38cd84661fa1da25844f30f7f59b7c88a4975be2beb07f07a9),
(0x10125b72b09e73cc3bede69e4ea7743efa108146c38a489f48a314f2509395b70ff7f7d4de0f0652dd45e4c6172e68bf2a42cd6dd1ef6c5925fd86d093789133e6acac9a0584e7136640fedd646a84688afe0f2ae1e383a7d75d35f639,0x92a7ec50d2ad2585531049fe8154f1d0d86ea6d8fd7f55a352539a1cfee4f94d506d4c348dfd93fe77da799f0896ef2c46c97521763477cb80d48bf2106737fbc90d65520e3a3ea270ffbddc9845be55f757a6a42ace7118f5b018c04,0xcd80939b8cb6d73e20bd75b11c2f22f4b7546714b6a5257950519e5ded897d1b8dc889e8c4c33b326424c353b99c27d0f7f3d1b9eaa857765c073951c33337c4b238347e9a5c530ae0a89eb284489de67cc72dad473f1bda4c1dd19a9),
(0x1133351ff4657557fff1783a52c811784f0dcac1e4786525cad39aecbe62c1f02752db9224ec387389f69647cf7790b119a8db16ae0fc6f3553e00f06b9263c51b1386609fa1cc5febf575168c9978e70bbb7051c1ba8294798259caab8b4866f4a7,0x0,0x1a7c37698af5fa916fa35f9523d15d4fb9ddb8a135a282ed16dcb68f31a2f67f8a5e1e711b20ad7a55e3420877c4f4dceb08bd6fb1c2946f848088760cd56ccbc9aac260034f37fb7d2023e8b34c637dbfda270c048cc3736808cae95c4c189cded),
(0x290d37cb444e271107dd51f3339381b224adeaecc44b596933170ac30a65b4e02ddac20dce1fcabbc24788ad642a5e56b03329ab263896fe5eff5801f45b2d7c4c0d29cebf4ae71dba77dfb86c1953e8b5d0f678aa5ec5a1e9acba43bd6735212db0e3,0x22f40e7f0283d14f08a7cf8f1f2d5abd0d349528fa4ff0622d400a1b258f950f301cfbe527d8340b338834048236057437719fa113ec83ca57c7f875819f2ad56107cca22688f073958cb6afc35b3b4b322949d76054c3500744458621ce920971c666,0x28a7e01aa10f3e986d32efddc81748c12c1e32953769416f504743165d34e7f3d7f984adb38f91c23533a79410a6057098fa2474d4bfbe7e260c6d1241c56b2324fd394df888dac1be79892341b315a61f1d6f7a102f5c8737fd5f722f3f364f9767c0),
(0x26f78bf5f1d62f152a7714c9d9f5041c18d115febe5385dedb7edf3722de8ab0cb86a6331aa82d703969e6bc9614378c4941484d8f8a8fa425dcb1a22968b81b6a3c5a9f033fb038f3a33d5e06aabb717b41d6342da14ada449c416352d27a1a3af454e3,0x11e735412f5f2432dbe0cc8f506ffa15bf9217a68fd11af460b4523b090e1043cba8e7417c22666311f80b435bbcacf4958c355d7d8343f33188e1a883e077554456963213d5e409dcd55a20c91abd87a9d847c3cea561e4cd2caf3d98a7e062cbcaa512,0xa000381b6d918484ab4e10d6514def7331b58ca0d09edac98fb5e830af94f7542de43d94bee5adee67a06c981b3800066cc688bac064e20627d1eb352e91064d48fecedc3fcd95967d6c58e41902d6175c9f1e56f20d55939c0a6133de22a6e74f5b5af),
(0x19d011fcc9173fde21b67ecafb868f018c638dc1c37fc946402be8eb0071645fa8e55a6d75cf5274f6c30b8ffdf21860c5e007d0dfa4421798be0ea6630b13acfcc933e90a79cd24310cfd98006e99ef0a6a0850db8f5c092a097dc81b430f4095f610bcb38f1ae4b5,0xe1a1a0766068365167f7c35d470402846602a8f77bdbb33d325671cb0da2b8eea48d4e3a50495149b348fb90dbaf79db76cd34b665d0a5bb298d53ef87db5f79eb4d3f76bf3240c62550265ef48b8827f8b4493b360d16829d4f7e54ba9bf3a2c4f3006e34bb38c0a,0x157f3edb33ffcd7a039c5fcfe571e7b1c4ec65c922ec02b9bedd86e297b7b8812d8e1bf25f15b5499d497bfcc1c65ab2fdf42102e57fd232859ea760cc954a8536e08f1db83b160f58ac7ab9ac8875503fec03fd81efe16c7f6092e95b43c29de670fd33eaa43c17c8),
(0x5c52d255c0bbc7cedd54593ebfdf253be9bf91e426dbec43e3450cf1857590a0a475518dc07da54b97155c3ae2a704711fbb67f4722ffb5f4ada54b0650e02dd6b369a5d52eda10134038002bf9461490755affed25e67418ae976391c5060fc86d77067a81c4c6a635bd,0x6f8794843073ad0daea57933fde1c130ec09bcba4da6e4ad9fda278514322ea44a4f56af1579c4472f4bd5c20a09cbc2be4aaf0f433cfa9efb3e2a72c4524d107de3cdedcf559b1fc09d650ca645aaa7feb6bd2ff82e16ef3fb1285760d237a266a1d1a0d23cc58f3b34,0x3c6520a698863c90337431f312c9f66a1207568aa7c60371d8085395a194e4a496e3c03d3cbd2349ea3e479f778e0167b45f16d448ae4d1ba3df9f532cba58ab9368c25aaf816c94ac794b3e1e9d64757dafd4dd8eb43855d5141c54ccab13847ac74b3b95afbcdacf21),
(0x7ccdb5750bd9d7ca1411d5e4633f96454dab87277ac7ab12856987cf3d793cd22850d78eaf05d9427eec4ffd5a03e6712bf54636e19c30b2cdd69446031ed6d3bc9ccf4d9aab23620b6d5f5f4cfc1071fad6f3e678fcbe2b34b2d8596b73ba68dd4d67af54ef216a07eb5fdd,0x34f5744e8fc9afda8726cace2371f5638831faf027d506c12bd865d08e37d46b36d70642f13e376b0c5d45d51c38dee8cdbac77063187b5555443ae55096593ee3464b436bf3fb731db9451157f3b0225c894fbfa464ac470aedfad40fb4c449bc52a6fef31d7c53a3f56bd9,0xdb04003756568a669c98c7a2b9fa5143d4a2fa2cc69913e7493c1f2856ddbc964c5728c490d4133d808b89d3849c25d4a57343088f6d93ecbf769b633dfef6e6bc1f8118c976dbb162db533bcf482503205dcfd48f1e92c6cbc4e3cda30e52f5de2082e983f2f0dca9c525),
(0xf99b6aea17b3af942823abc8c67f2c8a9b570e4ef58f56250ad30f9e7af279a450a1af1d5e0bb284fdd89ffab407cce257ea8c6dc3370ec31355b7431d3cd845bb7c21c391d6ccb260d170d32791db9c522f9fb267f9a29335b8fe4f40ec3cba6bf10a4032b33d1e624db2e3,0xc1b9a5c7aa38cc0cf28a44188cd3919c9390296afbe46b69d5da3b319a7ffc848c27cb6d10844b16277a3f997f826fd85be0fc4fc9f43701ac4ac39c0fa8cc74fe3200620c8a07047c90c0c1e60ec6cc84f9db99a148e3bdaf0128ab80d8c3ffbe11bad17ed17fd3124cd4d7,0x7ba78a5b0af7547c14375add5c5374bc0d819c713e3e00e059cff87e24d096046ee40e4b6a200105aa23ef84550a0f828ee8e3efffca066a2bb35148d72c8beb81703304b9302b99389c56877d12e19487ad17763179c4960bfd5edfe28148bb19177c935d0f8b359251fd12),
(0x32cad242e5790ee62e4b701f73f8dabaf4c321671e1a1b86c38c3e4f8073a2b5d7405e71c02db807f7d58a21ebb344ebfedd671eba8cc368cf97e3a4855fac87ced18f41e78a046d776bb649e79ff65e6e76d85411e1169647aa98212b6807b24212de7cdd984e4f77a9eb7ca00df5,0x0,0x22c7bb06d539f873dccdd44c623c37ba18b85abf1a676bce96b2fa15770ff4921b76e281ea2d3413b3eeb29d9973db4de7eb7078e6bb2cc86f5fba624955d440cf7b175f8d8dddaf47562a795555a25980113e43d4d186d1f5bc9fe573a597d53ac93b8b84bb636c81395f2decf777),
(0x88811513c8b5580a9c6abd5487accbd671cc69c520e629fa2d88e775a936c548b27cfdd1b47ade956a0de33b2971c93a3cf30522955a4d2920b0f2819aa600b8bda2775690d4b8f646bba2a534c8608d64f40005296a676a7003b13a21d0703b3ed219e75773daf5e34c5f9fe6d258b,0x667dfc8b7930b7ea84432114c61d462e423cc8aaddf46aec93d71408edd0aba863123abc825f354bdaadcfda66b2b9d693b363343421fb8c2fbd05c2e75bda2f2f70c0773902a52ecc58f00720db1529f03284526f2f88905b350cf116a81384bf1410c3854d46e95e698556d5586a9,0x822ad84c35765f8f8773f3e94bf999eed522876e5ef6eb211575c3ece7fbd263f3708f76152f8bdd1e37a6ccec66de536fda41e68e1d310353234383980b27f8ca071ef55801ac0fe20d0014a952310c89ebddfceff941fa55a78cf1e7267d8cf6fbd548e973783099309ca27bea3b2),
(0x2d061363b6835039fff774d291800e7b8b28dc22f509ea787464d7d7df0000b22a5f19f7daf746ca682af4a2d37b77cf257a68019822f8d3401b47740591706ff7f70094f49a8ac5bf63f3e5c5f2aa533e6230c50d8e480db4f82aa1921ec321269e71066e9943711b24fde97b9663d7aab5,0x10e2ae44d85944a164b831896136594ee4534d94fbbd51665baf7d6884edccaf824c864da12e2de8f42eac37e60191133ec77ed1db199eec9bbd467c0179d866d22d0606b310b7f3853ce4b746adcdfe3166729f7acc0d4ccb38624ad76e33896f07eaa96cdf9757ce7b825e9e12e19be6e3,0x1fbd8e837587ce5e58cfb0ceca098045652e41a5500b0a249117581bf5710d0cd30f94ab37659599e1e68b6ad0f3ae13bd4c2629a0177dec003d047f68739259bdeaf74da3903d009d9cd5f596852c80ce367261d63d774381f88d164afdf0d47c9b656482cc1942d9c60e6e51f91eff17d3),
(0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fa1e987,0x685b61872c9966f2697197f3582c0599fc59a846b097156071a28b059e11fe3da35a74f0dfb1f45dc05863f568e237333e5b3ddbb60bdd05e523a0a3dda8b2ba134e1a279a84e6ea9bfc2e5985bfd324f222025d3359e7d48d916ee52e595e09a6e01684dfe5deffb1643c5e1fd4ce67895f8ff861ee3e9,0x12cef921c1de83d45211d5cc1b190c32074aed77503fda140173628297cd4563f337f884b63abb0af5b6d012df798600963e8a37258f3d40161429bc076e3b9a3bcad875cad81fe188bb8cf1ecada07407f708ab724c36d6adfa0ef4040797d5586fc0149dd3375d60a2292d6a886bd32851978c3d289243),
(0x279ee0b140b47262c5561ccc7e85521400656a27ef7,0x0,0x0),
(0x2d3175fd12eaa7e442d5263fa3f4e15cad8bf165ae14233b4d703,0x1f47e623424bfbfba43fa4230f8e57cfeb2a114f375e9a68c2efa,0x867e8d8d625cd16ddccd7e89d9e8249c7ae0d1ae4ed1c2e78d24),
(0x101094f0f5b969ae23c1c4989f47a46876400f2bcdace7aebd1ecf0d,0x0,0xaceb00019604980b718416de91cb6ca3c15ef78d650d868f27c3dc8),
(0x153ae9d4afbb9778f1a1021ef1fe5b281c086d4b23a07a429c13ebbffed,0x0,0x546990a93616b3710bc31dfea9369d91e13b897e893bf7cfb465fbf1a7),
(0x26f5c788d302095423734da467cc5ed79d2e87547076af9070c4c1146e4e609c30096431,0x11a2a1de6f66852ce31a6610bc66bd2fd5fb90ec6f7be463e5d9459e42960fac3c50c5fb,0x1112bfb1094ba7da0aa6238755f0cebe44b508bd04a65266744f199c5be576f74b64effe),
(0x287449c912ccb7b3a6de522eced7eb08fa29f68c96ac35ebbbbf6df8f72169eb4fc17836a5dd873,0x749c9902e5b534c6a4127f53d3389f85edb61208be95bb72d53917b7d16b95a3b18cb0f56aed13,0x23282a403955d54e9dbea212dd8bd3c463bafca8e93b694602bf32bbcf3b770762127f580d99cbb),
(0x7edaa65f43b3710a9781a434471b9042667315dd6ff99e4aaa54e49f969c6e50076ce54fc604a1dd41,0x0,0x17a643ddccd64e4271857081b03e877d8fdce73b01e9772bedfa5735d3711bbb65600dde58c58e83be),
(0x8000000000000000000000000000000000000000000000000000000000000000000000000000031b10f41,0x530a903a2fac6372051c6b3d116135f3e4cfe831d23669de52798445cd128476a44c5ebef256f1138d207,0xe2909efdc7f82523a32568f0caf546bf1050f48c54a6c93aa236e8c6184c4c235a8b40deb26aea0ee5c6),
(0x1acf5f8f937f88af2f6a6fd5979275c354910399cf3d73c14fb,0x0,0x0),
(0x1381f2c4508343a68571cf8a9b947de2b6100986466ed16e211594b599f92b,0x0,0x119552c3d423015f93f9d8f206a149d833383e6a1fb2d46cc7d90ac28b730),
(0x22631d3455fca30c5552f2dc50e7ed37cf5e80faf4f15a13006f9d4492c1095c41,0x19626650fdf2457ae2c544fd06eb8e99d9282bc9d628e41f102a02dbb99620e78d,0xfac6217043d41f5a09cf21daaa25710566cd85e7a035e2eba2e42a928acc9cb4b),
(0x2a0b2eb4fd21e35a14526aef5eeb91093c57d9344c83642e65f540cb0c5a6729573b,0x0,0x6b4bbdfb459aaada8c0bba1b597f7f13f581439536e21a233839a74a82d30643d0),
(0x63085704503ed2852dde21e1d494dea0c1347c4d3fb23229597c2a8eaf2eaca9569011,0x0,0x34ff810609123e2286bd5b33236007346375a7affac705b7409a79e6ed12e65cf47533),
(0x24d0bab13780caacc86422e27ed1f39f0cb2e30d516869cd4afbc4d4fd93dc5df0cd8d9b41,0x0,0x2142fafbd45535a03aa90b84b2a4cef076f0bc772d24dcde4bf875f13f6106f965e4a41ba7),
(0xf157a21b85cd76a1b49910ffb145ed82018b20b38f2b5ff34e1e3781b7e2ea21b4f47532b3704d,0xd438f3c3f6f738637a94b42e403c36a158056e8c4ad2bf302d029c1c04157458082214b9684cb7,0x2af725fc7ea5dfbbe0a5760f7426efc532955a25c6061c48963a4c010a66b42c22a5631627320d),
(0x3a3f34e80969720eecabdecc9d450b5ec70b8889d61f326b17064999fb60a29e9a20919aba63f9a4f145b97,0x104ef669dc7116ab88525f3b81e711cbbbabed6fbcc80c0a5ff714a9396ece9077fbf587c268dc021fd0063,0x23b13456a07b086c3a4e796013f6f2cfb4a793b63a51d8d55c8e90a00a6a66593dd27c274aacfc680c3fb12),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320af099,0x114f30a02aa80bac598291e2d2ddcf469713d45f188194ac4b8243052529f23765b390c3e9dcb8230e434a16588aa4,0xc7056c5058eba85b7ebb6f62e58df804ceb2328f7e31bd0fb931ac9bba024d438efc5500e578b072eb00a0d01ff0cf8),
(0xa9a0fd783e922f9f876fa5c6debd78189c2da4f823a03b4f,0x0,0x0),
(0x243f6f0243f6f0243f6f0243f6f059d7a841f38f66bfa58de74e69,0x0,0x8817030d3ff8270e7be474e228bc6556b38db596317e1a9f17dd4),
(0x200000000000000000000000000000000000000000000000328669dd,0xad5816001d25d7d6546215fd2bb5fec98d660a5e67a906a2454ea78,0x17a213132e0269b7bad639721060db22a413969dfe28cb68e683f1b6),
(0xc5ca801421c5dbdebfa1f19295e219f8e84243d8d,0x0,0x0),
(0x24523c2a642dcd111c527ce4b799de7bb32c732b33aae3aa0d02ac1,0x0,0xdfad7c95f07341571f75ef4edbe7e1904a83701a4579dfc31ab54d),
(0x8f3c2dc8d38434f0e78c35725414df2242002161ceeed356961f5a22d2b6269f67,0x0,0x372972296a8751bcc106a0e981d44ce7aedb45c7329a62f0b7077fef96f0572d4d),
(0x142476703dbe9771e08fb78413d2ef60d1c5673af4e42a97330086a1e9e3bbb8d68f,0x0,0xcc59f0fa83abdd12648e84d84578b1b2749e3e9a711e3cc6649293588f51d67d6b0),
(0x104ce76d97d6d8891a972fe2733e0706a9597a85e27bd78ea296adb5d64949157ac7d300aa2c119,0x0,0xad50f3eb019fb01ea2844197cb4a99c38a7b346ad12b22f73e6b53d633c57a2b52a0435789dece),
(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000032743335,0x7b48395476aeac5fc5bd42104c6a2775bfaa985ea54005e2deca5a1f3f7a81adef4c0e63c437fa2116961572c97f29,0x4cfc200fa234c3903f380949333f37996f6461f452a56d07d68950c0ed5fdf4916660d5d745ec5b8bf09e766c45ed9),
(0x4a3dacaf7fa91a4a30e96117e32eb36dcc724ea79b,0x0,0x0),
(0xf5597a1fc757594da22812c87bc7058e6ad19e895d0e95242b3,0x2cd0a1587a15f1d3fad844980196ccd0ef1bf9e4598c8cfdeb5,0xc99d72d2d6514830c7b0305dbecc5268e447bf16db9136d5406),
(0x17cf66f205806212a0b49392a4c42cf45c08a739511fe915e02e1bf,0xab53a4658da59177984ee4d2e9948ebb7b21ca42b8c84f8551287d,0xcba2e0fdc99aab11534745a1a08b6ac2d9bd41d6f1b47c76f98dae),
(0x1a78bc66f9b25fd0b2a3b817d46ec35f837540bc613c663899fb84ad02219cd,0x0,0xf33e98e49315a702b1cc2e5b2ccdb69dde28361a932256493ba9969232f109),
(0x3dd57528fc537e383d9f3f551534c6c5453039918cdb2948637ce73214b025d0757a2ab,0x3d9ce1f6837139caf27e362ac0536bbe7605b2ee859a9b60541f749f2a292abe8a04836,0x2450899c3bbfcf3b36fc788e06ebd7766498a4949e7790924d26bf0c75e053d894408b9),
(0x7baaea51f8a6fc707b3e7eaa2a698d8a8a6171ef47be7e2a57a6884652256fa40cd8ba1,0x389a37dc6704ef8511e58961911d15448ba91216af46b4f1735606a51bd5564bf69ed68,0x1bd588baaf4ba80866e5acd19fa326ac8585835df2877b53723a052740641b5d6c85441),
(0x200000000000000000000000000000000000000000000000000000000000000000000032f7bff7,0x12159013f743dee4e3f60cefb3cc553d742016ab72f47a200f822ccbf2d66336d68f24c5c2469a,0x11fef2db2cbfa4dd94e383f73dc7c7322dab0d914e287b13db66cb0f20f8b66caf693fb72d977),
(0x2a9d395ec62a0d51381ad076834b303549ce62d4185,0x0,0x0),
(0xa9c84a47a07f5637b5b85f80a9c84a4c626ea531168d21713e4ee7857df,0x0,0x7c4f15b6ba221b2e6b72fdd5302a90532972df779c07e5c0624fa907353),
(0x2000000000000000000000000000000000000000000000000000000358dacbd,0x146ee90833f85ddb2f6c2106a86e027935d722ab16ae436549c2bf3d3110aa7,0x14c993f7a267d44b5c1e5d193faca3931456a1b6dfc47ecfdfef149b3cb451f),
(0x4007a6f32cb503b0fd90934f02711f0e0dc03399e40313,0x0,0x0),
(0x40000000000000000000000000000000000000000000000363128eb,0x0,0x29e26103e86705a366278c158a89d1f8c576dd12c8f2e5491e274ea),
(0x5450a8a3574806fbe6a31d305226bd10658d337680d16df3,0x0,0x0),
(0x1c5c5480f32f14d54ea044f01b67ac8e219005bc6cd62b23cc88ad9f9,0x2c6e284f905aa23aa67bb7d13986c0f0975dd5e8e99087d508051002,0x1c48ab5b9252a7ef273629aac66124c2b8a240abdef1f37bb51496766),
(0x59e73b4a08cdd5b714dc2863d65e7edda7b2edb18695ee89171fc57420052a8a4e15,0x499f74126f1c1ecde6eb7761b759ebf42eee113bfc935211e4f3f5562bee951782f5,0x30fef4a29b2f6370e3587559eee5fc2b60a53d3589caeafaf4b194df6387eac0cbbf),
(0x5808f58068d4fed1b1f68608e204532978b7024bb94b608097a6a7260b1f12e73c1b9213b4f3,0x4bcda1cb0bc293b5062b43f69dd340a6bfd4be4f70567398a5a593a6e419cfd9d238c86714ae,0x2040fa92ae0e570aee3eeb43f65398db18734f42b359f2c5333fd0e243dc99295b7531a2a3f6),
(0x1a47bac7df6d60367d89aba51b9ed49a8470d55e4e77c258c4de911480043da1f36ee1da78b0c6cbd1,0x0,0x19ec3d7f05d55a32eba019dea489d472291bfe777506e2f39311ffe7ef4dd1adb690d6253be23f68d1),
(0x800000000000000000000000000000000000000000000000000000000000000000000000000000000366f0ae9,0x157e3f1e53079a85213cb3db4eb0fd01d9b9f26437e8ec99f8a0e599cb1e66fbd0179dfdb3d8d236a95eb0a50,0x5ee372a01859bb8f160df9e0c77c156bbb1105768275c82eba55c5b907ac0bb1a042ab8f2c0ce6d3a31fe5e40),
(0x920919c25088739b2b0f702a20e736f4d32ff2620431,0x0,0x0),
(0x6eee4ccd9c0ca18a67bef66916dc50b9b66bb583008bd04daae6f5,0x54f2fa8773c05555f44344c7c77f39ad220fffa7e12143a7e2522e,0x50a624293d548a8f30472b6c0f16a0687631bc1b9378433a03bfc3),
(0x1cdfc07fd70b6cb34fdf30557ecf974945efb3cf9c327d0fd7e0168b1ebcd,0x7e2fa76e5c440a53247b6e95aa59faf008f6cbabf6022cd2b0026180b505,0x117ccf6a2692bd416c5895b2662dd5781a7f8d30ecc458cf0a1a5276542e9),
(0x32c88850d7f7d7ee5f3a4ac25e489bd497d9cba17458d28e4ab961c2556a3677,0x0,0x1df2191524d7a8c5370e69d0e30dd0b2b896c777195a634e9df908d85675ba78),
(0x32adc090f555f43b80861304f1c8e38a69da98959a2c661b89331c12c61821adb2df,0x0,0x288ef5a443e434d4e7945c5923be5133865416ba68e949b9f08ce013289b802399be),
(0x8ce433fdff4e39c0fbcabd181afef135694f150697d66709f0fb1a5bf651c0ec4f41a6cf,0x0,0x65680167c007f5ec6f7ed16ef1bcc54cf024662f7d804cad96808fe30341991f5be02ce0),
(0x2b47195dcb961f1776e2885bea58faf5fabb0a5be8a88d8b9dda2400df1a80f30d0ac5437ef80a169d,0xffaac854036e21726be4722bb516b56eec30530de8364017a8c9b86a6597437f9c878634008b14b6a,0xc4adc59add54b84657465f8abe52f0a071789564ee0c216028376cf389373fc2ca6e36869f3004082),
(0xef9b4091cac2221d72054bc11b632958d26d81e7400a6f7a3aa9be9f5b217e5bdd470995a1cf033a253c7f7,0x760ec382b01452fbbd6d9b3793b1d10e165f4e92ae8b4c8871511d466513764a0cdff073ba2b04de8ac0ab6,0x2e0d63698adc5fc40ed072b6d29ca6f6c066cd50182adec6c53a1865708b8fb51c8f0f956f5dc059f04e963),
(0xcd9b7146d6cc890393c761c0bc40fdd2f01e205f6476eff01b530de87a56fde84db962399ff02e070dd3bd283203,0x0,0x51487d22170a1d152c21c2d107752875928a3e528751f296b602de90c12da8010b11a2efa9e9c0e5cea8903c98e),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036e4abff,0x82571c75c2e651e589a6007ebf7a818f21e63bc240098c7bc543dd9ecfab04e1c08c64b15cd3196ea066b552c457f12eb192860,0xd2ca0a75eaa5960f806d864644999eed367dd16bf9305f67438287e1d1568d01348c0b3482609ff30aeb31cd2b23f2cf7302d41),
(0x93c17548ff0e2a5d09868bd0a51c02287f8fcff5f528f9,0x0,0x0),
(0x1000000000000000000000000000000000000000000037883511,0x0,0x3f71ed186ad74f618291449044f04f6ce178de2e1f415d655bd),
(0x672ec38825aadb5d5e2febf9739548eaeadc86791512401bfd,0x0,0x0),
(0x16b3aeef2d6196618be00528132d4ddac6d60abaef132ada660a0b,0x0,0x11b5171eff06ecfa84d8d9a8e62502725226bd9f1c7e99a029b43d),
(0x854f694b1da3e2ba96092127c10473b62a8723505e220d531a9a679f7a5,0x0,0x3da6794f949905ac720e93df0fca819ccb4c12d09129bfc24e7f7c78c24),
(0x203d6c42988f5210d3cdc7f0433a843339eb1073c8f1e9c64bfb95cea0fce0f02a01ff,0x7c7c696fee6755df2a329e7af7be4a3fa4daf980f1dd039c042137d23735884f6e4d4,0x7d4f4d35d235c3ce073257188a09677f6ce05ce503a706b8efff96ea90b4d09c17c5c),
(0x68c79fd86fd1cab6b05cc9ccda7e2da67c3a3cb44ebb9702b83fce8121096fc78a1cc39,0x3445ad8142a670b6b2658a2f5f60a3d3c052f68c11138e021873e5a4124f072d68dc13d,0x113957593ad29d05bfd46c439014dc3e028fef53ead6bed8ea0ab8329180dbe515eeace),
(0x2307e7facfdbec2171a0e893741725fe0079c59c5329f87b83d1db9fb76ea877173af9e600bf,0x713d46a28440e20d200ac4f6ce3c1d4f0e955f4be024a9796f85f95d0ab36e2b6df7101d7ae,0x18f854e32fe310ecf96771c98fd8c1873b814329603b5fac8e428329ae28a6b9b14334163a82),
(0x411c21dadb75f1d1e901e2469035464d29425499891c0da7510810df199c1dd5e6e6d7657b329f9,0x26e3548a11371a62c437f905dc7f5729273c9de8d4cb7f7b4f4a9e9c85e7924158a33706f02cde3,0x1d4bf03d1a7b1e32fa0d75a27dfbad2690e435dbf0a0b4d6e7a2e1637451db05860f4356c6b95fe),
(0x23e4a6c321141b3df400ffb44ee941aa1e26b64811a5c4de8a2e8d55b37fa547f110088cdd20f83dbb6f063c70934afb,0x19a086fc62760ce3fdbba5d96b158c170dbf9c90b085fcbbcf5353eea4815c67f03b2463eeee416344b80cb56bf26f4a,0x12a0d283afdcca19816ba50d74065a02df1fe4366c977cad3b6ae5d34c1dabe799a397ab4dd0b8ed98df344d1a3f581a),
(0x4b26bd288d421909b6e217618538617c2f210da6e4f31431edb5168328e4fc61568610cab66dce7c61bfc99cb870e612579,0x45fabce57a2b46b86c57fb0ca7ee403e49ee0507d12e15459212652f3e04e5cfebf2bd41c42bb9b2042895ac8646c7c98c4,0x1eb820d2f535f435f8be4eda1b40d834c3a9c335b1a04f1ee629c89553522377ef5e5ee3bc31cea3f5a4a25a29024d22157),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000381c21c1,0x1eeca6339dfee833ffcc16c50f62a2311cad86e00cba343ffca1c5a7d36f30b322bbbc0466853bd1df094ebfd94d50d32c6890fd8,0x26123314b289133e9112a738922a53ef3e92dedb87f5b03630379a94dd9375320f20cedea485f0a284375df4ad7dab6a150497350),
(0x17323b9c4e4f8a734fdf63e249912924640cf77e0e7afc0fd91,0x0,0x0),
(0xe7f6541b0f1b68811eb9e6d6e4e4397ed70fb4c674c2678ab49,0x80ddfff4a9ca9a3f713548be6be6d77453aeb6fa0b31d24f1a9,0xd1c72451eae74dc7e817e4e381fde56d6d514d77aa481ca4feb),
(0x17b3e38632b45db947fa04e044aa56f47ba758273d4591c3f8abdaf289,0x17409484f7e96fa789cdf10d6fe1c662720e59a7478860ee84e7798955,0x171d3874a2659bddcf09c6dd0483383c5e4f0e0a2d686200b85434f254),
(0x230c0326c2ac1676178baf12722b6cf9d782c478a41282dbc41232fbc56c5259,0x19e25ca7e3de598d1e9f0697b534c94e4bda3bcc493091866831ef59a9f84347,0xff124c30b4080cd15dc9a2b7103fd3f19c37d115d36463da1619ad29b46598d),
(0x3240888063ffd5c957570e4a1a647037b6bae92f9738ceb6a76f5c32ecbd0a54e1f4cf75,0x285815bdbefa82939df55437e4507e8ce9f6a28bd180af23cdd6100dbc9df69aab2a3d92,0x2477270978b0a49372d0d2e95222c61fd09d80311f99ec1cb9f1a1767e14362089def77e),
(0xfd6b705f784b2b1e5b74050fb31881e8f6807767f7460d64a698206482ef1e629f704cc84d,0xade942ca1f26169fb2268bec796f90841fc5b278a88f2210572d5939889cbe91af58c450db,0x42cfc425c78c8b9e43d09a0d7a3a12ae6a40ce6822de8fa41718d12adf53c44e796ece27e4),
(0x36ebf770eec2e16aa29fa9434ea7471288212834531b3d9ae31c9380e60ef4706945064c5a5a845,0x2b7c21dc7e3eeaeca628bef33c70e3acff4fd3eb3f976d7b15fac96339fd6bb6f09ec4d6dd65610,0x2a5769e6610641e85155b1832bc8f200e1e0993830004f789c6cabc880f71e675db504345bec77d),
(0x6f68b0b36993f8da1b59f78db4707abfab7ba25a012542766c72c4bed2d03e6ab71d8cafc259eeb674b,0xf45c3978a371c6674bcfef1ebabbc22bb461825e0feb138c5acafbfbcaad545ae1195292af5aa0a70e,0x24a1a73411759fa806c18ecf5277219ca732d2c35e283c09913c454b86ffc3c538ced86cab114744b47),
(0xecbe777d405a70cf7a1f2e0d1f6f04d74c66b8ff40aee9d1b054a72b2efb221c194b7d825a3cdf5a93ab,0xaf46bc9b49c5dd156ab64bcd54052e46abf13aedb1448b831bcbbc949423adcf15374f9446b8aed65f78,0x717549f0b49eac62f0b5af95eed39857ff0f3974d2fb0cd6fc764b28b03aace31deec81ffc000273bd2e),
(0x1f714bdea28c02fb8e38241dbe2cbea49825a491e6a19c406eb6e425c6e537f17824041a8f29ce9d299643,0x14dea0da4e695a09af01dabda83f02c3919b4ac0adb7a10777b8cf3ff2262194b239ddcc2175e4bffa0426,0x1de10bb16be2da53d21015f488847ee12d0d36e7165986cfd17c9e9fed859e8d93e9c641dbc52fb006bd6c),
(0x73ae4e808badb252e5e49fac0c8178b2058d5f728e6be943dc85b183503aca44dfea9db77333e10a2ca8fc750297,0x26740daa347e614830ec8ae62bf74a54436313ba7e51bc38c01eed83b6055eb923d89c285ead6f9c8f68f0f4fe2a,0x42cd99d5e9941e804453d25d8bd5acb777f67932e465305c4418b9e6e93f940b3d68da78fba5be34f4d4d569cd75),
(0x3ce92439d1cacc9a41871e328173312b3e9303da3c8259aa87b2ed20a0e5770e9d0633e7709a5da5bbc0cf9fa7fb73aa8a13,0x208b12c474ed85e3efb3095a4331786f4c329fba46b64140621febbc2c1405f461e3886fa13dca43c10ecf4347e27735ffaa,0x4857a1ca9a92996425d2989fe22833d6db4226aac52b3eec2b6140126c21ce8019ea4f87ea8370054810d5983888db2db5),
(0x59f03f7d5fc5721bc4c1829693241699da6513b03d587865cc4f1e175992dd79b75f7460b239a542be0c84e8e48900d409a1fd,0x2b9338e20bb00c321695af2608eb1a1356093c50eb6da455412210e6214b1b43adde8d694e8de61637135040a882ac99869d96,0x50054920884ef1ed5c65f3295054ef5b848f91da9c4478ec472bd9aeaf5a0abd40637448dbb0fb0fb8fb42123edd1c2c9617cc),
(0x29cead834784c80ae875f3b3fe65c6818484fc26ec841ff751f89d1c10d2d907643d652ef2f3c7be9dc55c7fe8a04306bb72f039,0x113ea87a3c9005c97e68c14ca065c4dedb73004262b30bbad4644aae7559cbac0a5357b0296206447b49867ddd10ba9498016294,0x372e82c181c961a9794511217efd127a9456b19a2c38cd5fcd7597dea602b25112b662252407d0176fa52ab4cb47bac594fc50e),
(0xa73ab60d1e13202ba1d7cecff9971a061213f09bb2107fdd47e3667668603a5370876c27667f8ad2de6b98c49ddc7981bab2db5b,0x5c76b6413495366aaf9fc56009d1de7017fd2ccc77b95d3b73f834ad72d2f4d10869e4612c58833fa394e354cf67df20fdceb95a,0x40769723948a06ae92fcde4bb745cbc384061f0d1daafd0b8a3d203fcbe672a3b9d1b82178095fc371316db6a8e2eb83824b85dc),
(0x1e946c6a460fdf51fa88468167d3f1723c2e456f787fa461a6b542ddf738365f9a211f2a6b186913fabe6384b3c967f939f9c1df833,0x13f30c87404ef77d8a229edec48a002f51c57b264a6e27b1e132b904a68011e2a3edc612358fc65d99b42003b7e1fd8ade191f6ba82,0x1c04193346ddcc36ac8a87276005ee2fbb1544fcb40835cc8094d57a20c96b0d901036a3e640a3ec11bd9c5e0b596e4e837a458f9fd),
(0x18d8981658ece5729b8eb949245c342cd0e5986a91e7b58f577345cacc233023b19c72d19475165dd1d2c5d00170660015e0c456bd5d,0xbfde65d912cbf4d72081093c4d14b25687f8f1e8aea2472ca326b4c4a4cb53bff8b694f138688683f2534e29f95bc8a4ef9658953,0x28c01e8473cac1bc3bce1f01ee9d4a9693bb9bca672035ec9d6907e09a5aa73384e6a14097913dfbc3b9b3c84cb13fa297a1090fd93),
(0x6044ee00d09a57550effe48466d1e5a0c72ce42b80078325add9e63564226475ccbd4e7f1f61b4d8aa3b0b66fda736a895ba68715574f456c94d,0x0,0x2f1b6f21f5dc67bfa5f1a6973cd9a78cd37f92f8feba2e0792e89e5ab9a90f8ee0dbc5b7bcca7cf1de4470ff9f8d5c5bfa80f0887c87770906a2),
(0x4bd47500d08841c23d76b4d62906714cf0d1b7939640b8d5dd31fc4c2049758cae2618c01801eabb90671c2429e058cacb6d0bfd477b06d49166ef5d97,0x0,0xaf16e91c1831e650ce4e4b6c21598b0ffad2398d2f55e5fd9c37aa78b2b774624314df62b379c1bb7b2864b5b73754e0287d745f2816d3a327fe0acb8),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003820c44f,0x0,0x25d3458410f630ce93a49f41f018d6cc1905c2a011effe52c7301db66179f073ad1dfc57fecc7c0863f6b32ebda40d6f45fc06e917a80f5508e21a7207ebb),
(0xc20198c0af248296baef353159fb5f65d12513c684049,0x0,0x0),
(0x19534bcf365f3e2b6153e1b16b5c2419f327f873ab1fa3cc4c28c2982b475023,0x10777a5df836be2613be03070cccc9994d9738762ad7690e13cd1797b38407f4,0x18f26f59648c73039f746d192499281097926bb5dd9ed8e98b17cd17af7e340c),
(0x41d83066dcb376b54db31417256ae6ed86fc73f844d7cff448ac82ed5b392325229b3,0x36cf022040cf88d1ad7077262656acb3c9dd26698231a03f02b891b8076ea2e1b3076,0x2cb482fc9625e1a9a44be74dffae72a14131a2f773ac41197063f8ca2f65c4b45e15b),
(0x8619ab937dbbffe37f1e970aa3d4981000cbca618f471dcd60263601a5c46ea707d87f6b,0x48f87fd2df278af74fc5038fb6bf74b04c38d344353bd2ccd96565cd17aa5f77f87c1083,0x42c2d2d21c862192dd45623bd54ce083c84d3bd92a0c47f23ef85e5225307f76bd2bf604),
(0x2ef32c44dea6a91371495e658d47280c7ccca96cf1f60739a21db22d3257bd5bf0d0c535819dd3,0x0,0x9a04837aa1a60d819b07e8448e58c5a6ccb9eb8e015bd8b84e469b64b5b098f3c5345e1a19edc),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae7439d,0x0,0x1bd54ff8eff04cebe903a27c00b0c537fdd87218f4fd7675da20b43e6c8f943a4365634ce24c42db1bdd0d66ad94e7),
(0x3bca5c705d822cc4b1a22415f14ef06efdd9eb4a6dc1109dfa5,0x0,0x0),
(0xd8bd8f1752f7e24903ebc2cf8c738aecc23b9fb2edae1f4f8ff1,0x4262fe0dedd8fa6acd72fa6b0cf385eb75ea811de3f0874e3d6,0x946361412797044dcc200f8c62bba0be5381d04dba481f5adae1),
(0x35d090d73a89ac1f4109398ea850279095d4ca9c6f84efa163b63329,0x2ac2934ae650bc3d91f282b1bde2323d3d8a55d1d5d1802ce736a3da,0xeb48edff875d64707f606b894e598421a2dfd07f2df2d4542d73d78),
(0x4000000000000000000000000000000000000000000000000000003c1b71eb,0x0,0x2e718e9e29c70bec5ca0abcead5c36c43c631a3f4f581e8894c435249518b),
(0x29a83b623626c6a5e4f005040ff43e52d03e6019595fc65453f,0x0,0x0),
(0x36accdf0e712e4b9bc7b06955532979d7a1a42d82eb4600da8bd,0x0,0x277aa818c29dad2ea2d4660f0f21cc5fb0ee4b0c08fd80e27309),
(0x40000000000000000000000000000000000000000000000000003e2e3a6b,0xaf10885cc4b1d9120966d9c789c8eb6482edf7e9b0e222558a9900bdba8,0x10b14e6ac33de0be6de64f50855c194146d381b004e24bd4e999b6741eff),
(0xb3f93cd365493ec8f5b789c243c9fdf84faab,0x0,0x0),
(0x1555555555555555555555555555921ca23f8b17f57d4dfa956dd61,0x0,0xca2a1b2a4b2e60499454fd29a351c122c45a7d9db484c0d4fcc486),
(0x40000000000000000000000000000000000000000000000409f2a5f,0x0,0x172cf8b6205cfa9e9e629d0e944b56e05101ae88cf65c8807e6ca8),
(0x953f3c5293c49988c4665b598590843bd2fc8be0560cafc9d,0x0,0x0),
(0x26ed0c90c58e442ba580bc5dfb5e50fe6d32d4a0098b0ea9747d286007f9,0xd3b7f8f4e5bc18e44edc01a179bc828efcbbe408ff5243416d7720b5e8c,0xe238552e32528cc3e3954a45977812acc25b842bda544e0f8685fc26e19),
(0x8000000000000000000000000000000000000000000000000000000004177df67,0x60323a0ff78c5da2059f0a4d755477d1028bfd7882b1cb6da5c76f1bb4161fa62,0x5fc8d3a3822de6937dce88c2408268bf4ca40239c2257e4222ca0c34d6af5aa7e),
(0x248f1fafede504d25899d1e44c9d052a75ba81a01487e9a990d,0x0,0x0),
(0x20aae1ae546083fdb87bdc5c52f5662df5a834922cadae4b20e54032e3,0x1a4f826a1c03de9be567a7bdebdab2aeed7f8a2f1ff658351149843bb,0x122d6da9c2647e339f5621d037c9600884ac2d5274376ec8dd09537c81),
(0x525bf0b2cb17c82464e0bd01fee2511514726169bb434249df7e3309abf7745,0x0,0x7dcb5e4c7c4adfc9f7996a6384396f83c878e10ee13920930745a8b78a6375),
(0x400000000000000000000000000000000000000000000000000000000000422d4cab,0x2bc0782db1a6a956bb816a11c837b3281eeb3d4c701a57c539f8942866f9952745d6,0x34a72ed19e080cd50664fd154868a75e9c029ccb2704cadffc086d3c22d6549a65ee),
(0xfa85761ffe9e05d3ac63f77b62f2378c316a04f6ad69b5485,0x0,0x0),
(0x75ad30bc8759ba3cadb9f4ffb5ed79a2e90e447e147e95c8817b,0x0,0x6b4154721f683e582f454db66e366e54050ba188b244ea3592f4),
(0x161079235960d2eb6092ddeff21d3c0ee031bdb04629f965c36af,0x0,0x958520643529fe85cc2ce20cece02611df2497295c47c1c68a27),
(0x20b7f7cc076b722ac4cffc8b17825dad5362094d02a30c273c102f7a982003,0x0,0x1188675c7b68a20c6f99c5dfa21eb584704dbd81277a8ee36da4cc429b9e8d),
(0x729ccd8b6e105e0570102d339b7617904f5565b5b802116248b3f4c6d3e22a2b30ee0f6325a379,0x50aad6d4c3494b9df417cadfb029a6ac7bb05db5e4793c466fe4dd1477a84b7305508d42e5b224,0x51f41fc9545372fafebfacc3280f564090f8f3a63c8394b53ee8fda09f177d2e932c6e2be71dc0),
(0x6f88e15246a5d4727a92e748ec3a47de76aec15d55cec2cf9d34b303c8fa83db1296bdc94064edfa9399e263a9,0x6f858ac1253e7741e3807e9749284c60d2f01159d1515658ccac0658b560f4b6ff36fb2e3f86fa2e4509916a04,0x39b1f8b5373f9a35d6a26d98f44030887dc7b98eaa8404a287a63d2af4fa43f0fe0dcf796b35fc83ea2dda6a38),
(0x1c1eb0191140611b939fda9329aeff3994a8b64a0b6b8208aac4fb0727a56099ff6cd09f2c1e742ca073c922ab9ac7a13,0x19f7e9ba5020fccebd04bb372cc2b5a23f31ba9cb51b03b34fa1ca1610e0362f6ab5eeaa029d2af862d85dac807411f36,0x18c9afef05787635a0a65cd56b4c3682ddac7bd9aab24f729aacfafea65cf1066059ae1003bc7899582d88983b8dca1c8),
(0x493a6a2ed6512c3c2c758d1b1bf50d3997fbeb7fd9947ba6a99ecbb3ad2f53d710c60fad81065c1180e61d547b2640fb737bc960ccd3f,0xfdb3852b21de076b14b81eb1b16262f590876c9e201f00fa2e4facdc0da449566abef04ea43f0c3686bf08f538f3f855b09144cba06e,0x2569a5a347017263660a31590c4fa53323a8bb7a7a74a5cfddbef84a23a09280d6f92433e1f37be765c4812b517b894bf399c2ead4f5b),
(0xf566f3c977c8b08d109d98a4fe2a24f4dae89e8e51471ed01e2d6ae715f28d0c86dc84c5786a0eed6c239d3f43433fd8bf7f6b22fc82063ebe16bf1d1d5,0x0,0x942caa78fa8d73be9128ff4357e36a344d822e0c8dc12c2d87afbdf2ad6e0a93b38dde26e25652d9b20cb9c506e63ea364a87fc6f5637c69f009d5c9a8e),
(0xf566f3c977c8b08d109d98a4fe2a24f4dae89e8e51471ed01e2d6ae715f28b33f580709b8530690da4ba0d04f3524d8cf0b917375f61b5fa1ca33e04e269,0xe287d68c7d5ba6a4f5016df413bdc9e7a8535ed8437c3635c94e422624ab707a17a92c7f08c7575e4bb9f790b534345081aa3cab747287ddcc2b4619c4,0x745ae55ae62c769f7b77c9eebfc9d2fc8b8cfc2865eadcdc8db0ae969383767daba760e7eb1f830ce0ba1db79f84e1075460ed9fb0fd1e21ba44680c305f),
(0x8ba6c30253c7c41fba0d81b5efe644448b047573f8c9ab9e9225aff5f2e8dcce0d568378beea869a0ed5d854eae45165e4e27d27206aba817f61b49044022bd7d466dc1,0x0,0xa286e6aa114125479b4408170404ffbd9e70eb726d6b461f099151659529e153ba7bc678766388dbbc1d90a9fa9ee7040be873b33b3b2c5c6a4d5652d01272f9e116bc),
(0xc7077da29c190f325b6fe9e1a453c34153c42dc8750ca2f7f1377823dcde015825a0515ca2a4fcfdfbe0cb31aad516ecb10463670e5a8efaa1a40b5d81b839b80a0b3db3ba70d,0x15e620dc7c64f9d1df2790f1184ea98ae171e2b6bd412ed26b1dce22a104bc796a9e39a034fd1b0fc18fad099c9cb3bc83a13f3ffde4e5c9af4f2b408c3e2ebe1e11a45c0d564,0x9b4c6528e0d11f4371e394756853ddb92120fc6342214bdf32b74943f85a20b8e254c1c3ec3c7c8625475267a90d21d60c53d4883e14b581ad3c8fa8b8ea6313f8c0d0ff151fc),
(0x4aa2cf1cfa8965b2e249f7b49d9f69387f69912b2be4bd1cfa74cd0d72d340810e1c1e7694c2b714046e9ed5a23e9e67d23bca920bc2bb65d348d684c38ab3c8c79bc5861a4093,0x37702e23f2e974ad818a630c0858e8e7459103fa91694a16b5b6e6ca9fce841086e883a66736f2133d43bc3da894d079e0b4864f1a9aa842f83c658692925e6025a8bac8dc3ea,0x354742b9441cf5bf12c8cc90cf97ae2daa3c4b58493da62f32755ffa5f2e00f3b6dfa5ea313fe781afd26d900c452806339a00ed2422e4003195715cb4831778e9ea7683d28ee4),
(0x95459e39f512cb65c493ef693b3ed270fed3225657c97a39f4e99a1ae5a681021c383cea1b7dc367127a5bc036e68ecd994a0783a4b0195b37a1e9f43ea6deaae87f713763b90a7,0x5b77ebe66fa615cef7fd7c924e8e3c7507f11c804652afeac3cb0a11bc4b9c1e5d7402783b72ad946773ae9e093d1f4aa29129802c19074846de72142750c0a8bebf330f90c0b6d,0x9043788f585fb8934607c4380c47a6a1b285ce5631957ceadbcb1b1f3e9d4cad1c06af511afc8aedefa68acc07fbaa45507a02cbc0043bad2b667f0083164356e83cf329d5596c5),
(0x140e2ba4ee115ad4ca61c4e9857a78f977eec1cb8f9a1d85f013d206258a306248a2b7d2333a2d9e0fa1b6fd50716d6c830c71613f91da8d89523fab9b46cdf9c403e2a50f73c22380b17,0x8e55b3eef5d2fcd844a7d872a4f7d838f1415ef66ed421b14e36f5d7e4687fb9789aa2a9434105829198b9b091fde9a4e44e2631946cd470cb3bba8fe6ccccdba85918435e098e7ae14d,0x5183d70875758043cabcbc3e6e103cdaa0aacbe2cd3bf3c9f2818fddf101f0e1030106e1afb23e3c61ca3a8edd7403e893df52fa9afcc3b9ade031ebbeeec89be98c16617bf05cee2f91),
(0x17d05f417d05f417d05f417d05f417d05f417d05f417d05f417d05f417d05f417d05f417d05f42c05035de1c70a1c1dc74550f1f7e066468a19b17dc229ad37039e27e26d394856804a6ddd91b,0x1afbc498ecf46ff62c311b22eab934223cb6c63b829a544fc891f9b9cbbb2fda4fd3eac5d1430e3b35a1b2fe582aae9cc98eee2a06929cadb59c78c3d4d65e74cb1b4d6af331e2f9663b5c2d1,0x1785c1c1d8eb6fd228abbeeb7cb71ba0d6c0ffa2892e36a8ee8dbf303bee54dd3b14299114e61ee077a787b03d423c4ae9edd9f38fbe0f098d397a2e15521adc58aca98eaf4fa7bb274f8f43e0),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041bc9977,0x0,0x2297caf479f528acafd2ff380930a4675c6aed50c7da1cbb10d8a64e450bbce617dd677852177d06bca0fc9c6fd147b3a7ce3fdb977228260d5b841d726e874e1281ae03418ea11f91ce701bc7),
(0x2426f033404fda005e24c8e4f056e6615a540413fd05c4ad3,0x0,0x0),
(0x5c4d3d0d771d3b7ae73ce65c816911cdec4e57cf3bde86ecc4d9a5,0x0,0x136247c1e7cc6cc0b0ea701af142670fefc02b9e73d6e5a3e5daa1),
(0x1e4504698e7402258a1d24bb8e20708369a5153f50a531c478bec29809,0x0,0x13a377c64e4abe460828e9ce2b5f86b2e42bc58ee77eb86528d07ab7b3),
(0xa841a386bed6d7eeaab7ff2e8b0652f2344485680883baa09e5afe5fbf4d,0x85761b0a56d4ac65467d9e925a7ef35d38b7c42bf4674124f58fd3947d91,0x8e655c2b4bd22595c62da62d168b6c9b45d63616a8bdba89da015c99b1a2),
(0x1f5934b9d99bd2bcab462676f9ae7661d1aeabd2dc9ab2145a04df22c38e823bd,0x109978c4c65cce0a108e17b692153fa7ba144b72f1a80550e34caed734f5970e3,0x716df3a6bc17c72c38dc8e9093650640796eda7ba9ebbf8cd7a4ce8550d97c77),
(0x8aa2e19c5ef6dcf76239dd5c45996f36ffa9b8b595b1f17b4633f4817cb142a66ada21,0x2fe4bd4da27f19c9e90bc9435067bda1138c59b35d64df2de76dd53c9e061198fbbba1,0x122f008457f4317def6c15482b5cde3bc51f26cff41d8d85d8f1970b05b3ab38cd9e77),
(0x14c527aaf0abb8e067cc620069a4d5981a43019673f7774a38b677a76c5d9e1405a195a0fc30b5,0x0,0x3109946da65325860036310cb53c5b0f3f52c1547950afe3b2f9bf2987efb9bbf5113c104354),
(0x362beb6128adfde681093746ace63e41f2214290787aee2c595691ec6397ef45a7767b90679988ab10f92814bd23,0x0,0x2dbd44268fbdfa3d70b59b5aa8cfb00ea7e3df42a309a355bfb11d0ceb2a1a76ba07f0bac1c3c7ba607493416854),
(0x4e5568dfe4ebde5de3f29a84b86a19725a2b672df27ec3461a9f0cd8066a1c3c49dbd6d39da79e78e5b143d5cf37192d37,0xfbd4b05da7434607f5b33d7786ace00552adf2e4b9704d9ba5fcbe88e66077be521a81364a5f94490e15a180a2c0d0a22,0x4e1c705d82071b9de22fe37f3dd58d2626fb129737a7a2f422a5e633be0976a4a0a66f506503038c32821debba72f10f19),
(0x6077ae95eea1a7705f54c7c369211aa06f8050a22b4bfee11fad2819dbac29111748208275b0bc76bd07796246d20f1f42cab2ab881a0b3,0x2c2db1e66b0daec7d1cb8ff2aadf666a44a4af051704b336614aa1ea3d79daa72664a99832c60131071a34ae22f1d9135c2386126752741,0x22066a64e2abdbecc5f9195e4b828cc590ccd5957be320c97ed90ca7fe2550f56992e1ef4ebecec1893f4529eb232691fb45754b7bc0787),
(0x3d0d530742e66a02a0d95a2c13e69a86e9a614ee833787825bd293bf3b5fe7e1bb507b3d1df1820b024eccb9b3a2fff5f8e88c30c9b22f18c85c0e7,0x3a2cc88cfabd412c1bc70b0c90aec4fe8f622f06e05e0552b025ad1892ce6a6a4ef8831e01e7926d1327b61a18e6d7c641e6be294a1e46e14c3ed29,0xcde97c3b2f52515f1f59cfb45a76ca1fe592f23cf485cb1fd0c27bd934bcd5edeb80247fa15850e882405f7323d757d5e15400b2d2cd36a8813d78),
(0x340c9c08f0c8efe0bda14d2013f7593d84b1d758575e1746e2c84675c85e7a42742fac2c42e084eb8c85a6844f9eb93002baa60d2bad6e9e6da8795a0b,0x0,0x10b556210fec7051cfc24a4f427991611ccf21585baae22680bf83b567e757735b211fa11e4d897105b48198fa10123e748a183a7fe54cb06943dace67),
(0x1febbbb17bab3b1cd44bec4cac3eb1baba6111112d94b4467914d3363be1f1459d22ec5ed009be4b1e4900d388b1b48c615ad74b8c45e1d8738874ad0d1b,0x0,0x82779622c687c9001b18302a93c86f53f4a73297ed34bd09b78f1efb1d1c0924fe6b2a58569edbb60bc064b1c61e4eb3c4ed9be991498428a7189317b71),
(0x375cd987d27cfa860033add4fabcbc3fdb405999cb0de8aa3a001e520fdbde836143f423742a64f77675554215a193db944200279035507292bfb289a008f3,0x0,0xcafb9d2797a977747a98f44a99af4f84c3633825657c98fab0251f5c320924bde282849c0a37235989c72153b9c09ccca15ff6743439f02c08fc720a6de5),
(0x15433ca2434bcc781c06b90f859ca1815b16e3cd82318773151ab4c51aabdca25814344802a6ab8c74518950dead0905419bfb33098923c3038cc29e0a8724258521,0x0,0x13f54e6112b8c4e47617172e5d4fc190e7cd8b5e0c8480a91567a8d9139a71d0c5b4587587a5bd43a85ce8e3b00803eb1e5f6e5382c03c10a88dd417ccb906d1ed86),
(0x3e3651e96d67439768f5d3c9f38194eb8c88226448176081cae7c002bea4de56475e2e108f8d2a0bc21ea3d58baba09b8259ce8ded773f4ae8ab8779506ab118b06c46fcbb7,0x35ff05a9e2741d4f7a5262d3d7f64fac91361a75d3c24e5589c439c656c272c002222155a61627851114d55cc4c0aa4e803aa3699794362af5f541bee3bf93a5f8a21e03509,0x2e889cdfdf8417987efceb05aef86cb2f9926b6721a987465ef58ccd81b38f1bb03173e43d7a538f3b3ad2b16a0c26af15a94b92f4547f3b82589878861ea11b470af43b701),
(0xabd7cb01e651dc9399cc06a134bd4e79228d87ff3fa192728397643f94d926a411e204e34cc4b195dadacd67628f5ff60717e80e4d65c66fc2645ed83f00ca7c1a52c3e62dbe09,0xaa25e451fc2813d5e380da501e272655ddd7c75cb90b62dc4239df551ff75139b1a6dbc6463fa54d150006bb53070dc30e029a6270f7526db97cd0cff0e7cef1f9eec00aa880b1,0x25798ffcb03ae800c766c1fafadc9488660f03afb7d3eda5ab8a3e081fa8f55f4216af843eb599fdaaecfb231655713cbcb357079bc7f98bd17722616976284aa9bd2fb42658bd),
(0x71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71bf4ecb5c3abb029fa2778bd0d4965ba3025907857f8ef9a7ca03de79da4894b659eba8e9cd,0x5c6534e2607814132bf6b570f23bde25a8f71d3834f4a72eeaedfbed2b9bbb07e4d7ae98c8040b46feaabfc9d9e02bbeafc2f4326f1fdbf686104221f3944a7877bb31f06c295594a9e2,0x41686376affe192967502fa96f4dd056bd5aa142d891c8f4e76a5fb3b8416d423420e564cfda219940f8b08e8b8b5dd90bf246fb876e979c2b43a199cda9ec3085449b5c40963bc507f2),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042211401,0x125f11851ec708267dbe653377df5148c94f7c91be0233e332627c0ea6535e98dad58406a8a5e318ebe798b49178031f51221fa72929a06460161e8b1932873b4209614cc5ef2808aa04e3,0x335a9738990cc7ee0985e4ee1e0ce57ecfa7e4a63624b8b2ce43a0e395416802621d2a5afd79d927a59d90554d38d65b61c58b62cd3f33de072d383994b4b2b2420049d2aeb1dec34b1f8f),
(0x32918e32dfb93f856af9dd8d763a8ecde5c411577c66d,0x0,0x0),
(0x8307d57bdd711225a5f07f73ab6d68060703b49055febedc9abaf9,0x39484e2d8c9dadf047ba639253d7131b25a31f6376451e87b8457,0x509b5a4381a742ad5d746b7eaa01faf6a0b0ca8d4c28bda5e6ad1b),
(0xe36608da13f1abbde21383a015bc3a8f5d04b2535feec8147827b1aae44df51b2d382e5,0x9b4955d3ee5cca331bbebc45e173e4e3678e6d85c7b74c97c850e64eada0db7b7052034,0x6ab0614ee0c854379167405d95f0286e43bc414122bb0e675940492a00c3f55e4aff6d5),
(0x3e32cbffddc04767edd3da87d94db7d519421a4b8eb7dc4767edc4402ce677194bb11f0b2edd0661,0x227d1d0aac31b7201811a588d5f703c2d6d2ff9418a5e4749eaa929a4462dc8c1ca181c62cf5ecd,0x1ea691a8c4a312b2e7aa110271a1f0b93eba1a6a35a7898281e0ab518cd3ffb919cce73c61acbe51),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000044565cdb,0x34c6ad475003cb6144b0750101d10d9cf6c5fdffcbdc7da9d4d1d23e29fa392ed7d4e47968cfbfd5c6b55dfe8,0x39682cc03c6b1b31bc249462b116f7b26971fcf35fa880bac830af36dca0f02c1c426ed619378ccd5a1e914e7),
(0xa12b121783ccabb6ad97a95d70a8062d99d10c1a31,0x0,0x0),
(0x632f2baf067d561bb3acb3624ff2ec63b301bfd794ab64c3abf,0x356a87a295f8359e9d125da21078d5a9fc36622efdf7d9073eb,0x580f5144a44d40102846f54505305be4fcdda1367325e31b766),
(0x400000000000000000000000000000000000000000000045267d5d,0x335a1ee82d3bd9926e271315a84966d36801fbd0d77bc10bda8688,0x3c863f38b3a3136d587dc3ab2ae2c1aa3dfb71aef44f1782d89ea2),
(0x13305e2223b226ee3227053f87ddf8b8fcde57afbb,0x0,0x0),
(0x8000000000000000000000000000000000000000000004581bf7f,0x715dee2bebbc26f33665c7832a179b82cc134cf8dc9ce30740559,0x4b017a4946a2b3bba8381faf9c8db71871c2dd918a9f8a93efba5),
(0xb2325a023cd201ad9302199541bfcebd53371,0x0,0x0),
(0x28181b1066dbf25e860fc723c5447c36ef7e91afe3b4faceae8036f,0x4c0f9168957612b533a5bcb2af270401812fdfa2a91a8453e47618,0x63b5551d56dbe5a9f33291e6de7e001a885d66869927368b0f11e3),
(0x200000000000000000000000000000000000000000000000000000046162c59,0x18b744f2f3c56bd5b1359f59e8233a175afc66a90cf7a70a59201b78ad81b11,0x1f288f5d1181ac9320aef8f0d7c4fd0d4fd8de5b4a3e5e446f5d8401db3f3fc),
(0xd0441d9318dd3fad36a64b5953f7ffcbfb3e6817aa1ae74faf,0x0,0x0),
(0x752650a2bdfc73d16ebd8a623a0a08afa1de45b4e5cd8aeba69,0x0,0x10b7008a064c81350a6155f4fd6521a13b9701740bd83ea1adc),
(0x4a223f06fc39c14a8813f19228bedb3705071e4f74f98527b6ab3,0x1fffd025e3c7707dc961fb71e272f01c5211444a8a5543d71a048,0x48fda242a302aa4630eced0d0ac4d0acba690af0a17099c328761),
(0xc2b26e6c0b765c98a7481982f3dcc26ed96de87b3fc9d67698ff439429e13,0x5b5c946c997838d0d69b9a7c078f0ffc1a5bf26acb2c107395d2a8a97220f,0x85c494a51b7710ca302d35f009312c948c6eaca5ede1297b631a50f8bbba7),
(0x33cbc209eb6c2b7b7f8e357b23ceb0adf18a2382d2c0ada7a8333a2517e25b164a5,0x1853038fda2bd72fce662b3bedbdc8ec665f3611bc4a61700fb2dd971a05e33c07c,0x1be8d00e9e2f8b916e20a9c420fd9bf97df2f7c9244632fda74ddff2f69acd892b2),
(0x542b1b501e8fc6a8af4716e81a2fdf1aa78256277209d03c259c228ea29796a6012f,0x1f70a604ad5e2c7ca425b001a6760434cc671cca743282bbca29aa5beefef6b38541,0x51c92ba4059195382cd96b50e0b158bb123b9c592ee59287f6391f0106cd906a1587),
(0xfc8151f05baf53fa0dd544b84e8f9d4ff48d8893a1e62ab3d3fac3014cd6e500e191,0x0,0xd53b0b104f29e0900fdb6c236df29659de03c9a2ac50fee5a2d6c410c3323caf486e),
(0x2f583f5d1130dfbee297fce28ebaed7efdd48cd13678a1692c0c5617ced259862a3f5,0x0,0x20ebdc44a26eb95cee268120f4ee177f61d0010480f23bc986a37f902102e4b45728e),
(0x2a2a986ee34f874601cf5d39c71e7b851a0eebdd792dddf127566727503442639b24343,0x0,0xc7790b7f274097ab62f62a6244a4461d1eec93d33447bd91964f427fb0cc57d84481be),
(0x4f26fa48967c142a17f3acc41e141a7ea43fd3a2b97c5f528676496949d694b6d1e9e184403b,0x0,0x1794db3daa2e1665f4ff003c31923d29e6457dc5b1cef9dd89443b1dec1ec60ea602330444f5),
(0x245fdd612bbbb58d439645931a92cd2fd56919e4b015a1a794f937cf7c143da501520834bc5abca9caf,0x0,0x18ae440dd5d0217b73446f9bc889035920f76e6492e9d4c4ce76c02f4443bd80f5ff28a16fc1c494bbb),
(0xd1c384d9f8ff3e7c5f9e79c0cce24a9cb4a5547e371a1397d8d784070d8691e38d8a8d99d255d27604bc129,0x1bf86603abd7a6bc3809e3cfd11867f6ef45cd3b8be9c0cc0de6176f6d22ee58773e2772be55506e48d6f7f,0x7492cc8e2bc2a92dc137685aa9281dff2ebfecdd1b1977e3024fe65ca0edd66f19e2c19f56af9d506e5713e),
(0x4d4a7aabf9455d38f807950b25c6e4cb31846fbe35abe39ebeec5461c0121d261fafaad25885749a81a3d1eaeae2cdfad5b5,0x1bafe84ffbf2d0a8d369a346388c731a809a9f6b53f1591f26fef42a46dc19a7ba60d1710f210a5b3838f5b1f171f9e4b5f9,0x40933794f447a8e2f27f5b628adfb85e90f24e0cd06208c6742380f99dfaa2e713459a3d37b389480ec1f2f5bcfb824d2451),
(0x30531408abdef554115b4598b34385a666daac996db093558da19374aab5ffe972c54834fc2e924d1d7f007b848ee64703105cab,0x322d0b86b43594c8a078189cee2ce48aeb3672bb3668fcd1b46ebcfada77a60c7f2367f974b1c03ed1e30ba676534c021793530,0x2b58a2b3d9eefae79eb00f1784a91ea79b8f19855527b35d20dd39b4e151fbffaac1dcbdfaf442c143dec9d549e4aba3cb4757aa),
(0x36dd270f010477eff0d94ae77f582315a996689c0c0f6c028db5325d015c7ec217026c6921d5778bc024145920dcea926b915ed78a84f,0x1df32bfcebe3f43c13895361d6d423b2752f8421234273bff7544d73a7166f3cc5d2ccd08fd289bfe8ce7906043bfaf773f28537e7cd4,0x3bdb29e969d5a528d7e9ed2440e5d3b01b16c54efaa7ba0e3f9112f4e0669a32423bda8c77571eaaaf5cbda8cc7090054aa255089983),
(0x16b7922c366bd9a959b9f903daba7e86f83847509cfe62b90ead06da89851ea6a6199459ae26ebf124eba9eb524dc1eb795847327e1f0e7,0x14accde0b8f20b331685a4400f7aca9aecc157326c17556252d624654761c07240b072e3a79ac1b1593c7417baa830cf7d7efe3bae8e832,0x837ca0e59ee76f91a46f20dd199f5a39504f861846be899a6340d8c321d8c403797db1440b75faaf21b4992f2b63fe2e855e4f32a3e8b6),
(0x24f9aab0b94c14060801fe97f815648a53dda5dae2577dcc36676312693845fd099e224c76a702fc06afee77f120ef345a687cc066cefe2d341b3,0xbd4015dbaa0e0dd4a2b7ef20635075f8bfce4928142b0c4bcb48ef966f09a37dc60a55fd1e651c0707f1150026c876e4324507b75694fc21585a,0x177f0a1216883dac3f7437902c95e664bcec1426e2cfc87dcacfccde70243cc98a8d23ecf0e3337c50365413098d844d65507f4a968abc58f6703),
(0x2339d81d9e13c176a6da11ecd5c8da3cd336f23b920b213d02fc5b15bf6adc8eecf8699ab3ab0ddc186d34dcf07e0535c5de1155e70f650020375b7a47613,0x5e9035111f0c248dafa54c1c4c9511a1af94c258940455a75f71281886bd5ea8df622c9cef07e898df3d4273c3a51ad89fa122646bc04b3b6b552a3bca4b,0x41b8fec546267d922266832f179ac97145aa52ffd13b2004ebb7177a967cc4fde401f25434832a9cb8babab554eebabf8680335f36d7e5bf506c34bbc273),
(0x1d1ff514c20dd44eee95deeb0fdf5ecbbbac48c2215d67ddbe2fe0adeae0af0cbfc17fce7d3741573a3d34b56a8eb9b322bb792522c6cd031ed6fdce98abcb8111f41,0xd6ee87b444865acc5b9711179dfe021a7483572b33a6ea5c566c18fe15ebd426dc31b6c6bea26732ccc903e23d812558bd1793dc19e678246c45889d04c9b2ad2328,0xe601bd7f2ea428e1917593cee9155f21f27cba3e5d76ba0e4c5b64c73a92f35aa72db7a3a1936242006c9081089a73fa0453ed14a3187f739649ce6309c31e58835d),
(0x3087034d3b4506ea0e32d0438a3aa3d1c295679bd5b7ac6bcf23ea4ed1c6fd93c1c9594dc4170cf21f1f4d2b22536c0d78e343da3297a5388d7174d6cbc30114ebaf9516f97,0x88e8691f41594c80f901cbf60a24091ff7a35d3e23bf1c115333719acd7e925c33f5268c804d8a535191a2fbcd61e9e312e4e723bf628e629f0137354a412cc534b125de66,0x10b9aa4cfff0a628f8b3a8b15b142c3d511b7831029901d26f0ecc379ea37e419b9419b10edb44d74cc32a5748d25f6871338a8c22a40c92720a4cf4f53e656ee786d46b10f),
(0x3277042ceda6787b05da60e9b0a622cb9057fce07712761e19795273fcabf2e730a740d76459be92792f5b848fe374de1beb8bb90e3700eaf174542b3517f5703967deef9abfbdd1617,0x1ea9793398415be9199bd6605b96bdc906a9b93fa1d0b4690db77ba1d5a7046e13570ec9767daa7bbabf8f1452c133402de41af807039f82816d0f2dfa58cca26fc8bfaf87c0f9616bc,0x18af72aa8962898a39918b269484770b3ef625c199713292384614a9be662ff7d3eb219b365a787c16d0e2665773bd19444eec2d9ef68ea150813ba99d12dca4f230d5ba1d43f2b468e),
(0xa07b9752589bbc8f951741d98b435d3a559447d6b41fd3df33c0d7a931641d1dfb7f927ff46e6ce4cc25f9258e5ed5f25cf70d3a832b807c937c97467e689a99e4c1fda2db157a64c89f7736bed7a9f,0x55f957fd56b8bebb3b35b62a0930520edffcb0f0e0ba1749a289c067a42bd152eea35f77c947278006f66e541ee762d859b501683a07555a7b71ac2d2f1174a1aa135f1a0d5c2658a2df374a827e7ba,0x63b1c94719e9c3263ad5953154f5edbdf5779eaf31832f2f3fea211061a3c7cfcacdcfe6014292cd8469604983ec2bef173d1aab43f2027c2d9ac0dfb5fdbd684cde08190b995769d09ce9f069075cd),
(0xf4aff2598cbe68ff47731ad4ba9951ec119432cc554f98604c04797fc2d1de80ddc5974e62b1ed06b57ad65e217a974dc13fc84d9c3fc9602dbdb55934650abcd2c7028fb55c2fa09b5b9df4539cf6193ca4adab7add0e79,0x0,0x4ad764a3087ae0f2a073b09d5765c9c9f2fde0affa515f1e33cddc5e8e04440284e80f5e49edbc83c72e7786a920cfc3237caa6e0620f7e58597c1fbadb4a5ab02b6141bd7a245191ffaa1addd2867bb9cab0d19146a1911),
(0x139c11ccd2ee2379526fb72b56ab1811d6895f44785bbaf1269758455d07cf8f3a46ee168ef3a673ee8645dc0a4a430c532bebf4e6fca980615f440bf0c77b253516bea5f86f46514b9e7825d74295645f1f4bf3eee6a9aed2ca9b,0x1077f3f0c5f4561a487102ff4c26efaa690260e810d3f82d8515bbb461845dcd3431a1e3f34956f7d3f7891264dd76aa35e25f6f8adf5c8bb4c561ca3fbf09d359d4a1e2410a800c034a723f3c8f7c971f95d0168f099f7a344dc6,0xedc8e6dde9527d9a15516774d4c17c3d5ce51a74f447bba727082579d90fddaf15b601392c3b23d06901e174855726b8216503a8dd880c7ab254fe24857818ece4bc6c38934ffda938ac2f0a1b3bf0ac9521e604b5a6cd37a29cc),
(0x1c26b5392ea01c26b5392ea01c26b5392ea01c26b5392ea01c26b5392ea01c26b5392ea01c26b5392ea01c26b5392e9e2ec243b520d313aa2c86e2413cb0fa66fc18779f02c5c03790fa60e2d1f490f46b86d41f2194a619dc119e7e0ad,0xeb967d4da8e9096ef104ea1ed3f7ada79648b8e58abb111a14f24e1e73349c4de89d36b718cf1d12be0891b052ba3fe20acaab7f5c31acabe62a234f024631047e62a045ab9d492c38b61cd7e42b026bde57f2ec431be59637058e69b8,0xad433f351839b44440d19b5e85832e0da1a392f6949ad81b44de5eacaf715935186a5f28a7c5ec040db83d615f8073fd0b08c0a7796a7c41ac42107fbe65bc73d22b25d0e84f346b25cae9a57ef5a42740a287d0db3764f0b8cf9c1272),
(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045b6d82b,0x1828ec6567ac189beb9b8560188c259dde68d9d9ab87d7938b2f88951bf7e727a1f0eb46f2d6ef152eef1948badfcab4cbbcdc8f23ebf6d0b7ca444ab5f1d79d365df294af22ea1e506381e6825a9fecfe7b735595883d3c09e676ce89b3b,0x52e7cd897cd5e3d74ec596f4e37d327029c52f0414726ae5968b1d0a31982200e6727ce95cdf88c272a0111d335c7dee456d4b02c855058ca7effeb125e9223044b11b35bbe7c25ebebd32e96ce4e626889a09f1c3535844e29adf631365),
(0x22663433bf7513a97455eb2e9c71abfe53145ff5c55eb,0x0,0x0),
(0x2cb1d02a4b96375e00f2671eb053750c019271b778c3ef7643310f,0x0,0xf694cca1eee1622098ce258677b1d9e2415f8ad8290841b148ae6),
(0x4d0e5a78ba54474dde3a3d1de97fcec9c8db97beb80001b2d1f5305d02321d621,0x0,0x38019368801cd99ffd531bda0042e5b123c4e60fca397ce1ca7ded32d86fe6a29),
(0x39cac3da8bbf357a66abadd66f1fdb176444b10530dfda1ff9e7ad351bbed5966d,0x0,0x2ef50d25cb43287778421ff1d6dfbca658e232892e1f0932e95d6c005769db316b),
(0x214f60f823f2ef65ccd8ed9e3c02cb746b6929b588c7b81816a6c09e20b211eb30322ad4b,0x1ea5714c5960b23784e7397e82facaf9c62d33581de1c618da3996fa336e495b139d0c068,0x17bc695a7873a510600d5e5f3db33e639a893343ef7e0b03f7e1fefb7298064248304a1e9),
(0x76ab15edffdc550a73e26c1e89efed957ce741c19affda2f7cd241c0fa065c48ab51e906e0b8960bc63,0x0,0x113328f7def547a66115ce6d7b409c47257a11d7f63322b27fcc823e44a4f7d2a83bed457e267cb77d6),
(0x108c5d9fdf6506afe426fc19c636403e8f99f3b07292280fe2ae750904c7edf58d6b6aaa40db9a0bab1e58b,0x0,0x104ab46205b7a69bf89687680526cbe0020fbf2d52a05e91d670ea1dcf7a0704d28fea4997414f1b664ef8b),
(0x519ba78fdc77be0d450dc336de95de02bd075d7d9e88779eba5a279057f924ff96c0ca4cf78d55c3966b32805da7aeee7,0x0,0x486bd84d3a7c2a6dab3a84bd6aa153c25ef0a280028d859644989868c54960879e9d5e9a062d3bcb21c61eaa434efdfc0),
(0x17a03d11910696805d76ccfcf98e8926f0f38adbe70e68096ec9fb46273eeaa8e2c1acb773089df4fe7dba2d1e489004a02ad,0x10baf689aa2136f830a621344d3ae5fd5a89d90fb8e91e0baf953f4b0bfecdfa98a5838dc222f4958045c99032a6e2c55b7de,0x3fca80ef13d4ebd7232cb23d728c297213fc5b491f971f2cc37b80344788510ce90d91a00b2c81542caf7a120725c3df7096),
(0x6d6ba16ebabb0d1dd6e9f6024c2283b32bad668063298a4c593983e45a8af93434612e895223027dfdeee5820b131043a2faa6685917,0x152bd68a5b36a377490929ea0a23ea4c9d954ffd470b109fffdc1d9663005e771fe0432909dbccfdeef76b9579c796f90e30073f9afc,0x3366e396eb029c978aeb6e292a16aea407cfff0be9c0ee663d8633b6058cda7b835f2aa8be1a73078ff699b5ed582f5a7f74b7b03642),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046df43c3,0x0,0x26203027b0f9c8a22484505a08e5ae16a68b33dc781d3b11699a525270d7aadb77ab96dbf168346353a8c3ddd9af77be685e4e2d4e1154ed),
(0x77838d67475265a74ae580c6d14728fd6bade1a239d381,0x0,0x0),
(0x3b835b8e6f5b3a828f420a23956f002fcb978b4f87f5d1dab73b9,0x2e8e13d3502ebf4159f0ae8318a87b49c5fa1592302315b39d3f,0x11e569a6d76606d4d4899dc9773aa6e7dafa03a21a9f1eaa191e),
(0xafdc7754fd1e34bd90d15fcf927e04994f155c39e7430919434e44aa6b,0x0,0x407d8c36354241c0b2deec7c28b22adfe01a934e647bfa6272d3097561),
(0x1dd3ace9ef4721e60545340570d38f32980839cee706d84ab72461258ed76e6b,0x0,0x1d8487cb13fa25b6662d1736c9265be58b3bb9fbc75fa52660eea66862dd0334),
(0x12dff36c096b03738f55caeb7165e09e0490d3fce15736a9e3d99d4d19ba7a3c6b1,0xe089fddda9e173c815bf73c7c36be49c617c77606ab716534dcc3fe126a6fd0f2,0x6d1b4c49fad31a33fe6b57ccb9a56f70ab7bc8f6ec353620383451e56eb70b13a7),
(0xc7fc5853ea286dd66a93ef14f208ee2ed5d06e8d10cb5f095fe03c939fed473a0b978511b916a949,0xbf6feec27eae33b668116c30a00a05ce2c09f9c1ab1774cce57f14a243b47af4a9f894bb5a9bf82a,0x9b6e6d65931f5a1b6ef4e9479ace8f923faf27522938e6ba67e54b6bc2cb3db827ee91d7b89678d2),
(0x72cca623795359c34a4f7400ef5b0e2b1fcbfb1e635fb0e141c8ff4c49f5824fea96955521a5ee7e359d35,0x10d2f795cf72c1572dc26accc3e46fa8d52569bcd7adfe47ad2a0a81ddbc3aeb353116e9f0e671135e59ec,0x29955cf015847498442964f1b342bcaa03cafa284eb3e18fc11dc9c7060e3a84907fe04dbae22737c3e938),
(0x612c4b4174dba95b7c86fdcda95e27b9db392216b66a1c1d222726f9128ab3b18b75da1738aaa33dc1a067aad60934d,0x60aba4bc0774c3860f76fd497e41be26a973f77e31b33588ce61ab4005e4f93e68433dd0d730ebfd62bd75fb0e7802b,0x2dbe543bfccf473962907729ecb8fe9eda5589b8e917042fb26ac276ad646eb49bdb6aa0048db0755d9bfa2048bbb7d),
(0xb4ae5bedb5486ee61b8affea66eb11dd939e3b623b2d4c4696e740979661a1c009713ec826b2ddb095b691cb7a00c3a6d,0x6810ea2d22c2574384bc113904c50dc06891c9dac1d905d3a01b6d48ace8eef03f8c61be71600f0a5d24d526b043e144c,0x65d2acdc8ac4bf2e1c7d8a2c8d7f86baaa344c5d98c08a5caba6471f3dcf78fee09b448ae7f53e78426b4d3d7213e9bfd),
(0x32d1ebb4cde581cb425eba67acd71dac27d979396adf876c79d787d5714af1890ccb0604ce87654ab24927ded85892c0388ff3,0x25d72ca2bd6ae8ebb5b398b2332bdaab306d403940e4f2a8669b0cc0c2495ee03d5231525b63b60cbb0be4365c20cf838cdbfb,0x41064d843ad6d2970fd18bcdb352d093b954ef55335d6185044667ae303c8708ce0ddcdb6a5fdd02182b8d11394d28276c55c),
(0x8fe953684fce1a3c86421ffbf6026996b21866b808145c8dbe48227a937508bc1e9f420088c175eb7f19419246e74412414b97947,0x29e78c451f909a094cce6e7b31e13cdff6b129cb61f70d705da6d3cb1e5c2869d31987d6e39fbf29f8bc4aaa4ddff3be15d5bcee3,0x8b90f75048d5dde1918c5f89be434bdca5e5eb85fd6b847e0889e7d323381f599192d5bc4aa36a727de2d49e95e1087beae6451dd),
(0x11c7c801f499ef92b23deefe73f63d62f6a11bd2362b43f7128ff3e203931e4f6bd35946b4334c2cda95befd465f53f27946e9fd62f0667d5f4715,0x7f6c72eb04aeadc9ed2f8d73efb712df44d5d4524d03d2cdd7f4b5b1a4288194284abd609498c144ff54a89348ef59c0ce16cc470d6a694e3838e,0x10af3ddb3066d48e3ab438df73cdca9a4fcc75d66f3d71f0e3e390f20c0725666650f7c3f2645541d346fbae67f364707565d90fcda0b879f59c87),
(0x151d3d825276cc7e33a98bce29b468e584df5109a05360b5660af19c643d22007802eb220420fb004648e7edee2851d670d1aaac189aced4d391a81,0x0,0x14ff36a45ec42263076ecafbae0612cd53450831c3bb62156b7320c269478fbb1e58e9222716eb532ac17ef926629a6afd802250ed2ee0e2e5bcbcc),
(0x198c54a3b534e6ef457602d5f7bc8f937534a82dbb44590eb7f1e691a7362c5ac6a5e455b993d7fea6b9f96ba545aeabf64a8203a72df6a8c3ea878ad135f,0x18bab3b7e2dfd9b5a224478e5e3cf22dc0e0f006d5ce477430b9d94287bac729ad64ff4eb65c5b0c5d357c37f8e2ac12c8109e7065c46aff5e62706be99a3,0x18bbd745121675f1edd97c0cc9069e1701cd48a3573ff1917e5740af3105a6780b567a9593af6cef0c0c8ca504dbaf526c07083b2a08fca9294bcfe031602),
(0xd5f744db0d9b0e13e5bc57bffacb3272f599007f005c69db4489eb03d865b35ea831782c37524c518c2c60388517ab73ef668ff4c1b088861a5fe7b64f650f,0x938e542716c54326d0b5b4744dc6a7515eb7f7f15684ad65352dbcbbeb1dc190fa02be541b62af5555da1c6ffb359053fd1b0ee8dce2fd76d0357a49dfca94,0x7c218f015fdb36f5aebab6d987ce998985581feb87e86f805ce63b06bc36f0822e074e0d27423fe4aaf57d6b167a9b4a9a7cc6ee733a0632277dc8776d9da1),
(0xcbe24e2c7b46efba15b927dd7f09ff626ae67ae904680f1e5f9f2b60fa03689b65f45d6603465ec96dd33f4475c992407821f9669dd671b038044211b204c7141,0x2a8502e1037d1f4a61d12406d52fa95a08a727f8f2c3291ddacb5cfdaf757e148b9a3ac34e3888fbccee4e37e912ad28c2a208b40defd55c327c6e22ac1827f09,0xca85277d757fbd661c195c4244147badbfd250bbfb6edf33524aa840c7df582bacf49926f3a8eab2542f7357578927c087e8de105d0c7285582052ddcc4b58742),
(0x1f42727c51e6a04147d4a35cb5ba4867d6e3d65839ecf451682927669e5505c9d368894eb22623cc82bab2cb184d24726d09524ef4a64a577fb5863318771fc405c3,0x15cda193668c66065b3dd0a9c64647583ca775abbe95feb1c349d2f0c7ff65df20ac1bd84efd550f0f44422d0de7132f58dc8b74e3d85b64f310f9406ac141840ecb,0x194be3a663c4f65f3cfb06c3cdd0f102c4818212f78b9debb78c7f410733df6d7edf36a44d6a975c182958a17d490e53cf531fa9005d440983b768f54ab241fa70ca),
(0x1cfbfc1c41eafb11e2b974140151586dee685d616e169a7a7b137be7d3653c110c5948ff6bee084b179bfc89bcf81b6e1e408b6427534acbf64dd4d21426046cae770c6804555d,0x1c172e1cb5e514272c8b705a56b8f44bc8a8ffb49bc6a6bb61df3b6da901cb4dd4fb9d61eed5d74c19233484c75b803a9bbb7695f06fcf64238a952570a2264a3b2c6afb4199ec,0x98960ae20b3fe0d93d0cc9959b8c24907265c4e4fad2e8119279d6628676bd45ca11617a663e6fa4bac8ac66e6ca878070ffa980f745124c38fcf6a402bc319bb35b3c60a4220),
(0x20d5739802ac306a42d6157ea97e262c881239c85eb59afebf6c125c9d78ae0b4ffd24b1e7a5d50dd29704abe4fee4be87909700199494f6a8cf260274d0bf544d0196a6b4935e81,0x17e519c9f448445ee16e58f3854957823191fef383969bb6959cda1c1c373577dc8226b9b36e86e047bdc266c3457c04f5acd6333cd44402ec9781c6b305813372fdba4c95bb917a,0xd0300fda7c79a9ca3e7aec582fad105c94974f8c41c26d0ac35286d5427ca910b876cd741b164789fdd7ff74d4aba1a3759d8ccdb6a9da5ee1799f4dee9147dc18eff312804b1af),
(0x19cdbfc80699b24c82669f047ad3d3a01f2fd2c927ee58bf140fbeae2901474783ecc14690bebb9a9cc1bd95b42a99307368d119ecc6fbb77be1c71d093a6c19a0fb48f94e7bb466591,0xff1eb15112177e6377c82bc9fb085c88655bdd6017d7b39897571936c3fe1ae9146a0c06b3f117993f52ebf2f3346c63c40562950c3017740f6af442d836ce1ea139786ef1cc124e1c,0x1563baaac3c00e1775c4cabc788570c251c69a7e65b41ec59d7f35f7319e38e7e45fd227ff2190f2d7aac0d9f46dc582ede1b9eea8c1169f71e117961429093f23a21a6d04a33512c64),
(0x71bce4794037acc6969a3f40c2f5986116636ed82706458c322e9a41eb30506fe26470165fc481c9a54b22a1b12ac5a2d1fb0e93ec097e64232c7138d349b3d5c771fc9c359f6aa59e3aa423e6d,0x5411f19111a27683666855b0f55ac7ebe5b85a98d436ea6c194e59b5bf152a852435276967fa4a89443f9586fe701fa4c5f94c8585d82a02fe56fbd2657ce720864bb196ff38817089a9afd6d84,0x5d7f2540bb647547c150ee6c76da534cb1414c9eacdfe8bcf442c98550f4894cec0d5753dbd1301d0fa0666e41ba546e92b73838e4cfce75a3cba8ded480bd56c3a06b7eb4f6373b133ed28163c),
(0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000488018c7,0x96e2f1778405584331e3c098e7fc57621fcbc818a06a58da1fa22615d81dfe59fc2617fb308e8c06cacae225a3a40d7c6d85b70f06fa97f1a55be9150a40e723ab0ae737cfb9d7352834dd639ac89a4c,0xff71b057d4cd2c9beed16c0c49b03b7d8cb9a4e3dc309dc1bbfb948d52a9ecbd125a15408193f6d7b88ac05d23c3410d4b9a16fbf31d4e6101971227fe15ba1063fa225cb3c98add0209af0f53d886e9),
(0x77d09c5554b773c754e45e436893e36f76a7f068b5b11,0x0,0x0),
(0x40000000000000000000000000000000000000000004b9c6f21,0x0,0x1e74928adfbffb11f45f65feed778b84d9252831122c3679717),
(0x30ab31985fc7107aa927bd98392e7b9a01a58fc81e9ff7b,0x0,0x0),
(0x18f3349f919fbbfb9dfbcbad4c26f91ef5ed578d672ad05b676df6e1f,0x825b9a82a159ccf20ef6eeda7547d899d7ce43895ecead0d8043a3aa,0xbd2716a5dbdac5e9f4d483ad6a58da9bd38622571b1474ac2ea3c93c),
(0x1ae2a6ef95198f83968f49be260dc0b34b53f0bdac83b3668d4ad000a0b2db9,0x0,0x32c333e5022528de3945e11ccc61e8040a203180fbf0ed3a5671154e542049),
(0x418876e7fb6e4dd0befd43bf7cc185b5a47b71a0654ddba9cdb4013137d31367,0x0,0x8d5cb554c6037c2d54902b69f0c0693c12a54a124a68f01ed127143e220411),
(0xb65be5095aa47740631820ba6a34ba4bb7848b5ae9e261d5f55463d459112f39605b5f3,0x0,0x28ba88be6091ee39e243e00e4d1685b6ef500d7ae21b8fc60fa8ffea291a4678894136a),
(0x13314c2aae4309db46141176e6216342f4ab7d9e4bd69bcd22706e4e392013f77d083ab0321ad29,0x0,0xbd961baaf09322936a684fbb1376a10bfa498e947a2a485c4500ec244617952547b820fe21db4),
(0x1c4ccfc10ecdc8aa517a3db24b1ebc0ca4a0c7a0b7175143eefe0dcc0015f96acc14bf9725dd437c25c1b,0x0,0x162be7269ed5174bab328795989453c740ad94b860f1a92064d895a43d3771631d512d3fa58dc28b9ff93),
(0x1861edbec5512c333dd2e1c7ecd8aae4a496c5fe67be6b2d4b441eed2d1e23c4d9291895c6c281fa315b492f,0x0,0xf160be98c5552d15f0d668796edc076c4347c5e4dfa0fb20f28ca9689561486ef4551e3232385320922cb43),
(0xf1768cbe4ee5831c94e7ba7c831419b10d4ac6a22e05c84ec17c64da08e14e28fff5c06b8ff7575ea4a1f511d717c3,0xb56c05e25749cab5ae3de908e3f973aec9a8e149c19665ab465c973f7c8976a6930cf12d12649f2edbf3f1c2de5c01,0x809d4ed77d116a85d6bdc120bb54a8680f0a9b272d741b106637334f9b9417406ac08d04abd7d9e791d625f2ffaffa),
(0xda2e8cfdc675ceb8b8a50252abc89d9996c48bf6a51706ffaf50fe6da39c1596d5797956eee796282529194c724ae1b0fdab9fd,0x432edee50084ce293b416547b9c66bc9d9b141c312a00f12b30bf6b81747ce718617173e81534a8caabe5c6232df72a50fac73b,0x54ceecebf0acc9ac06a8f475aabc54fcb40638cd077cec8f5b3c80ebd75f30a1c232a4e6d29f0f1bd531527c21b63c9394ff15),
(0xc5ba2fc5fbdac35767558a1aebadced330a21ed7859cde57b6e0fb4e6dd4dec713df597237098e1de9076ca1a3ed2d0a8e34d3035,0xac785c077b57761a40ecdc2939e3b30bdd8189e351e6cdccb8c36758202f7dcfa71aaa02fcc81591f7c5f754c2c0bf905d3862753,0xa1a50d8a4ef0ba425d12912d382492e59e912528190469512632f0f592aafeb430833b844ad7dd83445615995809f627455542f9d),
(0xbc97c21e344e16d66081a85574c3f5afb3625923bac046b8e8cb539d4a875e599cc529ff8499d5a9009e1cd99dd955ac21eda421ec987ac63,0x7d885b41b5564b2041674cf9eda470ca52a18c886919fa4c4fbdc6262ab77dbfb2ce3d978d86c870d300e5b079ebfec20df665989aaa40c91,0xb7ac0d92ff2cc05ee4da4503b4791567fee9fed919a0fe8efdcae6ac68ffbbcf22dfd20740688ef092e3e32c3efbe475247f1050da4f96be0),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ae21ec9,0x1a63ac140e9b767b3f32b9afbd2c68a694aadad6d3915a20c2acf1d69c7a1979fedee1ae6eaa9f4e8af93319aaccfb32c63f1a297b84450cca9a,0x245287df7e5e7bbc6c4535899ed41a9cc9eaf762638b264de68c4c3bef634829c87f3ca5344603fdeadb4d7f3c162cdb8dea4bf029a970fc3e2),
(0x455a5ee120b8d4fd320fd707ef33c365d909ff93fb34a79,0x0,0x0),
(0x2e06840c1eb854a9f0f53dbc3c68c77c48f43273115cc692978b85,0x1c459ba141091e6e76a163c3936f807c18092ed9ea2789a04db522,0x2d0632b02b8145bad56b308c1da28d598bc853874bc0ea104a9e78),
(0x24801606a2aa168f17c7d9ce4f0b2663084e73e7607715ab54465e8bf35d73,0x0,0x14b30f966de182211f8535283339d44fa0212fb9bc4dae9d11a4db2e5be702),
(0x679ec4d8cd67d2cec7f151c97ccc3cb498b29917d1a967d7961af8a159920a4117957,0x0,0x40b7d4087ca40460657d37c2b678b8adc24f119d5b696db3326d50735720834846915),
(0x7884e97328e78170010cece018e68b9b0c9b18dba9321aa43d3a33a7a71c86c00196e793,0x0,0x58219acfe8080409ddcf9d3df32447b742fff894b20e89819fbc86fcb64f20b5195e8435),
(0x619e01437160c6c85eec5dd1afbc4f50cb32929cba026e96e2e22bc18240142344e9facc1dee3b93f,0x315e41de5b027ab2bd346fc4908ac00f8b57ac8239ef97bf08abac79f405e940ae9e244784b046ded,0x580e0eab65b6207703f1c5ae17036b17689b5a7257ed338640b7ba275fc226e0f44908811a3951c6c),
(0xc33c0286e2c18d90bdd8bba35f789ea1966525395ea541c4e8b8553fcaa150554cc7a663aede386f75,0x10cede0f71e28965671497d8240292f026ac05a8e9346a777ed1cb139f37ad0ea2ca99ac817524a02f,0x1d5c66dec8666976e98d16d6206d946de058fd7f368424d96e6467bb9aa0032d29b9cd1dea410a4f42),
(0x70f79a9c25a1d09de7db25a3d438282f587c9408fc9a5bcfa8425f0a6429e46b69a1fb77acb81e5efc7b09e9,0x2425be2192cbc2e9e2299c894b565d6f728edfad62dcff9420d2a6d52513316e09848b11a82a9e466ec2816e,0x43cb3dc06c1fd7c2cadeb4e22b791f24e73d92790ac71db35ce87db17ae071884b3db99392213b55fdd157c),
(0x3462e2437ef77cd4e9bfc1016bee96aa8ca1ad49f6dbb97fdf212b18097372a623d7bbf98548914f4e657c0808c9,0x1aafc6996ce8c7b7371e40f914b604ed61b9438eb065d4217190fd15a1d29f834efb2808913990770fbaffc9d067,0x2a6105b4e794c3d4bfeb0f76f4387192b5b9446fff90576995e9a36b15320a103f6712d104d348bedb5a3bfe73df),
(0x13e796628f4cff0151f4a8d08f477e653b412a3cbb78ca8203ffb95851e887290198a0f9f8e284d77a423c77f85e2b2b,0x0,0x121057c7379d9e2ab19f7ef43b9f2cdf531c585bd97594ce96dabfaab0c4bf7092d9136d6d9910919f54f123273b5d76),
(0xeedb0c9eb79bf40fd777e9c6b759ecbec70dfad8c9a97e1689ce18ca0c98093b4efb2557c060c34a72a7ccddfceb45b1,0x105558c837bafc90c3745b6570dbf23a94703a634a04bbfd7889c2363ef00bfe321f19d8995dd1f06293bbc2b623e302,0x7159b8ccd49d8d3dceadebe3226dd466b0e1bbfdd9e6b125a4570013fd173cd40f592e994ca5158173805932eaeb71b3),
(0x60af6afbbf1280aae997ea010ff7c674b95308aa00a13ba9dbd73d83d8084a421b39efe01aa977267ab92e9091c83efa1c5,0x1e51b49c74e4e43cf5e1c7858d453d74942c60121005b94ce9b04328717edf532cd1c131c1b3371b06bf66fcffbd3aac9ba,0x58636e697c16788d146835417abf8d227e859ce901548604f5af305a09fa3d8c441b1fe3dece570d0ee06a929f0d1dae995),
(0xc15ed5f77e250155d32fd4021fef8ce972a6115401427753b73d30e03c1b6ab429db7280e9170237b5a04d49da1b77fd995,0x2e44d0a00e00ed1cf16aef5798e41dd51ee77abb51dbbaf5977735a279aaa0576a4f395799f84126de73f9117d9049f172f,0x2290e0fc909905101128a7efdfe8954af20bf7a139d6df4e8b7fc9a55bafa6fa4ae8309f4de7366c125a5c6055519f83684),
(0x222666ef000222666ef000222666ef000222666ef000222666ef00049b69a012b75e3485c749e18592fd4ce34531ab2af9d12cfdac5,0x1b0775de98058e01e6d55747fa3ecd97d565e789d91232b8651945032cf20438225f9a4499f81a40be40a1a32ea334f0452ba2e3508,0x96a7d4c81799c79cfe9f9797f9c97aa93324242f3dc5e4123a9c9a28f5b22ef502f9c1e8e1da4a9334e66282564dcc7a02b01adce4),
(0x33333333333333333333333333333333333333333333333333333333c85fd16f97407b6124bdc72ffe57e92d8d31abe1f208f067bbe079,0x16fdb4a13f5ea90d364d4ba53be536c015c2aae53ab60461244413437673247811a055cfede8ee262def09a81f35d7330284206f7a921e,0x314383665ebc5595caa566a70483cd2b287eb9c35fcfd6dd777d4e601ffa9544ff0d33aa52b0915ac02f85687b0cf43d2111607b6b5592),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ba66d49,0x2f0aa799d13ca6652a100ccb65ec7c6c345b4d3bf6934deb3ff99bfa0af0794e734c310a1086379ad14c835f046b02370e14efef096e376,0x372046d874345c20bc7a3d29d32cd7e1bd931a8ae4616632e3e7b001e10143d0f3ec24409bab99f4e7db41c169e78732fc115fac24f3701),
(0x87fcaea5fb30b1bc224cfe95a7a6010f51916ea11f5daabebf,0x0,0x0),
(0x1739366b787ca71d8cd0ae639c4dd0276193df2da00185ddfc1b9184bcb66d,0x0,0x27d355343f725a1fc27fc82802739543861be47e037a96feb8c70910f1df1),
(0x1b93f09f9f1406731737cf16499c672c52c5be9cb4977b4926c4c75ff0d25cf,0x0,0x118c27563c3963de6357881d595886432ceeddf4d2c982dfeedd431e557564e),
(0x30b134d9d4df5b6334fe89a359f8262a16871e48d32eed51bbf9c7948fa211aed,0x17785ea67271c4b2672cfa46bcb1679f7b6a19527900bd68a55093b9d56e7c13b,0x16ff41c5882b7f68d22d86777549b475a1220746507d80cf2a387fb79396f9ba8),
(0x33bc4827722d5119684e723d8f97a88cb0f30c93c9199a2057acd5b911e98771a7,0x17a0ac2fbd793ba3194c46c4bf2fabcd56efef1269f1d8585ddae039c6c249972f,0xe2670a86a642d20420561a098c0b0cbfd3f7fb4f01186a2da8733eb98bd089fb2),
(0x2af72373406f6537f0279cebc4251154aa8ad9cf2a300eefbd31c871d1487d52c6853c6b7c9,0x0,0x1d1bbe59c18e3a471708826ff068d00903e5d6706093faa4bc0ba1168d01845f6caa6deb611),
(0xfee562ad606b6ddf74c49351ab16bca3af9e7eb0054f28d46115b302b624804f67584ca5ed34334707,0x0,0x9c716546f2b263d057dc4e8ef5b773e2d24d19a8503d0f08ac2120df4f54c628bdef0297d095d5e164),
(0x1aa96d28d5665407c42183809d46b983ea9a5352922a615a82c85858acd15ba737ccab7a7119182168c0b2a115,0x0,0x1b06d202a6f30faf540814f315b1537d9528c85ca037a6e5a54a2b52ae708295dd9a8ef4b19908e0d2ac1863),
(0x11e9d5576f60c07537c6845a69ab84a4a19faffb7a3479907874f6fcb69bacbb91a08e6713c75f452249526e3f3d,0x6cae0600fec5f177b2ef5aa203a3d7ffaf7312f0a947e5af52f8c0a5d557506587af17e6e06b30864570d2b3739,0x6577e99c57dae773e92bbf41b5efff249aa1e36e8a902ea48d43ea34054da10741572af7c16be4cb1836d6644a9),
(0x3d69e33a5f46fa309d74e5771bb057a28e5ec04baea9711816a70f6d5a119cfe0116f29018ff6ed8f03b974a17e3337b,0x1fc7698ddf9a640cd6e1fe58b85012637a469b6596e373b98e2d7746c1dc794a3944445bab9e70da6c37541ed78b4bf0,0x3b47ff82af4914b27ea9245026ea980b6eb36d4163de1dcf60b82107fed440af1495b835b8735065d95a92fc765789eb),
(0x7cddca802eb7cfafd8242c8cabcc0a2e0277a5f9e09f827178ac893972c6ff28dac3b3563baf77f5593dfdfc75d6adc29661,0x289ec6d0d41d9f5fd961e6b5a7347b68357604c5828cd4cc744c721c56c752fc65d0ad49bca5a9e9b31cc54b01d21936d0a5,0x727368866aea193dc3c7278a5573e019072189f0424f8480ea897711508b50e1f226f68004d9f2c43445177c89bd1aafc194),
(0xbaae0328e2105993a911e95b252fff8c541bf64bb6d702f7c2310cf00ef2c618b21687182ea8ca978c12f80578ff84aa3bc386ff3,0x5268a79b001b6db7ce8996854d2604de9b22612483a1e464f71b285ebfc0d1aceec48c64b1bc5e4a19b0b6f06ff98083f962e93b5,0x49e051f4441c782142afa3dd03dc1b91473ed005be7ec0910885fad793e4f7397d1f732cd2f004058320cd4af9fa8b783d99859a0),
(0x31448cb57a2970a4084eca261e007ae178f2a1305b711eb8833011d4f3eb2ea41d89bf7458423c12191087f74ce52aa6b70ff1e732c9,0xa7e592039e21024bb295f406772109a9b23641c1de8b450e9e65f5d9bf17220a89a269196b9096a41939ed9a7b53605905aca3bdee4,0x1ef12ce1f9deb268646f879adac4c198ae2492a6c688ff63460e4f173664771c4323d7cb1ba72844fcaa362ee9c54587bb7e7b7cc184),
(0x51eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb85423a880347c6e4f47d9ade4ae7aa14902b9bd694539dbf1f0e995781,0x1bd7be1e4dbec8d6e799e1a1af44b7f32950fddfc70099b46036deb0d96e6bd90996dcbcc7c38f6817d006aa6d43dcce09b76657d63814bd,0x39c235c0b15f85a212e747e637275e1f92950920f60f05f6e3de3767ef58544ed24409c4a269e30ce769ad0d69f2e3b0407c16368aaea40c),
(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e3af653,0xd68b43bfd8020b57fd07c0fffd77a4eb27fab0f57b3d9aad8235f7fe4b042f4a68457203707ae403ad811724b4d21acd041699a1c909c0fa,0x1f5a9f8bb85e9bff32f78fbe3ac12e6aa0e07dcfa9a361eedd54ae474d519f7919200feb7f68ce2a2a1e147ad396d7ad9d8d9ecbaf7785330),
(0xb06c79bf081c673605e2e5cfa25a248e4f6ef239bb11bdc0bd,0x0,0x0),
(0x2e8595720d2f05de2b94d1c791cb8a5e3016ba69194e6e2c3a889d6dea3,0x0,0x22d7e5eb0a53b1b78b55df63ce28f5077961b72f43403d4334e2e9fc95e),
(0x3fffffffffffffffffffffffffffffffff49219a7b8deeb75eaf4ef3cc620fddd43,0x10054b548e9961536f4f96113bc4fe307be3dd2ebbcea0cf15b77588d332c773783,0x3b0c7471b01003dd80e33f6b79135ccf11240e74cdde5173d855a11bd2bffa56984),
(0x200000000000000000000000000000000000000000000000000000000000517d06a3,0x4a92008ab64c216b11683f7d8f8a6dd40f79c631d06c529c36c656bb2471ca6f7d,0xfa1b1831c5cb9cdd47cd4836419eea6d3e7f8ec538be5516738bcd1f1b012114d2f),
(0xe5ff8aea133bf1c818415b2ef0b6fd74f6b1c604698d,0x0,0x0),
(0x10a06342207f478bacef70d0235869daa68cee182c6f43637091a638539,0x729879ecd8b70502571b12d486b67172196fa899f776301d23f6865a61,0x8c861deb20147be99a7c5937e37e18c722204ce6c5700c099e580e2855),
(0x33878efcb8ab8762deb85c9518bb40416688299c165ac05810b6e78a31cebbdf0b71911,0xe7236199332133950590f65807c742674c454a57ef206fba2172c57835abbdfd57db27,0x1b579262eea229f835791f9ea7053fc49f5cfa2f25707d8440d526f80098e9ece31a276),
(0x4b6d1ac4ed4eea29315dc79b68ddf98d22d4cb4449e3926290999cd52ef364a503b8e44660b1,0x2c535e2b1ce2931400138185f1b5db80eeeba98599119b431d49df5c76a5ec3e54789f6720ae,0x46a4580f29e4176478e65f397267d182a319b197b18b98f5421e7bd4a78a19c6c969e9495080),
(0x272faee84f49ffa766a5b8b3bd7b52a653188d9ac926671fa782debe6e7fbf1a1b990a9ed94a0299,0x1461db1d450002f4c218d30aad4e1a2f896945f89617193807220280d0110abe136c017f8c9352b5,0x1b9ee0863db7b793b6e3cc34b8ed1907a8539106d1916f45c884c99259e0a369666c9a39f6c67d65),
(0x12e485863b5f38348456ab35a75f0b537ddcf7981d60c530aeff83197b5cd7ac270a896b856829c3a49803cc7f21,0x10c7901e150a769bb98f1d0e5b9e1c74465058b1ea609ba4e91d70ff4275bd46ade07b590efb37c78c7181fc35f,0x1153af1185124430f4eb9b217115e479e80d6453aeb4d41e3d5e01f7a1565418e5acc2a952c92014da3e0c6826bf),
(0x179da6e7ca370641a56c56031136ce285d54357e24b8f6627c166a33e4bada66710e745d7c2fa713a7e57993d2b81,0x686fcb50295cdb07d023ff0f58df14817a006c466ff666f16ee95b1ad6ac61379f5b582acf714792c368afd2a598,0x154b16a25a3a8472420bf81c3f62e00798a66b554a3a31f35135e4eb7610ea5989717fd2a9d1c0cc6d3cb27b356c7),
(0x90a59e4bb691065215378ed2c96faeb73ba3c7a4a0ece504849a93df481523a1e0bc24dac6a5dd3c54455a4bb20601,0x45f7f028fd0587af424f8a0f6e39d48281fca006e42e1f3deddf9c1bbcd99fbcba154ce237ba89e233d87e3a9e209e,0x1efc0271b10522a0bf7e944142953e0f8c89512758e9dbc138b8278e5ab230b82485ba6c05bc7c3a96899ed0ce47d0),
(0x47940b01497d02005d1db50e43c056d58941378ff5db88652ede6a86238c7779fc310c9c33723fbe4f56126293b2a2932a68d,0xe662b818e622c7be38fd626a21a4323c2b57e34c2b4489529a987369fbb9d0e12753380daf4a784f393d97db3826e7e8f726,0x479c7a47a4e5d8c962cd79427a07ef91da26dea6e7d6e9e3cff194f0005719287a6a6346cf585229df63e940f4e54e08b6e9),
(0x1cc7c22d076b2cb99310b36a255d367615c3164a00f102337d9071577cd00c6085c5fd86ac2c86fa6d1469aa1635531c37c4af66fd,0xec0d2e31b7e8877c2a9db558d2b6dd3e7434a0668dd56e6fd0b6b6da7ce0a3034c7ad4c5b154ad7846fce057b6d6acf7c91366383,0x1056e57e86ae0e1e700ce9fc6f38f00f763faef5e537d090400885bc3baaa5998c1c58e3a5bba1a51614df51c0efbfc3d6a736fd3f),
(0x470f6900617c554f2ab5c4933d26805c54c79fcc27ac44543c2a05ec6ba9426a336d1fe6f335271428469d96c04aaf85fec6603387ebbec9,0x19558b94f597b3fa431fd11b10f80cf68e24de6b950aae8d45d4b591575aa47eb19a390ee676f011062277b4d1d155a176c585f3358e9339,0x1ce6b5f9cfc46356b9f9608241a6e4ab819aaf660b19a9adf26972b9d2d3c2ed05a66e433518f62b62988106bd51418c5f06e64809ca2b9c),
(0x1c821bdd5153430c68ed044c66ecfee1cc22b2c3fd1d29941368a5dae1b2763d23c217ca1f61d8a1dc8c8afd2f9b4624cabc3a7e49ebc97564d3e28b,0x41888ff3d06a13c45fe2c2d5b4e1dee502459a6b83386b220f480684f6ad407b2827fd04e57df88bf9db57aad720e912719fef4c99de374d44ffed,0x11c082ffadb71f14442fc90c9cc39b1d276a3538c65188abdd862500d2301d8186984a31b9a2ef765527f1db5fe4e31cae8af7abd5de12af7bac107e),
(0x1af2fe5736e0b561bb300e10394c08f172f8ccfd4545914dfa58ecc8e95ab37350a736ccbdb251bfc2aeab02c548b16473e03745abe0f4a19fa8538f149,0x121d15e05c8ef1eebfc3143fcb8f26c7ff9f966dc12ebfe7f2801090266191a0a1d476440a351f79cdc2052947419fb489bca3297a00a7b5a6e609b24fc,0x86f63b1b3ca11ce19ac46a078c1137e010d2d98322bf62e9b0864a0161b7901050fd56c732934578bb212394b81ddf36d9fd8406d2a399f9764860187a),
(0x9d1032544bd5a11d96f411f68def241f32120ab417b972da770e4402f0049e0915678f9a3960f8ca58cc43fb1156cc010c2ac39f4fd0f2dffc11c651f4585,0x6905b6ef55d531149340d27bd7afb0ed84815e81c70c57fe407f15efe511ed935a642d4bb56e7f690395ad2e10286f454af7f8433b7514a73f6bdac665eab,0xf5206131d5406cc9a5832861f0914228421140452335ced465218c651bb9ec0e0de8e1ee24f4c611314b453db415a3d6c81d37b825f8ba74c453e7800325),
(0xef1d730f0068be6de541595f290a93f9cffe170839dca24e984e7e6c218d4b891aab061aeae2d30087a593ad45923d8b7a23babcefb92331375f10b792e408554f34ef711,0x8ddd976cb1f796fa511f0ca1809fdbc22056038e5607fad72e4a7debb59a7e3562e4b16c1481b803373995a696aa459081e05551d6aebba9b7e0853a8d8eae669a50ab173,0x437a5cdccdb7d4402cd5137e4844a3e0cd3998e3fbebfaeed559b1c3d93e3ecdfefc5e388c20efe4fb8916bf1fdb8827dda40f35d57d6508ee9e7e7f2ba0d6525cede698c),
(0x2781adfb00bac850d3a7ceaa5c29ffa0d3cc8dcd32d0512250fca571a59d264437fb7bd5d571ac183cb209ac1691dd187b97ebd2da5ff7d87c6f6bd4ffba6d52b67db5ace83c6f47ab,0x1f856d2b4c9c93c67653c33dd3c955cfcf74c08ae16fcb00c0ac490795d800df9cf74feea87e0218792be1bed5e5d2ac6a1558ff2a0449b57839c63703e82ffeb9ece41f09e09e0657,0x173f6870adb0a8b2911ff1e837c18f8a719c4bf19c86418a654ace24b459561832ee3d605344f66fdd0b0816624390cdfdd09790d54a4ca0d63fed1ed67550dca08c893d30a7962c28),
(0x313ce864f79dca8e747a815b64d3bbff62584daf01578f4e83ed90f64f0786e43fc1a70bb6866019448ca2f191038e9b931ef6617e5a914214fdbde19ae96e22dc2bc07c62bef6fed963cd,0x0,0x1beb642cbce93201c50cc2508c30efd5be9dfb37e464cda502369db2a6e15ddca9d55d27a173faa42809deeedb528eeaf9537c869992433b9a9610fcae8c34f3eec3eef76df3ae6ff3598e),
(0x903d132dea895a240081f099e9a4ec4cd8297a8d6677ee5bbaa3f9f432b1a62cfa2efba76570b5d4c178c03516322cf26c51cd76060aac6ddd37ef0f9bc95bcf2737c8a30bbda45f85fc1f41bf5,0x4f35fe423c9c5df16f54f91141d782eb47c65431a2be3822ac54da96ebba7657a8165ee11b07b21514efe8345e9151ccacc403c78dda9a3d33e86b7b39a90aac11132efda03f4ac80f5a391473f,0x86d3f8b21a26be9afb940a4fdc943646ab98e95680e0ced17f1f864616c4a1ee0f153ec65d6965c826d6235e0c87a2512261cbdc46daa34dec265fc8fd80683610c8f32f82aa1670624254c8bad),
(0xe50d3f8086e9ad5e7d6d77c4a30cb452167e0d8ff655ec5ca57c7fa7c013213ab991d9c29f0ff5c085c7c21362d63306b7e4aef7badada5a6a2b845d525fb4194c130b7b85f32d0f66f6305008dcea14301,0x8e4fdcca6139e2574923b6aeeab02089ffc010634cfccf64b1238226b1d815f9a25c17420c573ece6ce394e852375812b539ee517604e1f47b118a23f7f1b059353db2b4b251d9002f3150d2d91ab818d92,0xb8439b9d6557e69f4f4a938a9c9db07d3648bca1348a39eeccdfa817789af748cf4cc04912b3383dd1df99793c12a0811468a9446656f365e867480c1ceb53487516c6dfc473953e80d485506d032f10ea1),
(0x80d773b84be37185268d935e9bb7256e2ca6e7a0fa9054f41d1607ce5c0ac2b108620a7d7978fa3c4b8ef1b2618b73fb0a713b3e1707910a667ba297b05d0afef659ca4d5a472cdf5b291e8f393b843e32ee1,0xb599864a84d52211ad9c6a543ff98cc01ad2837e4fda8105adcd8874cc726afb987b12b024b3796a70832dd034e301caff5824ab29aa0a4fb16532386c2a4c8a312c8b7ce2e9d7769d9f6aa27ba2e07fc467,0x5971627ac9ef7809580685eedb9deb31a44e584ab26126bf72d06454ed3a9eb308e1a9cb24d06694e81b06b999e90ab00206dbe33b1724879c0b45fd4771ff8bf2350631efad872e67bfb18cb4668648526a4),
(0x38caaff1139bdee2195b923e190e4b50c370b90bfb2802014ae8dda479fe4a7bab866298991cd739772c6e92282d1e4ae94b4bee974069b5017a3d296f1d56158634ce6105bc12e6fb0d9b188705753a826e85d2ed,0x0,0xe6fedf1ad71db57bf77092242e3649a782890cd9fdaa4fdce60b7bd183a6e1bf925c5a866afbf0bf060871e5609f4b4d467e45c25db625a9b4caa9a793013306127f74b9d78d9c408d2c939a64b916a1e548a56e0),
(0x1ca81497356619f810e109abb03bc759d1ec572172e27662b559e01fc3833f7371de6f0e61671ae9b09c83e166faefbc51d96988ba6f6d6a9761efc4ac194c5126b608a334cf44925199ff15dd905cc7c0878cbae7e9f557c3,0x964be9c461be92d9e2f1c75a53ab0e22efefe21d352eb8a2b9048ebd8bf85e7c353f0b45e99151e640b361e1bdc061290189fc02660b924422bf8ed8fda9c998bb9041d1a76b8b53a02136a61b776e2aaa6487d0a69ab5f9f,0x154bb39e24fe65fb1f7b95e6c5499ab61c3e310e688452401b86ffc11a157d9b5a8b097142494016f0ebe6490b0b755342ef1b9af6155729275c0cf52463ac85bb2cc12e72656f5d92d86321734bf4457990d8533184c173fe),
(0x82cefc7d78afdfea688c3ab4c4a3df29f04c62799ef9db84f2f0111efde4cb526876e7d0147d34c9593d71be948e4dbaecb70891ddf8135d9965ef4f291a9eb738340a6206f4aab5f28964fa7f2b1430aeb549d16d7117b640c435,0x0,0x33910a627d9c5fc185197438952e846bdc1113a66721fd59ea39d25282851d3160e77d0cf69bd7fc6044bba6c6b4f34d5c6d228aaa8b464369020b00c98448f0196a048453ef59cd9bfb5f90061582ffad22ec18d0e6a5af8a9957),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050f994f3,0x3774823352b790ba25c427e2c5c45a91551baee54502ba246c84ebf559e0f5231d1dd502f441032503b3d926cfa1818ca80f571e99b4249f0e25a5eb0bb56d34e3f1e0a8853d747b2c6fe1347b4e97b0a833c155d11f353bbaac12e58bd3b2,0x30a1535b4de1a978e2bc8e1e6170105e4ac3229dc3d6327a10fa45ecc4bc68cc2ef7c5dffdc0a6f05f272e8dc469bb16f2b76d8ea7ea8a6d842b0474773d8ae864ee5e55ec55cb80426b8856ade29629b354148783ae5d6aae96b699dc178e),
(0x12d3295e7ed3b20633163350b35d7148ff2baac5ffa9a2031,0x0,0x0),
(0x80000000000000000000000000000000000000000000000052cfe5fd,0x1e2bd7efc301f8cdf4dc70aff9917f70f297bfb6b5b12c20e666757f,0x61b25d9a06b5a274059d2b0ac0481b43701f26805497e240e9c30424),
(0x2c71eea0b7c1092c86c44010fdc270fc51ae55ff2e3dff9dbd,0x0,0x0),
(0x11e1d702a9eeaab0ea38f5c6d6931f9872967497a8e46e39f153,0xf55058e0a1c325657352ef0ae1e0511a4d8f21f010dd42efae1,0xe1b9dde5217a50e3049acb7ce2e90a7e9788a5c50f171f92468),
(0x2ad9e549a1eef7157f7706b8368a4db815f4c5d1e0838e8e53fa0b2ef0603,0x0,0x897284f6fc334bab08c63d562381d38e581a11d94517fe5c95d10f087880),
(0x5de093a02be1d07bfa3e2cf95cec9f263e64a55ff242d36197754af1318c24696143,0x0,0x4a4c10c2049d529069f3330e1b357a4bc9e8101524ce28dbd379b5df463afcee13f9),
(0x2294b2c1374a1d793b2d1937171fd59be96a6af30385747b9f78413c981c20bdc7eeec7b,0x0,0x4091fa6a95063c1c7747e23ce3519f1c49f9901a39ed877910a345882c785713a2ff95b),
(0x5a49ec799f1411644a4e7a2f29c12e02f7185af7f3f820afee22fe0f6a164f6788b822c5f50460a0af,0x0,0x31eb092db9966eb5d982b397d16ca58edc050bb1e456db517b76ca5c9ed8df9a2234b36b510959b9c1),
(0x222a3d36e0eb7d593bb48c50b0ec20dfbffd43ab175b0ca04a71abdb4cbd795aa12c53b855dede584ec7d2f,0x6a7978d0514be070a846d7905e3e64bfca5d6938377b4f9c5a664638101fd4253bcbcbf894fbd0926cda02,0x2229a03784e0ee37373926dcfafcb014faca0573e94442a95ea2eaa9cb31c94082cccbd47062b8eb1df85a3),
(0x13c06b63ba0824779684611ea64883015afe6b1ee98089d4001c8dd21883ec3bc0745907cba90c2f29bec6f1d,0x0,0xcaceef802f75689eae74d520d53fa0eda7823c924194c249791d071b5237f51b6eaf76471cbbf86913afe221),
(0x45812b1ea40e1d45365cdb9af82456d4274ae91711a0ca55013ceed443860d65ea0b6a8ce65c5553e30992c2560d38f9004f9f1467,0x0,0xf07d240fdce224aee37669300ab4154df6cd57b0a8362aea37b889c12cdd0d45d8bf35376b4697efd272f2555bba9b0a887b62b10),
(0xa96ad91aafe26758b4825749bcd893a51fc698283af7ed2f33048b92cec6fefb7a88715e220b329322e6f433324c23092dc3e9f55b9,0x1ad2983dfbe988e5a77a28e63a1e77fe68b731e85cfe90cd9ac2ba7e3e82ee0fd9fc3d8ef2ea78456c09d04a3eda99ce7ed17eabfd0,0x366bd4a77f434a90a92de9cfdad03f763208e9a5bd232dd981c8bbc7a6c6c267d6cebb24d1513a813a7dd8a00f130956cc314894bf5),
(0xb14eeadf9edbfcd785dd5c1bcc90470b688bafc47f4af95d8349ade11707acdb19cf88e329c587bb8c349437cde81ae628a8bc9e702ee54925,0x5b7c7099eb71d3ab73093f15438d6c451396816b30170f76d172ebad7f90b35e3e3d7e932c0015d07450c1f27dd3f0dd5993b873b69a401a02,0x8d547dfd47772de6a1be025c33a23d0ecd3e87e409226c534237dc335482c4b4aeb3fd3e11c3d338adf8331455c475632b5b79c84fd11400cb),
(0xd1dc67fead06604317710004e71ec41680bd550992a9bd25ae6434cd6be4bf73198ccc6d87f9fd9b5f86d7e774c33021603bde3ad9710826466d,0xc2f00d5c0a22a21876e1fe005ebb0aecf776d203c6997bc7388ba1a45323830e4531ed0553339b9a447aca8338d85992e56e7dc1985af50b2d53,0x28fed31bd62529e2c8ef8cd2dd081c7bee6607eaa8712b1f96fc1974d0f622935013a432b8a4410d8946ad1764bff020312aa330f83274c20591),
(0x43ec51bd8002c0567312e00247dab6757ee884f0e9193093a9c62f610f16edd8e7336f1ea89f6b187b1856318777b8859fa4f34ded3087037810b25293d,0x4175edc0f15f307bfb451a44ce4d8b92dd2516ed7bbf682f9b651f0c2b7ddcf9b9b92b565a258b310ac2a5e6b2c543addd65f565e007efd6f99def037e9,0x1f3f17d8332bedd00f805b3351f5e64bb3c1b47d1ce74762c98d00700affcc070cdd86787b1e303417a7ed377980d0c2dee92062e50ffe12d84c79771fc),
(0x3ccbe59db2d4ee6fdd07db760098527fc0d5cfd29977244a3286786b53436f28fe3f4f88b36a686e368900f330bf53d30c8f7de4bd5c096fbca39b0dda02e0bb,0x2efb7be7bbe9c79366c0286a0319fdaadb61d7c95745b4e9649aef82ca7f1a6b82f41c6e5b94f3696dd3ba80729716163a7e8b05daa2035a6c65358802685ed3,0x70c060e414dd1ed75930a286805c91074124e5b691d8ea27080a87ac9c14b5c443e419cf06cc1e8c0e308105eac8fe1bddf0acfcefcea683cf21e084a58916c),
(0x14183de242e08c920d9cd17a373b8d28f32dd7a448263522fda0cdeb7d2883fa4b421f23bc75a7fde280634cb67485b5d64a540cb648b5db0797e0e5e55304473c99b1cb1,0x0,0x2ca4a9b4df85d06cc7d5094de6134e048f843d7b69c6188f705d730c82af3033e37ce2f71fe5c0ab487dd9facc4bfb42cff4c5c8e6a6fb4583be98a63be5c622e8d46a97),
(0x13a9e0be62353f4e03760e33ba003417ac4641ddefe1f34b2773d4c089cf1f757298ca08dbcc0127328a2c282b010246afaaf84d84f6bf21c9f716d5f39b4bc3bc238525b25f1,0x2d1030652644f72dca57a25ff958dcae0869f7e5371f39d4dba0b057be879b2b009a7c04c38a36e611d508be6eba71ca6d6d45632a069658163cda0c4db1549c8d36268861ce,0x99444dd879c238c01d5716136c9287cf889edb1704c4277b57445a0adb230ccd2db08bcc45cbfcd1056d609037d0b77799d0c79ba28da36a331a9a861d2b5733693edaddcb9),
(0xd6a8d3f00f7c6bfdce30366b451dc32c32966b80827911ce7c248ef64a180c1a02bd38bdff111a305749bd57af200d036a2ea0f908f197c6dbc3e41ab32e5c5d59290b13c2808618d3,0x1c65a92d4bd400bd8b20c3b715e0c7e2d24111cc8958e6675ba51d6c08fe4eab6508d28b00df4bbb83a5c9fab55ef132d25cec7089fba6209ec0dc1e7e9b03af464054890f19829ff7,0x6d556e65206ad2df0c1624d5d1cb053c6d232928aae1901028f06d7dcc4a1cd24480bbc96cf5c5e60522cf8491bb3e3666d192d5fdb7d1e59b238758aca289a443298c31155fdd148b),
(0x6b0a8282dc7e93c961df9a64accc94ab6f101a5af402db9ee0ef5780c15052764b3e875f00a2a0e2aec2755df4bd95245ae58dfd4d5e79ffdb65599338b2f404b0e1afb1adbc372b64a240e31731,0x66289144e2c785fd844c982a87230590fb5476ea8bdb60280c8a8566e34ff8ccc6aff89c64d2d7943eafa32c150a3492e10eecc37fb7f28f3c0b2471bd00ed7450954816ac679967c63be07e7ab8,0x30c39f07ddece7d807502054bd0cd03802db7d6184142d491cba9338a8e741cb0a1b3ad06603b94f8ba7ec68467572eabf38e64c420338b88678522eb9dac25958816644b2b292c3991fa8b6187a),
(0xe504cca134cbacc0bcaa6a45c8d1ef62ce151941af5601089c16837deca322c18530ac06e0e8eb5392967c879a6ac83fa8032fdfad4e3a084402ac87435345480ae2aaa77f0e5177e5729e960f504f9cfc749,0x99e9f58d79b107c742c7e12b83b155c06cda33c93c99fb69c961ebf567ab9cbb363e2522f149a87dc75e9714441616d64af32e57041246c884f6b709c6e50608d6d94728eaba5eda89b4b7cf111de0a730a41,0xa479b2cb1989f9146581b70754ce0fe0ac90a3e9ca05ac6b00bb15e843421526b1fdd6cfcad136755471b959417870b74f132493a6de7e624345a0acb5b660229b0183d662acc5fae414b62639a2d9f2dedee),
(0xb86acdb8d5c9dc28fc61a3abf71bdb3b7b776776db3e58bafd61b9fe8701ddd33d36bc68a73426976f684ffb06ba8459e0c6f3566ce18949390c16b93512a64969b55f4d27507e027cdf3a1267276b4b9158d5151e687,0x49ddcf26c39dcaee97ce5f6486f2b783aa346b64444522f7c398df041532b8e4a4160189fb07833e1c79b53c21503188f59569d628037469988b3078191ee735887587b058e2dc6bf324e9c69de03005bd9336e739612,0x42103c2b4f8c0ef57743063d382ed35555a3317c73a1aec38eb5cc4bb982af888d4f0995c820f74e62c29b440be25bacb6a023abb78494f443a8faf346ae9f1cef0179294c2ea1d0bb13ff8d08bd0184e7cd705795e8a),
(0x8dc79b70bacddf65ef6c47a72196b5e113fdc9553f5e792c0bac4cdbcefd9793621028a24834ac618506322c7aaea1492f9f5b5ce0b98451ef4d622096e169997322bd46cb8bf346d60d8d7c6caaf14d4d70836d847232bbeb2ddd,0x3026a540f8dadd23274cc72bcff30a1dcdc6a20262e745d540c6c3efe9a8ec713014289df4860c7c5d60385823a42688f568215203ef315533770496ea7e01611d49d1fb308884774ecdfef4e70cd0f8dad4c7536cb510eaa64212,0xa2751ea945a8020109711ef4ed1a261e5f5182e13a76927c660f4465a7aa6098a618bf2e6af92a8ece5f1b8ee11d07e3a90ee5d7fdbf168e8da07546d59e922840fcca4e160898791f1901e3e80aeb5fd9913cdc605d2668a7c92),
(0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000512fb3d1,0x7aa889ac4af3c2f5c5544a3526e6961bddc123533d54add08b9d6a18ba1d8e6abde74b5a92d759f557549d795857aa164f8571420d031f44f5f3cd69925387400ba90407184b5a06340274af35d9518a148b1ce891386604c02267570f12349,0x35d07566bdd9e404f667a5822c4f330dea81954f750445c07f5d70982d00d268b59748cc3758c97d45169fa6f80316df14795bc56d84449daede0c0e52c08c7b5e3927f714078656581a699c8711324eacfb89cd8d679626d33a0fcc71acdc6),
(0x92cec4bced381c75e49676a4caa42a4d92370397712491,0x0,0x0),
(0xbbd553b00836e72e2a349d1fda3cc2899ec359eb1219e1e943d1,0x0,0x68966dbda35ecea264402209df842b885bffe2e3887a68c98a85),
(0x22f47f06ee47579d9352b28d8179a7217fc686ff2281df5fedf50cf1,0x0,0x457220f10f06ee35e10569c9ba5b7eb22a850661b4a362e32038083),
(0x376e1dff0991f99bcc423f4c0cb4de3853cb87645c172be0bd856c683a4d,0x214e18451c6b91f78bc0481b7c73e46ce73ad117e6179ddb9827e66b86c0,0x1e2add8f9e2c05a2636cc75947caee8862cf1fbb46806a074a3ba26045d0),
(0x409bb900400e1265ca1b841cb724714d68d51afdadaca68866eb9025972d23e74cef81,0x1a8459b6cb09b290bd6d0425fbba01bbcf8b15b5c784111eb752b21d9273ad8f65e855,0x4081f97c0308f4df54d8fd9717e46e130c9efb7d11c6a9201a74c5b85fa644dbd22243),
(0xfbae9e6c3986d12b058fb064dc6eb65ecc9fba1822d5b928606d27702c53fb5d0d09f4d39,0x1c14732677156b7a23cfc89206b23e8a05458a67a8d3ea32afb4c85bb9f67bdbfd115684b,0x561b68ed35119a7fafa50965e77a335f7c5e73b2ace9be49d72b30560fee951d3b74062f5),
(0x34b580e3904830fc2f8928a40f7e1ba778808fb3479d0c8a23c83d460e48da638e50ffe97fe67,0x16c5c2630ce170f6774aeae5cc1808ae64d05249c86531934894b51b4aac41b3ba44077d8418b,0x135f844a830fc13b6e25aa502a5500c1a669ffcd0122f688068c499f0a757c2695779a84d3e0e),
(0x11d04372b01acefe591bbf430bca98ca8d29efc44cab0fba38bd657734c8015ba95ba5f6adfa95f040138dfe858f1,0x0,0xfc10fc143f93a1c38c978c6d42bd0bb3ac934b36ec2eeac591a20ed001634181f87c125e068b425077bbc8a2012f),
(0x281497c20c3c51bc487e6e56da87d7c7bd9e5b79ac80e35ffceb8ab4df1a751b5e58556ecdea39b2c2ee9adef161b9,0x1ff8a3d50576251582cd16687813d0067f7ca4ac5e3affe4e7b432c8e1edf66d719f27194e3adc791da009c93202c3,0x23f0b6b317bb6f6c1be724d06dbad3f8ddc6fc48320b1aabfd5d43dd807786397c16833d7813f59970267efa11f39c),
(0x6f82b06b68362611f3a752d108d3589fbbc3b725a45691b41c8face0951d01f2309de1e81bb4a109e2cf3cc974872d8b39e7b9931cf4d,0x342701422d99d7243fc5f88fa15fdc32660ef65f21d583cf0ed41b707ea389cc760374bf6dbffc00a4c6118d0ccd488baf88c0abf099e,0x28fe5fcb8e5cc156b2ccb0f939132274fe45c064fa94229a347e1c28e34ac243687ca9d60b0bdbf893aae107d22671d60150329fe9e58),
(0x188ca98ee5654bc99bc02a3f7d0d6756ca7a4a660d79fefbc2f9b17366e7549b65dee423a085674bf51654bc8b880ee5c976f33b801ae93e9,0x106580c18f94d851efdc23730888bb2d93e7bfdb7b387a3706a656ce8ca702591f5845108087856ce448d05242fa3890c43b2e37929730e85,0xfdba6ed9c494b3b9dfd9db4cbe9b6f6bb637b8bad5d0dbee184f029d25a4c917bee42c23c0d9003fbb543b179fc93336abbe3952833eb146),
(0x13620f5ff2de9a768e19195b609c3537669dcdfdd363f2728751653b3e2c3e98d4a987f75c903b0ab625fb110918d6c211b0eed44b74f69776d5,0x910d97d609c01cdbc62df6fe3417a9aa9cd2d8b2b9a853ff238eb5bacbc68a20f1af2a0627379431dfd9a95e8b96426c92920eb8cfe9e9f7410,0x73c5c1129524ab330ffbc82421f6dd413d60749b1787e6a4bab1fe91addc1617ff58e84c831e8ff1773340286dadff3500dc8f8eef9934aa405),
(0x8cfcd2df235e03bcf944367db52f17e151eb3336155b4c9fe79f1ffa341345f13a60ab24d54b25fa69da1755a88d82f5f5ebd3c8520b7c366701a9b5,0x7d9f05daf018eeb19e196313acc06f0f9fd2e5a605fa04a380f783ef02e8ebf123e6b04ae44f3bda318e9c258c7a64113554d0f34ae7eb75e757f59,0x202a222f93631e1d68468d10379ef81a5bf05912d32f56c971ab46095597a270d0466c24705fd78865ceb72e014cc63a0fb65ad94d3b0af732e2e5a9),
(0x2063a053143c5bf8989d1e4b2cc0bdbacaad59fba993c1883faa47acff18d9ea716f80bca96ca781abdc5c6ec84fdea58d32433e6e7f7691b122d5c98d4c5,0x1a141ffd9b111d177fd8c4668b95287835620f0793810280a00d39eeddcdd15be87fcc434a820ecf670aa8653883b61960235d4a453b6439ce0455708844c,0xb37cfd21256983a7c6ec800029e5fe289da6f42ead362a409f8ed1d78e8ecf3f8bfd04d9e87ab238aa21ce04a961c7423e16c410c115bf6077f410507fec),
(0xe051fd5f632608f8b8f82acea4f2e206adb29833f574535ca0ee526922bf1d4130b20c161435971d6e87eaa0619eb777c9be53db7439f6fbf6652c53f360d9d,0x966fc5e3b2bb41fa9501b6edaadabd4edeff080d4900611d10363c1066ec6d974f77f26d2712de6ab35c8f4b06332a51da9111c33d2f8a9412ebceed9038930,0x90dfdeebacd3f122337ca7d4c571c7effcfebbb2cdcffa3646025eec553c62ae7030bb624ce61c0e98ced75cbb6a6c3f305da2e81a7d37f2a8171f71134573f),
(0x579ab0176139e21cf9577f3d153505fb16b7720339c55aef7d543b98863c0081dc5dc442da717fc0022fe4913a290aad55320549683e0bec22e78db0082345b08dfd6671,0x0,0x43711d18c3a0b6ab390f83025201082404ae849fab62d4f7cf0acd15cf37eb7813f402b744923a82e8a24aff358fef08ee9102bf2e1f17a43e6c82c2c34bcc429ed8f49b),
(0x17194e54001b11be3032d0bd4f6495533b62f844fb4b57a4fe3139687cf9c9237861fbe3f0d13dab6ee4c8bd1501c4b079b423d50fcf8cfda824be3a0b809c10d6f404f69ed24c3,0x6bf0bdcd991e4aca3b7ec69ec184887e9465658700438c0eb0277583193512464650dc1d10b2125bae10b3de71c5ac27af32201016fadc5edb541ecbccb263847451be5bdfaa70,0x3e071442645c3d5ff9432ccb54326fae95dab191ed86c591c031fe8115e0157bfad41969af8b5476ae42104aa090dca932073e1d290deb28eea5d93169bab51e279cb9fb8f5fe0),
(0x3aa4e4aed0887d74d9eb1572aaffaf5c1dd3a22a41957478333cd80348f024cabca719e3b9668bee413b04a069d6a5061661bd7a73caeb317cecb39519d25a341505094098f8896f18c99,0x0,0x26b5ce8a9e8ee2ecf8b1939f8c7289c096bd023cba41a3a32d2be4a9bc50fb8197e6e183f36dd48d7a030b1567b0ab6ebb2bd5862b818b0f68104824b247443a62a0e690f3565bbe5a716),
(0xb24399f323fc91a989e660f190eb1a1f895b7f66a65d6c6adc321099964018bab48f0b8af1e40fec76af17bc59328302b0f4fe4aa411c8e28277220143ce032b8a51bc4445756432445d1f3731,0x7d964c3fb463ca4e8540247e79a5750986fc831ade9e9dc13cfea96bb96a8ff8d02232e67ced8fbf60ab7a6b1f8c8cfd72a852885284e74f2578419520217879f109556143a83c214adf77251a,0x5c36e9d8615c28381cc2db6626fb604eb28d1fd0e36eeb9843d8f4827e6ea1d717d0d0d7b34cdbd040947b0ebe4bc441d24e4d6a19c9701c649eac88ed85ece0dc3d8178258e4a90de2664061a),
(0x225e389b161956ede685db937813d956737b177ac2dfd9e7e5217b8ee670d12107e4228261b5c309a6c5df8a8507052bfdedaf488d95c79f8fb4dc5a9db9cbbead112883b87535ade2d95e2ad3e111ab1,0x22221610a578bd07dbc6f29f66c2bd6e4d9e61c4776c00b43f62fa333e47106ffdac61f25a47c5c1ae5473d15a4452285eaf4dbcdae672a54bacdcc84942c3cb04bcd3124dc01a60cf00cde5aa493f800,0xa37bb87893722bf52eaa2c727b808957e477aed7a30ac9e3cc4d8f54c380134157e7ad8589485a515019ab04b20e6a4fc371f0a2569e5200e0e83711d5c99ff518d459aa722430fe6543485f927a6c07),
(0x887b0bb016c1d533d31fce292a50860f942d940892a5d134308b523cf94335c724b03788bd06cb2341f5ae37a20ebb51bcc550209d29f2fe81b2c07954808f540ae8741cf7bc5d9106f0050ed5d877236ed05db,0x302c0411b730cfb9b13b31c4e5d1244878b26d8f6cbe73911b972aefc91395077e2415841f0e78ac636ee6aab402f5d36d152855c2f3652a9c0f0b07baa0b9489d5ac2d0b5455d713d48ce55eb70b2ad2f79dca,0x4edf3240e83d90d5fd20b50185973042c77e6f32de8232d46e8141e30f3df9ea4e05c48677a48e884f7f479a961cf33e5971e3ed0487e076a1ef67604974538f108aa2746483dccd0b6f6e36a86f8f33d45da06),
(0x4f6196a7d9b57a4aeffddfc91505b4a049c49c39b638f0184f93d98b992fbf9471529af5e0c70678c45446a5ea00e063b3cd837d4786ac9548a67939363659b0ab9e2ebfa43fe91c022a5e50609b8601c934a72aff67,0x49663387a22e2bd70bc3702208fae853e937dcb2de2479e68dd0039de970fac16ce7940bb486bdcc6d3551398adc790869f7c00df35c23541b7e6600a4b16290ea89f027376cafe967ce96e8df713ab62dc893586c46,0x3e6a17a5efa08dad22fb512addd9f9c482e05f9e09c361f474e8252b0b260126a9f0ec58c433a593a9ff81f01d37c12f860aad4a673c2b0af3725121e0ce43dc110d5f4a76579c236047c549fd18b3297f4595f66ef5),
(0xa408a850d8e001b4d9eb9b6e8470ca3f386f46d3418ba8223c708489778baae1be2bb236157b445f8db226027c30ccb0de555bd62a755927ae40e9dd29c12d35b2716a2e10e5477ce81cb29c0a04975492f035412276e5,0x72c83008203ba18ff87f376c0804e484d79bbda17e52950c0108abb844981f11f46814e747e85ccca104c16c7d19db25d5c1ce35ebf65b15d7b95bfb40d7a2519a3a609408e768f358c631061bcc8baf945724c7368699,0x7dc627b9099ccfe250b38f90b31ded21ddc086e24a62e7b0c5129207e40a7d03816ff8fc4b89ff1341d162bb59f46b656937c58ae3dfaa552b2c2c9c331d29d5c6d7bbaa3e924638034a16c19b07cfc0656cbb74013981),
(0x25fc68fdc25bfe4729d5b66d439b9846cc452d4f4a820bb4471de8a22f32f3f73114518fb4211cd32e71b6db34a36fc0e105e613f6afb3a78b6109381eb0e3a15fe4e1d073c57f691492017226bddbd7bcef70c8b318aa60c43,0x0,0x183dc9d47d702642cd55c2dc94b96707c7d245598510345da8948356f85b777d1305858b20e0119a1d973acb023bae8ea3ded639bb12f0dfde1b5ce4ad51a41ef90cb45de212718f435c60af2f1e6a181d9f5a38420de6525d5),
(0x2f7b833d32f2fdd8f44b240894827e587f5678a31d228ea158e562cabaffb0f4fd5965f3a1296407fa0e24920211cd33a0f547ee4742fac49eed54d6d1a3408830cca109ce5cf29828d079b37f07f544cdbde02ee109693a338b,0x1d8a84bf9c3f5c8a6a8ae56c4bc745562e5da5a54810f29ecad522ef3546c825bff61d33b1a5a0af51895e3f66df8a06d5c7ce898889a2995ee9dadff4e8308843080457f502075ff1547f77087eb22602234a40c5643be88ac7,0x1660c5b640babbd0f0adc98fa5bb6ebf5d9873634884b83ce7fbcb417a617fa002d99848d761a5074896e7ccbfdffc92dcbc85db2fdd4a431112271a2888c485318859e939bfba774bfc2c560f7f61227f2679e477c6a7387260),
(0x8d852907d223c171766b4e6a6cc03b1a76f9b68abb84911a7a0c438289bf23c7b9809a77f6c5acd90713ad27fb088a2a8e9f1fe6b68524c8feb57fe6cccefd0ea4725c1f578083b75a9546b89bd90eee2476c1d9d0fc7a7846ef8b10336e471,0x28680eb3826c9ed953d51f8f859809b12023978af01cdd26c32a3ae15aaa18ddc711295afb0720b51d583199500722ef3bfdd16740a0af64fe81a38524b9041af443bfe475847a8681ca3f617a6272f6b8e96b6b19760da47eb66dbe8c3fc39,0x2a6e34c3bf085e15dc22c6c58736e3db9f1f1b22e272b47b73d61e80d21aea0d844c04ffecfbca6dacc1694c014414f70a8483a2bff2efb1e85087b34868cf44a05bc0c99616f83785de607f6d64450e93d2d283665c204a441f1b1064d09d6),
(0x1024472d0f5cea096404bf42ad8570fdc5bffd6d14e15fd8e819b4173c9c1821c0cd861e5cda8df60509a3890666fa5a5a3c551935ca961c7c9bbaf57fd29a5003f7b4e16439f6113dfb4eace8b560d276299ea2b8cda167ed0d33a9554a93a7539,0x1f969175fb1deeb7490f6c0fb378e947495f212fa29dadade7eb358188ef679a89c514603f8cd93b300edc0b6f648e7d072e55975209606c2c3d4fb8a658b99e98def5ff5504325f6eaeb93fd6f99e952b7ae72a731f5dc0f01ae9b61e5e921e5c,0xbf3e2d8107836b524f4b83a6ba00a5a1f242e55508dc5522c93ab3c2827dd4ed28422463eb75c6a56c02f4a9164e3409525f67cbe598baf3afae41686927454280d4230ff379b57f6083682679abaf2f97aa8f45667a775b8d9d76c3a58ab36f10),
(0xa6e8d4e5ef3163d405721d191deaf9f57c948ba5cc9668b16b6dd77c6a8dc1f816c521e2521cbfe02497870b5fcdb0c0d1828af16eb3d5d6b0b96d674ff377379597d275042ce8bdbb01158c417ca51623762cb7a4b797c1f069d2dbdc215440b586eb4dd3,0x3c648004d0497ad64014ac164873208f334aee7b16d58af5b031af28ca838089d574fb8b668a15bd3187df746d7d1d3f12bafae26140a955b00bbb1e843f07f842510532826a9e6703869a415ce2577728bc4ab4b8e52849f314a85c9494eadceb94625e76,0x6f58fbf675a893d39d69aad65474200d63157cffee4c74362efd619cb854917349952e0910e81c157a1be79a046269992e0dbe657c5970702c01b4f8c97d8cd49976c563283289fa977d01b128b67f9ee5440081658a29241efb9ebb1b3811ba54fc06b1ed),
(0x7d2e9fac73650adf041595d2d6703b781d6f68bc5970ce851092619d4fea517a1113d969bd958fe81b71a54887da44909d21edcc63eb068712a52a9c7f5f459255f9074ea8389d01bcea0947cf73d089e22622c989b9ca7ba1bb16f38549e1d02bdb0c66b5d,0x65f695641c65c62bd73d822b2f403aca783f389de8120cdddc8aa66d20d74608a1e3592be0b0f869cf1d64e1b7515c15431cb35d0180c80732711e04621d70f2449a34ef3e146f8aaa09ae05b48fcfe828ae4ffa38a31843e5d71db4511b435350068f998a0,0x4b00e1deace2fb43dc7261edbcb4a5a8e2870a0ba03afef4d6b6031c1160e1512646b40a7e321ad8b4b1e6fa02c2d27330619bda038ccdb6a5c89d8dcf575dd36681e0dd9188a774ea506051049a54f261a5ae561aea8bf4f05e4df3029085db325517604ec),
(0x20c333ca223371d85e11a6362e1f5f906fb428694b68860cd3564f8c2bea5352f27831e6ac9e24a9bf2ebe41fb8e1ff1d91fe11ebea1cc12d2f62b9a77ff47d759b1a39ee100d750f48badc057afa7a7cd3f7c2f8539ff73f6f73da444ccc12a8afebdd28dd3b,0x1a4aa9a90ca587c0274e2c40eb484fd8920e7a214960b47bf6c1cc72b6ad93022a1ed9cb0eaed46bd3fe5795749efb2a129522ddda53bf8cf3529880561c6e7e3adec3a650c559b4b1b7f46f3790800820261900d957b63f28cca8371c3062f7eff3e70abf7cc,0x19293513e29f7c303727f9c2a81648a6b1a6e372c42fe5f118412ac94a3d8d9cc105101ade1835c3019bae13d052bcacdf13c0f38a380d7e634d66be55687e600ba6b76da60ae338151909cd92f54cfe3a6f08881ec7c9664fed29daeb9d9a8ded7be39c8bfe6),
(0x936e690d99e7804da74f6bf3cf8d2e09f6aab5d9d3565b39b70465f6c59e76f5431ce08e08c7a4fbdc525828ebff8fc0510f7509217825da1d7397e84aec04036a650e0a88bafd1653280f6c54d879d7f0bb405866056daa820dc85acf14e3fadc57c0d92814bd,0x41264c9ff2b12f72d91cffc7216eb3cc7b81b812e5843e742ebbcbaf775a3c3cad01dacf53bfe2e5785b13ea8003612abb3580f753170291afca3cbbed4d171047b6cc02e4c3f6a575714aea8123231e43336099ffd4eabc0f324a6739517563b1003e6cfc27f0,0x2630958dc235fbe7fbf955570acbeba69406fa0ca6ed3b180ed8e4a93316d580eeed77ddf291823b894920fbcd19cca0b1494486f0ffaa18e07d721896ddb56f894e2512a1e56bc0db49b794bf474c271480c95add435a1d5fb1599304fe376bbc4af83f2db863),
(0x1c0d83b972d17796ba7b979c85b850e7f69ff75db5c8af83f72ed15a0eeb5c75fe32795bbf2939776228066f567011648247baad0e3dd6c658ea8911ee2f99f1b410852158a896efb4e5af2e1732b4fbcb36f7192e1126d1f7d183ab7ae23d224b1eb7b0dfebbb4157a545,0xcb672e77ab65965d39c439aac2c7d3ce968d2624ee585f190a7ac1bf6532899c4034a2829d21b13d562dcbc1b3c4bf240500bbfb22e8be7c132048359c6aa4f9bdbdf3227d41bfa103fcd4eab27ced624654b65efb4bf459f4095a8a2254f1b30b9e56053ea61b79a75e7,0xd8665edecb092ca1ff09e88e5eb18b59c880e0031cf82f100cd0c061aee5b8aac78c7b1f6e2f277f338b80aabbbf51cd84969af3d21fa809477a4e2da083a4302bb70ecad18e58f0df14baedda067bce85ccbdeafc339eaa3b2dcb4bebe2ab19c5a33034adf34de6f4f87),
(0x2310e4a7cf85d57c691a7d83a7266521f447f535233adb64f4fa85b092a633937dbf17b2aef387d53ab2080b2c0c15bda2d9a95851cd047932735879f83f0645d64a708faa85205e86faf967f6ddeb66cda4c1557b0f6b99a582cfdf9d63e1be249f26b4ad58de9dad16463,0x1c0cda8b0419c07b3084f25314d9624b92877e5e6f2927f6f81c05bb932a46beff4d72733cc6b9b3cec83b085104bb344b15854f8a3478ecc1dadcef0a39d9020f8df84914631cd264598c2d7d9b5023522edf947681bc882d9d384ba5abd495163037f108fee35759ae274,0xa674ee593e8fb5f95e0cb521bf6c1327aeee360570513fa0a52cd4ee8673c2101fe4f8c8f06c44fee28da5a0964fd5b46df46b6050ddd3b2e9964e4296d1380c971c2b5afb00e67445c4eb440a5eb7f9617085b9943021fd4bd66009e20f554ac0079930e0ab26b4f9403c),
(0x4d38862984b81f1fd1de2dbcbe04be01eb6b8001fe99175ad708520cadf74dfc578feb3d415bb751302ad4652e858c46c6eb912fe01a2639ef98411a67c8f3b017d2f6e980e7794bf6f807d58fe197fd8cbecf9ba2f73277fcae82470eeb0fcccd9a145b6f47f35f542f51cf1a109,0x348ed051e8bd1821db6a194032321ade8ac57f85d35a7ea5c5453f097db4625bac147d77803bdb3874c9d688f0fa93170dcabf830e725b4deda28bf9c693ab589d13c8209d41882ae380d0d735e908aec819a498777587864bbb62bf05b0ebdbac0344a5b5b2cabbfd2c4e9441350,0x311b527181a80773e3b2f219f4d51e37a423fd18d1686e17b01279b391ec8d371e24a39b999576fe68cd68dfc9bbb2b443839ed3cf3054a9c15666b281bc9dc1038184e88ca7698f99de0ddae608d96e6feba73993130f641b737a1936d5b073f35fd5c41900261f2eaebbf2237ff),
(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005371e13b,0x17cdea5ecb6e49a9759219589b3105912ec4153198a35e2a9059549e66a5dee6611de2057fccaaeeb217022f6096abace95962284ba4d6e45a0560bd038c191e13d28338e11af34bb012fa4a8e13683859cae7f0cb8ee4f6d0798757e3d4d5ab1551b138e78b3554e0af172635b63140b79e6,0xe746543c48ab5a4ad1bc5e176d7a7f30e94d21bd2c24be28ac456bce4aa5232f5d3aeac374b1d2fafa2d7ee38c013bf4b4bb24b8803cc9b1f710228cf7eac5cd7ec913c7887382b1757854ad51edd91e00b4adaeb65647628e77755c3e00960ab3aa5f51a6199dff0213525d6d6e92a3d370),
(0x1c609ee02a7684ba1fd9014b62710ff03708a367620b67a2299,0x0,0x0),
(0x158337310bf0ccea6138b03d37e690eaea9a37f494319f89a79d615,0x11ced16a3268683d272b342d4e4c364babc61381f2d7d188628862d,0x1255d8cc30ac2519a2869106746c64a2ae459995487f78eafc16fd2),
(0x200000000000000000000000000000000000000000000000000565895a3,0xabadc772e9c7947c5c1a2585bf093aeb0853653c3055a725d56813bc1d,0x13da95f00d8cd77202618cb695ab7d91d0281c1241692480d8b7511e5a1),
(0x9bf589efd43f8e594a8ede72974284647e22445eb749b24a5,0x0,0x0),
(0x1614569c7a8d54ad0101ba8aeaf6871e6ca12b4702738dfc2624d9,0x0,0x1e29ce6d82ac19dfea33534e73557afa05b0c84d1478cb231539c),
(0x163e0b6754809243430bf15ed7fdfcc4e924fcbb8fc4a63702914b1b117,0x0,0x1128745d5666e708d10569f23b4e080c9c4723322263914675b9e78ee93),
(0x2cd523d6710406081c43215e5da4dbfa7e822d71e2b58ca78cb89fbdf1ef3ad7,0x9d89d563d9f814f1b5333e0dbb3ed24dbf990a66564c87be37c6c471dba3135,0x2a13e4a783acd73c403ed8306574d55e55c5574544a0387c5d22ac4629542c73),
(0xbd880ec14f47427fc97acbd12f6232f7b4866770c94ddbb09b5a021349aa4cd9817,0x0,0x354266fa34d7c041c277d61a460aaff01f629caf674655de9f9f717ae21c8d3fb32),
(0xbec4e3428b1d3e3ca796a045863260970c15599f4e1e17730121b6cff2654f3388ddba7633,0x0,0x96e51e19b08a7f4c8babc5a4217ce5d40b0846b5134505323d5e543afe3cb6e106b77f61a9),
(0x23b1a9d298c4c07700eea2e72d27d09786abdc53da6aab9f9ea57413e4485286836f615a8cc90b1257,0x0,0xdbbb1ff88e85054520a68a6a6397b8bbbf3802418d3d69618009188c63608b3cd31f2541edcb19b0f),
(0x185f9e15751f41e882dbf3aed99e92f8a80eb4b82648ca44f8c0303956bedff42c77f9a1426737a30b4ab3,0x0,0xeabcc9479d365b856594f9fe5db608b3552b25f5c469e236bcae3d3187e2614e2edfbfd3ceaf38645b494),
(0x17de75e6528ace75d23405045e63849cf848a84aa1366b50b5ecd5597337c0654f102a8fdf19df29c69f3faa35e9,0x0,0xb1400ef82e6604712066d1efbddc0bbff383fe8a1becf5775276b468d418e329cd26bd5e2ca77c28c7a6e0e4182),
(0x2740d7e3c5be4587c2af8c402f39a916244f7cc2bb1e7e7853d182d1dd9c28af2e0f3fe7abee10fe4399cb1e875341,0x0,0x10d8d0fdc916bee3c2dfc5a80eac25c582e18d4c3f75e3d9642d038c02e04031f8129622beb1d12e772dc22fac4dd9),
(0x344dfe13ce1417a1c4ed9eb9dff55ce38418e709f1a9e36ce851bd5f001b6e8691b2501b4a1b41807fc1e0fad6dfc716323,0x26ece3c5ea8df61299bb8df6387ce11e9b334938acfaec8e7e2a6e552a26594fa9f705c80e3113d86460a944739594d303f,0x1781c860c7dc6da81396e1152a67e4ab63e7172b1b305db05058263046901dd138370d5ca294adaf915e7bcc22462d9ec30),
(0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055d8a4a5,0x1eb058ffe813af1861ec4f2a621d9bf46b689e29748de3417cc5710363be550c24bb383a0fd7ec690b4428f506eae00409e5047e,0x14c168f8d566137fda37072c45149cd5fb1359914510564dbc2e6a485b190b5518c3715f20289f1096d5cccc44432648db61e515),
(0x687e404e942e6560c2931f9279ad4c407140aa7bb49,0x0,0x0),
(0x1eb40a948bab5b372f013e9f1e4bc5e8f296adc2b0b3df62259806bc7a1,0x1a50b11461970e0714da5ceceead82a483b74659d8d10b7696f9205865,0x381543e51994e9daaf8f94056b9b7e7859a79a13093f62722b6876bf1b),
(0x20000000000000000000000000000000000000000000000000000000057a5a55d,0x12ebd945e4620606bcd9c9570742684e275ca883dade8a6b67340e0ed835a6cda,0xfb869edde8869ca5b30e7848f9b31cd84562d25e19f98b13c84ad981bdcbc767),
(0x67340895a03a1ca6c2883f982bae70a810b938f21b328981f,0x0,0x0),
(0x7fffffffffffffffffffffffffffff044b179861fce2038ebb0584ecb15,0x0,0x1a6bfdcbfae1df3bd9908aeac95a5af755bf53656c166e231c3d7c7555f),
(0x200000000000000000000000000000000000000000000000000057c6c201,0x12bbf16843514bc9d99e36e833321eb818ba365415ae75f339f117cd89c,0x15f2a3d566d190e395c8b414dff29859eea6812ab5e76680fcba248be2b6),
(0x3662d1fee0c61af5ece9c19d34c894498d061fa2ab08d49ebb,0x0,0x0),
(0x1c71c71c71c71c71c71c71c71c71d0c3bde8c5c57a1fb6e3e324fb1,0x19ecabcca6cf63f9896edcc877805c22feb587387d2e5d155af54f9,0x653a5aed889bcb7988a7f35bfb7edd2cbf97033423c0273d8a2e19),
(0x4000000000000000000000000000000000000000000000005851437f,0x1139a6795290b3df04be3da170b5d66826ab1ebb68c3181f64e2cc53,0x13f9712b53d0f02d8bc9e7c206f90d05a59db2fd515d47b4a7682399),
(0x36d5dbfe839459ca4f2ad1147acc0ff7228e2aca63c4264fe9,0x0,0x0),
(0x4000000000000000000000000000000000000000000000585b3b89,0x0,0x1e5deeec923d4ffb095b31d6b3b02fb3e4108f54198eaaa34c750),
(0x1d5cbe8b884396e10ac85e13e47504cb1eecf30193008ef6b,0x0,0x0),
(0x677ad4b0c588eef1a7e68609651be912b4c0b53e0c660bc328ca8f813,0x506d3ab498bc620d829196a6a48a61a63159f0d2b6f1ac6ceb6157ee2,0x1639c0ce606cfe338ec9f0b26a2e210c5ab3b672320ec1914fc3ff19d),
(0x574d12b4bcc5749bd8b339ad4605f23c0c28916305dc3c5e529fd3911ccac397f,0x44bf322be138228f497dc5e4a3d73c659bd2344350f110d5484804ff726f7a9f3,0xdfae1dda326ea6210af1098a579e8bf1829babae570bbdba5cfbdc73e2e82771),
(0x5cc1e3e00891cbe5963e6d481a66515fe00bbad55483f9c0ca866455844f3c07a9,0x607c463216fc3a8ab3b72dc01a0744f201779b3b038ce0212751f00e538cf24ac,0x52bd820eb8a186a23754c6d8c85919e715519b8f2cb7792ff1af4ee588e1ea89ae),
(0x2e60f1f00448e5f2cb1f36a40d3328afecbbe1f167993be6ad0dd85c4310c144b45,0x214612893176447a20d13662d4de2410408c7e0d521f6bff86c69586ee95cbcb8d8,0x2076e6d9c76d8d787cf703ca030782418c7b934a5483118227182198f5a521bfef8),
(0x1cfc973602ad8fb7bef38226883ff96df3967c8f5450058ebb74306ef38f9d411a45,0xa925dbcb7859930b55f7d96ce8816d55e797cedff556edb5420caa47be9589f59b8,0x790eeedbb005d566c2b4e96c90ca0c4549e82f803e707a3aa5cb5c8279740aa8de3),
(0x20000000000000000000000000000000000000000000000000000000000000000005880a2b1,0x1e29ee5c66bfcb7806a0a10440fe170f965b862cabf5ab6f39a4a0db94fd692f5b3a36e1a5f,0x13011c681734beaf1c0f3fb1446b0b7c513948f92eef24886a1dfba4fa55eb7af10d3e39949),
(0x548af2b5519c7745cf0d81d507daccea8479f6ebeb0f4dadf7,0x0,0x0),
(0x2000000000000000000000000000000000000000000000059cb1d27,0x1cf7de5012f63a3a428556c3e0543c957bc694e3ebe8e532ac722ce,0x1f4b655910f694ecbcd25203a43c20f2ee184e43ca6872b0135df08),
(0x1573be9a2b9d9be9975fcc55f19bc6bdad0c8bc14b42c921,0x0,0x0),
(0xdbc12902a544812f4942316e30c0598fb7d0db551b1f3e113db2c90bb0b,0x4b896934774d0d490867a3fcc11c6e76af36f070c6d3324201ae7f2ffd0,0x8cc1b7d21074cc036e9a49b40aacc1b3c446b971556347684142b7c4573),
(0x800000000000000000000000000000000000000000000000000000000005c0b937d,0x6cc41e9c89111ea0a99ef885b522ca9865ebbaf9f888c3d96796598e9f1bb0f9567,0x29118e6e37bcf3067bb7f83472e7d5b75d14053dc3824f1dbd1e2802b962617bd54),
(0x780780780780780780780780764ca7138852d83db2c0ee61d1,0x0,0x0),
(0x9d89d89d89d89d89d89d89d89e2bb3fccf3d23bf78238417b69,0x0,0x97c495cb96c0fb7c67abff62b30b06a74f8f90a1577450337f5),
(0x800000000000000000000000000000000000000000005ccfdf03,0x7e51893a1e8b77f8d7f04934100d554ad4b247d3e62a9c6e7791,0x76591f069582dfc738a191a783861bb85b38b1533994552f9fcc),
(0x857086a68c0cf1389c0aa68cc64c1dc7eb9ff112b,0x0,0x0),
(0x174dbef40cb94a379c90911d0b0e2a87c8b0678a7141f9ad5f33,0x24d9df48fbda206dd7f1bf90fd49b02a0223697e4e9333b1c9b,0x3405a7aefc40b12a8a1637081fe0b27abc35ba24cc3c5d01900),
(0x2b7f1eb6f1082703d8700ac658767e7f8afe6574a09f93016d6f5ae7f01,0x0,0x23d0fc73eb83a6f36d15e70b00e70b5ef8310e059b8d2c51112664b014f),
(0x29e29f4c4cecabebfb25ebd085d0a8f9b461c488f1b5f402faafd8d0d653a5a6d3,0x1f829ec106bcf9ff5346107f43960c97081259dafec21cbb5ad10ef37f3faaa953,0x1be189fd1728ca53a2ac174c78d14682e87a8e1aa336b666d7c86dde2c7aab4a48),
(0x2e8ba2e8ba2e8ba2e8ba2e8ba2e8ba2e8ba2dcb0ffb7c2927332fed301c44ae33b0c88ff79,0x0,0x24e554056f40f3b32be68048e4989b34da7c48bb7863c4c451975def270f4c5d3cb7639058),
(0x5d1745d1745d1745d1745d1745d1745d1745cc71cc6a90289a715876aee71f1b5e90240bef,0x10bd38171180f64a64f156955e80677d89c7263942d476b57e0be4beff6b6f87c3e887bdb5,0x3689bdf36926f4f00206aa2c3263f49a8ddca9ce5764e122fa92c2dcb1d7d0d5f3b4e9d583),
(0x40000000000000000000000000000000000000000000000000000000000000000005c84feff,0x2ceb361c5b3a8fa46b5b7ec0692d33554371134c3980895215b02155ff0f43e9ab553691e8f,0x894123fc7e8b2cbd26f1bd42ecd89a8ebc6cf1fcf43ec6bb76f195afca4bf4241e1a4ffacb),
(0x21a84433a09451076dbd16b91e2805a9fff4cf2ef0f0c4dae63,0x0,0x0),
(0x10d42219d04a2883b6de8b5c8e989ca7c2bbbad6b727f0eef987,0x1042741c05ad830826c0f51adeb2dc4161ce21063de6f02a8a17,0xb5e0c451750076e619fbfa90f1c64cc3c9246c13369b7ce4954),
(0x1f03cbc1d7236edc64eb152cab8eb42dc284d173eda46754e7e4d00d6913786b2985,0x6f2f3a49e42aa9ffcbf6488bd8504c4d735c18903049e8658dcfe7bc0e234dafadf,0x191677f552e8b80d3189864d502a2653a1a4dc75a2463cbbc19496ae37383c5db712),
(0x9e5e31fcd9ba3da4008f212f0841bca768afc6d4f824597a91e8b5fd9f22d2a78ed80955,0x245dedd4cc135dbc827f6715ba41276fc314d1f924880e9b74193a905fdbb8034ff7abd5,0x4b3bd9f36a6067456e03a0cedda60b703b5404535e80e1106345daa7fe46c729a0b91c20),
(0x58e5da75ba08b68f08119811c475b50dd5d06852609ff24d76f35e29a46a62e6c4a0a4eb7548d,0x341d8832cc0f09e8ee8deab0e296943c19915b7a90e29c3ad62337e6b0e637aad4cb2618fdc1e,0x18f1d70848113015ba4e8f2c084f45bd69d917ea8cde9bcceb0d62a1dbb34fa4ec875667d32f2),
(0x298ea331ebda63149ba4cf4b23ae73c34b247e72d38283875ffa6971c80131e9f12133fdb4544f051617,0x0,0x9a2d74124cc1c0fa5ac4c294fd7e72b5ce3521c91f7f81329ffafdddb332408cede949b6e0f2a1bd967),
(0x1f1cfc0f15d0cb5d8dcebc2e81c679715b3605e35170b6ac3a8071e2257ad8981286f7d60980860762a69efbec5f4fd,0x0,0x16a394891c48f9a829f8d5ea94fd7c07b515871357f9e4bf67109c9827c8fe9ab5459da64d75fa6404d1a49f3860c10),
(0x16111f43847305c17aed364702198637c9b1befcb444f09597851c3b359988211ee56a081201de1099630dd288bda4bcff82d9,0x0,0xd3c8f241f5323f15fe7388bb1c2c4edf08cc251b87d95b11b858c194d4c81747d274eb18bf6cd268355a70e5847ae465bd94e),
(0x6629ec16443ece76318c25a5ca7b77edbd2b49c43fa0bab7cfffd525d941bbf91c6549e99ce68e3d3bf4ca6bd70a0f5d0d9bc95bdd9,0x19dcb112886749051716b2bde7e93369e802c0ceaecbca47f022803c7156e7383962dd9a2a5d7cfc4d466aaa9e5201d0e09bfc96590,0x3e23c8deb94bd14e67ad2ac98756789d075bd5e40c1e1c5248e7f11f8d9a84e41f8d28d3795e62e9727ba7a65467bc13c680f9c0127),
(0x5bd5ea0ed213e84e0debe6b2cf85ef017f345ce10f7450d4c83e081b100f661a38231ae4de9d735a2bd4b6ceff2c104472c3bed362bbb1f4f,0x3aaab7c5723c0a03d29801cd9b0d48b6533722ffaa341abb390ea57fbb0668143b995e8a69273f3b8af545cd9f82249e43d8cc3e792a012f3,0x9e3aa546c00b8bc34a537413fff3af27f766f9d9dca3fcaac84a5d0ad498bbbe47f2168efb9187ce323c7191b8508f6b513aaa099db5e5d6),
(0xb7abd41da427d09c1bd7cd659f0bde02fe68b9c21ee8a1a9907c1036584504be899ff6348e7c35f438a9fd42d6d58db24e4561c2df9fdb95b,0x73f35ee4cdcb0a95405fb3dda7e11340e4d43e5ed3aa3d124623b7ac982efd4dbb8df591c6c0b3bc3044490d6710fc0b90ad6664a1053f585,0x92ac8a8e875cd72830c1070d71e94bd5441063506935ff1bba5a1b8ceb50b8b2a67214ac309729f0d3f1e9d7cb87ee7b9aca4bd414d1d17ee),
(0x2c0245faabac91b81d9c5ecd0ac22d0dade30a0d4b1dabb743d877f6f37d5251cb926ab65779e92f69cc8bd0b7e7fc0002affafdbbf749af9265d7,0x19ed5f73040ebc50052f338710e7a23a3e6506134237453e47a0b92793ae8592fbccd9f169fddaf4befc8fb2b3c261eee4e6490331f71a7f0233ef,0x9eb2cc045385348cc4fdd030f6a53df3d1a31fe19f0850f73a6704b5f2a307cb4aa39f61bd8fb08cd683d33d1d1b4cfef82619942754ce45f8506),
(0x10cb66a619a06d9f4eb3679a78cc4521426760786e74fe6593a06e54bcdb29109dfb2cf687f31f30307ca944e19dca3fd63f4f9673db71db1d3fd2e23e4c1499,0x68db4b48782b5b502771d8026710313686bac5b94e41d1ef5a01d85d50a8c333381c8dcee4bef6bb200dbd585c8f59b6961cb59e098913f814fa68a8bbb52e8,0x1043f5e0d3b213e4cc8b329c315ef462c1f264a6b23300b92cfc036c3dc1871f7f819f4188ec0e6e00487f057a92271b3c611eecec41870f1e004005321537b4),
(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c118333,0x110011f613318beae069fa5f199af7e64c634e724aaf8458b159356cc516373a41538fc1486e0bd1c7d62e14d22d530179ce59c35b41c0eef630eb64336e7b4550e5a64ccce0,0x4ee97554b91bfcde1d11b930a8ee347fe39f17402459c6590bd703f464a3d98c244872f7bfe5841ff3f13e765e0ab46b674ba4d8fbdc82df5879f3c1eb4a473d15145a9980ed),
(0x4a19f31254fd6f38009684b5bd4f6ee821d1c0faad1a70f,0x0,0x0),
(0x400000000000000000000000000000000000000000005e1c44c3,0x1cf8399ab03cc532d5bce8d5c8a0dfa3fc776074ca138c1413e1,0xcc8d83da71667a55ab834e7a73e32cad686db67aa0880815376),
(0x23ef74c9fa9951f38b0552354449d9e6c17ec5c37665974f1,0x0,0x0),
(0x49c2da0ca6500171992ade764cc8e74eece494dd94ca23ab5c4aaa7,0x0,0x4999a1d6d43509f652da415998c1c420c5fb4581879438ea9b561eb),
(0xe6069171e30cce01899d9d41f19618fd7fd4286b10daec20df54edd33f1cf,0x0,0x409ce018944c6a709a6babff337502ccaa8dc0d4b5495d04b8575ff636fdd),
(0x2b213b455a9266a049cd8d7c5d4c24bca986f04fb80fd67d0de167b7dda2c1,0x0,0x19ebad123bf8cea3fbc34d6565358eaf224daadd7d879e441316716c7fde05),
(0x400000000000000000000000000000000000000000000000000000000005e06d63d,0x2ba51f90c28c11c000667aa0f2eafa9722eb8db5671e845f2c65208be5cc38bc69b,0x1829745de17837c30dd6b2d26b5ee26fb4380e7bed93057b0ac3413bd07c647cbd7),
(0x55684d8ec4690f5e0f20965d5d80395e7741e63484bc7,0x0,0x0),
(0xc572580d687559230ea6ca14c66b9b50b8c3f7f8b0c2a46dc5f,0x5eed4b9c28a7bdf3e0e53434b8311e4169062a818e878f1a689,0xab75ccc7c882c769b9eb44cb07695a43945728b05e85c1289e9),
(0x800000000000000000000000000000000000000000000000005f27ad35,0x20296e99c1891d94a4bfd9716529d34a4469a82ba454ea72ad35cdb461,0x3dbf121dad141ea706e64d638d9700f22a69e4162be8cfc3f94af71edb),
(0x70fea3a993ac0d3deaeb67e8ce421030489f59248b05cd87b9,0x0,0x0),
(0x10289524e8f816a8f8bcfe5500a16504206015c37dcb33a3e524039a83,0x0,0x1bfff3ccef44e07f21f1707612f7770ea8c98b18f7efef9a59528d646),
(0x4b7da0a2114417fb544a5c5da52a4472d20e1d152cae867e0e87e53ba51c01f5b12b5,0x41f5fa42af3db236548be329e5384ea94245c43c598e9d926ef264566473672d8ef04,0x22038d23cb8307e40f6ad62a1e5ac688fcf68a3cbbb6ccc5bfc3ef43c9e73c420d226),
(0x713c70f319e623f8fe6f8a8c77bf66ac3b0feebb09a909da5a25b79c35d959eb8db2da7,0x239d8555099448d72500a0a3511633f57753e38f1741458b2f46cafe998a2f571f489aa,0x480e79e94a954f864e95da106b7520cdf5138014aae766766e5ea3e89e0d61793f0c71f),
(0x40f451437f8a3c8093ed7a0db210c4607197542f8f6618a8ab341b0a7ef99e3a9df7848d8a4d,0x2ec15bebfa5c411c25fd636939d81c7f2554a92c4670dd060e400f5db889abe4dec8d7b51d5e,0xb4dc0db612833039c5acfa42967083d7b1e0511ea5e9edc4b8b1f50b4558dd6719432bbdda6),
(0x7225ea743498ec097c163fb323ea07beb576cea5b1b0d81d52cda0041d383cb3e5bc62170a2b94a0d,0x3ecb60efef3c59a30c9189f172d862e59931ca75f67ffe415addd36e6c1814406c90abd430d3d5221,0x69be6023c06934952181392e0c5485ffce47ce2f3323422f8473143b039a308170b695f6fe55a3dd5),
(0x297ec9e32fa8222e21484a7515a2e78baa43094373e9688a4bc8d9aff521b28abe4c49ebd338a2246bee6e19,0x1f9aec13e871ee0eaab68a0de62caf0b303a3737a53f5f8c1d2fc5efda8405c7ac909101f6f61c9a808928c1,0x26c143be1af4eb3c47d278629837b158cce47ad53ae9b4495b155aecbc518ce0160f3c0c9b85f9b51eba57df),
(0xeed59fc0dbbed0a34426cde8e8df02415966048de5da8522860e7d0aee9ce1c49af89bb9e8f78848b437e0b035aafc2cd1,0x7cbfa2f165d5ea70b0fcace4f000ebdb7b9260d635252a25ace6db0a914ecfbb497f18d823057050ffb1e6cbf65450db0,0xe2e2dd767689ff54c20c12064483ac9c50db124fbeba920e400c512f8b97f83f5024c3ca09fcdb0c746ed7dcb9dc183286),
(0x17269a78c4ed7d10751e1b15e6873bfc6e346e483ff89ba649ef4ed60b1bc7df9dd9db81c94c24c0bf97773af7364bf6901c4580aab5,0xf45c69ab4bd10e24406d2495510880d9b6b70dcda834cda547b3885b6534b7f5bbf8559a1be75520110808b47895f51efc6fb6bd4c1,0x108e1557de6b76de0c53bc8f74ce28f885e626ad03d11864883f278a1910f99ea4c403dc54cc999a417d30093ddd7e2e124f85760e68),
(0x3cbe80c665b457fceda5e0f7af6764f7c392a5b9a35786f09e3f9aa2db7cb2b2612697b564b1cc44541b27e5758e225219131a26d3c7146b6465,0x1ccaa897978c4cc3ab9df20700b418ca1682ca54d4fefe290a2ab0d0b84fb77fdeacfbedd9a54eae4c09ba8b59ee8dc46de7d852e9fe5a3dfd5c,0x1338c841b023a63fb7f06d7f1f4eadba5f9d90cdf5c70836e3784fd8acd06cf35e045155286c0e590ab6a4fb6149e21552dd6efe65fa048b30ae),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005eb6dbcd,0x29db2a9b21a02f5553cc0ec0f3c6dee8ba969eeb8c1d6c8023cc1855953ac40c9e27f56b4e1c8d9f52601db9030874c00fa25d406fc4bf0a833c25f81,0x14de4fd2473027e9997755cdca908d22387482ede7e2068ff77edb95058572041a4e29c6d28fd71fa4e50481bf3b4e5629e94c3958b690c7921512871),
(0xcc6c4d75fcfb0f738f4e6930b524d775c5d4703f16bca0a2b7,0x0,0x0),
(0x246101ae1934e859b2a58b6dd18f94b6b7426f7ba4e08510cdcec0e9b7f,0x0,0xd14503af465088e1ccbe1f953782c80f7a83bdd85655b8098c168d0dd1),
(0x3bfa2ed5186eca5262180e2fbe4fc82cd18d91176bbbb4e29923a55efab7f1,0x0,0x214559ab664e5bbe4b9f99ad1ce37e1dec1adb6fa014181b127f8ef8b2e99f),
(0x1a3d747d3ab078840aea8634e342e7912e24038a030e413504d283e7cbd2449,0x0,0x161e10271d49b7dc5fe60f46ae97850c266d6c1bc084cc98a0614a5a375da40),
(0x28e5c88f2e790bd5cd03872c6e3546eb79ca5cf8bccbc42e33dc711444765b507,0x0,0x72b12bf1331a58c2f7420bc3461134d3dbc2f97f0efe3f840d7185b295cc72ed),
(0xbbbb4d90e685d908a7336ad33ddf048bd44f09f38b9a9bda18e4dd1a13c9f14eb6d9d,0x0,0x72561f4a4ae16dd5d0b98f48970b9c4ffae46542a05d9c6feac74d2595a9de048d270),
(0x100000000000000000000000000000000000000000000000000000000000000000000000005fb54893,0xc8b94d7dadd7434e50852b63b122c73d057d194b186e1720777e5ff1cf92eee7a76dadd3e7c976fc8,0x4c091a5944a4561a7d1aec5e1dc9d6f113c0edc7637a6f815b8142eed6f271a00903b3d624c28a573),
(0x61f86e8071fe520a44cc2ecec2011075e8152a41b05b3d,0x0,0x0),
(0x9631eaeef962b0a84289f7b09c310650def983fec4ac9e3954901,0x4bf136c852d51e0645de8e0790718728a4e70a41f77a77bbd96c1,0x89a319b5775c0bde014a39aa1d557c8bb79efbc9407ae3be912d6),
(0x3f140e3e68fe25c17c2e1d33e671ce72afbc615c0e22e4a779d52c7616bbf1,0x228eb00ec6704dba2b5332889df17230321cd9223fdab13418dca4092b5a8c,0x27d05afe560c27dd9292c020cc383fd790a7e331c1e74ae4d063c628a9b3c3),
(0x11b6aa9bfdff584d58af8ccb1c8dcc4445ec57f9512f7a544b499d6710fd0cf142310927,0x0,0x3033317f3d63b423e7e663f226a88a144a8eb48f07871281d6a4aecb90e722dd16cfd3c),
(0xc14262f0e5c3ccdf709d5db4f0e20a5201ac63e36b4f33dd89a98970b89a283158290eab51de69,0x0,0x68e9295b3a910f3bcab932dc84361b7dd5f739500c1041e59dd59a60db616b3ee3bb0b0887dac3),
(0x5a552253226ff8a62a548976575bcb39df3e8942990707ae94437e1245b8d833f4b843908952692c5ded50b4ad013,0x4a8980ea3f65a711f4f3b91ccca464430adfb8cd8a8e03a730648350f587b0ca2152f9c770072fddb30f38f9f3079,0x356c6eb675838e74a8ff8e4ddb63b61a959682ea4e3238b3d6994d232e6fd448b60bd1432032ad62114fbcf8df07d),
(0x19ed802ae3230c0ce3dcd3e3882e5e2f869fc1c9f07dd36a8a3370ea3149a761aa1878cd919f122e99019e19b0a02588ee3f9,0x181a1111117ccd8239b4d4e8c55b6ab67bfda9435a9edb2aa9d46cc40b7a57f350481ecc8cdfcf7cab1555065e4a4b9ee0194,0xc6c556984df0e1699c22acfdb45a42eaaabe7d05e9be377db9de7f691ad7bd9b18d4fa3bacdfdeee534663de9979fece2ea3),
(0x19ed802ae3230c0ce3dcd3e3882e5e2f869fc1c9f07dd36a8a352d6e95e515a3975c44d1ac6b9d56a6c0da34e64575b001753d,0x14c03d84ed3979e38609b6168da9fc25a2832d1572867c57879e2eae137d9fed0ea2bf90ee51cec96fa1903df9299acaf80342,0xd26ccb9f6f6b1dd44fe2e0d1cc21ad1006b76c8e7c2f30646897964325f94c7e1259bc2c4d0b99e210c1beb4cd935b9a338e4),
(0x1de4541771c553d08c638338fdec950e02d106c6f486d051803eae34b6314bdfc22cf94a58b23eb22ae0f049aba891e9002168de11,0x1c1bc4dc328c3312b4ddea33edfa2de452ff53c2c5c7cd06a225a1dc2addf91da054a2b3e02c5db12f6e30a7b8e87c3741edec5e2a,0x84537ac371fd6a56bee87f1bd9124ab3ee2a1f6982f87d6b2c24fec791057cfa1582e8d0be6b30b942c7df95a0befc63299161434),
(0x3b45e13efcf8e8526860d313e2823f0fe855bb10429fd2d39bec49fd4c1214faae0c679c4e93aa63ec26241244bedf8771c1121d230bf,0x37dc25e8f203b1bb34d430fdcb7fbc934fb937243b04679437f4050c038407db2fbcf97162abb43cb08c8f05b12974c5bd017ffa39a59,0x1fa9c9ed7d05c634ba87b09fd2c730f745cc4772cc49b92a177f4e8951d17bacb68ded3a27cab9ba6fea1b7dc0a012aba1af26ad9b4a2),
(0x34186af85c56c4306dbd19847a14796cfb3359694a8e784bfc0aad057d3d5ab275f189393754bb0cf3c65ddbdbb3923047cd8616cca936d,0x2536bb4627af406da9490476cc2121e42e27e6342e2c673a9e25f5def62e3be0bb1a9a4e9d57853e439658c59dcc09ee86ce3add502d11a,0x192116c79682c8460325eddf04b2f5be567d5fd533ec853dda3b20813facc1af771aa6b5c3d103acbbfeca0d5e7fbfb2e2ee0f3a4cf9f61),
(0x5d36f0e704b9006ae75b2b789ab042849039912bf5f78c1f75aada36afa301f31fc68e88bdb8e36d32bd305f0d4f4e956d2a645d532f7ee125,0x0,0x31c9ed2225917865b01f057d9869e98ae177c4bb68c149857c31b767816fcafb6cddc6810e868f6c1dfb9f9effaf2a2e38b7acc10a398fbe07),
(0xfa51e90c8297ca69193e184bc3637b84b924e632ccb67946de03f1792bb575b2e49dae1481c7fadc64db8f53e61a44045e858db510cba66c46425186ed4166b,0xe552a99d0632b7410a4faf9fb2a0183e059da6b426532644711f8f924af8eccc28f6c00d13047de407c8604d0f0a49e093de4d6396b7238d93a1317e9d8fc43,0xecbfc457736fc834fa55ef53a8a0ec6d2ced4f94c5a039b3eff86110d7d42ffe980a39e285d9e10520963dcf7abe6b4c6852717d8d6d24e7c849f618cf5f8cd),
(0x1524da112aaf007f7ee96318ae190caa562eb16d3ab755ef7a0bc57ff460d8bfa211f0876ee9029eccc9b39160dcc6cad940be9bf5a6fe7a5f01d1f11b5c271e443480d014de41209,0x54c755e5490add8961373b97c7a9522e6bcbf2b3dae2687803c47757531047a8ec82834866b61c02c43a23673ad8a3546b1f3bc9484a60b677348867f573c9e05857fbf7aec54006,0x659eac17f29fddf380ccaf23ed57c6b37ac7d80dda49d1d52c81d246b8494e07354f8bfcb0bbd70755cf95d1954aa7bf190a294c31c175dbdeb32059ed1affa1631a314903152cd),
(0x3222610eb434f22e4deb61f784cd6507e258b6b1fe38b4c2d261e94a6471a1ee614889512162c43211f6741c6789a07f51c32e6532e3a78a1119122661c5723caf052c1b38595e1b64b,0x0,0xd0fc8caacc2b1e35e6fdc4ca591a4457d41d37305c093ad54435921b21a84c7312dbfd0a5db83aeb00bd56d0e6c2ec43acdd04efa7d5aecbe33dd53c1828894544ea1a8408b72e9744),
(0x1fbc915a5e2ad7ab5ccd438d30ea8f4d3a7c4b48f2e6023937615f1e77d3e0bb60194085288342abca56f790b77a5d2d78ae66a1cadfbadbe8be768f4dfe613a19196456287bc8ac352c783be5,0x0,0x75bf7da11076538fbb93dc13b7a6dd1de6b35090955bcde7cbfcae99eb7e4c3296c5d6197c4239a5cef0479a89247d266b5ae3de865ed73b4853946b78130d974902fff1976efa78f38ad11fe),
(0xeb4ac3b865e3f582035a84979084c64823853bc4cb4653e38abc4dfde946a59a90e7e087d8be99a8312c800c5f00e2078beb1d0c5b259d7ccb38c0bc33240b8105094111aee66fc7fda41dd2928fad1e09,0x0,0x4e02c97ba2524e971c783db623b3a022ead7ca3e61c5eb5f0545cd048435c1e2bd36956077d4bc6987ab0b10a0d2ead5472718f4dc382808436fdb6c66877894301ecd5e2f8a0a2bf0827364c0e0efd0ee),
(0x169a8b3e7bdd8ee0128702683ad970c042b60cccf5bbc77f52e80ddf8f423a52370cb5027f93d2bcbc77b24d790b97b08b7855aaa649397294c3d37d0c43e1677aa3200db5ba54fca81995009c12d22c7242f98c0d,0x0,0x69c17f647712cebb991273981f9133797905f73b36e2c15e13cb95ef881f07c5e9f07a4a7ea5c20bcb91141473c31e7b590eb54e1b6d84aae9aa21cad7e49ca70b10c5a0791dbfc7ff6bfe253590a87ad68166838),
(0x26f039dea360ab1fffea93258d60933b32eb9c0d13507aaa55d1bfe61dc91677a0d4e3d14dc5a60720aa3218371753688f8e2c73b3624748bf9476ff3f8f8f650001056c93fcffa74558189ad8c8cada77aa0ef95ec3,0x0,0xc2aa98e4f0ff68686d113656b0a6c372a0602b098a36f88c50a7d7680a6149e1f8ea83ac48c0932581929315bee4c986417492bc7848a7a00ee7e1d41ffa47a074c2e032cac4e91f42c3947010a5bd9fecdbc289a69),
(0x719895b5c7374865d3e647a24ab75e05791b0cfbac53a919f42ad5f9d207354858b9428389d6c1249f4f5472553c113810c8fe461596a5966f9c8a72509f953a0ff40599b3b4f0bcc9b99995cc9c2de497afba51f95bd352428b,0x6746ffdb3ee2148eb03b25a5ca3a2739209f5aef88b0568c904fddb935308593d71b9d3dcbf981fd58333b88310d5d1254aaa1f79274719488f0b286764edbbd4a4b17fadc57656ea7bd432157e2c7f13f7f422c82b25086e41b,0x6d2bfe69e3f00ccef3aa5ff704d158fe369e3e67b0a5da2c66fa86fd889dd185eaba94e5a5cde0dc1c926f2caf036c6787eb9b2891678b4bc74d25ab851e3c79ded25cd39e38b8914841d94132cb723ec17651c84a8152e84a4b),
(0x68f1764e6e8a926212423d2d6e06665c0e617d7e80b349b87a1192ad4a87a8b955f725f284d6e56e552cc9839fc3095602beaa5ec60e2fc3cb438483781243314be016af8a92344716391acd2c5e7cddadafcfb10531c7b511b287f,0x10b08e1d410fb445fd63f9928a02b9091cc7f5a5be1795fcc864db218c72f2ddbc54fb0ac3be11c2f647da3f12b3d8359a5ecbc903e6a9739ddf8fbb07e0ff64509043ffb97fe4047d0f337ab8abdb9362d3645f2fb82d0d47efd62,0x4edb48733e4b53a107e5e41d77e17ece69b041c3bac8a370a58143afa4cf7e4e8894d559f50ca3f355920a3fd1f7ac9bccb9edefe0f5d905a4932cb6a3daf689eaff33e343c25919ab922338169afd8c3193c35c768bbe04d607e36),
(0xea42893c026799d5a58c16ba4a2b8f3c1c26057783e0b75f2994fc308e6fa5557f728b98462207f3f367d2f0ae8008214f491515ffb086ab0608a777b73240aa411223ad553036b615ce292a73db977e3723a1e9d78a76d019739014b737,0xc137053859be2f79760dfd07fa47caae34b9f02f33992ca28aa796c7d4d9ada0f43b618792d7d37be8d45893ae4cdb2ccabb9f1cdea96e0cf7bbbe67db97dce18b011bd9e18861661f77b4f5fc424db1f84e21a7e1aef46020da56719851,0x9c8defcbcd0ab4801d1a662cf124cb2d9c2bbf2f1d1148568b577a1e0b2f7ece8baef02d90356a245ec6ac2597c5210ab65eb564ce92a5ff364e866de85772d11a8f46a9c869bd54902fe5a407e93fd10f4cb4b0eec7084b87c05dcd0e0b),
(0x83c56d31c15a46882d1eccc8c9b88091cfd563133a2e67258763cddb501ecd0017b06e85a773247938ea66a7622804e7dadeec45164d969d37f49c684372ed31d5c7b2dda592094d517150df58353c57bbd62e9b32526443d62079bfd48a3,0x7e99a96bf8c42810ba7b222f740fde5c9e7aa651a9028449ac42ea3360721f5f6ac79a56a6773ac486cf02f4871fb6f1e9d991dae62bef228d78d93ee9d71101f10eda29070f70def7eddbf3e3fff412a01e9a33bd78fa68fc7d4fe8a98a5,0x6f7b6d5a69c61cb8d911a8fb74f0a50a0afd86a6e68be7569a3b92b9fae7f0f3fa9e52d2c0d8bfcbcce04d8882589526cffd127bc657a694b6ce8085d7278562c3cd347fe9500c7ce2cf188345e2e31f3e4710014f80699a30251366d42ef),
(0x17039d202e9afa4d8c915f18196b1f4477626ebbbdab56b7c7f368560bb04121c2232a6d8bccd620c3f6c049bfdea94b5a9b3b45d8978f1fade3b17ddcdb23b9af06ca7f273e8eb7dc67ee2f1259abefc730578f6e382e5772f00e094e579560e1,0x1042308257df7a85d42be357bf916e8ea3dba4e93b27378aacbef3d629bb8167c9512033de0e4bf54810e9f68dbf828fc0f24f7dd44e41d59e472fcb506dfc09de3ea788cdb41a4d41378482aa55e422f2548bee446a2afd9bec91a04fa12a01c9,0x5945be43390978c544c42023fa9a7f6f699ddbd9652924a658a35bc1e21d7dc14b1d7bda1355df25b49ac821527c2158417636f874c2c99dde62499b8b655d56753857e813ab9fc6e2f968b0f8d18fb128e20d5d4856c4310a8e00b51bde6192a),
(0xfd27c06200a8c1550a3f1609179a57f1213ac211265cb9e597757bb28092cc735782d2b501cd33686b9a432b3e91463cce44f06551803fb37e45c506defbaeb849f2defc4c3962d86c60fd6250582dc204e7132ae58b21bdfa003157c279faa73f,0x50cf41c560cdcf7c3a3075d8bb2cc75033d0f3e9ce5a547dd2cdb088fd87a8c537a2d40fb5e9a4fb3663d600befa383bfba6fc8b51f0fe5548eb67cbdc9a8f6cfe24b1e42e692b18908b34ab0bc69b1e59b9612bbcd0dc21af6feb3853dea67014,0x89579f1d8fe7387c81d40f767f7b799833f442a08de1c666332d1dce0c5d3d972ba7c7b15d71eea8108373b767b03f9977642a9b5770ccb6ccdf5c3e29975fcd45093c791a471f4cc57970845beb6030fe746897e84865bc5cd8ce4ea54956521b),
(0x108d1f4a669117320edc82992e3390cd46ce6f5417fca48085ebdc37d19432ea4887332cb6b0ea95d34324a23a8e7c663bcf3d8abaab163236d0745a94e75bccf0fbd05b6f047c42598d5c925adf2783b2c2ed47fa38a24c7bc93b8d92055d934f33049d5cff787779,0x881b1edf5983c3cd0f6405405634a65897a5a3956d5e2ee68d9104ec5b3210d2bbddcf27d95593efa15a0050cc757e7f419d5c715b3b57d4a5e242d61e3c6d68fe7fc6e15cd679f18274216ac285adda45b77fd4e3266568f13806723d0971efec8adbdb8ccc9eb85,0x49baad5f2fd0453cdbabb93fabdf4889b6d45e5f7a2ebb7e8b1ee3f9659619f3814be13a695faa94c74a0ccc710b5c6eeb40395f0912307014631e4416d7d5383318ec52b71b171a6cae6213f5c2f17342c52b1c3b2ffb95ef1aaa3c8ff332131021bcc6134a48a8b),
(0x1e94bed0778213db7d756d4d065d468b47d36bb26051cbf17770c9e3223ad212e001cd8d9d8ce16ed3570eafbe3143d8e481e8b5537d22b916b954265167d274209868fe8ba44d048d5e2c24e2c250a0450081c0ef1695ae47610e6f0326fb0064f3fb03996c0dc597e9,0xf1693cd0edfa24bfed38500e976ac751308a7e4a9df2801cf2491cbcb39526f1531b9a36cf518fdcb56ecd156443c848b69820515f0bbf5c89ef5ed1ed6859d36413d2a16950c092b55da10f01f1a9e455431bf14af6ff2b5799543a9dd0df77a68bff1b71bbdeb56ac,0x12170d72634345e431a92be59abdff89d8a95b03509805270f941637c186bcc24f00a8386402ddd02094e8fe64d74fe63fa7c952e77b7518e72566aa9b98efa14cdeee99cd9384b5760c08f982e8585fa0ffb06de4bab0bc12ad708c893c349ff997f4c54a13260db342),
(0x5bbe3c7166863b92786047e71317d3a1d77a431720f563d466525da966b07638a00568a8d8a6a44c7a052c0f3a93cb8aad85ba1ffb507bb815d20dc91a3a17f1db134c3e779bbe454b334fa10d00c282eded70cd6ec37c28fbcadd714b38bf0fc185da1d700139f46f2b,0x0,0x3714256964f88b3de1a45eb549826ec02a17ace6a14ac5592d660000659c21aad4557bbb918e83f1c761af59905c2f2d69dacde4cbecfe2d34542d00c38a06c1dfc1d9108bdca1b8a6d8acf003dbbd04afc8944d9c4ec91b28c1345e0b9cc9240c24c9b3f152ba70f889),
(0x1e8d95d0d0ed6e09cec10a3b916b53dba890e1ebae16cdf81b9cc71930985deca49fd689ec2e0ec8d284e61f1d54ef99078c3baa9def39455c414fbcda18f17fa2c884bacaa3bc7f5b89f80c873dbbde685981e950135e8e17b14edf15617b13894419fc4598694198d973cdd43a08aefd1,0x13489aac86022204eb557ba0d4dc2b8193e62a7aad1bfaa0db88ee7fff219083b5871fd6f178c39a6a768d1f6a47853fe2ff2e1ff102b7969ed3465aca2fa274e1381ffcab72ba08769159119c5fb7309630b2c9778f39ed6b4f820d5d2aea1c11de1641221c45abf7efca5d940b1c1a3aa,0xbac89980af15054234473bbabc6464924a3a7bd3ee9df0a32f67398e95b278a95d3c47a6ecdbfbb01e505eff4d4e1dcaefb4c673fdc4281870a2e5aa6c322000faf9cb0bc2639e2c7cd3a02fd4b2fd03cbb198f5b050a8c9418fb063f31bd8dcdd565d6e991e02d24c075430f42f955032),
(0x8ef7d41d4241595287198e7e47f2a809cfbcf2e9eba62da649066403b1b7ee999a5b4bd08e62ab12d69b4c0fe9b23fc6dae1ec09a9f81fee6429f995fcfa96c59bb82ffd02c2a0c4b721116ca0a3f804484ed67eeb05f50bc8516a2dc1666627960658fed0f182c1f1c5c2db62944db41c5e159ebd361,0x5ca351bfbdbfdd7d2570c80754f914c759abc0c5f507c9357d7ccdffb5ffd9bae602a76014891e1eb7f13293922b728afaf2709ccd8cf571b61fce52364d0d8b270fc5acbd9dca45f2356fdaa00b75ebc2afd10952dd61c41eb2d1360f7d0cb0e0d9b57207ae812ccde10d94dd321e8a0cfe2d4524777,0x388e969ec5ed550d9d46fd353dfab77c1ec1c867897f48752c0ae3235e425ea473be0390a1687ad7839a4cd538f21120f6bca600b0e277a85e10e99542f38914216ec9d745d23258fde204324e051de644895bd199f9a802e4f755394e3a4af6941d8948d76b4171ed79a9d3cefded8d6095401d94fac),
(0x58924eb8f0e82583b5bdcfe1cf877d413b0ae5ee2cd40d7ac609c18159566a331ad4f002d83870c3a0ca27612506b6e115fc305a807547d8c19bd7e145fdce842399575a378b4ba84eb03e594f6ce584681c4e542b5b75b4fe8b9cd1ca69d33e673b3bf3772a0b4827cf195a2070f704f952311ab2d6828e220235b9455,0x3c633b0b44482e031845ad7deb2cc46eb17c692b3849eaa57b6cde63e20920f68990069af4b4664dfe4c2962136a1263ee57fc7682821206e33e751d2c118a5a63aa34cda7baf480da2d35f921d8199f72290b6ed985a8eb434e7bf2e8640d84cd4a027811fdfa645ca8fa7c3c94af2981684b39b9dea9c2acc12ad7d12,0x3b08816762efe5d8f5a45c9951b22dff980d1e371eaff0753d33804320ddbcb39df730c09d137f3f976232d61d45e6a778577c564b921932df5fe152821196c7d5f9910f5baca3254c5da0d2533ca2ae2ae2baf4a8a548c229370e0862b7b5b6a05f68e3502d7bfa365b2c25a268930bdf03bcc2c381f7dc006bb18e290),
(0x28224babcd2930ffae5a0232520964c18ec0f02fec50161ba1bc6bae9c7b281f28287cc149f99318a4db99d804c70addfdf645e90235248e37ba9dd213b701b1b121f33bb1e8dcb396ab4d6b05878c1403069ca0338b1763fca93fd1f75503d67b947ff44c1d0f0cc2ee5fc21a2c399a3a49829bf23aa46b1a71317302261,0x223678e57dae22b4aae45422756c11ea375218e6df5ee938b9b8eb0bcb1d5ed0181893541d10d3e0f0a1cf256455316304a21b48cce2fcd101f6adeb03b92514b8dae7de5135dfa85d570e3f239cd3cc1fccd606c5b255407f69c6a817b8c2c49625eb3e8a3cf605791f79e38dd04f5c02f0f0e32b4c22cb2835030f04a95,0x180a4afc8ecbf5fe0ade3bb560911f507e48145cc503cb5287098a57242df961de743f79abca26986d5ba452f0cc8a344ad8c71f79fdf9fb1bf3c7d7315c57a88a3159391563a7f66421bec146ff6408d7219c8149da90c8d61317ad4dc5843b281344ee5967c8a948ca8b48ca90d6cd207fc73d122bb3c94be7e777e2558),
(0x28c43e0f25680c3666108b652f166ca91fc9f8b91db0a544d73c0cfd201095140de18820b1ed132b334cd3f7cd725208d7bc0ca91b6f0cfeb9997dd8e8688f2754859a3053a7453be2ed656fd7419036332b6ce7745dc150c114aaaf4bbc48fd671ebf5936e61fc6cd960be9e0ed2826485e01ab830804572fbd38d6ca4b09635,0xbde45acd682bc8c7209558f0e58335b81fc6dcdc2c59c05c73953a40be3d7ae0b9e52f37ae0ba064abc65f1a042ee3d22ba196700c7397a8b582bb3c1f7a68768b88f913156ac03b9fba48b260f6840c349e8f30e1e461a070b7ac08041fc35c45ba0dde2008d12522bb18aad0d0104631e1621e9670165e51d8703639f84118,0x1e1137cb460d2382f283d73ac4ae48dbacaaa8607b9fc6ac3f42099c276b4250314d637aec0e5ee17242a855bb686942f4700bbdb516553cd2f1d3dbb0423e6119e092a0dd7501c15792b7a200dd9abb76dea5277e571d1b6c0f67fbb0b86ddbd299d3d0a6949b831581b457470d6825cf4781d90400a69eeadec639e12acbd0e),
(0x16ee62e8850a86de99694e68ea7c9d1f21e19be820b35cf6b911c74e620953db47cedc9264155ac84cdb373b63904e24f959c71f1f6e774f486656ca02bad08623478319a8a9edf56153e2481026ca799b665451068fe1a1ca070497d030cdcee3fbcba09043c44092f63daa81e757273bd9afc3ac097b2744bf3b00dada606819,0x80639dbd2d86a144e71d085f72caf16ac0de5c9a63a3d7d264749c932f003351d4b9f513c998d107dbdf8d72971283574fc31b8ee6383941714df9836d3cd62ef1006bb9640bb4b485a4b60998b345189caa35d2e5f1751c24544bd3aa9d59b7b57934e0543ab476d914a06a3c7b0660d286cc161292cb427b5d3459da689a172,0x8e7307e24b3616cfe63344f90603afedf756f81658c76c9aca61da57993a54150f337631968e1842ea71eda2be3f66b4b7cefb176a31205e5ceaa26dd19b5005e28af5f2b1a204a27dad134caee6013fa3830ae1736eff643ea2ad007ca124fe8d3b2b7bf41dcc62c9ae21d5097dc89dd5df0910b5ac6ce6dd91e9f2cc75987ab),
(0xe477734fc001b15929553e452ab92b2c7d0055e1e84d04e5e23f3146e0a00e89689eed764345024a3e3ad378a3276b90409087f004980692d7c41e1108d2622d6f540fc78a286ed4167c9db3851b99a6f7ea4b70612517aca90bf7acbf3e6f9f31b0f966adfc04d14c4a3446a97909c06dd8d14a6085e36de6c47b1424bf8d7a44e57,0x0,0x4313d37bcd715b83e0e75b2adca152fe3abbc3dd9ea4638dc243d3d82723d23d8f6f4eb8f954a93da21056c48f28550f38c1e851699c833beacbc025ce4686ee75579ee891a849e02cebb8ed375910d6d89180cc5b0f6aa9051acc530927b6eb85e60aaf83688f211ac1a762959cce5bc5522db475a7d768085ed255c8539086eccd1),
(0x18fd109cb9002f65c08552cf90ac40b8ddac0964b5686c8924bee963c0918197077161f8ef5b8c401ece6f2131d84fc3c70fcede4080a0b80f997349dcf702bcf82e336d0c40e10a3bafa8d77a4cac5a0a9c2106c798e1f2d6cddba334f5cc38b4ef1962580386d446225656ce25b1de9b30e883cf7c12353fca2ecab2ad74491a1c249,0x0,0x134fa5192b74241b1357112de2fe1e166fb9d967f7f7775e815560a255eb95ec9f397e07d150813caa86d71b7db2eb012640698e6cb2bc8ff9efee71762918144b1bb2f1ab4bfcf90fc75f45803b6e708a6326daa29c6e2f1f9335c3e479c04d26fca1f878205c2b94479e11acc1493687fac2d0a347fcc0efebe5163a446115cfc8e89),
(0x29c717c6054c4f3e1ddee67305dffc35129b9fb45f4a9575496f2e32c5f344a880718fcc302d0e7b338121cb7f55a55b50ce6ddb93d70cb3ba148cbf7d6cf893eeed10741848d934aa54d12d74383f97c90d60ac7f6237f57d4ee12806595851cce1446a8bb4ce773c69604cb81cdb83cdb3dad4def28c4ca1ffd02f980ed3690cc529fab,0xf273b0d9e65ce18a0b30d277e09a88413783adaaf41636b945427d262099f048502126ee9a519b0406257caeba3b994cab871c6d40130126637910d0937ca9d4ccc4c00833d37af25db8b1a4e8576a75f196c073e3479a5662763d094c1e14ede69da4c38315dba2c4d18b94492b522310f5cb2470562ea50b946541eff44ab1c64a5fb7,0x3906970633124f63a5bff48af49ba89e8a2cf2c1a2b35ea9b346b464042731284bd54a4478caf2e8ca89d61678f1240fb1dd8ab59f28053abe8b28966a1a83c35fb3b7a702c5ab7a75eca74d1a6ad80d02ab34b9b915112ed22aca70260749363a38d312c0c19f67954209455a4416fa33485a42385c3bfa74a9b443f09cf5c103e4a200),
(0x18368ea784381274a74cc21ab8430dea4b0a1ab37a8ea716c18e5ee06727044662c89817ddcf05f9702c6e7edb1697eff8abdd41ce7118142a5e1e58340d5b909efb3330e7bb25717f6a6cf125e0d05ba7c391869d06ff658973aa6ad91c56032b8de1394d3da8c5ba5a893b32b5b23a8db3b9deafbb518372e106d273fde812e61403186ff0fd865,0x125242f176f40b2c01ee7452c353a57e250d4ae85c3f049c5dd721682788289168b0209554244595093f794fa702b2428df684096ea5c502d180323d0031bb6bc931446bed96e9b588ef84de5c935fd905c43c32a2b3c2e28fdfc74dc15ad57cf10bb16facd6b277b5cae92a539b380ecc883e86962e2077165e9d469cf3aa792f84e73cedba6df30,0x5b980a4ac4ce8fbd12a29b9d8af2feef0de25d3813d61abccad127071e503419d1bd4c69b1d85fe9d25736039f083bb5886f222c4505e5327f44f421d86fc591cb5577982078abe76d9f1a47ab9eb4fb7a1acb15ac3f1df1aed4f0005faf1900a4c5919fd9efed0a62526a6ce15cab4c3b518ec82b2580227b80e076b4a57463fe0bedcabc2e74cc),
(0x42b20ca6bd2799653738da53a67cb4973d71e3a18b8dc0c483054d7783d8f85207000c01966c399bc3f8c59ec8d82032ec31ea1473dddfa1f94973de514badd3dcb08153ea5aa580592f196ae3858f8bf592067f7e6f63b1e64d4e91c61770d164a38901dbbaf5579ceefec3805d3be5567a5553ebb59d0421a8cb13bc4e5c1876507cd08a86d43beb51b18ed,0x27c288a8267d342b37723492f157de22a3a855d593d80205a01df77d93c8664a1041a7ceeb3f73c2445d2e759d5b03c9b92d1b00f6280e55f13badd3a0321dce5e271d8de372290b6b7fc2b1762b2eec8fc1a7ca7b6f92b526379954fa9c9e4017f9e3928bbf4724e784b939f4afa0bbc8bdeb6f61ddc24ab7e0da603a1e7bb099b7d30866ee044aea93d61cf,0xcbce5ebdc45081f14c6874e859f77c2f6b52cee075387e6619845fed3abf706b922b49e1d9baf176324fff563715123d9258aee7e84d537f78ad1fef9766cec75d34ed052ea9b91b3d835f6e1cdf7d2e9983c126e73cacc69b0f13843d16f6a978db764acfebf149ad3819a4f1abf69eecc42405403bb83d870df1fd7ce261ce46d63e60ede08e0486eda169),
(0x652687afe05f4e63c0fff91d5d3ea0e25eeff979bfe5bb9a07b4cabc81b5ce9a671dd2356861a25e7bf609b61019c6d53ab6b34184b93e696651a5f9eacb06608f72b023842bf88db7da9ce2cb307fed5a1f741001cad6caf0beb9dbb1d6d970920eb675364183edbc1f4cb0faa05c052669c8e53ebad8210ffce6a8c01a251c2dacf6cbefb47666d32ac4a9e391,0x4f015a3957ba505f77597e2492a724ddd27e0af8293b97286cd77d96824deb3cd10b4a4fb586d77fba9cfe573a7c119269a569d1e45c463d906145bab399134171167b97600310ad417ae516028abe3d4711d13aaddaeceafbd95244201451e5eab35d12c5c4923970652ab9256bf315bb95f0cc03b8a8934604ef27e7bf360db2151239214fa4a5d21bfbdf4ff5,0x32245d0e45f900fe4888a3cfd13c7507cda901178d4a931826e9ed42ce79b4b4e72a64ad08b5db9507f49ab83f07d01eceef51700286f5546a96d5b8fbe1b9ad2220b740714f77f1065cd0118d2c753a37e0e91562905d781cea79c62b340afd6a9594999151c51a3080436894c54a3dc7294c50b362a1110518d3c8e4ced362025cee3b26fbc855ea0f4a08a26d),
(0x92fbfd2b920a7de8f473f5feab7f01c8f1f4b684ead9d49bd332b699ec7c30385dd755759baddff14c21861c8f6574edd9517c7b34dd2eb128aea52f292f05445072a7f39c0fe523d0a1305007ebca1e612b5fbeb2620192a6892c4a266df5c01cb7acf9098a233b0f82ea08f4c33755b617d7613495aa6ca692e856f0fa6dda99086203ac5a19f1cbc6bce100d123,0x2ec65427c49e130e1a37e1fd285a64b987f46ba99d0c51228f321410fc3d41033149ed24783c278158171adfa10f5e336756c577ff54e6c079932456bd7b3462e02da6896f2b5fc39c651d7e420fc55a780615d12b0abd4554019e1f7bf5ce6374863f93857f4d734b81b0ba53d7d88b08951eadf5cf28f9d7479a9e074def27634960c386e80d834955e34d02aa1d,0x3ae7a13b3ff51c543000a37b8677b13b3e0f2928a08c18d867d56e68f7f9821ed7d02227953c70521ceb2bf7f1ecd4f6f3f5b4fdccd7a29e2c7a4f44559b4a676dedb835dd1c6842b20b31dccd0370dc1979cb82968e90d660f29a3e2f1eaf6613b0801eb3e07324da9b5279cc68f2a6c3350aa5137081d18567843e67da79f7eb2ada1463ede014bd1eafbe8d6da9),
(0x4b843c055ed05cea81c1408abef6f2e6281552eeacf964edc43274af3fdb21c9c2e8a8a1224d2179a6ba0b913e0d6152bdf563c7dc65eee1e1009ebc056b5b675e2268fb70b845acf4e44741adb0685a75f0c2c5da51d240ff28a55b7ea819f85f075fa1f12cae82a40a4ef1e9b5292c3b49ec208c1bbc92fde24b979ba0b4b2beba2015eed3d7e99f135480d4e428deb75b,0x3f663f119bc17b63134494760c804bc03ab074e448cf9b75b768835822f7a3d491ba30988ae0c8c9d5bafe16058f767a29cd8bb7462edf52da401698a0b71b2e7ad23c745d919ee96c9c56d340e003d34845c954ee49c322e3416f468ffb41bfabd04780946e7bed74000482510504b884b885bf73b5f3b3878cd7b57e1e53011742bc0be5dcb9444f5a3cbd8d553ee4610a,0x258f3b645dc691dba45d57bf92058991bdddf54d218d55f87a37406b1d943f14d698c15feb09dea8005f7fb6027852ef30d15e839dc30dd7a79929505b43a2e4e261305b893a9b77d62047e507d4c83bd8570980d60d275f72a5b4d46efe8f3a7456f479f35f59a4cd2034788fb6d3894a28fba556715c97abfd919291353bad48f6db7606d09f1e3efd4830e4f0e9fb2ed3),
(0xd548bb854d5bda262890234e3fc0c1c5413c0c246aadd32997f6f8a3cea28790acdf0f6a2f81b2e704de00a30d662d19cd8ebad1ad77374588879b66caad48e9564ed6fd52724883a89e93ec977d59f2c93a221e30ec20a9ff89324908a7732653c05a419bd9e31f21ea797b6163f036e00676277dd6f0aaeb96a6d7e26f67f9ae5979cb61224e115b01f51bf42b0bf27819361843,0x279c075f40e51aa8bca4007a442bab2a3e3149b45ad7e54b66bc02fe80cd865a39eff1f4754902320c28b0fe9e44cdca765a08cae84e18b6c8a878f853f9a97c87a065a438e74b1976d928af2b43a67debfbeb1cccb46792192a8353e98f93f235c1af767cc2c409f46e5f95deae18d2ad2198339baa283636185c713ec5f1df7c26dec59a639958f6b0b53e0a6d3376de62e3b8d8,0x683f24cc98c786c3c9dd7b99087afcfd5b1d3bb2355979ddbacec82022635288be59bd52faaf36299a2e3d4e2de437ec3b1262afa69b3c2cee3e1dd4492e4b5249c63b9bab5c7d31949f30e1a9ddee80e562d071ef9fef457ea87f2338821e21fdb726d6bcfd1e788e586a689dc1c42f1d61684393b7bb9beb865f76fc115ad733e7c8b40390b5b46a7539f1316a52168f1c2a54af),
(0x191a0459cb3fbc6797ac1eb7b88ece8e18127229d5321f27182b87f93f54aed66de86c8f6e4152af2259a4b13096b374d66a394aa75b54d845f67db114006ee1be315d5b6651053ac6bb51d0b5dc0f6d84e82eae3fc36db352bb89ac555987abfa6c7dd0ebb67dc2967f6ad366668f6e19da8ca65922852cb623d701ac2d5503962d7b3faa027ecf30a5dfa0ce37e37a8bc3b5f8f156e3,0x17c656dd4e384dd7220daedbe5a92ad8407b65b3c1d7d78f9862ddfaccad86353406f28a7314abd21020e37a1be1735ff551aa9b92a7b3b4b7e385da55218afd003c9fa61bc05e73a3dd32e5a1a9e9a032c017de50997efd04d9f47a391cdf9400c768fd283150d9c470d409207094b236a5988dcea9c245b1bcdb69c4d96e1e3b5cda0d03ed1e37faf44c4775e2e36bbc131deab34580,0x13c4eba52d579ab81fc1d9ab058f22779b5f43ff0830e81fb73e3202136ab368724e554bb9bbc7e1a20b32a1e8e243cb5c162e8afcc46ab7cd926b0a70276dcfc973a330d18b9672c804356ccfafcf004023b49876eb4236209dbe6f7cd1b1e64d31bfe3497380f72ec30b51c06e31e1ecc0913257074571d674ec12f2f2ab49f48af7f61c8dea1f372065faf7e794dea47fcf4e71016d),
(0x64582ef06c2c534925227ff371f86fd9aa5e8cfb164f92e4a9f0d458f198a7c313f02529064185663692d60a8a3a0e75c9b935f25c2f6b9566fdb0c8c5f31340cdeb1a30856d55a5cbbb84b90d27d8eb238ed04515e244b7dbe6c81a3f89892b5e17a73a119779220cb91cae7c110e3950fa6a5958291cb3b25085cd2a66d9877279a8d491edcde740762e773978512df7b16946ff3d2043f63,0x17fe22a89e83cd898f2438a787ce5a1775480d50f108f5e2128e6f987dec55853bb70205687f195e5fa4cb324349dbf5bc61931c717f3830de79b7616205bfcd8e826d05c609fe37ef1fd47d36aa8b5a603f0153e37589c7bd69b94bc017f1705274727d2dda45e66cf85691889024f3ee0d2129750132e3f5778f32afc77034aaaf69384baf489c306e09b38028ddd129acbd2aff06188e43b,0x23396c3de4ecdd1787531f939460c367a06372245d9c8755adeb97361bab93e498cedb026d3fba1a3988676ea57498843d602156067861aaa930b509ab728232699025e9379be9cdd4c4aa644a6c20337c12525e900166702a43a6a7b11e4c96ecd61f652de69f0572fe0aabe3c0f5f01b4aa80191c875b9fbdb2739d102be2bbbb027d9f2e7262cf03f5635434293aedd2e68c101d6baf93e2),
(0x2c4aecb81fbf90c349643a7a754ea95f1433bc3ad4d91fd6ef034dbb42a4620d1bcd00671bc2ebe21e16d07aa703a061fe0ac0cffab0ee7cf275fb089f604b7f9ae4c68f6ae542ce2eedc595aefec4e280dbf9ced16410157714afd9bde57d3c371eed90b1869ab7a5a32d673a6031d80c9c691d24fa936e772dfc555db707348392e43b1676f2965dbf80526a40cf14fc07d528067c65909307b,0x24777f2a260e4566505317a4fc5ac571827aa66ed72157efd0a6ceb01e5242d8642ac51ef31f09e6b8fb14aed6be92ccacc6dfa7dc098606cf5a8d9a71e1661f05d827fc6b8e0e162b84216773ebf199f067134806aee5a36de919b63f3a93596857aacf95b7b26836002fa61bae6fc2480994f1da34f7b082d8f1ce93adcece564675845180db19ae3d0d762e4c4ec1e2c4a2ec00b57b9ff3045,0x18de12c10478d3e7dace5127d221bd86327bee331db5ca35c4a01207e16870172aae4dc2b0bc246668920321822fc6052a6fe5ad6efa86b8e9195e303e55b9fa482f029b950852fc07c4db7990e7f88c3aa4e2592d4ee71d1bd1bc1793f3d8e45e3bf915c798470f1a6acb0b5f4dc363edbff60a233760f61f5c99544d6b817c61c8a7a50f289bd2dc6f3b221e5abfff42d3c514cbcb5fd010f9f),
(0x54f3b40524e46aa68dc33c28defdded95bbf3a04d63c70113c6b561628d1480f24522fc5c23eda6aafb5c1db3e53f49bf23e9fcee5d15969a508487989adb0cdbe14c8d51205b721740209f616a3b72c4325de37f0ae8742bb03d9eb1e08466c046ef44151bb11cfceb2a1efbec287670fcd5e320b77cf90f566f75aee67dfb221abae341790db88624e4e7533a21631e8343e31b9b8ff150be8e239,0x118ae1cf9e39d830f0ac19f9777dff07b1787fc3ac334fb06e19b0e73947e8a90bb461d4f588254c9889a8b87e5704f1ac894b93310114806c8accc6ed18ac807a6cdb19b86bd3facc6686efc29952714b54c95007726603dc7f175a4a47f62b949a3631d128dc799d8ea697409f41ceed54c1143a4c98cd1af9fc2bde72e4c59439767db61ef51f6c7542440d02349b87fe6ceafab2a69ddec63344,0x29898334432188dd09d122f7b7b2c6b67e530823706c7be2b67fcdd0f31898fbc45d21b93b0d1a0d19852f816baa5226ce90ea59de554a4500d53ffd322b996b878608ebe31e99c992099a3b434e7e41efaae90b269901a7278c13ebc5bb9ca0a7f0cecbc92ca7bb10993adf561f0292b905c6862188cbbda200c785a9aa5e2cbf022b4c3df752dfdcb9dcd69229010f3e993a60436ff411d00eb937),
(0x1617d913e826c007766ccbf4a4f6b6a27ac45c59427c0ebdff95b004dfc93bede291de792ac91c41dab204f3c48a28d3addbb953df4ad68c3b206b69df17b7bcba8894971c8f2260de070daa9f441f657ced71a7a74c0056c46b46900c3e24bf8273bedfa525b012a83b84c8a040db6bfbe760c6b041020279fa4eff7707070a4459f16e7f501f4ab20c90aefe481c5dd58c2b0f788f0b0e8cc620630fd4bb,0xb44872b0e2bf59a23a8ea13aa68f411c80120443f4957a31fb92af081f9188b2715fc5cfe492ace3366a3d602ea140e30f27a48852b59fb3f6b5e408779893aa7abb056ccb3c22071df2073afe881a84a0c8d3b7ae4dd966cf822bea0339a715c350436b5b57dad2716281c4cc45a053c24a1a782b2b950b709742ebd5450e1ae0a13151f71a5883050881cbdc454ade5a1d33811a22a52fd9d25939ad78f,0x70ebed380cb4db981bd567b5290939e78cd37de8f1f163e81c539b46ae84854099be7392a22cc60f5879686ef910a3b160be638a128c36cf50bf5fa953bac878f724ae534d5c82e1b62156e1cab1ae81f8f7c2ada2f72f2320b7288b8bf493cc8e753d3c94ab42d7dd27c7be60bec10afec5baaf03046df1737103154182bb5f7eb6aa021508957a0485ae76c61fdbaec3308454f51d2c35262e4be01e60),
(0x78340ea047cb59e790cf5e274e556a5f3eb901c34989542b7742ad6f4b2ac737d62396eae5ef3afa60046cf92941b27b6cbde2d86549a548c1217d16f5b0b6cdb862baf77568c1d9a90c7c2db8f62fc8aebca32cbbff45e3f42a98e0c3da15791f95696108805f911ab853f01fd63320f2956ad8b4f8640bef09312927180ea36f7e9095b2f7ca5e2f614acdf7f1ed922d71047d07e25d5e13e9fd67ffc796243a60cef,0x1bb81f5f649b4afef09f7faccaa153f86fcbad383ce31d4f564d615c85def8940e2cdadb155e14ca00285f23d89e01fa2be8a0cb42f2ffcd4890755912a583a01e5fd709c1beead4ac6ccfbe954fa4599a7ba718c4565c5808ba0e0822149d8824f9fa341bb84078ed67da3ba2303dd7b30d96a6c7ccf543a0469e9b2851053f83bd40dd620d343639c247d6b0cc70327b3a5952558ac1dba2fe1c0f7021dec23d18fef,0x44dea464e9cda31d239fe08528e0bdea93331dcd9f409017680ec5cae269cf0d07d70107f53bf53176a0a191ef68a985035da29c7b58d699c468401658244de02e18c9c1bf1c32d9911ad59321e48c4bf6b65f634737a95d82b42811f435e960a1be1fb848186a60795b13c3308df70261ad92b9fd883a6f9cdb6967638d2ef138c6633ea528695737c4bae0752f491e88ebeffd768473b860ad6deb7e9e6b32d1131ea),
(0x1d5428d21ac6b3ce3b5170b810c7a5a8ccde42f93f7c61641c87bb1252aacd4c9e14674e8d6307bfe299218b2a40c4bb530d6f4d2cdd0b0262447eec7271d50e356a1d293203c2c57f974c08987a129172dbee147c4e29d80a6fd159c8091cf545c8dddb5761bfdc1453a65453b151e4dd9acda60596580da4434036eefcb95fe9d8d99698925a646bb2ec4aa1e64ff15d393b69995ad0204b67c940547a02fb80332681ed04b4bd,0xa6d251cba6bff341a930ed2c6554246e789fa3fab5a5e491f9c40e61aadc1750d5864ba7798678ffd08ec523eb66319ecf7d8cc06da11bee4383002816d418eb6ede5026f03302fe36ccf3db61524fa03baa5a3f4f033211f48b0dc7702b585e4b38328dce990310d36a07bc48442bf2526e0109c962e7045f10e8569fc3120c7e756bfd3591bcb66cfed0f1cdd99a24f147f1c0daeaca73d0efef747b56a8895737391ccfc0f2c,0x7690a9c1d849d9e75c9f9be18c2c80f413243489f127b008fdb00f0f60a13521acd0c7f8f0463fcc03b2a458a8a1bcf277a55d642419423149bdc53253ddf1a834785a071c0cd0697e03b3e1c2eebfb5bbfef44c450f5db5c0ea79da737f5c70ac938bfa90447ff1b13ecf6fd777a786d21113af1ac22b7adcd8423d247a8dfdca20abd62cc0544134fc80ca9359ee841c62b25f28b43a5637adabf599472ce8fa180ef5c758773),
(0x54b146e0b7d24ab948caecbf8674851fb198d2e64093ec3c5762f2f4a937b9577f7c6b5195c83820db18b21d1dc38819ef948ba79bcd4e0aa2444b84497b367d47beacb535ad5c30d0b1a64fd24e821e82ed9740a49db6acddc5aa1924b93f666bf6bc43c2fa9c3c7ae7509657b7e9da2c0cdc6d74c3def5713c58fdf8235e81772afcfef2aba5312663a956568c1be6f540c35c36794f28c89fac17b1a78328c2e11157d08c8e8dc25,0x461c5d8a964dd75998a370e13a47a92552647dc977b0121783d85e13c1d6e5929ad029014db88acdfb96050ee605d7e46338e2b6ec12ce957fdbf94133abdc3476fec421dc2dbce60efaf6d4b1347a2a5a626d5ac174f4c5504fd4cecb7765373884c39eb196785ec56c63b7fc3b1de8b43f4be55a55c4c9be53a0c397045070301fd5f91746dce7f6f862dd1571db6d29e43a21704b9d451ee05c76cc32421b2fa274d56529a9612af,0x3463cad742a1d630f57a727e765b5dee7426f54c5f8a156c2c4868e18056d88a499f99de8ef354e9f46a4ebf6bf740f67ed77cf7b5f038347558e472fa234dcb5656dabe1e06c6cb24ec99aa3fa9674c1c8d803a618853abba94fad716841c8b5cc02ba7071b916fb5748c07aa4a9d5fea1a8c873314cf62d18f64605605d8533ae66bc155a5f3ede50f771e0b7f4480f95bc99b2bdd3bc48cd0e46fba0f3333c085755c41f7f9d34c3),
(0x37cd92505e7e3a2616fb5c7fadaa541ac2f74ead9ffab6fe3e1ffd4ebe62ec49abcacd82106d9d237dfc449379356e73fec063085e8304f4b7ac79b5d89e840609be9d31a1af0aa755f19d31c5f4a471f48a65d1a2b68df708780159b72255cd71ad6e21194d55b4b66291bd3f6ebc207e9bf9ec346233139847dbb0c2f625bdc75058e20239a407afcfe7d08c5c2d7eedb9d6a50e3ebe3ef0b25857b8cb1d20d50b36ec6d31048b1582bfc9,0xa775d842f4157696b3b5ed0c931b638dc6825cb782504d5258dc68bcef4a0a2fa47c88041bbfdb84136b8960a12f57b66aa28805136946e6bf09b81b1694ccd65a13ce8af7d6554f86ebc51a95df88f93733c49e39a079e7947ef2515b6e13678af027b562e4a818e3863875044e30d4cfd361d28dde5fced998ea8ef491a44f261cfe720ae16c1d2e0c636e19f0edcb328f054937d19e5af46f6f06165734b74280f232fc1ccf071447acc,0x2769709b13454a0322644f4fc13e4809b985d448e056c4bd04e84844cc5047953c345022727318a11e90ce77cc69d7c27a028bdac9f19ceafc8c40c437137328809f2b78f9e49822ea81141c7594664d087f8483f9dfcb063bddcc032a812811aebd560e647c2ee165f3ebc21e5e7c1975dd9d83e562da8bc9e5c80da1df4f03aa16380fbaf08e358ddf44e5c8cd182de76ca2cc598fc9129a3c538a48f75b97076e1a4bfbe4c49895575d35),
(0x105e508356cd2a620db3f66cf15761f986a3a1e3314a4a5498b403165e37111f2671bfaf6126699d8c446d133ea7d732bb22f2fbe46f309657b8f4622dabeb4fb67bd9a4a2d40c16554d9faef84ca294c6942016014a78dcac2540b7cc494b52d92e4c34f964958d54609c16bf41aef1addab853569fd1d295f54d4a442876406327fcc02531e0dfb4f670909e4042ed34d4753f8d3403c6d5f6c625c00feddf65395eeb789322e841a975e8f398d012ebbd,0xa09703ce357418cee516b10be3368511be1a8cfe230118a022ef237740cf9bbe1e6e55b2d270bc34f1dfa0c8bc40194e8d78891ed7bf78fc9d4e6bf3e59b21459f1a09dbfd82b8d0404d263ee9a71f7c554f74637c7fd25ed0a3e87b1e35233ac8a5e18888385569e30eedcd5d7e5bd31f8cd78bd51e1402199d1e01d2a473afa0ac113804ad95276d93aec54e53e8627f6e73b96324b98323b85e731cc8d10c4f68083c7fec76de43f880d7d3049c300c7,0xd5245988f5aaf199ec0a689668ca7678e57ca76d1b03e467b2d397e35de6bf8e16d0f11c9a060535182185464496ef65196861d3e43661659bec4bcbdcaf005646d2387fab6be7bf486f230dec4aff7874db392077f3bb80f7927634eb030a16463529c156fbeb1686813d286cd5038ad6353edf724e9355b04ec549da0f7ea730d472be66b54a646181e3f39c93e0ff4fa8ce0d6b9c15ea333c33682ac610df42a81c1da55fef4e620ff5f0c47170f5a17),
(0x4f842be0088c6d0495d15dfcfbea1f53ccb0a94f4e52855736517b7f8970428cf32254d05a523ad1fa87e8609d401ac9d257a7a4eb96a66859e5de31711e4aff1cdd672a69815b37fe2536da5cf7494dfd2d545ee605676301c8a26f72dde3f9009f12c72ce01476cba601fc883a7e88511fd83a8158efbc721ff78c5348843944fb948f6c791f2925b23d530b2ea81d6fb728083f79622441e55ffab57448dd800e263df5bb72fa63ab0a50c4e564b2f736afb,0x17764ea1b2ae126a99d8fe70b6b7b6ea26293886894f9145a50197115072ff0f3bd0c57022de48405cf72d4307f5a5dbf330d452f2d065845b2e8fc6662455e1a1cb4e4ded865a40a7ef189a1d02317e23909d4787e6d0368896a8be1524cd010f72990ffa730e340682b765b549c34582a04e7ea4c0bcecaec3dc3a731a440bd7702e08b9159cfee72d21927b38d42c223be5a9e8335c8d00be049b6b4526d47969c04508384bc90fc989318488e91deaa2941,0x2e7be1d19916ae4c2d05717525681673dc560fb0e975b07fe613caf7e5fba64aac7fcb8a208c6627e21eb6f6390ff48ab39b8fe6c23af4cdbc4de2eeea1ce2eecae736c52351983f5d32082edd9d96c10af8fda802d97e06069c5a1137de79b496af5a557ebf174240ad6959d2e1f271a6f7d9e3c8d8ff52706f86d436de0a80eccec986ace23ddea93cbe458a8c2c24825b26686611c438b58689b771de92f96845450e317019966dc9483be75d47b009bb0fb),
(0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c3a3d3b,0x766f37fd3b66beb050e9b673d444d2b6f762ad74d5d2a6d305aae7295a1ed921c64b7602efa59d71382cb482b18e2e73f16fdf0b09960845298ee201dc38bb6d749f541e07ea2ecff76781f6943f6a56219c805d9c9811f340780bdf33113f9edd7e4a842af8fb4d27df9752d97109b43609952fbecd9d2e4a0ea51b3acc76e8e562b4423928df8b72f637162b906be150e4339e6c96992684f4954917f4b03e26aa6e2513d881be6c1fdeba72d1426dd6b53a439e56a7eda5,0x4d3c827eb5a23d4efd28071f26bba37dd7203361f73198b63ba2d23d5c67f6ada8f229d3fc8acde12090f8109d001660c75d8ea96edb7cdeb3bab49e3cd296651004c09ac8fc4d79516b779a9aa7d70eda8185fca0776d2be3bac7273e1d0be7eebdd07ee4048bfa1d43e9041a322dca6b4744ffb160fcbf0ed9885a2a1d03fb42730b8735117a1526341d46007dea0846751b7ae77f1f7585c69fde3fb4d8c9723c057fb03e4fc91dea6511f1bfec3dc7dd9f209320803714),
(0x4950691177e309a746f811a55859e525657fe30c68cf,0x0,0x0),
(0x1676b0dd9ac217380feddb0c6eb19c6f6d2ba9348dd50242cb57,0xb62f6b0c7a55ace2c17294ff49c4467135ae2106ec25625f5c4,0x7b6b038b9ec38a2bb4a7b02a52fade31195aed69df99850046f),
(0x59dac3766b085ce03fb76c31b9c2375f3584d60b8e38429c0b6d,0x10abcc6d3d4fb10ef8b6d49e0950a34875dd95a10e2c3fa68649,0x21f82741a27b9a411e0c3643aebda1a51d6b623b18029a1f1d34),
(0x2197027f9d84f15028719e671ab4ad1e96aab65f273a27e3d0dc314f,0x1d9d4cbd8f20d65069546587631faf48105c7d6ba9990842ce147163,0x7fd23924cad361adff4fc852fe419bfdfd2eeb436000902f5bd7a5d),
(0x844299d67c3b762b9f3f5fb5f9274aaf560c25be381f59634d491364b,0x0,0x41d83639a87991eff0d48f6de84c1311cd94eb051e6c5edc4dc2976ba),
(0x9847ae9fb389764eb99a3772c49dfeb48c2ed534bac855dea32f586c4159,0x56294c5c5afa5b4d39db47e1cccce6bb778ae0f7e84733289f328d12428f,0x645fbe1babcbc6cc473a6339ed556d937f9e6abfd60a27fe652ac6be067d),
(0x20b766844f92886ae9e021e9a83df1c091bbd558fc4f6fda8e6b79e94b2a17,0x13264d753dcbdd626fca46030e03cc83614ea76036976e054c0f3e16037435,0x169d64e0e45ce806fe2cc4429e658d7fb22fcc7f955f15d9978c61ec79130b),
(0x67c7333151bca37f576bc4a82ba8e1a5236a4541c31a18cd1aa27bcfd7e6082576952224b,0x3fa012cd833752d389a77f368ba068650f518a07c8c050ef878d2f8e76ac79ab5d224fe75,0x3edbff962f0ad64efb5b813fb7749399f2f510665e31b771e3080362ad464148141793c6b),
(0x4758f331e831b0678c1a17339e041b218858fff1a39988c3df80c197604c46af9ba93d358b,0x40998023f28da6942b7ae03ab283045329f464361d08512e8863c6474a00e981c8eff73c5d,0x27db2f1f49e3002174cefd16868d224959a12e424c5b899e3069390787a8fade1e2c6acb76),
(0x5a93ecbe5bc714f374dd1f74879b36719218fcf14878a813c11f42bb022602b25322be3d92c6d,0x40f466577075fb002d9cb9bf305cd2d7eebe3b8861829908ca79f2551047d21b6d90debc55f9f,0x2bc8d7044e750ec23c93d5e11f478d6d291c5c70aeb63d3fc08f224be705b3a07d2bdbe43fcc6),
(0x1f611f14326b8812178c5ad5aeba956c784d082184ad8bf240dfd1f0613a001237c3cdd18768904b,0x262ef95d68eede34e149ba42cc4f62215cf3fdaaa32cfe47e82d95e888eb7bbe8df4ddc3abbfc4d,0x80654e5fd002c72720a550f436caaedf6c9cd540b78e16cf6de30064bd6842114044bd6a28a9df3),
(0x641f7e0c4b80490bbc1762035a26e8c1b4db220d754c73a6cb07a21ad1a137328016e89bc9e5d6148882ac3d51404641,0x0,0x715292df69bc9bd0efeaaef1b4847fe5564aa47cdc70a31fcd34aa4285a52c8ce450e540abca88370bab15ba5dc2446),
(0x12106e8dd7df352dcdff77fefad3e51e72d14934cd99bb1da81d13d4dcbec417ab7b3f519244a61843f953fd48ac020a8c1,0x362b4b0dd87e2759c11f76e6a945a431601895d5ca92c25dd9eb6a3bd3414b3d3d549b3d150b4766990e901622fc187b2a,0xffd3be6d1e5dfc044f68ec32c4b3017e09f6a9e0d2e247b051ab7d5f24eb9a6c22d5c5007b3a662d20b08e32812dcbb3b0),
(0x1aa0e8d7684347dc7ce157ec7c6e950ffd9979aa5605b6faab5ebb1f6e101cec918d7330407b33af2df1fe39aa5bbcbe322a92c271d,0x17440a179a7a441e0d3898dc6e4b4739fd8cc6c4e6617c9587807ae31f6cec229c39f8e2408f8c6ea5abb4164797cbf04d35f1f111a,0x995a09d34c5f99fcf43cfdc3fe96a49e77273d8d6712a7acf2c73391b2bff2c3cd95008ff84d7f710e2c598e10a6bc20bcc1650976),
(0x85248c350950674e7066b79e6e28e94ff3ff6053ae1c92e558d9a6509de89bf56fa5285a907810df0e174357d9427b4679c2d95cbab7,0x4e956d2b3cccb1da2264ef09b8d4cf4074eb6e7126ef0fa6a2cff1b798b31a3e61f70791f0d97effeb07e0097971d324e59b1b10cc6e,0x163d1e59b013e3c0d845e2370bc49ea3104cf05bca811021d79532b2489072aaed6a8d802a3ea13586fa06227e22ba5a610b70cfe4db),
(0x3a3ffd5734132d32512cf0555031e612fabfba249c2c804456df38e8a57dd8dca704f861b8ae0a06d36b627a271e99efc14ffd81a8685,0xb62529655a9f6b63ddb60879b78202c96689ba1b9695ef39f89a660793952e5f4a1124afb66ff6b26118bf42f1a1d07a84a38868671f,0x1f2ea376a599fd9a5bddb0742487465aadeb9eb2f3a795e13aa349565500f79f8748e9538d884065de9208b6f1be1b6942796ffb125cb),
(0xe8fff55cd04cb4c944b3c15540c7984beafee89270b201115b7ce366bdd078a95a2c1fc54a3e3ead0f9d39ff5c3afa05da22ba737ca1d,0x42d2b333f57b6a16257488ad3c04340ff43c2c9d4514c15c2c6eafd41b7ec13918111e070c54221b44aacd868045d457f8e51a12ec440,0xbf5c13f91f625e79b8ea50b3020e45b0935f73535ed4565c111be9ffa955d592a1f6cab9e8cdd7d3d0535f5f64da97fec799cd9641847),
(0x10d19adb6e3aab743fbd2c327a043050a9e35cb47311bf56fb5f3aafad566ec8f87836aaeb615e7269929148eb63d8e699ce533bb10caa79c1,0x13b49ada715f252eb3d7fb15d6dc150f7fa9c891a5009c9fa8f5c00463f9b5862fac713abec0f1b2ec93dc1f8ef0d2a8095b7bdf88f6f55,0x98ee9c0ab1a5ab475e2a76696356b0b7ad957baeb697c086cbf2671fa6ff985d954254f48034dcefe6dcba792c03114a0ea54f7ec87dbb05),
(0x43466b6db8eaadd0fef4b0c9e810c142a78d72d1cc46fd5bed7ceabeabd67791b52b827be89827eaf1ef48e5370316578ff897422ed5872c89,0x22daeeaf6a1479627a48365211d6b894453d54c4002b21f7304bca967b523afd183fde575d84e6001294adb0b970d45fb107ae995d3c2b77d5,0x20d488d82487ec6e700b6067bff81f1e924a9dc33bee6e48520907fc16b0b40dab2ff8268e1d8506ae8572523d35cd52c1febff32f1eb8c86c),
(0x1ad46bda9edfb78e3b7e91efac87a6895cb4a8c8a3701b91c10e464dec2dc1392dbde48cb21d60f244cb2dedf05dca9dbd237a1a15b795d1cdf97231185,0x0,0x16fbd4a599c36a5903344943a2093db1f69620f53c1b434353ba09f70817e0b24f1cd4e6d20583c9f60c31ab64bea85935b13c1a2afcf0f0fab4c461564),
(0x57412585ebc095c65ab21f0151bae3f526f3340d09ae5e58e2b5b959f87fc9306018ae46abfaf125cec2f80421f2ed82b13b12654af99d039b741aa9f0202ab,0x293569e522126da54153fa4c4b6deb80cacde30aeb7308c9fc177f821f81a54307383804145866277f5da36aa6f572006a7597e081c1a406461af204e17d24c,0x311d6780c9c4202ce798fd83ac0d4c20060001754f1b76756932cb45ed68a24a9d48cbb6b4a2fc4d071338891f01ba43d2859154a4345956b45776fdcfa09e3),
(0x2aaa6caaeb244988a7d81423d154b1909f53c8d01e4f6f95a8facda629c02d9acf31ced2db5911bcda016c2ec34e68a0b087b334260f35bc9f215a2b357c9cb49c13,0x0,0x1c95ffb1f5c5664299b958db231c8fff093e8df89d4b03626a9771b03da2512b55b40b11f0acce853541995c7de1d6ff09e9839e843d6b5d2b38f560fab9c4e104eb),
(0x8a1723ab6296d9dca1d84d5193eb2b769ad3f331788a0b9e354b425581b6785bc8344d9094d33aecdd9530475c60fc01f22bce66e19fb12254cba601baf2204121af670fe3,0x5e458e0081fe4c06c2c41e34072f15b54e8a3c7515273fb25548835907df8636934a3ec2082e7569d3c5c95ad92aaf9c4000b1656e77e382bdbd1954ed5124359dca6eaca7,0x3d1207fde6385d0c07a42856103ae09c949d6f003582a3e3ea37802a9a1daee78ee872d7fdebcbc478c348e1508ce09bb95790f018815911625dc9999954e92d60eff73f44),
(0x17d283deb05ba6a28861f56ee1dfbddbc41368247b8b6d9878e0f60debd753954b339b8b0a8af3181e64f4b75366216ef0ec8b8aacf0148521a747e2abd121a9c934631efad2d7c5d18b,0x0,0x38a0c9cecd215da508b3b295f2db32d1ff80b0c8c34c6289169e1fc4562b0d97384e7de21abdc87bebb9d380ec7ebf7ceb96cd1ab68f37030d733b96c1fdfaecfbb163d4ea04e7e8ebe),
(0x5364878de23ac5cf328bc8b70763960d5580dcb8defd032950096601b727253dae735ffd5dea8d93f88cd2982ccfcb9a5fb228021e62f0cb843a965b29d3e94dcb2d6a420ac52b90f852da7dfb,0x3208279f3391c3741ed44329d5e3a05f7a8910569a615376f95aa3bdc7c0807c2b2297cbd038e5fdf688fda9d0f3f7f53d919240193de66e9ea6636c6a03a4c61d7be3da2023b41d1595b70ed5,0x4b75b3c95c5f40914b14b9c81853a9016435379533030bcff32ca8f5e4addd7e3f63bf7c20d5590e9b0e19ee00191ef589d85bfd2d7ee259da4d2b38405dc6af37b7f208b92b3598dc8e84d29a),
(0x1360be4b2e782fe1dd1971c0bc5fc71d4d8466e1b7a3d7be1446d65e078f90ac33f8f10c66ab15832b4bc335b35a2713feff6696aecbd59b32fc9450c17828d711a0aa6676608f920e134e974b63cdc75,0xfd7b2d65c2d0c16fe765520b2260b10128abe8728d722e7e09312dfb2e1e8e4c7c7ec74204b96087d15c95b530b1c9084a115e6cfebb62cfcd50058e6cf6dd284d93ba5d71ae1dd869721d9b12e5898b,0x617518078d257ce33dd95fe177444b96c3de25cb8c7f0552ff920ecb876dd8be8d7ad50223ec8c7eef85794c2375a4b8ec77d4691a5557c1624ec3676b70d67f27fca8cb24a7820c1604cf21c0d6fcef),
(0x8cf095f82c1967c963cf60540a9ad181c284dfdee8d4740b2f76bf1a5a4dd21002daad8c8be1919fa579983ca45537b455f688ac9c32494cb825bcb0f0942f2c3ca50f0ea047707ab092d61234f3b69216481a25,0x7aa9626ddeed9313d81ba0b16844706525471d290965c5c93797a9b395bcef52e2d4197746a79c3367d44ff57d8954c9f096628d35cac8d180c592e80eab76323accfd613da010edf95d35b5ff01efb54d3b46a3,0x3ec659e01db0059b23948b95e61f28039af8dab49cd40d7d0a1a92415b2b676fad5d82d03efa09d3ad5d961d200aa4a60934a27340509e3019e0021fd805158d2aaf471fc547a290ac77020f1133422b1035fd51),
(0x5e9701b285afcc161f9185a1047ddbaca2292108ecefc1006d5e99f66a9343f9948042822d3185ff9b7f8e326f610616f1f66cc60b32aef9ac376d5307e206c32ec93072d13e525e8112fddb103c58172026c74518dc4f,0x1201efdb312def39619e866d773ce233c8488a469adca7d22bbe633b4e7c8760c9f21dc03d0973dbe0e6bc1b21e7c75e7de203c729bcd7b920f415f12d156ccba40de861381d35700374cf4f2ac7783a09078125c7c713,0x3d937ee8888903e6fb2af87e8c2d38ea0fe6356e4644e4f41f7a58bd8cead40c068cc6912f06cce62a0ef5b226fff78cdbcf2d0e34a9074fbe162880ca5bebdb4f1253a9265367e7e3e2bc67c40f7f40c52f8a329aad2f),
(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f7ed651,0x1c5a1dd89ae113d9be2ecd8f163cfbf400d52dc5116ff46cb4895345b30b9724502ae7359eda6471280a09c74e533a48b3726b50f1f63eed7e80b9365d933d635fc65ef08409b13b348c53068ee11040b93e94302e7482201a,0x1f864e7483596662acfde58feebf07bbf854263d7a9f6ff8d8b913af74cf9c6e9ad05c2f32ee5cd015e1a68975af221fe782371a3c962c68fa74012f781e3de65bf51a80f9ea2ca6d7122d7775ad60b032a4795efafc8f7c68),
(0x23eb242d0559179676b48e059e60f4487b818255409353895,0x0,0x0),
(0xb7dac446bb4b297311c210232629f0440636771720b8de0c5a394f,0x960b16a7fd49e133ad92dd509004f394b00276c82e3df851372037,0xab83be91ca905c88de52c11f51f8a4a6f8a6650d5672050d481307),
(0x1b3dbeec55f4ac7ed5d4d571582f5335e4b0f03234349b6db1a445dd0d65d,0x15fcafb0b84e5b9255e1650c9676cc8c607dc285b2d93a87da1d61105e950,0x139dea183ec6d92acfcef8940aea21d5ed18161047163e48a9231ffe16382),
(0x6f562985e08ae03047ab744b7dbf164b8360941d1dffa4c988c4929bdfbb5c5616c3,0x315dc6556f6ff4c792d3aee183261c58f76bda5ca37b5d90a937537b372231c36e10,0x1541f00bf36b1e9f66e716198e0af6f6eae4317981b3d477769a72748cdbdbca54d),
(0x2e87576bcf067c2a722491c0d003adcc04ca62eb74b544def042fe4db1f2fcdd0ba7ed0535de93,0x0,0xbd8219b3c05496391cd14affd744b41ba921f021573a6405033f7d6b36e1aaad43b882a4b17d0),
(0x3665292b811eccd87f40d085312ecd062af9ba74cf2652dcf37b5799d7f2e5184b9b2107bcba3517bd,0xb2e2668370f6ae37fcc13725f591b6e5ae9634baef3fdee6814da097c7b12f8ba87a7358fac1b97e5,0xd3f39a02a219e2079f58fe034a15094e0e8c8f3f4b75721d8dce78524d6a848fa278493333ebef27d),
(0x54fe1053f9c0201246d545d01cd92059a326335684d2c4020dbec17186b262bbd53bf4ea710091f81f99,0x18da395c98afc14c810e0531770c563397d3c5d14b333918ac60d33cec7c1ce1751e940d2342bb5fc4cc,0x202d711dc8e1071f06c9701e0c7e24cd66e03cef0863b11055904e722cb24fdb790ea965f8892133ab69),
(0x160d032f1c3ebe0ea8afe615a357b9002a1da5d7415686ce2a960b062da69fe872a01735c95dabfe01299eb0741,0x0,0x402bc92d0123357f7642af82ed2a4d01baa272a514f6bc6f67f0d5736731fb3ef296afc452427ee287cfa32dac),
(0xfbe5ec1db193a08c79e00b82faabb9cb097017153fa9f8fa3e1b4481e30f032d0a0435d0030d4170c8e218fd16502ac87011,0x64d1f8132edf7cb085bd38c682ea68dc892e6899725941509ca7c30c8c5657466fc2835a8c7fb337993ce791b6cbec92bf87,0xc13a98dcfc0bc4bd5e6c308040db428de55f87bb1b708632988823a92edc1130a03df5dd58b5d9682056b3278795aa564922),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061bfba8d,0x193db59398f30806ab68e76286ff41c1994063da9867a9f40347499795f5d7559f0feda676b59cadb5f01aab08b40354e5876e3378a61,0x11010d08e20247bb503d4bc4211bcc77d826bcaf894592203acb5f1b6bf18ad2e31e5354a1c2e77b0d83eb0370f5c74519cfcba8fb39b),
(0x8810bf7ae7f4f2524f85c9e695400a68c56d4fff43c9ab69,0x0,0x0),
(0x6707da01c481b5ead769f4a3bf0e4339edaabeabaaa93cf20d013b91,0x4b14c6f6347074ff211e14ea895bad624ad8355fdd31d5b3e7e10eca,0x5c5a6ab7f0ab3d7896e91566104d16c14bb8b5b5b65bec43a2efe98a),
(0x138ded80e2d81e5a15fd147509ea5fb705b5f1cbef1561c23f3c23aefbfd65c73,0x1bc05be27ed8cae22310e81bc066621fead795bf72a5f73a6c6bdf2c216ba0ce,0x1280812136addcb47f14f445a851fa11fda9916324c0f3adea631e24e5b2b30f6),
(0x126d9db9755ffc993fd1becdbb6c0c788eb4091b01728070b4e5129d6fd0bbcaa4e77deda53d8495,0x0,0x90f2aa45e4307dbb13a61231122d1086cf6b44712d4691aa0e9f02aa7a51043945d191fadef902c),
(0x479922ecada80ec8e99449f2124eabf3e5703be08da256afecd8076b72d6c3b04d1f89237567c009a55,0x4051a3fb6a4dd666fab15888c36b5c9b608d7e9ed0a7cf3d7a6a3c61e9532048c8e832800644c7ca28,0x12a0b6ad4e68ae5102ac522903809eadaa3a6398c4c5e12593fda4edeb468d662c570789f6b90381fe),
(0xa35557abec2761ba54da48b039c37844636808984368a1e39576c306e555caad0205152a748f0a732c1f5,0xa0871560f0d83e599a51222e3fc21974d3b85603f4bb021be0d9dacd54e7061cebe38a3602a01305e1b64,0x9f430a5dbc79b1ae5effee0f79d9592d381e662b6822ebfb38e11cca72bea4e95fd0afd3771f7287b46c2),
(0x146aaaf57d84ec374a9b491607386f088c6d0113086ddd051c42f777d5b262e56c4a49a1f660eda4b41f95,0xe0d6efdbfb3b71efa9eb68ce69b36721202a44fcfebe378c207e386dfb170d35a0913616ae45a3e5953d7,0x104467db2d99afd4359f6494dc61605d3c76e6e31bae3af6b9807e87123e89c2df630736f60b0890ec5713),
(0x1786eb00e3a42c33b6f8f138625207f2d9d19c3ceeb6f2ab2616c5f6d4ed912797ee7d7be6b2987665e988bb,0x1608df344862f46919c63b2c2318f9f4b86544a35ef56f61f9840a374d8b51113acea94d31ef4170050636e5,0x1700eeca36ef685c1ad96b5f4ff68de2e9caabd9b1a82aeca7073d23ae9e80417f9c0152f9c972b9c5c45bbc),
(0xe1800e1800e1800e1800e1800e1800e1800e1800e1800e207c469ff4939161f4c74b9c309691db4d9f35c44b5d51,0xddeec1a39ed5123c800fcbd5c6536aafbe8c565331cc4d8b6d6bb2a847e4913a1c37785ebde0eaf443c0c15fae93,0xc31269276508fa50ad599d20963584f3c1c11694929a0eecff0e191b7fc1e68e21385242a5acc2d4a599741af9dd),
(0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000062a99921,0x6190dc1a98495199927e076ebf7be8e55e383466f2944e4cb5dc2e064a596fab90b57b343f96e47b2d5688eeaef5fcb,0x464c02f94caeab4cf28a474af1b63fffc45d7b08840c24e8370303b2cba3248f417578537be3cb55377714307476fb8),
(0x3706a9ce9003706a9ce9003706bf2980d5329b840205d59fad,0x0,0x0),
(0x100000000000000000000000000000000000000000000063679785,0x0,0x2e4576d2cacad6d6a2c5d6a3666a2773057d6474a5611c5eed780),
(0x16fd34dbd9f93e3dc32f6defd305a3dd60a6f054c7111,0x0,0x0),
(0x200000000000000000000000000000000000000000000006423a4d9,0x171e6634abc43ab6a61ba9056b523e7244675ce967e0aa7726776bb,0xd458f4611a04ddc441be9bcf56663c4696c0cf653c7170de6b83b),
(0xc2bc19d32c91530eb2b16dee431d8dbdfdf462a3589e553,0x0,0x0),
(0x9864f16abb20e32260d5ab8223625fe361a09aa7f345dabdb5e1,0x0,0xe4fc772fcf2cbd1e6a968200d7a44c4dc800453a1b6d8dd9f53),
(0x42ac299eb1de635f0a5d7b08ef872472ad1a3418dc9fd71aa86027,0x1cc8e183371a6705e57a5e28405f5c19ce770ff6a7fe2bf58d23ac,0x3d660f5ab2d4168fbf84238734a221e103194eaf65391d0c2c18f3),
(0x33b3101e27f61523aae96292eaddd76adb2034ca034e65f206eba72490b,0x0,0x533ea1e1df9404e2544c3bdbf5c558cfe21d8a5d774e64a30457dae84f),
(0x5a795c34c5eea4fe6b186c811b0437df025759de1552c443aafc8563e22b,0x0,0x3dc2ba4be1df12bd9e80be45ee2d8062d044b6d8b4170aeed3d78889fb16),
(0x3dae5fe82c76f7f54174492d2eb2aab5254dcddeecfea82e1f6c455cdd43e2c0b,0x2f6550939e4a2f9e68c85894243f711d3716ad9ffda9388e83c6ba27593bb6e42,0x351418440a52cbdc32e1ad6db67ca660947f37cbbacc81d765c2266016b786793),
(0xa7d889d892f7044a4a310f4a4e7c5ea6e31e508626b1024efba6b3ead46251bf64ff30e70dbf,0x24c5ce4550adb49911398aa318ce77e8cb8ca1db515bf96743e9bd179b5bbff52f91041af425,0x190cd801440afd5fac35b894d2f4b21bc319b26f38cb6811e3b686a03c1d069b0555fcdd7877),
(0x3a1e15935b1bab4699e652988972f6ed52bb35af5ebccc3cda0e26334cf057f92c0baf4f601972bc7,0x102f4b0422a6d2d57ce6e2160b7cccfca2949e59bd643da7c1ccd2576f6c92c1effacdc8da122c7ff,0x89bea400c01d578b4a019a1b709a231bbe6a081524ebe6faf470a86652d7a103b598788821358988),
(0x2dce3595701e57acce7859b6924277bc17f8be17d975424181078430701b846f5b70ba47877be050011331f,0x19505fc501d6aa912d212c2ee376a13577bf5a9582477505092ff910c90404ef1efcbd06e3425300cd4253a,0x1a04b65accb113dd465d1acef460bfb69cab2dde756b4f2daa193d6ff2c8fe0219db3102a927c80cd7519fd),
(0x10733e5e5af3e59c9f6658b80126bee01cdbe4c4b0a88aeaea4c93bec12b4c8c6f8a4947388956b8d8d134d5a59,0x8b3b847379f3db8bc1f8c02b8e9b6b5a62a0c788a50d4548d62132dd1060b6f2a9d7e1aa477bbf0526be72f4d9,0x730619caae43e93108f7f9450f9b5ca0c2935b8a26b35f47f67a995f3a9c73e8a26196724c229c61f3a0275f55),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063f14097,0x3bde3aa3e8f64c72eab35c718a13c3474c4f2267c5ea5efead1a49b537516b6b9300d414d04625fd92c9d4b792ed8c469,0x140eb63b565ac9de85d3e6099534bacbc997e7ea6582148c799fe993f6a8f53fcbbb89caf19dc6e22597a2293fff2d58a),
(0x16799792dfa4b7514df60a8f87c7370db2df7b49,0x0,0x0),
(0x1da0a2f3803b4145e70076828bd07b90a4c272e58c75ec51845b,0x115ee957252e64ea7a0e8a7486521368450a42407deecc61b607,0x65a6d7f490753376046f9fe82df44b7d5de9b89fd4874140cef),
(0x2000000000000000000000000000000000000000000000065b4fefb,0xf02cdbed6d245936ce21f30a6ac5fbcc2f13cb3bc8ca69c9fb9bde,0x7eef6d4cc7ac3d204819fe15e0e4924e646ef224669e94714b024f),
(0x80c94534dd21792d4c15a29318c663821abee175857eccb1d,0x0,0x0),
(0x10000000000000000000000000000000000000000000000000006807584d,0x0,0x666b598db1426cea01a7054d3c1255a541f6b541783860ad899d66fc0f4),
(0x3bb289101dae492ef47f57d107f46a0b0781c39159532083,0x0,0x0),
(0x8a14294cde476a272fd00714d2b23dae8ab58d29d143c6c1808e51,0x9e377bfa65028e322c846d90030d65b0d24db8022e1497b2dc539,0x45df2204809a8e8f999914a1f79894488861052f93afd4176f9d25),
(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaadcf059ecdcbef4549f166518ad1e65,0x78d7a745155bd036beb297e843371a757a2cc2de172693400e70d455128,0x3a2f6d72eacb33a8f04ef2979a6ac7744a87dce3c196586d1e9fcea99ab),
(0x200000000000000000000000000000000000000000000000000068c7b691,0xd8653bf58ece30553bdeb72918057cb39692095404fc58bb09887ca3667,0x18cb08f33d83d745d2333498a59687d35a70160479bdb1f7985f2c018a75),
(0x2437f1189aa8f8c3e066b59005976b5fe52d46960bfd57058fd,0x0,0x0),
(0x42d698fb58b59cac41d05aaba7011d618197c1e01aa2ada0fa60f9aaf343fb5,0x0,0x2e0a9552e4445b3a0785fc490f24e5399398050132883263467e302d8de21c6),
(0x259edf048b505d1dcd8563cc69328cc9261c75bb33db2a5c3bf7435c927f6fc67ab7b,0x1bb5276355f6c05bf943911e094fd47969ea5613b52241d506f1eaa5902efcdb7ae90,0x483963aa32c16ab97bc79cb823640046bc308eb0e9141f222e85588593584a1a44bb),
(0x6b60f347dc04a5052376d75b85ef1fa955c2dd663a87dc77e6d66fcb275bae79f7d114e683,0x11cbd12b0fad8b7da0068659ee3dfb73773d2773b4292349548a922e288eede40de59873f8,0x22f68ebb75c9e96edfb81494c82462226737a73e7248c39a71a761137411a0e08022c82b99),
(0x4604905479731a914c346d0c6ca2f8fc83252befdb5bb39dc6d3f38321c9797e3e7e31c6302cabd,0x29812403d5dd094c44e79bf29ca9aefe5de9f71d099980814804e833fc8a39a0030c239f8947dfe,0x2e1da9aa9b0fad57f8efc7688091c75664a7bd0126ad6c253aeaf093508d192f27e51b58284caea),
(0xa2d308ea91556d9e36a8423ece7994e6a5b167068875595a20d5e4f8c70ca82a3c558ddd735052a39cd,0x36337fcff00312464f370aab553bbd7604f97ccb54b2d831539c984ffbb030a9b887b3e2e9b7615dd85,0x884a53c22908be5c34afaa82d24b3a34d8a28d3c5c4ab31279c14d3d99568a80cf2e01fe24051b5a5d),
(0xfef6158925307c0ecca4f1f46aa7162725e821dccd07b2efb870f6c3341b8f38798edba73528ae16e0f7db06fe42b2d,0x890018c8e27c91bd9bdffd8629808fa15f60d25ad120b7498deff9bec3452942ffef4572c53ec3c5585023c5c10fcf3,0xf0bde5253267e3034e8b749cea962846db3b8eaf85dff74a555ae65c6d6bb6f8e5ded37fcce69917fa5bfdf6c480df5),
(0x2fa951473185ca23ee9de882b11fe05a3be5c42b42f1c211ea5ee81774cd950684b45a87fd378def5e497893063b922fa011bd81ee9d,0x2c2341672fed65e98ecd9cbcc3d7e9ae3a030fb67b9a7e899b1e69572bed508820c73e1353e6f28b6134ed12048efcdcca1a6763b12d,0xe9c8ffd8f341493fc90de4bc25af0d5f2874d279d12512540e1d6b2fce0d8bae07a6436bb61794e8ffdbd48408dc65c7a8db30f1d3),
(0x437d41974f9ff2bbe16299bd0fcfa32fc5d0da47424b554e5e5f63a942297d3a95faed7af98d1012c67368f19aa105cb0720fd62513761d,0x19c65983f51c57a596112d4c373d2fc5a0d3332ffd0a2a8ce74b343b16b76e454df7ee3b5571b0d57facc061c30fbeb466c5355ef091cd2,0x38c35812ecf30c5a81fa7ce26d433f1376c04aba13d58c9194f792908f38461578a880ade3477ac019191d46f8266af89dffd7b267875b6),
(0x329df1317bb7f60ce909f34dcbdbba63d45ca3b571b87ffac6c78abe41385501a6997d2bd26e0e41efd8af66708d1cc276bd80067f029065,0x0,0xfcc58cbcbeb30c742575e5820691e34a728b4213d084733b7cf323a55436ab6cc8898c1708ef29edfc26c23c29db4d06f3bd5668ab1f156),
(0x2257d519063e2dc6fb51748ce30e3f32c5e9845a3613283e5e359c719ba8ea8340d6f05965584278bff948601225dd37514619d61dd6ed16e5baa3,0x0,0x13bb3a13074e4b1284323e872c4e797b367eb6fc80ec8fb1ec0dfd7b2df046856e096313b8806b10020e371442071fcfd190120cdc05610db0576d),
(0x23dffa42259b96837001df04d6445f4026899e6198a5dbbd435b165994636ceb8c978296de0dee72a651ae6228d465e760a4f5f1562c63cb96b132575ed,0x237b991c5ce0fdf63ef94de78f7261b2d69769137404cfd6df54e6183bb0059b86ad76f41ba84084dd605652cd2ccb9ffbeeeef2ec2045b06936da15d6f,0x1ad15e0bcdbd2e3321b3904e944c581561e18805887a07a02ff3aaf4696fbdd4668786d94156321f4f5777dd09bb8259c2be3c51ac87ddc2c766acbac4b),
(0x231ffda31d9df8024e55dd38567fa5a7cd8155ea6af4da3cdade5cb82eb0b66fed98e8d9c197f67cd50c40e8de34b8357e538a738432b2ce1373d4253c5a9608cb,0x1d99c45b39bf6ea68b2e1299635015d5a018dabf5fae2d9a84e6975b45ba6433cb86eac864ac8ecc954ee712f56314c8d0e942b4b8675a37563ca5969de7e43909,0x21226416d84bd9bcb76fd5b431b3c5a640cc11dbac6e125273b961ae6fa6f25b99c2638879aca5b1851cdb9c0397911129e76587d796d603d9de288c6ab6cde5f5),
(0xdce73123d84379be80a801444ffec7d1526f665444a7e482b87a731e55a35b5bedcca21bc284af1efdb836cece4c6c8c25c3ea23b20c72cec589cd7300f5e2ad875b,0x3e33d4e5c79ab5bacaf9b1f0d70b51ff20aae3921d4e29fdf398a784dd31cb5484c7c870ed6471b19fbfdf8e874a44a55788852405a8eba9933059909bf3b6d8a3e7,0x276f20f1e85003fea3dc1c12617b97b9ae05c925052e808eca72962bb46b89a0f1d41a6a56812bff8ea774da73a5ec091df5beb6291818a4187e7d1deb73731c5715),
(0xf3978d483af1686d2b5c7abd1f5ee6c0e4991cd0b180dbc76c5b714619ceb98da903123e943bbd31298de54a6d16b59ef92df13e1d0cba6909db7dc6dc867a4ba2c427b63,0x16b887176a3ecd7079c3e72e75b6656ec3e623561874102cb533e8c50d9819adb8a5e88a648679e0adc9d5cc1c6965b9035d05587972090ac86b0a10cd67c7874c48bd9a8,0x543bc270e8370533462b85a9c785b5918b3348ebd609401357f59932a435ec466cb3386fe6b68e97763e3baefde707b197dd937efbd1516b84de67d542b7dc0f1ebf9001a),
(0x1b6a50ea46a4c08385dce06f12146876ca7650b187932f7438aca65e8e8a6f6b7ecb18cf7f8ea44a392818abafcf1b93a0dcd22a74e2adc4e6454349c85da152ec48bd214b06b21,0x6098b120890d12896c2bb2d1795990988243299bc6e7c3569ac77fe7e19fe5010bcaaa0e2920d0d364192c8f20bc5a57eee3eb558290cedc8f30f2ddb1d224a753346361575743,0x57e1b9b0aa4f85206ae5c0cac8b1a4f60c1c99d2f24871dd49de4066a8663a2c72288c392eed4d5f12249965153a26ecd4c6f0f04dce621bbf0c4ec88b5d0db400f84690c5a55e),
(0x1164d5e85e92b32b28dbf08758f5d65c84cc79bc7cfd6c6f97fd1e6cfe4df3dd4e3aa6c1fba890d30aba690c1264aee838cedf5e9558e4080cf5fc1044049542e448164ebf1499ace90109,0x0,0x300bf8da80c4e6feb9bbc2145405fc76cbb451dcfb814090bb1720a28ddfb7578f0520081bba08f4961a1dcbe8719d08a978b72d4f9517a391571349823cc4cbbe85fd46bf96714a6de40),
(0xbc3546bad1087261199d4b2c522a145698020b9eeda39647bfdf9b2eb2ee739a740e8b0ee94bd0cdcef81ac7fdbfe9eb5a84cdabadd75cca057a4dd12d1ad5292a4051f4a57611d37fc71e0f8f,0x0,0x7844d0c5d2fd37197bd0c18030123619d82f16b141d2e05d5f0f5910f4c9f0d12ea2df93d9e8cd4257b7c1e21c27cb795d51912a9049fcb6aadf3390c442fc9554910fc1c21ca428b907dc1f91),
(0x230369d25a28801b6a13a93a617da2fec9d946d5c67511bc26628acb984fc4f5a97ce03ea6cd94242971ed5085419ff0deff6448c56b9c8a9188ae04284329f5bb34c44c3dd4e90c15c8b1e218896d12885,0x1a180144c9cd3e8bdc549fe863ffc157ffe0afdaf82e9a58ba4fc4bcdedd4a4ce4c014ecb8f77773ee0dd8fddac15f247461ea5ec58e52dc19a10c09a340438ad90efa7b1264be5e61390628fa5b1a77ae2,0x11311862b594724f430d1801f87cb77aea987dc2779e6a8fe7e694c477a8b720a63d622742f587a0bb16ebd9c32dc83c2f064f9ad55f4dba1ae1b96afcc67efc79852d8eb28accb3b51a7d82c8fe454a63),
(0x726f9fa8c006570930305b84971a239953cdadc5ec0a079161ebe1caa80f45a39e331cfc9c402559706b61e0217aa75e14f42162059f393756801a227bd360b8342983995567bcfeee568d80946d6eedffb958daba3,0x358baca0d5f6e33686f8fadc3a0cdb5b100c920b669749340c14aade1c54c73862b5b81dcf945f6cad10756f48000150a3a965bf4a029ca8871187029ccf8bd529641d9b2db2b49c8203b927d114993c342d9036d14,0x6682e4b7818511c961f8d113510fbb8de05b2f33ed019b7f195f4177fa80a56cbf81038e108ebb1c3a6d9d6f254ca0728886a2bad58cc2582684277dfd5a654b20aa3b40642d3533a5290bf01c0a74f09f72ee826b0),
(0xf1035908de541a4448ee886ed2603c23870078d08cabeb8a4f74532cd94d1211a549f437817014e94b05184cfe58326aaa26c87be7c863ea7cc49251f4c919de80676cb56074dd531c47e3589bbf7290366a0aaa3cb32f7,0x540c6e3368fcad3991d32bc8fb460389f35602a99da3055ac8612d63eb0c8c4126937180e46a3bfb10639c204494dd693405c8a571e4f19021cf831b3bfaa6495887de24ad807c69c8be1e49187731778f6d7cd5ed55e21,0x2d90c0b53c024c9eea6be78880ae5893661caf3f6f01a93e31764fd7fbc6653e27de884517b202359e0a1c966b93114e63e22a8f36cdb2eaa60cf651b909d47b0f6efbeee6935d024b2f75c4be3387d7806aa6442823572),
(0x4ae79a5bd1990369d8eaa246f14208b0caa5158c50b82e642c519719a04903ed9beecbf6802a657fc160c55d6899c5c0c016a6583a82225ebf84f8a89444c99d46aaa828891088de0d00bfcd77b160b96d4c4372b50bae53ed,0x0,0x27a1ac38f99b60ff152fba992db2cc9b938c39fdc7fdbf86c74db70d88a138e92eac37bc2762d470909cbf1b07589a3e1d8d656bbd5f6e9b9bd9a4e3532ca7bef4bd31d564334a31e81b7f07467c0711b99b588bf20760235),
(0x7d7b189c1098582a4c1100764596dd4f7d4954574a122de4fa5cd14306c24ad748bcd0b88f229d615d7d2a27cb7fb66db22cc535c43eea9c6c78cd428192dd5bcf215e1b0f7e29dcbfafa3f221c4cfe73cb832cebc155da5f6ddf0b83b0bfb5,0x1e4ec8b6bfc052a97b8960dab249a7f04139ed0eb77a48033b4934e91c2b6fa32a092455a42aad7c2d017ce2589204d8d192ab63ae491dcf0c974e2d9a754bbaede34a2d205ffb56711f247225df49a58acbe30797e505a40924d61fc54d2dd,0x6cb124c8f550ed3329c23c05a9a0e8f5ed2402f5d99afe71cc9b444e1958ba8827e70e7c645947c41df04945f1c7d13aa26c2370a8f412858b78b6dc0615644ee22c14e4043a3b72882fe23467e30e69d3f67c3ba469266e5452b0fa6452390),
(0x1ecc3106bd5f9421fcdd92fc46601309180a0930ad2a6542e0c122ed8b84a495abfe614ce1b97396265652637f15efdae4d62e00fe989167b46313434208f21664371527beda0b9ab07d348973aea18ea438a2cd9ead44bb6e1713cd6ff1dc3a1c59c00d,0x221af684c4b9469bb5ca92a90cb33c1208e6398a30d85a00cbb452c8e745223eb79e0bcb0a96f67a92dd08fabfd20c0550d040a448643d8112169c4e77e1896c3c75e491bdeaa9ec76fad2718e1ebd61349e49544ab56a194966377571ef87949547348,0x95b8cbf618a1358a4a46d6d77830e88b3b7cf4c4d9478229c95ab9c8a6facf841d35eb0709dfb7354d1cf9638ae12a36e1868172a73c50ff49f1e256e0c24d0d5398925c8ecf8cf13676e59e369dac628fbe315ad3203f50949cd0b5c04554b0c93048a),
(0x1d628b7a053bbde34ec279e651de74423e7181b0c4b207d7c8324b39b59de347931587d77c6873424db0689471b1ebaaf21b5056d1b66cdc2cfeb0eb1f47ee5741638c6188157ebbb339221fac0a80378334701d7e077910f7244a934c6f6b6e80556ef00b11c0f6b,0xdb84695a8b753b5fcccc35e6ee655220cf84f1824e666306ac68e53b6f63abc46acf4ff13865e9eca708f0f363d94c30d892972cd0c9c172c02ec84b18dea293641134e00292bb590cfe95875ae79a561e88d12a159130695b99aae363f05f2e237a6f598a8b98de,0x4422fa3acf14599e3dd1ccb34d09e8dd206b010b9f25737b29b79f5efa7e56d16a4b23de9d556f6b39c1fdbcac023c10c4629d2eaaed178a49ca36473f48f9fd130a0118ff539d154f3b73397af163d0158093924f4cfab03562abbf48b5f7538d8b032f07943c2f),
(0xa32ec2055b1de03b0098070fc1fd635566f80da2942e3a910b106e18b3f70d119020cece9203a9a9acdcc690ab73086990938baefdc7b72c68f3629c62a698c6f2cae65bfae2050ba883e7e29bf80d597e4f75d33921ccba312701cde877a5285b2fdd41020929e5af39037c1,0x3ebcc00f61969f985c0f6b29c2052a3042626b5d3c155c2a38df2231af018d1c5bc4f80642c7d1a52203589e9a9a1d35c5005b49c7d14f6c9b16a295a9e3a2dd9ec48a1d6447e144c74ddc77457a5b51f8f24bbcac44f73a2d70888862b6c1e32b444e2a8f12b9b1f9a668c40,0x43354093765bb70417d441f1e20affa47c7efe4fdee83e2c07fabfbec74e1e65c18936b00f2127c9296b9a2850eba5c18c24b8fd1fdca104510fdf74c38b58bb0ffae240633cdfca18ed4c07b6177ae274d80aae03dc0264c59d9ffe9b09a787431f653284ecce5be66f1d88f),
(0x22dc0d1284e6f1d69ab07a022dc0d1284e6f1d69ab07a022dc0d1284e6f1d69ab07a022dc0d1284e6f1d69ab07a022dc0d1284e6f1d69aad9896b2a009d9b40c20ebef24482bda14c6f453d82995bf317a62ebdb99e6fefeae50a5f66ba60828a5731a07756749701842a2c123df,0xec0a33078fd9aa781ce57830c36eead87fe45d21baf8e4da1a62367eafb06f9845a6cf437ec2f4652b620469b2f919ff3062d664b1496714217d8ac76089d11adfbc25da6ead23e49763cdaf72ed9e3c8e77a7b7a6d3f1fc814b339f3173604fb79b824e1e8f73890b12a7c4784,0x1d952909eed8194077ef9776451ea7733f651f7141fba64da01e41ab4675ff75a05739784deee63da02d2d09f88c7aa4137d77f18d4f639c6c5e118aa174028eb8ed8799dc94f0f54320e4906aac3973dfe02e7f2e4e69f1b213eda5aad109d46af4c0ea9a61b4850e52a966cc89),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066caf53d,0x3e9236943404c267b6efba09aad5639c2a822dd44bc50e9e72d640a592dacf554f2e278987f8913747c3ab21c27b5fec36e4f4623d9ec79de8f7c250ff75544d5a4ca8ace999b30fda3359922e745b12597c80f2947e56643173141b327e44cdfda83e447b3b263be7998b3b703868,0x15590e1066b943bbd4ec9b4920760028949136e505c8fceed5c113b6f6f5c7ab52ee675adbd268fba0ef6832b1b59e385fb82be677142281ee6fc1d6dc175aa757e21e48f157a842e2321a2d078772bfd2d50e60650aa6aca5f27dcb0dd9383847b84cfffa3f54ad3c7df6cbb152f1),
(0x165e29e24e6801713cc811b80855bbd4ca794c2a2d48c661ed,0x0,0x0),
(0x41dd25b4b07fa0bf3fc9deacb5f004d8270f93d3659cc857d7c6d,0x0,0x1ef1f31caed0ccbabb52c701373c25a1e53dc8b044a8987af73ea),
(0x225d6acdd8fbd9a3c60a9c7b1daae007f34f0944451465f483f099fbbef529,0x5cedec86f1dd35f86ee9f5aee583027e08f78e971ffba18298403f2a9f3ac,0x14b26f194c2c079c27f6e13e6442dd2ae3715ad806ef6d3c0d48b57c783343),
(0x88c1d29341fed490011ab0d0b57596463b3b333280566da30d0faeab2d7d66f80c173,0x6dfdaecd32a2bf56fe0fd8a9053a8a06ef5e51daca4e2308369c7515118cc5b1dcb05,0x1e8c73579f20fb582d389fe5e8c310d954081df04605a2f98405133b0053acc82ca0b),
(0x263b9ba15bec4868dfd239293a77f130f231dbb23858bb623a74ff7afff295fcea643b78c572731,0xfd7b03f9bbf06a2846c8de36512769e4e67b61fb9633b0d8e30d336eace9de06d30731f8fd68af,0x126e9e1affca916b09a9ee8ce5e452d7935674bd4fb88fd05c522f46f210079ce6c61b2bbaa1dcc),
(0x524a4bf84cd98fd9b9bd7907bcd8282059494fdc8033dc2b4479abb5a23b3ee7245b2c07eecc61f5b,0x469ad6fc9c0b2bfae9c431a75574d6f62830378573e5e17bc5f528ce53856d54645757d492a6dd4d0,0xf641fd6f1a1e1de94479ef1c2fdf446765f8d14e93fc73127002229c76341d8da2d9272b45ff6460),
(0x167e9c68eb2a51d1dc7cc4a9e45893149fa282600a11d6b8dcad5f4af44422539a99fe6a820b2c3eee90b90f,0x1649c2b34afe12d9cad95d94e36565d767d90bde514883bb752c1c4516a7f0c180f3b004aedeedcc87feb695,0x124738657f4abf77ad2af183d15a0ae7727da5cfc519936256f15ea3a15fc15e6c51a0dda89047459482d0ab),
(0x59fa71a3aca9474771f312a791624c527e8a098028472de3fcae265ed740506da6a6ddb6d1cd2c59ed280c85,0x2b10014195acfa6d7245c9dab8f4cb9ce0f47d0545968fcc68ddbcf11eb7a8c940d13f2128cf59f2fdba0d04,0x1a9cb0c607db6efbc55ec873fcc72617ee8d239b2fe1a6ea844ad893e242ba7f214a8f9d1acfad8d297c18a2),
(0x4b0c30892e003ca0374ad72bb084bcd4b8740f5872e02d8a95654f97c512bb5da3f24f59d2436651aa0e48532ea5b,0x3921471e419ef58427b6c5a72c35e90f40cb9989607dea94fa93acf93170da23c28cf9ed2033e023079913bd81920,0xeb1cc0099bcfd72928f82010f99406d89db5eefe40d0e71bd6dccec44a8e49cc331308be03625a91ee40052f7956),
(0x21430bcdf8ab9a5eb969934c2cd8e0aa1ead6e62215004273fd94510d01d5eb8dda3104c8e232322f72bc136c8778e56c1,0x425e5a53bc4f26f4f6f9a70dfee68c524b32f68b1e52cefb389d284fe0086612db11d980df2227c9a33298f675d6ab49a,0x1677e2196aa446a765eec2dcc2eb32ef51651025a89ba76353b5c8ae095698d583299df6d0e2457f8e2e581966297b25df),
(0xa9d14d4494941d219c9e0305e8f743048a9f728f0013853463d0b53678feea082253d6bb373dbddb3452362d6d3fa66db0b9,0x22c77052127d90f081906829c7384f477e5b77259c423ebe211f3c7d6c2fc05f397c09c6a449440526758f7c294763ce00a3,0x309e040b4e51455cfe60d23dc45e5106ac5a20825652647548ac2460ed50fd303b9d43dd6efb29f1223bdeb053b09e9b69c5),
(0x18affe408cb6c39138a30e88d6461adf330e9c79142a1b8dca4f5e73472082a1dc8efc8ba5b0f6e1c0463ebc68e26df605178d2fbc6f,0xf70bcece7b0192a4fa97061def90b0c95197fac2a0109aad52e05478864844db0e8e3bcdcaabb760aab0afb0c327f092f13dd8858e2,0x813dc974610f06ed3851270a8bb651f1762b9b378fb927923ac919d045e9a9ad37a86d518d26e778da65e5217fc232be713a6e3a95b),
(0x63cf88eef8e6e8ac1ffb3bc33a4d6ea4636c129d84863d6640eee2e6bf22a8a4178d300a5c32789bb6cce9c42c453863f5504ecaf17ba9,0x169cb20c61edc73a0c9631f29ea083dd7a3066548c845d1bea4e66a97eb7878f426b73d701b0c77da78393858b8d2db2badae8c78f8cfd,0x2f67322b79d3bf0951ea7e9ed57a473caf56d27977a7cc606bab73ac1b18255c14f1e01a3160bdada1b8676375c4a24520df2d4c58ef39),
(0xcc36f791dc61d3f0ffe66c96804a532e4f0d162455ee5bf7c97637204ed2b1b2a2d8f882116c2c2ed418fb7d9e31d55434d795d771b3c623082559,0xbea082de3231a613f46d0ebfb71f93f7b71054e52618a33ef1e3ba7978aebece944ed2fc7a344ce9fbaefe83963ba8749ff9fe705db3927f8fd5eb,0xa2427c235c43987286e6cbeb32dfd74ef4fcfdbf53f835215bed5f3d84a29246e2f87c9e5301efe1ab6fade1be579306dc8f52e15849e99b225664),
(0x27e2bc5a7d0b1b6511fb0135650e843f0b708e5318c88df6655916c44f65f0cd79ae8d7d745c0174ca9c8f343bbf0cc9fd20e119819c71d1e1d0a10d,0x19ac165ab3ebce9bd6eefa840a58621eebcb00f8124c91a829cd86b11f1157d06f90e57bb098c307ac2efaa8598d8ee5afa313fc4f97b057afac5f86,0x2602b0789a1b23623b904855a5a4ce68782def7370fe9ef3dda369a06b10c6a76a8d5410fca571eb24ea256c67032e320b1ce8f7882b275a82af6353),
(0xfc5a949f729d5a4e161365b0d31410afd9fb45f83905b324db0e16338382ae42ab77b6d0798715bb7d68779f76391aa205594bcc83c40833c13f974e5b1d2a8e8cf,0x3ac5abd0edd1c67b6bf94049e3fea6518ca03d1923ddb7da557fa369a5acdc36f74e91c7439e22b0b8ef7a9b722f9be97e2dbbf42bc6bd34fcbb2c02e7532a75d12,0x86626ed2fb7ca1e47b46e83fcfa62369bd60a9cd77294261ee5ac99dc3b256c92d6949dce75285ad38de495ebda70335bb54ca23869b5de0c72e751c57e900484c4),
(0x237cbce66c1e20b2fb1aba4cddaed258baa755d6e804cd312ecdfb1f3e7e60816034246b1e2695883512acf26d898e5c146fe02977cef955f2d766dd4a14b8ce73f35,0x6d68372b1551aa36a544edd70080fa32ccaf0d54eef5c0824f1817746fd3273d955db520fab2c7b40f39e9803974546f005dbc9eca172e052cb2e1a7d7f70cfa86ae,0x1aa98f4f8cbd01cfbd6ef00d46e64c834d58caf0f38ca0ae84d36a418fb0517073ee237ac7f84e15a234c3a708acabbd8ca828b956a2d4da88f66ec85e621affc961d),
(0x2c5bec200725a8dfb9e168e0151a86eee9512b4ca206007d7a8179e70e1df8a1b834430efdfd07c9111aaef30fcd075c367dafbf298aacb68a1b7c5976b8210b5b5005,0x14b9c8114daaf658bdff8bad6eb1f3aeb354042e86fd71c6f0b868aa378ec9eb4b034f1e092754bbb6a06ca9a23e32d63f39cd16307d5d8dc968f62b4d9aaa525e9a36,0x192c321a9285849003983686b1dd1a562baf689e2ff16032bd2abb1a1e60b7cb5fa6e08a0d8615bc4cedbeda0c0b9d0f4a42ede603b784f2e21ce663a643b7ee495283),
(0xe29a671cb0629a4738ed819d4aee2db06d717b9f8d6186fafe116ff898768cbe281b3218ee12449da8d4b7649ed8bd19efb03c2055bb2fbe90d952ea7e5ed319d96e58c9a7,0x0,0xc0c227ab0f3359fa074787565a649c506dacfbaa304ca3bd58e8d95abb57150158faadff46f97f160e41a33add8eeedfe83da8c36e866de66f7a4ca5ecf57adc694df86585),
(0x228585b55edf0580d9ac2ebef66a48f5e0ac49d54e89db903cb4a80edf3a0f70f81c241b5c03cce7f7ffa66068fa9347567c281fecee113abcbdc55bf0077d59b0ca198df6dd,0x0,0x186dc181d66a05326af083843a42c875b7d515be2174f0280531ce5c7b1b7cc16f0b9d58830b10dc5b1e8a6aab6cd20a144b1f2219f4b19a021b4045e4fe0f9aeb83424978a5),
(0x216ab82caebb6db54f487ec4204fb8f2605599cf91dab01f8c522a07e52d0559bb23cbead5662da13c8015f866ce7a311c30620e5b23e532079b29d5cf93a5b13d1a237754f8a66aad,0x0,0xd6254fe4645fc1ca031826cbf63159803e028c5e2768869ac531b10a5c9f42262f84e86e4f9eaf7a19480af3d433571424cfedbf37f740418baf1696c1c3c7937077fb015af540feb),
(0x1016a12b831fbc918a6ba707ec8e61cab0e1364d2ef8894b304e8ebc4d15ecd37358fbeccf1e2c61075b4ac3923e71f3cb789617692876157d17f5199810436b8e3d9df27b3c225f894b9,0x59587ca77b5b3e7c6a88be49e7fd9a6225a1ab5719829e90e4bbfdebdb24ea32493e688325fcce20fdb36090ed6dbe361bee2ff7e2996f298783f5c53d095ba23bfb34b2c086ffe99c1,0x9dae4914b70dfeedb9753b5be8889938b3034fbdb835f8d28bb1e1b8407c97663b17a766d20579c05511735a026f0d7b35c5c0854cc461ff029f2ae106190f3b753e612c91a8f2d5197a),
(0x560bb5b5ed6c12fc328a627e5a35de7e9cd279ac259274fe703ac74bf1ecbbde7a46e7be006fd26eb3d295be401621b15a746952c6f1b7525c1dc03c3ff766bcfc6740cdd6c2c9cca39673297cec1292b1,0x5f89b51bb8ccced9c86f789bc6464b7bf0fd5b9d0e8781f4bd52be34679b333fbf8da800f716b67f9295ccc23db1e27cbef3cd75bab1c4f56215dc5ad9c914a37f4fff561c533e5ef38c7b514dfc77d4b,0xd7785485bb0f9486a3446cf46a6460285f3d7af1a56d8d2426d730fa422f0fc2498cb8bb49b01c2ea720f995d7bc18dd1617241cbc7caa007f102926a0a224cf0b6fb922a2ab8bffcdd6d94df6fd3c7ff),
(0x92fce0d85723ae2e71160560777a25a3a9444b78e1eebf7ae5176892ebb4b6ad7c413fbfc21f0528bbd2df6920e1c032893e9c40ebfa0171ac612bb82ed7edb07cde67d574a71dded40fef707b9089c5d754b,0x7665699646a75b36435b3cc57ba7b07e32914a9b3f825a3e26483950c84e127023ed382f42288c53274c4cd9cf18c48afea07776fa4f0f7b2b305703a3f259bbb82e79f64b9d2527a0fff503e0c444c44277,0x369f7e1c729b7c67d4fe754a17c1c576cdad1c9ba6cead8132dfedb6136851d794f8429e122f660d6859da882cc7107f167c60b0e9da8524194009f2b9f040cb2ca8cb9f6bdaab88cde428a77e43c1a68368a),
(0x79305f323e357dd84615891deb9a8267846ff3f5856b810b7b50df208986a911017299ad2f26e17dda2a58c870524d9490a9b21165bb753a699abcd5531b91eb2039050e3104dd57f6234eb7803c22e827ea6ad9c2d,0x1ff4036c0c7bb4efa2252238b5aa939227876665fc2314220bf492c6e84f730e7ba55182ea704cdca72ccaf92150167379a1e56527409d91f1ac47137c7ccb46a39716470d6c642db46629f60f108fe881c2d6d46ee,0x322bdb68e47043b36455283acb3dc814ba808dc17579dc2f065382a00f4a6d8e9b08b11c2d358b1393402ff33bf0d44a3df4ea5d1ae316a74fc2edc6487c7a698edcf51b5817426452a04bcfb1c5ae849fc1f26407b),
(0x170554b62e4fda8228f08726a276fabc7b1ce3f4341a0f8dcc7f782fb8c044bf3d6f63e11b69fe3df9b9d1df0ad9d19e193716dc1cd64fb0934d0704e28a635bfb1d40c18d6b527c75b8a10ff3caf39d1efae0c38d72c86b829,0x181d73a4bb189058d15489830e15046a29dce582f755a9e7b951965735f6498a956a8f044bf66f17a9a6e502f1e4e6feed3bab2059bdbd020911f72074c13d560800ff2d56dd7d6f3d8384a31d164e2d9ac7df72618b8a2a9e,0x12c5d6dc9d32c2d97c046e6ffa763bc1b4d83fdd81934b12950021d36500469b2f9867c9eb31c9eb94a8fd6e1cb8046df8ec6555f5a12ed7cec83fa00cfd75cdc8161b63af62a0e878e965981087a7c7c6c50582688763b2a3),
(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006868cc17,0x2972d6afaf47d3c18092e05b1148b9178930a6af399c6c68d7adff58281d74f89515170c210f191ff5bf62d55ad95add306edd73cf99a20084e9d5622f69f30d05a7ce01178d17da8bb3d10f106c5382aaaa442d3979ed9fccf83b6cd,0x3e2cf59e4e1a1f7093011bbc919487193e880dfb0a0fe68907e0ad9188c30965275cd85544a37d1aa8797beca8d42c23c49759d5575bcc00accbe23d21e0ae359431bc66d7e4917c3afba9e564b4da0eabd90710874bee3d83b744afd)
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
private def e0 : PLift (validTo 12) := more beginTable 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e1 : PLift (validTo 19) := more e0 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e2 : PLift (validTo 27) := more e1 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e3 : PLift (validTo 38) := more e2 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e4 : PLift (validTo 44) := more e3 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e5 : PLift (validTo 49) := more e4 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e6 : PLift (validTo 53) := more e5 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e7 : PLift (validTo 57) := more e6 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e8 : PLift (validTo 60) := more e7 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e9 : PLift (validTo 67) := more e8 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e10 : PLift (validTo 79) := more e9 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e11 : PLift (validTo 95) := more e10 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e12 : PLift (validTo 112) := more e11 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e13 : PLift (validTo 125) := more e12 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e14 : PLift (validTo 137) := more e13 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e15 : PLift (validTo 145) := more e14 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e16 : PLift (validTo 156) := more e15 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e17 : PLift (validTo 176) := more e16 20 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e18 : PLift (validTo 183) := more e17 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e19 : PLift (validTo 188) := more e18 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e20 : PLift (validTo 199) := more e19 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e21 : PLift (validTo 205) := more e20 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e22 : PLift (validTo 217) := more e21 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e23 : PLift (validTo 232) := more e22 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e24 : PLift (validTo 239) := more e23 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e25 : PLift (validTo 244) := more e24 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e26 : PLift (validTo 252) := more e25 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e27 : PLift (validTo 263) := more e26 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e28 : PLift (validTo 271) := more e27 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e29 : PLift (validTo 277) := more e28 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e30 : PLift (validTo 288) := more e29 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e31 : PLift (validTo 298) := more e30 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e32 : PLift (validTo 308) := more e31 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e33 : PLift (validTo 319) := more e32 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e34 : PLift (validTo 329) := more e33 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e35 : PLift (validTo 340) := more e34 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e36 : PLift (validTo 346) := more e35 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e37 : PLift (validTo 351) := more e36 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e38 : PLift (validTo 361) := more e37 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e39 : PLift (validTo 369) := more e38 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e40 : PLift (validTo 375) := more e39 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e41 : PLift (validTo 384) := more e40 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e42 : PLift (validTo 392) := more e41 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e43 : PLift (validTo 398) := more e42 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e44 : PLift (validTo 403) := more e43 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e45 : PLift (validTo 407) := more e44 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e46 : PLift (validTo 411) := more e45 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e47 : PLift (validTo 421) := more e46 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e48 : PLift (validTo 435) := more e47 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e49 : PLift (validTo 455) := more e48 20 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e50 : PLift (validTo 468) := more e49 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e51 : PLift (validTo 478) := more e50 10 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e52 : PLift (validTo 492) := more e51 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e53 : PLift (validTo 504) := more e52 12 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e54 : PLift (validTo 513) := more e53 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e55 : PLift (validTo 519) := more e54 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e56 : PLift (validTo 524) := more e55 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e57 : PLift (validTo 528) := more e56 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e58 : PLift (validTo 532) := more e57 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e59 : PLift (validTo 535) := more e58 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e60 : PLift (validTo 538) := more e59 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e61 : PLift (validTo 541) := more e60 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e62 : PLift (validTo 544) := more e61 3 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e63 : PLift (validTo 546) := more e62 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e64 : PLift (validTo 548) := more e63 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e65 : PLift (validTo 550) := more e64 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e66 : PLift (validTo 552) := more e65 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e67 : PLift (validTo 554) := more e66 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e68 : PLift (validTo 556) := more e67 2 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e69 : PLift (validTo 561) := more e68 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e70 : PLift (validTo 572) := more e69 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e71 : PLift (validTo 579) := more e70 7 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e72 : PLift (validTo 584) := more e71 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e73 : PLift (validTo 593) := more e72 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e74 : PLift (validTo 604) := more e73 11 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e75 : PLift (validTo 619) := more e74 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e76 : PLift (validTo 635) := more e75 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e77 : PLift (validTo 643) := more e76 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e78 : PLift (validTo 649) := more e77 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e79 : PLift (validTo 653) := more e78 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e80 : PLift (validTo 657) := more e79 4 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e81 : PLift (validTo 666) := more e80 9 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e82 : PLift (validTo 674) := more e81 8 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e83 : PLift (validTo 680) := more e82 6 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e84 : PLift (validTo 685) := more e83 5 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e85 : PLift (validTo 686) := more e84 1 ⟨by decide +kernel⟩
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
  ⟨join u.down (fun _ hl hh => scan_sound e85.down v.down hl hh)⟩

private def init40013 : PLift (Valid 40013 40013) := ⟨fun _ h h' => by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w0 : PLift (Valid 40013 40241) := extend init40013 228
  0xe1302043406241021a6118f8eeb0804b993074902cc811c70582158c12480861101d10430d211b0891070a1552943ee48b2389461c3184208752a40820d75250e09236e48a461a20e188221054fcf082a09a9e20a4c124718417042a2e10820da9c0cb48850b1a010206b2427883207a30e183e108219160826609c1ca49510b29880648150a0976a6aa9745ee99b5c75f4d058211042fc160734c1c32513030840cb68c20215f4c589b422481041b12020608220f0aa20648861c082426312a0c5103966a018c106ac83550178f2850c6108215b0b2828345c8dfed0e32016860f04228e388638c21042aacedbeb82e108211052fc50503ce2444c114b4c634f183041530d4bdd8c42628c2098211757d03b023f6f48688308160865842083417bf2502ca15408270c38d2042820ab25cdab82e51c1f08160845abeeb546b54d1f324410a82b7e418792c86184edf8cbad88a920b041b282b9468842692080469a58e0903be318396084b2203d605f903e28821194318504e8df8ab8a1ca1c310422820994851338c0c204095616808b79a386286308160865d144106b8ac9e274810c71a20821904bfdd7141d570c7ce3073d13482c624c0d53472c34ae20a83e6962ea48b1070c2608671343 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w1 : PLift (Valid 40013 40469) := extend w0 228
  0x2411058ac676312d887923441840b042b54280819ac103322a6f84a0813f385486017a0328e3860f431043398221811b0ae79c2862974cc4aadb832248da38a1882154104de28240430843650883c29a12054c1e74b13a409e38b10410cd03aa80813a6305040883840d3978312e09f4a78c210422e182c106e220811c3036ad0e245310827455056d2708e3898a308410e820a881e1fb5e124707820d412502e102c108b7c78c85e01baa60bf920b4305c2104422e00c521f8618269832a0be541cbc9c3e28e188215a8506981fd755e1c318420845b694248e3863081e0867a2500818d620670a9730656506e10821517862860b8420855a202c10681ffea98d86b187860828318db34e11f2609461a20a18c21043aa185c106ab184106ba282c106b8d78a6266488092218e3a282f0c1e08841cbf6481c73843cf1842d70481130853cb7411580bb445cae70839239481042b7ae68b0061870689615210149a413041ad20a6ab89d205630c20782196880b842084415bf34c0c11101d550c5830a1c1a241a88be4a1ac71d14688308410ea9184106b3d284106b8630841088217e18304141037050d9ad0b1050c3608450412c5205883860b84208641a2de4a63ae268a18c21042ab1061082157c505e184c1088245b3b5ad094f4e05c210422d4618420854293f0c26e9270874a1ca409d20410ace09a78e1874a29527b83441620e188215711c26083712070864bd5ca82f5d288abe9a39480bc2058219042fc420634c0c768861b2900c20480d30541c324420244c0c624579ab3eb6f0a1776a9de1e8c38620854117f1060832578f9ac89681af6070c50c1e085519660ca382f0c160854147f081ba5ed5ec88e384c106a082640df31b6bb420e485c106ce59c8066b7a88a6224805c20b8211892405040d9984aa09c09a2c407821159dc8a8b82228821141048247ed8a60ef1a4103922161042861840b6106b2b495b580610820d88c2cf7850ce4890c23554074841d709960c78974750ca02c2488211d82725934c480fe90820d94b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w2 : PLift (Valid 40013 40697) := extend w1 228
  0x10481875fed8a8a7a2308160846e2531ca068a0c3357043e7d12d0bb2917b22228c210432c21041a0adf9060611040e30840e51a79e5301961109a4f0a19e68860e48820cd08c060aa58e91038e31061e2a0784120ddaad68763088a0b042328a3a42adc16098b88775cd1841b0423b0219c09a22648821e29020689a78509838611a19615bd94f17464f1237344108b85f3864d6708211047fc520f18d7d4d0fd910583b1644106e4616312e8851a48859aa10f92610b9441e18259b1dab0bc605a18c205821565d9a0308e2c40b8215042fc26e1c15512ea74444c670ea4a1042be9241e70a20cb3221c69821e13a786d0258470a3a650220470218ea90b9ed107841023bf185010779c328e2860b042b426098a1f0baa0c10a82ace18ee60d6ca18413042b41e5a42a63a281832461698c4a65040d5de425b42f4c3a6239c9e31e96308410ca21962b1844505821505dfd00c6061090ae0954596e70b101608467095d258ab439c4c1a208211a8e4473c910408d04c18a4130c634f0c104b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w3 : PLift (Valid 40013 40925) := extend w2 228
  0xa0946f7f939c4216963084108dc1bdb2edae397284a303c108d240c2841c125b0c47b629186108211485c413f710a7f3a2316668e1882195630e18c2058215070fc33ca3577c23073c96020a295f5831647a30e1882114104b862083672cd04c28a4130c385040d17b280afb9a31c81714260855a20820d4104a78e3860b84208541abd24e06e8db923d185e30c210432fb202e08441fff54c2121580c684411b14c403081916ef5e3af7c50c6103c108b862860f04222e10820dc8d20550f085b023648c21042310a081291368568557670c2382c108856ff9834c812471714688208650c71c305821570c4106830fe218f2a08e78680c6bcc380360826510808d1080c20615526477db1be4088a0b840b042ac21041af8a0b041ba9820c902131d64d26be2f1870c4108d038c60830a181bfd5d3d8124711141e08447c205820d7d9020837511b153722fb6449650b8a2084671443c76427cee70ec33055a98217cc1d1470c410ef240410d0edcf4acad8e792208350412a4605820db4521b6483d22505c33824349ea2d0bdad92b8ef205880b042bea0133b20228e01cd245880b042371a696f822161041bb0cc128c262888a2c41c314305822190819134b78340630eb2610b82099454b79a90da38ac618417042b20e194608b22628384c203846061a4218d1a60e3860d9f147d7119943440782114c2983a28b8a2628c21043a085f9a60628278e08a5bc10247c1d2591672680f8a38630816086458209d4d0d214387524704797c7452c44518413042ab101686208450413e8902e32060432021e13046d48581cd1f1416084655432997100dd1033c124304f9ba11bac2308e2860b04228feea2248e0f8420854123f78120b3dd1142da24b4c120c18306f529e3c5c233bc288c210422aa90298b5206880b842086415bf05328681038944759a20c28a248 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w4 : PLift (Valid 40013 41153) := extend w3 228
  0x90423e1844181278d0b4b63da962b1850c160856f18d31206111a2900c239c50629540a84810a38930218921f0811d20440ca49030f54d0c60c38306c7dce14819c25481842085528c3441c314305c21043a091b4cebee0df20160835041abe29e09706167a03a2960f042a12df821bc69822448839e3026240c0386898f8428272d3d4c6242702d0c1708410a8360d9a909c922518588286308410eb3248c207821505efd02c27b6c1dcdd111416083630942c225010665021725531b0880c334c10764909b29827ebc3f8e26282c108d630a28eb82206aca09d61003346108211902343041433f6ebfac8c1e74050c1708410ab120a88820d738983860b431042a3c10482c7e60e11a204aa860d616e942cc81840b042b50a40650221613a08850c606abb4cb605c511141e0846315007e7bbbc25184451a208215ad230c4c9159a3b446a8270c2198211b0c0ce2171c110809130318d04429225348521c08630429509f1c966edf118dd15450c6108215e1049221839643951551c4705c20982118812c728830f18530308c203049eb3409de12509c248e2860b840b0432a0eb4aa394805a182c10a82dfe1b29641d8147b9c2e28b102e085728133892030c525818e0a341050abbca11640fe38d46184130432d105880bc31042a0db1cd85b4338c9e0f041ad6ca17146102c10cb8c812e40f8a20855a850dd71841304228eca13c71431840f04324c0cc77bf88614110784a5c15c7706fb2c74507a188215cc111b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w5 : PLift (Valid 40013 41381) := extend w4 228
  0x4c109e4f5e43bc3533e882c4505c2058215f0b6c520c09c3e5214f008607b8eba22a482c1088237e68860c516142ad07056f601840f041a3e10820d5c505a188211d200c910c78204157a12c285f16c3344106b79cc1f7246f900b042af990c436f880954272f8d01ded15e1294747db16203e1082210812217efc410b1842d655020604841338830a24d606082baaf6a62d59624b28431c410aa949621f9622481c305821904efcc3070441cf7900c33450aad32fab8e2f3044510422e593070c1e084795c609c60225920f342560b3c54dcd0588a0b042329e38a09cec81ac21e1a88d638a1882154104e222050a69019cc16f82a901ab94248b5885e304c106d62b2c0609c03a6d711c71620c21042a4c104ce0884050a2824aa260c8981ae138ed0aae248e68e182e108215a946035410ce14430b3441c71840c20483c604c4d639810a0980c618810a0983cb0443021886030d069cf6c096ac7d61a8c0f0423a9a786308604090636ab0386c90105771b3c6b1c5630e18c20b8219638670a18c2058215e170c38648a857d4c03081608359c714c717146103c10ca412843c91c3098215051fc92031812e350cae3860b4305c20582154cd9830816084721566ff5ac33809a625cf386108215e070c12306d2dae88243d218471d1461082197694d1e1a603c10882bfe682216b08a2c8869d01cec6f8954b4066491c3098215f43282307168349a2084c169cb15094368e0b840f043a93ad31bde1c92dd310c71042a0dff963a18174868e508c9222481fc7104339123860810756280d5c41c905c209821150c17081608450213445491d2408e3888a3084110b100abd817389f5711c9b4465250a461620c21044a0e2042a7f8c1ba58f485fc9131450c1e085640d20411020ac0959d617c9cf194707e18c20b821962a5e90a7b3051b2c70c16086419bf18910a14c40364859cb029c809820d8d254b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w6 : PLift (Valid 40013 41609) := extend w5 228
  0x3e12c54c1574b1b1245230821595521e09697e80a34a05d101f08410acc410302c06102608f8aa4f60eb8d0a58820d8913db79c5ca18c5c615c10b0593d219d1cf2813026f5d62b0fe3898a0b04231b2230d0248818aa20582a36fac208396fcdce0ad8bbca1672470c17081e0867605049934409e0dee2ab5455abad518103447c51114160864117f1c319410267aa0a8388e2f1816084623503c719c2020e1c2a5f3abd8194b9bac2cc810422a31306103c1088516c34e2d618471620e18a1882194104bae6dd41229346103c10cb383381708160844145485dff082be15baec601620c205821116082696033812030833a851f197870c50c3e0845041359ae2092208810e0dab890571f0c680c238a182e1082191ecb7ba229729e3081e0845841704220bdf925a4690e0490819e10220e90a3a631860c2987b44c23a431879613c62bf7685a70dd51840b042391818e48839e108186e981ae433b584492c7c51a20e18a18c210443814098634498184d2dd54b22c7963862084674412060442d32880db1517cee70f1ca128942863081e0866830728c7ca18d1908172364431c50c6102c10ac83060c12bd5fa3dc1a849c0b041ac21041a8d9222283c108fac9658c42012a2081aa1d288824a15a409238f8a0f0433786d31bdcbce21367341e0837110b0dbd9a954610cd1847078211ac65470de3473c3061912064ee497816c41c318413042ac5205881304228f6f108ba267e05584a691a834766a62c8e386130442b9e740651c4c51431842087408518377f60c1c62540d2707092610 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w7 : PLift (Valid 40013 41837) := extend w6 228
  0x59e3170c514848d40b1c26c898d5c5e303e10821189c0d1cd28094f3041f98308410ad019260e13408610462892468a0922632d714e4088a34405821572903862084730c630818124818630c0813081c98071ce05868a3107c940708260768151008d2130d53483c17171c111009e8f029ebc2b184c51c31840b043371268e12248639c4309aa09090249092c4161c289058268830220878a09e794698592490386c99a350556505c106c420610e0a9bb982b222283e103c108a0248ef204451431842087517c1556e08e43ffb22e282e102c10c83d7ef08d941855aaa6176c471c17082608453b69c21fb38694912471d8c1b043a0bbf8ac0c103048c98d2139244b902b184a302c10cb4407820d4104eae1812344d385c1e8c2083621490cb08450e6811c20462ee25fd0e5e16871027744d650b1050c410ca07a68d1050c6102c10c8307e5960882041021c0d7ee8925b05b1070c1e0845b7cb1842084413233d0147a60839220845d8c38630816086412526197686d1c563098a344184208751b2446491042a0c2d426bf98c0611060e0c0f86d0838688218ec9898c290196282102062d306c8bcbc0b8413041aca602eb8a461842085410271b4e90a9c1401608350412c04a10c71f14410ca317f484106847fe59ac103c220650a828faa80838a1d451f2571f6a60e1882115f0e11b0278e20844117f14f0d905c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w8 : PLift (Valid 40013 42065) := extend w7 228
  0x50c208d0e0d0150cd715359c3860f0422e1d14047250e188215046fc80c66552d33451c65413027413cb2851d678d0d60943c3787b8f96f088a27041b5a4323d4b6ae2628d1050c6102c10cc8e0e4827bc51a816c92204aa26060821ac31213479688c0e589e38e18c2058219a0654c70273613c41a4d11c70582118ca16afeb39ed8050c6103c108bf8e2c8e0b840f042bd02794f255eaa3c4a682e10821198e253090f9e2a0c14a1c31842085620826f6952b57c4a30820d94c08560c1cd30c6c20a82a1e9a2e217f2458820845e7cb1041bd0c0c1b6c98d82e8d102e0835f7c1f9b42512862903d1850c61082217c2a69081258a18c2104320f9f86534088704d81f698bb34e1a202c108cc298f0a62058a408106d0ad5fda1902a276464a7135c491c70c1e0864157f4070c20a193c168087bb4050c610821574505c2104221542be0a5b1d0b7444106ba6482f0c1608541a7f20f2d121c08a4ca48aed087a072b88692308410af421033c21830a8ac052b8d46148c38620856524359510c1d210f38e04b18d4181c610808d0444cd2181dd04304e43140674670c08ce05b8a2085534968098a28613042a09ffae512204518606bdbce16f2474511146882c41c3058221ae13032c50a9e1d5b60471c5e3082114104caa1013280e3aa20e18a09899a6282b3e3c9c8601a5246104c108dcb30c587bed8870c6104c108d4288d9a61010266e50359125246a30821170c6102c108dc0b06042b911e1603082e102c106cce9878aa84bb61e56116942e28e1882159d225830f0d1c386a0f25301e083620583ca244 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w9 : PLift (Valid 40013 42293) := extend w8 228
  0x1d61040e11432da30f7961040c910859a25848d09e3275310c71c305a18c205821990343ae74c41ef3c5e30a183c10ad650a91e052135d344092c5c51042b69a19e69018c50841e32882e09a5a631098e52822e888404b04c2006eb892382d0c61082159025cc006db832fdf5584dc9124714310432087fa450240472a1a608c8e9306d1c651c5883860b840b043b208706f3ebf561439425c8158c251874507821de416160543060451ce2444c244c944a7c02fa3308dc14305821103ffc54ca894edd1c3fe53180494467f2c5d52c6a30bc61c3078225066fd90c22424c6fd2f8c0218e3441c305c210433826184c1e14065933c70c4108c40987ac0a0b924be50a61e1bc7f501cb2602d882860b042b38cc9eb1a40e9a46187a441630248eb2483e5342acd0bcbae8d0e8a238620847181228c2db1412ac2887dc17f29aec0820d4104ea68abb76cf3ba2cb4c1a20b1070c410ce6182c18384eab3406ea98281285630c2058219b8511338c60504883e22fde14a4e6bb4344104220d0892f4d7462f2c5990278e13042a9e33059c9184270432125f82604ed9abab8952050c6102c10ac81421aa5302a84c451430bc21042b82033c218d0cc881860a19e9567e6e0e18a18c21042ae7876ab8d104108ae3178d817ee9c22796291870c610822155571f55d110a895450c1e08542bff05841b24850a1d4753445e9820248c21042b112786e00d8d6162940ba20a182c10ad60908062a019e1021b46aa21c28241608819c12c3bb37dc11caca42bb3a88c8258d10610821d04efcc10268206bac1f7604f79824b287450d821544505820df44181308 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w10 : PLift (Valid 40013 42521) := extend w9 228
  0x58500ed8a105754a5a7ef0869304106a13962083753c20d47d581ee081901d6055a9831328610821904afc809d0de35445491620c20582159070c38546f7b342e1170f3470c4108bda5c5411524491c588386208747820905dfd15cf1d6921c8b42fc81041b11820c51019c3bed43aa8add98aa3081e0846e30706a39678952588925888a2860b84208751e70b55b1840f0422099fbe702616106060c1235ec55859903e28e8a20855dc5344c505c21042ad08a782e108211539359d91e2409d2050c410ca5184c51042210bfc26041bfe4c1617841250e182e108215b892c60941174900d14f4e70dfd30611c50c410ac608ae0d0a023c70220c48860e0852fd204657870c6102c1088b04128627a231ea68c5204c505d1016c41c3143104520c7fba0a69041212c22fb63a1cc1114160846c6d704c09637471ee0b3258f8a22288215c1b0911440eeb00efd4e1041b7082141122b071386d1c4a30e8a308260866458130c0850272181db6c6fb0695c77a9e9082116851705907c207821116082419ff15c80f0840c260ab1cd6c60dcd1c31042359222e7aa6281020889842a61ac41e79a6189842161a241ed8ac10ba4a9650a22050aa085b220aa9d8d2118cb139241708410ad01426061bf6fd487329a00b842084663486c724c1c325d1c361bd12d6c56303c106c6c82784090806498c3c3085a468aced85f5a1164092388211a0419d3200d90d0c8cbac2daafa626282e108215c03186bff1262b621309e27481431840f0432b1026860f042208ffa42163a220858a61810ce0ed8cc0e1856d7c7df561105260d64a1c31042ac85676b83c106829fe52040491060e11a1020409864581b42b186102c108b96013d807c210422c3c6a234a48d46111417860b043ad1050c1608441cff5c140c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w11 : PLift (Valid 40013 42749) := extend w10 228
  0x1c23137c530c19d34338a10c7828085cd3430894046a108139d0b64dc13141708160845a84b1041b8b6582a9038261838a09ae2280b92588e3898a2862086504134a21ac69218ef288044a01a4308606c5584ab2378963084108cc49840e90821451820c4a039e2a841eb0a156e5e66c08638ac6104228209943282062998719d71aab3474902860b84208652eb4f1db4b1c4705c210432b8a30816084417bf1180c214b27592b2388e0bc31430582156bc9148c3e28d10410c820fe1826d6bacff7c1651870c16084478209c472d13434a12074c70aaf6d405d5b3c491c6107c10aa31625581c5942d481b47104320bbf8219e29a4161050abef666ace21257e80fe38ec61114610821d04a41dd542f8da38c20582115405aa829648e182c10ca578f2ec8c2058211021860f9fc54c61c282581754c4d6503e102c108ac409c21042281ff5212c1cf16208215051fc50ca0810813a4817e40f8a2e282c451840b043aa18820da0506e15872b8c941405230c21042a97ca13a40ce38bc61c31043a09ff8261898c626f02808b928183aa09090408813eabfa6289e5019c71042350c6081c269810d4e58ea82caf50178c208457fba80880ce1042208ff8218204a77e6aa36cd384106b084106afcfd84b632f9381e0844147f3c759420f44752dcd1b12469902c8e2228c207821db0808d12028210c0857080c504318a3041c560308102750f78d5d1c4714305c205821550c4106825753a03afa6887920b114410abe9cc1847178c0bc305c2104420fdf82220702218f1409b0dfd3116943a28d10160855c307c2118211d858120445d189e0b64491c6883860b8423043380e92efc34e1b6b3450e50a18c2118219c070c944c2c111008e8041c21436da043 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w12 : PLift (Valid 40013 42977) := extend w11 228
  0x1f2492d214580374c20b18206c5fcb237803608255044f1c305c2058215f0c1c230c6c26aedd02d09a4a05820d94c21e3441d3ced3d64762d3c70c4108d672a298724a1850308819302651a6163426201922a4d0ed6618870c4106ca1b4132bac32039e29821c082a2c490814290786d1a184b20e2450a1bc3acf25736e8c209820d88110b2857060c38204a43b881ba3b184106b6e9b24ebe2918160845c305a1882111708410682b7e4061247c1bac8b2384e1082119910575c11483d120c081835edae908c19a3329626283c10aa70963b18168613042a09cd1856c0992ce16640e8a3860b04320923e0a43f159e3c4811c705c210432a18c210432023241b5f9a2083840818346eef356c6e9270ec6128c2b042a8b2070c61082151608256202c106828fea0a1dcac53ce5c42082503f344659820847b1e1058098fcdf545218d105820d9c221428671018c4a328bcdf108eca16202e108215c8350533c6da50892070c1e08565306082baac03a5c1003346dc91f146103c10cb711d67ff089de52db234c805821507dfc10c7691107049642a0fde216a40a18c21042abc61c310423b840a050a21ef822381215e7a638353870c50c16085674507c218345384236c6a79827481d143e085790d118d5c9a2884c13c7178c286308410ea61a68f8a2628d10410c821fe1a124651ebe3e283c106cca90d8686d07d63801e082620473c580818206cf20d2178c25184608450f245880b04239185a6a9038e2d3cf8aa0e8af405bc9171417081e0865198053115c1a434a25005a18821906ffca3440922a8a43bbcc1f144108c672a38613278c31020409881e88278430860eb101be9268dc89a2c41c30982159031443030826ebc6bb0253cc05820d94c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w13 : PLift (Valid 40013 43205) := extend w12 228
  0x1336130359d1cf15c7413278c422c819471c31841b0433d1079409ad223656048dfda83e1d387c92c7451431043a099fa632461811a098f12226b040d3522db7bc270412d4605820db810c20455c7ba03e4962a12845491042b6a870222e98c6a030b58c722ad0b238a18c20d82155e5f3551840b0422085f82606386a176df8ef89aa58e18c21042b70af8709818a142b461fa625f285c51840f042ab8a208359c19c2f181708410a8217e0822041abaf9e209284a30e18c21043313041e118804d1a6046a059ea8221cb78cf5066a502cb9028620856f3580d06ea7201841e082631891080826b4540b021e268904a1042370af9e0987be69838612eece2eee8b8a208362081251284b900f28c286308410ca18e2628d1016085751d758c0c668870206151d9a16c08314e11146104c10ab1566ed81384b0b82114f3a76b6f0891218b239ee34845bcd1111416c405a18c2104520a3342c7f8c8101ba208f8c44039c810702086f0c40e3040d168da431d66882730260845eb628092d54045903e288219059fc13cf3606c26ff7aa83e6482fc5143058215ad52146d504758224c48130808e21c1850c38363f28d51947111417860b042ac5f307451840f042ab9258e18c21042a099fb630cc10b2213998d011849c3cb2844900b042b8183046062836937690ad2e5210893a42ee4c11240b2383c10eb30f56a8820d066fda3081c544c6c61032ce304151e96808d09a0b46408211aca4042d204868260c7d51070c13045c22024e9db176c6b1c16083637c611018134b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w14 : PLift (Valid 40013 43433) := extend w13 228
  0x3c110129a7a7ae31560a6318e288aa0e78f8a0b043209ff8c89818468283e1186049081030c081bc53688ec39a22481430782154104ac41430782111e08250413c2e68262e1b393717ae8e709a2c4098211c542ca1811de0424368f8d9124707c2104232201048447d37de139f34651c4108e229052a22019a6085b420e7a6cfbfa233629e3f8e2c405c20b8219c8c090cdcf11c7158c2228d10610821d902460833e7310d101708160846a14c3d604b04081025ded5518e112f2b44591c4450582151c8c2e956148c2863082e0855041aa4605820d6b88a02c8e0b8420855f919a43071386df2c27081e086404768333f4032413ce1892ca0541136901020480c65880975274476650b1070c50c410cc8d8c61033a486f8c28e39a08382040c58260df3c629cd1c305c2058215625a708c922228e18a18821d670374c2608350412a182c106afd2685e108c108a38e3862084542540ac09238e8a0b841304321236433df88a246b21ae48880611821c08222410821e90239e29842e48a61e12e79a2a8dcca1992416084691042c254f38110c09104818284c08244e3e551dee4f05820d9481c20c136a2f44f781686308410893041349842e08221cbe0ce11c717144c518413043311b08ed9420812469850260810563feaa8248e351870c410aba28e183d0c410ae6482436698b8e09263613b41acd8b884f1c70c160846d3030c5041c2b19e6e15c154e1ad7176e608e38821568820835a7b3450c4108ad69620834197f50c18109678caf3745b23a020836d2de39810f1424c12119b823b28671c50c6108219c0c1ca1036557e9083923a28b101608564082103181208 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w15 : PLift (Valid 40013 43661) := extend w14 228
  0x81adf9635b28494916202e1082196a67d112a40f8a0b042a087f842a631240a143a3d89a622796386286208550412c238820dac23810ce091151faa80da38a638d461042b19e12df9626a9635185e302c10ac460e7822203aa2a6102574d9eb09a4a1a20c21042a2c104ce10304ca7ce15a79c332482c108a5cafcae3d5ee88ac61d14610821d7cc5d8b6c7d2bb2b0be0ba2332482c10c8537e1830ac3ac96b8c892278e3a2888a308410eab1870c2608451146108211044fc34854b290bd916a5ea42c41c31042b8aa40e930236e9081e2af3cf958671c7c51c31042b2a8194c906344827841bb3c546c88b4a07820d944152e1e8b1747577e1b023fc9a6205668d10410c82bfe512e2e70c6205024869a420e13408813b1268d2923b185e302c10ac653220412e50c1d811640a4610423288626d0820609881cc9059e1562c1050af980bba2c23c596208358413041a2c104b394c131417082e085571450c6103c10a82c7e19e0aa60468860acf812aa278bf484106ce3026f26b16d0f46184208454c71a8c30816085721600c53037c3569dbf12f08a0fa561eb542a0ac611142e0864157f14c3de20309a4e09ccdf14305820d8ce0432d6114286093b4dd31be402fc51042328851c208b344ae104b58f16da1ff3d2d647890308160857e14719120f28615fd47d311c1d4474510423496504c10102618384296fa46be10a0903021a30cc133cb143942c41c3078219a041c630c085049e9ea3d58068820835041329842608a23e70eebf5b507b8cd05c2098211a0728225709254409614368231708273898eb0f992248e2084661070c93070c6044 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w16 : PLift (Valid 40013 43889) := extend w15 228
  0x7242a639c68e506f0498bfde05c21041b1087840818304a3d1272d8c5204106a9184451a203c10aaea962d396298e291844507821d4073b0cec03d1285f90338e20865c31041a12ffb260e78a824ca225ef9e3862084621d0089c3fb2844505e18a18821990c18a10358654868a34c3c270d3ff4af09720651c688308410ce409e3357d38742508b2068830816086665846062810c264821a04c30224c1c204108283444270ced9a28d963860f042a98a20835c31041b9a648c9c4da16de1eb660ac60588a0b840b0433e26f3500678491c943b22db85011a4b17c94308410cfc60631449638a206105048bd6a22042688c920b0422081212a3b58502503e10821116082500c4f12094308410c821eed81cc2d8ad207c51c30782151786208355f6d7544fb982f1850c17081608842478868bf0443d3141360c02debe2228a188211531c5882084717081c230719d4edf1e78470c50c4108cef18c26a8841e890e1431059449060c89a39e09060c118b8e2a0c361208874272015c7b65a020835041340c3103a412820c9201a649220e320a3536b188651c7451a203e108219d8411b1410ca3510830a499644b02dd2851902628c20782195e30a18c2058215063956540ac0da09a3862862085546941b041ad2dd8d615bb9447a3670c6f9a25c81044217ff9c50260489a82432d095685601842083622440d5203192bee53106acf11c71840b042b50a610306097584ef5b18a40e18a182c10aace35dcdc12937154260844177f40b09260348d2442d22503c61033c204f1d94530d61531816035a16040de814086308 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w17 : PLift (Valid 40013 44117) := extend w16 228
  0x98300810c5a5c33dd5785882862084640c6046040db8fc9544ee50e18a182c10ab863084108b863084108e05964aa406f0a18409040e10a20e51020413eaf54851b2c4490308410acc0902a2ceceae347cc05c2104233030a698415a79535dcc43dc668cf4a16202e104c10c8b041208bf901842a018e08a090d67f571c844f1041a097d5cf146409461a202f0c410cb9293870c410a82efe60e103630d5115dff445c51314610821970c1f08160847670779611b09910b58e358d89a86f00b1050c6108215a0c482303158218afb437728178620846a69411b08410e04830a0503062dd4da80c395407a30c2078215aa020218910206ea15373f80260825c3143058211ac93100864070992087d511009d3035faa66b098a34414305c21043320c09818e090206702386f021a688752153c7a54d1c7943081e0855ebe6d3191246882085412bf20719534308a60f1c630206efe1a222a15007820d4104c832c28658a0b639cc203a209ed844963861d4ea89ac0a7b306b1c610821569a6002b83818688f86e78bb658e8a0f043a0f5f86197554dac31eed005a18c2058215610820dc073da04f2827042c1247085143381081a731d486ed9821e483c108a628c2058211c0338d7471ce2040d134308131c6c21036c610b68d10c1c30a0c1030619cbdf4445ca70fad3050c1e0855f640c210422e933406880b84208552e40f8a0b04229aca158c3860f042a1d074a4363c436c9bd41c318420855041ad75a698a184c108899050f97e4081851a0c1383268d29221e48a18c20582195e0d3c610821150c4106a0825035495709820d053fc204f ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w18 : PLift (Valid 40013 44345) := extend w17 228
  0x10b74a1690a5e58d10588286308410eae282e102c108e41a85a23eb62f73501a14b1c318420867a24378dbb45916202d0c1e084644c220f0c54c307f5c5390298e2084658035ce4130c920f5860504ca1471862130811082d541429d2072c23435feaa26d0b1070c1708410ac81adb25bb5601b947446880f0423b946287840861856e477a823d4c10640c21042a98a0f620e185c10a81ffe0901844a0406b6273505a1b5107820d9c94480c12204c30a8b5034ad8d94aa2233285230b8a0b840b043a8b2070c260844147f1987dbd5446490a8207ca88db73070c168620874133f1064810cf094d7a0d71de40d461042329a18ea8838e31841668242608a2069181946b020e4b09be10821611a604ddb46c0de13144106c6d22192abd9a5dc40b8420835a20a18c2078215c0c3c262e845515e2602c106c429818c0b610247c151163934491c50c410aae1f3850c4108ee68ac044d146f8ca383e102c108d88249083942827a411022651ae952bba98017a2898a0b840f042ba0690a93fbe1cba37c81041b286b24ea98a0c4e12e402f0c2708410ce858aeb5fbaa370fd013ac280839ce1042a085fa48be784b8b1eaa35266541334b16471042bd209b611a184d70e5216b4b1eb2470c160856a0492cf082a7a4883201e6282e103c10abd45da638620847930f487491cb41b7c4852708b49a1b8417042a08dfc0784c923b6130386298196b1062411a386c84838a9cb2314809c2058211a1b48909f52fa5710c56531f32416084741c35481121410c20cd1a30eb22f1850c1e0845174b16f246f900f43058219047fc3534b92b0d2b0a23bc8078211c501030d91260bbca10d2470c160856261428a10b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w19 : PLift (Valid 40013 44573) := extend w18 228
  0x2c10812af32889299a2628b106102c10ca228820db441c211c3dd50c1824371cc85b10f2ed404106e50187922261bbd2caac89d79a2dd284dc9078215e810480c13cb36a621e488e38e18c2104329636e98aa88a23860b042a09df9aa9072441830a486394a267b4218704418b3420e385060d431cb6c0e6e58c210422d8a588638f8a0f042ac207820d14dab307d32c4552c50c410aa7357a634c49e3a481c31043a127f8e814f8dd70431c4106c468e1b20901aa6164ae2c8e3e282e10821598206b14afaa33ecc13142608457fb1987df05820d049fc51073541f08550c425b49358733670ba258b106106c10e82d7e08e59a08832aa0e526add01facb07e18a182c10ace28219412472ea63897a882c106ca8083a4216d8ca1e9026101069ed59eb8898985618420846e30c0950470d15447863101d634f182789c015916599c30a482c108e249610248e194088784d2b61aa36d286102c108c4a8630222e18a83bae98c55cd21844b128c2e288219e604c3084207842474534c4eb2c476509461d1450c160877430f1813170d11bc0ac3090dd413b940f0423aa0b844922268a299c93291a4f804a30e8a22282d0c410ce6f38d9c9ac4a1d412a40e18c20782158883063848076308290c7e9a3862084620c13ad7edb86014305c210422b1017084108dd018bac1026020e90e6b304e4910422d2ece1f4b346108215044fd30c910f0cd1171cd30b1c358f65fddd10c716203c108d228e504488982a0e10a2061ac1036a0e0a825c81d141e0845ebd4f100a604f0c410a824fe80cd2a2041835ce92656f03e10820d4c516203c108dc0863bfe953f6849650e1882119dd34c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w20 : PLift (Valid 40013 44801) := extend w19 228
  0x812ed0c31ebe35bd386649191241708410c8249bd9097e11a202e102c1088541d8d1101cb0bc210422d984e150940b043214ff8261039241ef3461838220e11260e1827c1f7b6c310c205820d58817041b71c2185b2410d8a28204e8014048a2a02f181608452ba3d9644106b88e29184108826fe206690606f08c81b23ce48ca382d88308410ce50909942907960c020615c539bac2b1817082e0845842083660882d37880cf44c31a6442c71883c20413c63452ce341035447ed5c5e37d112471a20c21043296fd5fe2f8c2104228f28d3606105c1088397e6065ac2207122101aa088306acd6789dace19924763098a2c407821dd500cb18c4c628510204d2c24fe36305f10cd162760160837b0485db75810b1d9af4b757445aad1125244108ecc061857b1e1653611bd9345c510422fc29a0f842084411bf28911624430214170e05130324440b74c10e0481cf08c30335030718441a0880c24e096f69c02bfbc1585e30d10410a81ffe098216182753c967dd1620c205821172e509720260847909be38dac3e8cc1ca40e18c2058219c043c54aad156ac036e48820da440cf34d09d0a4aa09461620a182e102c10cc851a41830a61018c406312aae52218206e0c9a356962e282c450782154e4a612d0b1016084478209049fc318d2447d2095ac936c0d0a58e8a0b0423498137327c58197ccf17e4094607c2058219e860505de342556e4b8b8248e2b186882c41c305821dcc224c1c30dac942dd28711c46084622102d9103 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w21 : PLift (Valid 40013 45029) := extend w20 228
  0x130825703f5bdd11240b10160846960e7501c608d2060581020883da2900c72501de3880c21410345d5f32d0b0920bc30782117e5d175c5cf270a182c10abe28820d059fc42023481d208510b14410654410f1884033583c60426f7bfa83fa482d0c61082159203924033c524b2c92080c51480c23432cd20878a3440c54010a0231a68d101708260856620f5865504821043d1095a564ead846102c106c822410a58c31079428260c08823691883c110a2653823610a38a9cc5cd6111940bc30782119c23295735a00ba20b1070c50c6103c10ec859a62051210270975e03c036c87658111450c1608550412083f881acbcebcb62dc75009820db9210306d03dafed8e18a182e10821526082681cd21019104729d2606893080860502c204c4814070d13480c13044c984b28d1a0dbb585544304a03d1850c1e0855e567b2c0ecc33aa356962c41840f043a345026014d110be9c2860b840b042a2e103c106a104c1620821150c1f081e0854149685dbf31b0965dcf137468f9831a482e102c10aec0884044925a6a9018409a2b97e9e35b2873c9178c2085682957081c23430c6304 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w22 : PLift (Valid 40013 45257) := extend w21 228
  0xc092206286f421404a30e8a344143098219908081027464cc4af0d1017084108ac41041ae18820db923482cd54f06aad342cbc20f0412c207820da060911026554076452c5594d3c5512c53903518410acea90127283f247089c923a48178c2085772d20430ecb0e4567c22841012b63082e0845647148c308410a8287ef9a6183a42bffe689c92218e3a28e18821991448e4170c1026f87416d0c07306cd2c160844321aa03b686882861f042287cb46b0e21d8c2c414305821d1e082422bf04c20260a0f15c77c918420846218d0d27443d36841075590c50ac86a9aa2ecd384106b8620836704763d02446f0a2e58ac61842085700de1914024e1cd134534576980b0423312210b0a49e12a298d14a2618e0d1109c257287290278e0f8420865d142f081e0847a04b18124858204151f816a0991f404c5ca013840b042aa85f9b6d8d8fc8d607a1882155f2f9c95d101fb8ac3772877c912e40f8a3441840b0452064e41edfa0604098a1c698a0418a0c8d29a3da962e28a182e1082197c507a182e10821570c26083790472c220f586148082a093288f9fd40431c5230c20982191608273283850a1d73a2caebc3f030a6386208452c1f444f43a03082608558413041ae18a18821153af82b09bc66982e102c10a8497e139fb2058142dd5ac3c48111470c410cfa7a46b85ac4924049a7ce11c2608b4a16202c10ace123c9063dc18e40f8a26288215b4c1056415f4c56b13c4106c43423a9f39bd819325a43e288211bca0d88d4b23bc2ea48e5205e084791107ca0505c57cee5d5110cb1f144108ca08898408120808c58164714c71a8c308160865c209c0b041a8209f8810f24120259353674f10b8a2083674442178454162410ca34c2050e2dd76280843e78d1050c410ab51850c4108a0826f5482d31410c57d0551175244f1c491c410ace698214322206b1860c08818ec99006508786090510acb43b4435413c711c71042a807ceaa2374c1647078215063fc52432d904412b984419028620846b34c099c166ac361a9e2b1870c50c410ce0b0a0c5a6a87ea8c1a58f461d1416862086550bc2d646c5feab0bc6184208658e40c520491c7c510432103fb01acfe7396843de87d91d0943012870c1708410e8267e1b12fa88bd4a10c707c21042b31a3b1b1b61dc1620a18c20b8215a04 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w23 : PLift (Valid 40013 45485) := extend w22 228
  0x22491c30840c618d1de1d3e80f0092b3069900b840b042bc1408a3bea8262c290824a9040ca9a43609018e6a82063390061084260861d1c2564ae08e38d1041088f04134be18ac9e1940881128a019c806102206bdf4e1899420248e185c10ace3822a070410306b88c8fbf80711c5e30ac616203e10821d7132c50c1708410aa433e8894607c2058215068fc33c5696a846d7c68bb3a82f7d384108820fe43639222e38ad82c3eb8e9e58a6388211a4c4c265b6675c71903441c30582159c15443815532890960f5eac35d963862084643c558124a820248f8a30826085663900c222fef1a233296245963fa48b8a3081e0874ba15a9e268668c8e5898a34414305c210442a1ca13924410a83f7e0b0a145035d21eeb0dcca14318420855dc25a434405c21042bf0a97dc1eb8e09305230c2078215b0306f8cb406d5982c414309821504ef36660380610820d1e083412ff0dd34b79a208185558d357dd1b3112a0964a1840f042bf0a186c9062c708f9e13879431a7945225be4b018409860c4aa38e7021a451a60e30b004cde18112f8ad6278bc6143058215dd540f351c9d016e0f461041b12c090b9aa8850410578d2c7452c5390224805c21043298a2862084700da1540cb085031acd973ab2278e2e28c21042ac2e588e4a05c21042aa59220c8143184208650e94308410882f7e40491735d0ba3a282c106c6314e06d8eb993057491e8c0b8417042b12adbe1965060542d0e32050c1708260855543c0d0f00a461842085414bf2180896470824201cd1131c20a1413892da62ce488c920b84208551240820d4104aa64c1cd24419020854137f0473c124f ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w24 : PLift (Valid 40013 45713) := extend w23 228
  0x102aa61843418b5c62d112c4b11146104c10aae28b10260845842083458209d5830318c0c605010224c302081b634c112408e3898a0f8420864582099490c65882ca2961c4c2c0f7f30610821198850604930218314d13212f70431c6103c108a628e18c21042b82e98a21e7030066b22ea0ac8a889a3e288211ac514c375298c89226282e103c10ab59b386a30b1070c610821d042fc420f1483cf460407151c4645714640c207821189c1c654c3c304efef9505ae50e8a308410ab4c810c7148c0f042bd8c606b9228812220e12b6815415d246990386308160866a048081a55b5cc5c15edd4ac2861f04228209ecb08c20368c0c33483074ac982f648f8a13840f042b13cc203aa0885a21870409e03ca2ee091fce1840b04222c104b24c49ab63a28e1882151e0824157f0d60c13ef4adf75884104ab648c21042371838e49820c0b02246aa20648240488240c088404b97f6aa25182708160846214d1d70892070d2a428098e58bf9229186108219a8531315e4ba0cf74582064d9188cb10422083f8278c09218e50818a70a670c7b4e128c308410aab1850c2e084700820506c50ef7f3051b2c584907d1070c50c410ea0827130b1d24041c19165da241b833a33850c6103c10aad7286f90308410aa0c81c31042209ffbb00e10c606f8248e3122a610b1609e3af4eae0d4605d106102c10ab71cc1c31840f042a9e923a28a18c20b821906d47545610e94238e38617042aa34a05821108efc35c3b8a82af150161246108215b854119821a4898a3441c305c207821d9032df1038d4300d32050c4108d608b0048a020409ea9fbafdf1a20e182c108a07d384decd1314410a8237e2b2226698826328f8608880428704b61f3aa328e3e28c205821558828630816085562260b104108fae107aaa0810306bcf305b79827a48e183c10ab8617041a8209b8a04f ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w25 : PLift (Valid 40013 45941) := extend w24 228
  0x708430f14c30f3427550fd505b10168630816085640c62843031580d734c1021869d0c343027df2cd518d244c505c21042af8a0f8420845a053451b2c7c51620a18c20982214d52c1e86208449a18820d4a30c210422141a3bcc172cb13c714307c210432ca4a13c7184208553d244f1c70c50c6108221022820eefc31effa0056147c22a0d1070c6103c10caef1aaa83c1068267e21433a62e118404105060c1295773ec8eb4a184208451a4b07c21042287923084108b42b1aa8c4ca1c31042a8e4a11c705c2058215076fdc082b45e06d81664088a20845e819317746e7051058211054fc32511cb49971f04520348d0d614861308c31a1411060415cb0423cbc4208256202c106a0f730b68459a34c6477a0209cc19c705c205822107afc25a8d2967c03084106c4096592a08103040d5bb344ac9822c811c71d1450c1608750733440491e8c2c405821959e50e18c21042ad78a3aa2ae9638630816086420bf1810cf04911328c2c318110e2decc7bddb16471840f042334221c492606290984302c04aa259d08a786094098588b009138c9ade05820d5a16d107820d052fc624744147602f0f8a2083632c111738609722795b42cf284106c861671242e088a1448820cc9222691060613ffd1c5fe016640f8a3860f840b0433b0260610278e5837c59eeb0b293063900f84208545c209820dd885cf0868263e90d513b295547247a035a09e238e308410ea541548671cd1304b184208645820907dfc50c229010204ba8dbd7705230e1882110ea6dbb9b23b1870c4108a5481042209ff8428e7ac8381b20a0d322883246201338a617684454d18d246102c10ae4288e2668a38e107612df7d917609c2c8e208441a89f3869902c8e248e0b43078219160834167f0c38204e54a0155e05a6382c106a08258d40dac32105d41431042ae183c1068307e20611020c340a0e302fb4102184320206a90984bb808eb8b9658820d881044 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w26 : PLift (Valid 40013 46169) := extend w25 228
  0x120841ce153519e6edc4231c4dae3a4813c7158c0b043209bfb0386090604a88407088836b08b96b53a3dfba30826083626581db8450db1a03c20944c744d60208127b4c52c8b0920b041a98a3860b8420856e0818266acd146260fe38a182c10a970412ca382c106e220e08898412bcb981ee8bb0d55170160837a0533c220b38d40408504828524f09a7af02ee09ab9a0b041b50c2283860d509423648d4613146880b84208745e184c106da826194e065213962fe4883204c505c210433142c0e31c2081020a890c2183c2088d9a68831229011409e7842061a9abff6b630c4c158c308410adc106f7936b3ba3148158c0f04236a0512c06f04b1b7d506962f4c70c4108d4606982606081026412c4452c56309461840b0432f0ad4041068374254d51c931445c50982116e8f51136e9c2f92874518420885206e80b3201708410a8567e13c12ffae2e32870c1f08160856a44c1c34882ca64c5cf25940604c2133501c635ce42531c640d638c20782159811c315430a081a8de22a8ad5d2989460b82114104e4408d0a4040910373ac34c3a88d461c31840b0432b31c4f60610821104cfc264831754c102091e934468f9825184108c46a0f321835d963176c531c1f084108a860f041b6063028161042901b91b70efb8817084106cc082604c92836a8a7840981a41243cbfc6308dab307272c4a308215f491032451cb09ee1a5310b4ea420836524b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w27 : PLift (Valid 40013 46397) := extend w26 228
  0xc918436105040908bcf1e9a60ec605c21042abe4a16202c10882693f03cfc0389cc1041ad101708410aadee68820d075fc440e0543c234c31b153ef7fa9745c51a20b10410ad261e794086504e083824714d19766095ca1042291cde98fb92308e248e2086412ff7901c24db65a822184d418bcb058211cc206f9cd405bacd13c705b101708410c8365bbff16c5c51a205c108b97340ab629dc0ad81042a113faa103400965b0386286178420855ece602c106e650429618cc18b0ac0872a6182b0211366e8e3206104c108d44a219629a91f6106d898a308260846410e1da74175711345a40b840f042372098e30e194991371bc3bc81840b04228e38820dc032c130c2cd4077de1435992481c650b0c204f8b229897205c51a208215610820d9910db390402436395512239d31049423248c210433d0223e106142a348ca63a123484106a082478209a4d1c30481124a11db6847c60443c66483034420aabfe6b5a18423041a2c104ca38669a22c28245140eb097ccd205a1882114104da818d8420610cca8f1a2a97fba62dc7385c51841b042b6187049ef8db1705578675c46cf94c7c505c205821904efc43021493cb2851020c3b1dcc153e6098a34405e182d0c410ea48e2f18260847a0502c20437c110b0d204728206c5d6d7604121e90f8a386308410c8b0413a985ae092214111498ca03c481fc71a20c210432b7923441c318420867631f6ca0441c62133c51073ca04b4c22104d104709bc69c3a4668ac605821189d24c5c92131c504308164b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w28 : PLift (Valid 40013 46625) := extend w27 228
  0xe4c24062b06045030e0d4a01f545405a020fb50148c3860f0432e18820d454907820d5cde7a8244d3870c6104c10c83b7ec06386ff08145a128c3860f0423288fb4b025883207c5131470c6103c10ec41282140981c1e9ebc31a482c106a80d9e33296248e308410c8257e2a042411820e50219408219c10af0d367604949111470c410ad0a1e1b0271486a4fd112c942ba485c10af240651a4087041d652fd31f32470c1f08410a8b0413312384b1039690818431839ea8899e33012513d013184f1a8c3862085672c13081830c183ab57153df082d0c6105c108ac41c31430982156883084108ac407820d045fc51c209e3c349ebc0b8420836221b6821071857040c220b7c55523d5515a40a461c31042b2a0130a0aa622393850c160846409e60d447f1c531c5630d10610821da856080cd243081092c4fc7b4338e3a2898a3860b842087703073813cf081247af48591c7c51c31840b04322c104ca0885a422078b0385a261052a808d0428812ba21f5873c8c551ac943e282c10af669278c18c040de4c7c32dc432993fae24a48c21042aa183e10821104097fab2a0cb2ce14318420855d1427081608457b246880b842086584705c210422135fa82b783caa8c1a58df2070c410ad67060d057f447624d10640e183c10aa7248f8a0f0423d0409acb4f162260c7204f1c6883860b840b04422e10820de043c155b2cd2043e110f5de51858110370acd19d942628b1070c1e086640d108aa04338ccbe291bd75877903e2888a308260875124b1041a0abfa018e9af552b880530699020846a0909b0a439728454905821194b0dd861fac3a6cc13142e0846b15a7b60ab429c816471f145882086712043c230839164309d0ce166e08d09a0b041b5045ae10262ab0887923863081e0857030577f2255138d4f1c310423384c081a483058249832a09890c08cd05e7eb8efa2698e18c2058215c075441c1826021829e6111cb3aa0a0d9a0bc3184208641826116417b83076682c106aef59a60f041ae183c1088b840f041a129f841a0d95013d246b1c26084621130ca244 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w29 : PLift (Valid 40013 46853) := extend w28 228
  0xe1d6bc4e2db12f94262882114104d40a21850c9023116ec2286208350412b08740699028617042a087f8c8b280469819450c0838359a3ff79710b1050c1e0845431840b04228439a224819c71840b043288a2861304220b1fae78a08828204bbf443bbe21608280d1016084537a9c20835041208dfb4608d1462839ce0e19a490306e589be7707ee4fc2d02e108211e9c102049fcc47b23d181f0841088b0413304081020cfbd278fd658b101e86308410cb0841068b041296a74078900b042287de1504a30821105efc11120a15da9f944611c5880b431840f043323c4aa9a449838a88256df8e2104131020a018666960aec611842083539652ac20c0355852265116119c308410e8377e120bb6327e8a6a8ee6582f0c1708160856a3030833e081bb96aa63274c09820d50c27081608441a866688579a2d9960b8420855564af57bc3e9cc14310432b8ca14c71842085408a3836bf081209b07ae313f7358470cd10c705c210432b5a58b104108828fe60e118584310d8489840e688586308406681835194511021347c51c30782151e08251146104c108834792d3b028e9e887c106a660a9a5c158c13042a10ff8221810240e3844181ac1304817e40a72070c50c2708160876430748460a38c1161411021a020e7480ce3482cb2901c22852176412cb0881c73837fbc55d914099c2e2898a286308410ee81ae09022c088584110634e887ae310386f1a1845281311d7b75c14d955ac0820dd1635031b4883c260903b186a30bc6171470c160876214d3cb5583020c2bb8f48c77858956122f0fe38bc61114688208742bf661487384d171a60ba9238620865842084422bf34328d2447c16080892082858432da313086147182214 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w30 : PLift (Valid 40013 47081) := extend w29 228
  0x252504ab0250bfcae2afb6a60b0422085f9262010a0982cd4964476502c106a628820da4c1030415cb0452cf4443db04830b77b26a8251870c17081e0856225541244110e09c2acf1a14b167cb10423283014ca2386e9ac04088d86c28ce12e40fe38bc605e183c10cd43083a4502d9e288404f887846ba2c8e29184a308215bc24531c530309a3201825484ce04f0cd5040817201c27b99cab0f46128c20846240768154408910b1822083d905b1c120272d551b03e2898a0b042318c49a3ac1a8ba9702e8f9923f8e3440b8215d4410a7847cf1420c8863185ef8863888a0f840b042a2c104e2404686c8a4e169cb1d2405c108ca21c1089848982366a0604e299b9c180591c68820846b04561f1904cb58c2c20db6e5cbb43f8e2b1870c260856d4501c210c2dd2481e11040c90537825ec6f3d6c523088a2084655435cd14a4313bee6f0a3206102c108d038409d87d2d71726602c106adca6886382c108f220e1269e68871304349830816085660a03075905034980c33500c628c2031600da08110b57f301037c43c916208211ac624c28210f2ca348 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w31 : PLift (Valid 40013 47309) := extend w30 228
  0x130481d43f69e6e0a184e104c108d010c80652c1ba8137585d71a03084108d06165081ba48712dc1458a8083201f08410af019c0901288f9541ae33416083620444073501c20687056d61733280a183c108b1481d146102c10af429a20629a406bd160b8ef8e8a3084108cc09098708881e29a138bfacae0b71470c50c16085671c94041826b9793dbc037648b10160846e04f08604818114808920c48d80f4ca704081b8f3133930890fd406599828613042a8209043fc2441dcab0b9930531c16084691471822030826c6ba02c79636d284108caa9010261d6ed5c53e6702c106a082675503161890c76881db24c10f0c10304ae29a32248a638ec605c20582197a39825480982116102c1068306b15a2988ebc521a204c108a98e2628a18c210432fb207a30b8a2c407821d095fc25172511ed4b1a5244108ca40ea92b86944a4cb6c22228d101e0846b5420609262db98b00b0258820d74b2c4a92c50c1e0855be40e18a182c10a82a7e214b20584094dc731646bc9137244108b08160836e08127aa5d41b7cb1cd244108bed69e22282c108fb096d8a63633aa06283069d55fa31805883084108b8daf6d813af347c511146880b84208841222890e1f885c505820d4106841fe092a0eab079611042c698c2448a80608279468a406942a1d61ba660ac106d6130186ba8ebbda1620ac106ced0220ef204362b01bc320804082a402b39686909855c70c6103c10a826b273c474982228e182c10aa08342bc96f15b6270ad019b94329284a308219708f59ed0fe38c20582190229a103fd64443830caf2712b8b369a2862084563037ac2c41c3078215045fd420334d5d304540744815e1f14471650d106104c10ac859a20e1d3bb633d5c43441041a82099ce096b57bcc700c21041b11861429a18cf2019708859c10263e975b031139e2573386102c10ab1a9384e9020844137f35378605c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w32 : PLift (Valid 40013 47537) := extend w31 228
  0x1922070821040d214c09b438c80d820d9cd10b38d30b4824030810553dc14c6ec9199244108af18160835eb6280f8a2e282e10821904afca3432cd44c3c55681ab5c636983d184108d22a012745175871650ec60582119c510204dcbafd618784f10e9435184451a202c10ea02482c106823fe3428183bc1036e251d4be114309820d4451c3058211c030810242b45a0661128c2c41840b042a9399521e2402c108b8c81ac7104220aff82406992808786cd52d269e216034f1d142e0847a2073c3168506b7607249148c20844129bde88ac1307451840b042ade6f6aa344078215066fc460218910a84c3cf081ad9d136c8b8a0f430982114104d2e18f24e10512322cc5d768569034407e18a188219c046ca2480c13ba49c581f29420835cf24688308410ae434060e0828368849ddb310f4609820d7372c651c70c61082194a2df4c4a32c70c50c410cbbea68820d073fca35f38624809b53c2a09aca78820d8ca24b6c374e79ded09806776076303c108f40885020c071a130fbd355708df206102c108d880e308986b1a10741f758d913c714318413042aca3888a0b042398414729231e7e708921540638e70d1070c6102c10ea228c2078211588308410882b7e1bc7148fdbe22049e2fe48ca383e108219042fe04030d1997aa0f7f301e0836220449204571c8f7d27102e107c106d83926109040c18355f37d17c0242afa6358e2860f042aa2802c37074517142e08542bfbf41eb63e2888a3863081e08643a679634c8148c0f431840f0432d1061082191608242fbf1483c57530d4c72add118a40ce38e182e102c10ef40b61050635174fec48c43e28a18821174c91672468817042a352028c9df00b003d2115247c514310432a943711ba24df38410aa4f268eed301608440ca9843bf34d06e6e1e98b3920bc31431842086578c3081e0847010648410e6443130482026840d20810df84810f15d21228d0c206944f29a6f888a0f041ad104106d4510e2612038c2ac8e53ae2d9bd0158c3082e0857209f40dceb425c81c3104232863a480ed9429e78a49e904dd109fad8c5b306102c108d4616312618b1a086fb26087142067848799a20928471c4c5184208662243 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w33 : PLift (Valid 40013 47765) := extend w32 228
  0x28d2081c23031506b4cddb131470c4108c4310e04308a26f021057bcf36a97c403c12b0e188211431c5e302f0c16085412ff5992107d61440d11583c560b2c27134d24024590e0b6c7bee6908b2070c410aee33a69e9928103aca1831420489bf85607ae502c106c62be7bda621dc501041b1860812757bf25c16294208358234a0e584745184208541b1b1384190308e2c40982157e83855153e06a0b69f40488670fb9230841128917d12b7e21819d01e30221e1042b0d1242058c21691288e30ac06b6523686f8b3ca07820dacf44970605170a743594a3bb6c7016708bd3041c9128c262888a13044209bfa8184141020415309befb43441c305c20d82156c2982c41840b042aa4e58a638b8a2c405821970c61082115f4aa909520588308260865a69344b8982ea48c1204a90208742bbf3034e0f14c711c4451c3118215a0b0c123d18a9738850c160835fd260b8a0f0423c8a41e88adb6088186093471c61bc22282d0c16084478209ad910c69510f0c184f1da61739108aab815019b14f12e260da38bc611146107c110b1d8d005820d054fcc08d55af4fcbe118413041b31a6240a238415048d65a300a7b304106b084106dc33820468240e488b8691018629840e182060c1b1cedac5600b82094dd73c4f19833248c2922c409821d590270f120688308410ca60e68820d6990248e0bc31842086425bf1483c3617270b1530431c7450b8215a4410309b605d32e095a9a0b041b510e041031615956035b42c405e18c205821545bd8d0af0da38c20d82155880f041a1dbe69d571a45dea02d0c17082608557b2344d36874514305c2058215431c6a30c205821d102b626afd811e25140b04811f58c1064480de143bbe38aa886d6baa34405a18c20782194432c4106820fe4089aca181342bef926a8f9a4a23e09385bc91841b0432089f9810233858caa8c238d1050c610821990b4894040c504318140b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w34 : PLift (Valid 40013 47993) := extend w33 228
  0x835b94f55c7f491842084621081890d1284f1fb4b05e18a183c10ac8194690196f3aa0e282186b101961827e49b5518d2474510422d32070c1e084712081da30818110309c81345eccd17141708410ac4088c1ea881286e1487ea50cd4a0582119c378c303627596037c64076b591698d447bb2c62f2c60a50c72056303c11283bff0aa3a6b1818451a82e139246a621f59e20c81620c21043371240c52839e90881408ad46773da1c16e809461314410ae858ee82836088c160b03a691a18c2b8758d418bcb12e40863898a2086713030954081c61435c104b28d11328a51c2c3792ba03a9284a90130423282b8e11020650240494243e088a0630840413cf544581ba29c3699621d285230b10178620884127f3046921574c30e847e62e6f8a500a22c41431841f0432a5a5a2dde198c4712e0f58a79ed8ff9278fd65898a0f0442165f8260611278e0b0614a8218c11a2046a0426a8409d48285db109cb05e1882115880b041b88e786be4ed6b8ac46784c106d208658c498706141915b50075c56f6d11c305a182e108219069329e5b705ba503c106bece5540782114fd44052f0d4f6789b9220248c209821d70c4608342fbf148359f9ba42a0a501041b11a096304c0e334220182c203c3040b22a049446d8da38820d88346d2cab0b8faa22ab2850c6108219d130ca10b7c920b2822073d2704 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w35 : PLift (Valid 40013 48221) := extend w34 228
  0x19644250250e9922ba4888a2860b043319e29a804088c24b18102645069eb83ee48e18a1882154c51041b8044b079609a18cf082063203960aa40ad5809d613d5344106c669020e508124b11e35784a90308160846869496b7b6442553c6102c108d450861a823c583705a86708789a386308410cf41027e250fe389461d1470c1708160874582099451c375080b3480cb04521624d0c74f99a90aa3678a1882118c559791995d1aacca433b284451042beb0826510606482986e9218e0aa3bed1839e0b060e10542a93e8af109d4584d7062903e2888a20865b9f9c25c81f14410a834fe80e78aea0b0a1a8956bb68652509238e185c10ae22049032e98b5fda22e79624b286102c10cf411298c88821e68cd7754aa2e599a6386286308160867030a08840618131644140e351202182aa7b9e2ab962f5287c5184130432ef0d1360170816084412bf30c0c22501c11100830ad94449605e72c4106a7e33852303c108f208e1a2d77484b90338e13042318ae1301d61232e531041b4a07ac330386e883ae3a852173eb08a4982c2d89e388211042fd41070905c754120234245e562b024457d411e2b444a30a182c10c8227e60c69039e482604b1278e498a362987840d94b3aa09f4ba220a1384590308410cb68e2e288211047fc5102533027b0296e68982588211bc204821f68c30343ba708129a0bf14260846748d717392e69c218e3e2898a30826086628500c211b0c6608 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w36 : PLift (Valid 40013 48449) := extend w35 228
  0xe1106141af67171d781618e0bd146108215d8810a34c3020454070880c3405aa90bd77a22b183e0846e0413d3361206082a252c01b6314538531c431c70c6103c10ea9b82977708f7a540534b3c6a308219081fc36c733c454911c70f821190c6c510829611d4138ea821879e2863081e085683c204438e10b48a2540866480c1326ffa63245288c773059698286208653142e083411ff1458242a0dad6c471c1f08160845a0660ce38c209821556903a28b8a26288219055fc130604c1522ef7c25f10f89c351962084773d70a091787356e0a7205880b840b042a8d264eb8964f4aa208442a7aa288a4ca1e240b10610821950c1e02d089201f0826086408d6835bf1070c10240d5555c6da354c6dc918420854582097dc91d3241e084412ff194f66b546a30e182e102c10ac48162820408505719270b9658bf205882085584208345820970c50c160845f1450c16084571444510422087f9428811c41879a81639a22619c686102606fc2818da469812208cfe8ad21f294351850c1e0856768114808375f70f5c4bd2c431c70c260856e4130c224f4c151028257b4b055c03d1817860b04236a018c0c0586f5ea78e3a278da38b101e0856b24421b14109208280b2382fa30a182e108219a067551030e1d9ecb44560f3c5e3082114104a861b041b78a8d1a78d1ca10c70598a308360866e0812829955dc14cd9c34405821158e6e5f6c459020844147f4072442170486073d0f3b5ac2b186106c108c4e185ad429e3e2898a3863083608662247622aa032d4c11145880b840b0433418db41020ea133040f2c711c4a30f8a28620875186602c106a5184106fac0a9a7ddc65e11c71842084663452d324c4c33413061d2017a421c4c1b1244108cc284c5c9a256a6892920b04231b63acd23486192a020836244f090febaab1844707d5ad0d929a2084411ff08d20257133c4c12c476508e382c10ad4d0899413a184dd9ff3604c2c1d51f0e9c20847b2810d315275638838441c907c21042372a6241060c2d28cb1c1244cc9171468820865d1e60d1050c2608552cbdea04e102c10882683e12bd7c5c51114160845ac1cab7745bc913d2470c16087410d1858bf4443ca30c1c654c1c91183c610b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w37 : PLift (Valid 40013 48568) := extend w36 119
  0x13140c660c182510cd2ddd07c21041b11218c0a8f8671818ceaa21d090596d0d8d21e0794453993c4108e4a9a604c821943085a448841e3a1d2fb27be3ee48c1206d1c6103c10cf483038243e3aa41851a098105068bde75060903b184451a20c21043abc61840f0422c7204c5058211043fc9413081830a91658bd9220c8178c38620865aecb1647143184208641afe687587272c260835f58ded70982110cd33fdbf9e21a202e102c108a083404d9834ff081830492a73de1804ddadbf6c610821150c3e0835b0a6084a58f8a386308410eac41041a0d5fa01a42981820eaa8742b23e5483d8175241708410a8b0412a07de98c2104220a9f961826c7e142d0a6b4d21f144108834ad53c4fa983a480782115a5da907c1088377eaa812e612666601b2c9c344058211cc21433823431cd2043ca1483ca354582210082b2a51b584a902b186103c10aaef285e308211dc56dd054c37c5217890dd1195a80f8a2e2898a20874167f80c09225418a2040890443cd604 ⟨by decide +kernel⟩
private def init48569 : PLift (Valid 48569 48569) := ⟨fun _ h h' => by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w38 : PLift (Valid 48569 48797) := extend init48569 228
  0x55b3d1606c03084106c4a8a386108d86902784848d5506bb2c4c510423184861176b23fb963d6488211b4c50714306ac1114b224b5386290308410aa0a42aac8bc618420854143f6020c12eb7277e7885c51a202c108b20cc18420847a04544cc29088614070c26084674812081c21180d230818a2570c3b625727ee896b78560588596b0a32050c6102c10ebefd6fae2787b9581e084421bf081a2ac1773f0898a2860b0422a48678832016c41042a08dfa09a411040c09838e2870a15809f063cc427d6689461c31840f0432e8a20835b9a60a18821104991b85eb805454511714588286308410eac40982110236e0f9fc1081ba4ed486cd6702e1082114c8c74c651c531c50c610821d048fc605409ffad7db42ea48b10160846835ad260d1922628e18c20b82198813134851443ca3040948dfd312a40f4618420856268810f1540cb2892161857072834269f759101245230c21042b41e58c8163848163946061026062877e4729096ff521620a1882154104d652039e12e88fa5684a1fa026288211b810d704910b54c403049c920bf1417a282e880b042acdca07820dc863104810971260b7922b181e8630816086643cb6425f46a02d713849d2c70c50c6102c10ee05941101ac1854a92c7f1c74511146882c407c210442f4609820dc495de0951cf7414020d0719c0b9c7184709821194d0c708c7c77586020882c3069ed122b89c923860b0422c0dce0b820dd8d2200825cb1a02b29634409c205821599030b7492c2142b1ac0f58557d35510c71842085528c22288211f4c816381205049b23d7b22c6ea88ef205880b042a9e38c2098211042fc35aea675c4e0fa90c5206108215c9430735011b0c12af4c10b4b162943081608556203c106d2408b0c81810253213e8ec00b8420835184e80a182c108ee521eae88e54540445104232883a45ae83b48597b3c70c1708260856a0542850484c130809104f6da30c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w39 : PLift (Valid 48569 49025) := extend w38 228
  0x28d2081826042d3530f57153e60a183c108ce288614098b86108a062a81a61027d742b5c6472c1608354ce602c106e228e114286282737d09237c5e94d05820d6103c106e41025a4f2a98ab4333aa3f696254962ba482d6308219f9270728134c69210409641dfeb437199e2b8d3859c91c3058219043fd506049654549330eb0368e222882118c345396556c67c014c491c1e084766901c338c4c21410c234c2c5411ed1101f346882c41c310433384de7d52b2313668bf49a2d72866491c4705821d04dfc83c604c0c8756189942518160845fe1346108211d8610828210c1c535f3c204838182039d0430c51d5f567081c9a2860f840f042ad46171450c1f08410c930413d324868b4bf5ad8a4617141e084671d550c2831aae8e78bd4a0588a0b431042a2e10820da814123412ca349202586b36b022e9625c805c2058215b855903ed516b4b15a40c2058215a8420228c3cb0601c7405deb3f710c89234405a188215cc2041540289c55845230c210422caca17e40ce38821570c4106822fe6867bae1038422679468e10e0d4557aa081f4521d1470c1708410ca6ae68b8a2084410bf2d15415318a40a461431841704334283022b0186295a8efac36f5f485630b8a2628c20d821d260824107f4024ed7396fe112121445c5058211ddb28c0c605d0d29a4ff9df1c307820d905513ff55c58f45551cd660b8a386208640fff1509ced69747b5982083690505d141b1d230c3d52100c120f2c110c1de6073c570b48960369f23222f0a183c106c613c09ed8c82e31a41038c81031a1b644efd81a20e183e108215903 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w40 : PLift (Valid 48569 49253) := extend w39 228
  0x59a1183c214f3c520b5c12501d27076c3040d462d2755c4130412f8a2228d101608545f8a0f041a083f9061669039e7181a6dd3876dcd1a20e18a184c10cce1acc1039428e3841c10504c9fe698cdc7d21a2082115630e8a308410aae1d501168cf05c21042a8a74e1c640e8a386308410e827afff92f7c796a702c106a2282d0c61082190a3e21befd03cb44c10219510309c3e4f1354b101244108c443813917801abe2859625f286102c10aec12d4716ec8bf920b6208211a604020891db54510b14d3da34c61a1418304c1fa1eb88799a286208445e183c106b05cfd41c318420855c31840b042209df8a1960981be0a05bc8881b651030b04ad9221e48da3888a0b431840b043adaf0698a1882114b755119c66088a34418420874183f2ca24c6c63031810437c27b66e90f7658a4ca1e8c3860b04338ba20e2a839e92a42c68ae24ab040489a7b44861412c24b485d8fa029528410883461ca038909e3861b0422f9da7ab8b894e1114410cbf466a6b620080d419087d31d1450c170841108c9bd178fe60c28409b8297f64651c610821116082642036504130921412a09bf678f8a308160856a60b38530c0cd35b09e10c78e1430cd5432da8070d534f18130c4cd253182784fdeb0b42a52158c0b840b042b92261c7101bcb0839e8a02041385b411038e28238afc522d578066bc94c4616290c520610821904efc134c1c91534c2303181543 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w41 : PLift (Valid 48569 49481) := extend w40 228
  0x1234706181317dee75785572c70c4108a628c210422a32070c2708410abc2bf34dc14318413042a0d1f9018a298b024869a4c161a241059685e59aa3a4805c207821188c0c2041da0b87d714189c20835d1458813842085585244c516202c10a823fe0aa2061081969025946aa59e13ab2aa6351816628821189c10244930a6895c254da68ddd10174f1840b04237124386b0acd8b3308ac6a5505272c611c410a8237e2ab9c50147ce809461042328218e097c351ec0edc4e1f146102c10aa71cc13145882085410bf24410e54d412144407097fb60185f1f0dcf16208211c8830e24c2063442da64410249cbc46d0800297b225186102c10af4298137dc0d41a78cf1e8c3e28c21043380c1021ad0909861025f113c716508320174405c2104322c104da80810a20a094ffb4476d2c5880b84208551144106d010441698489b33b3ef89f799505f9020847a2033920484c910c0c1a6ba3cae284cc1c31842085498209ad230d45d4e75c7d21ca828630816085702810483893100dd5031df7a03ac25433870c4108ce71c87ece1cb941f840b042320630c28852ce8830209a8646333ba210e0d41c314307c2078219f0218870a2450c20c1326f38540983f8e2860b042a98a386308410adc6ae9842101aa61018609afa56a0fd4a0bc210422c720688130423b101940a098e081025a7b14c440234c50c61082156e05d11620c21042ad10610821178495b9b8229e5014b24410a83dfe1835262c5513c7131416c414318420875fa9426b281e0844107f71b08d1031c21134d20433d640318a4071c614c48230f5d91040c34bc565ad0e5005760596bcdb026528162283c10c82efe29e63cb284f1c6a302d8838628617043b386cd78efeba3fa4c10f24651c6108219e894d697e80ad206883863082e08664 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w42 : PLift (Valid 48569 49709) := extend w41 228
  0xc10813e018d41cd244c50582118c71504de085a1b3d01ab24f1f1417082608542a29ceeede01a20c20782114cf13c545980b042a0dbf9ac049103b6a8221614079668841f0982343102260840d18f8ea0944a1f146880f042a8209a5f1821481852129d5417b2444518417042a5d0e568083658e18c20b82155505795c7ea50e183c10c837fed1a19408821c48228d04e72ad5043f2c4c507e18a18c205821d70c6103c108a21aa1d81041a0a1fa20810758d851143c680d46131450c6104c10eb860b041ae8a26283e10821551aa58591a20c2078215066fcd64c18230a4d8956b0338e222882118c214c203090106096a98d314c4a808b4a058211b504c20d758765f5846880f8420846a0473ca1031cd4200c125e6f6b686676cf5c50c17081608558420837a785726132b03fbcc05c21042341018260691a820283061dca4280e2a278f8a34414318413043ab7f02d6198e60e182e10821950c610821106081b597e1ae368e328e0f0422820950c3608359e4b16b4b1042a147fa4e06f220a031288e38374c00eb0a8f9a35182608443230ab4b2e898a34405c20582151f0826084417bf2991d340a6323f7c17441840f0423502090392a0810408121e05315708be3cdcb2308410882496e2a82df960b840b0422d10170816085458209069fc40cf04c2d305530f44242e9dab09992338e20846511215f2c280a54a1a8c3e2882159410c74954db28d2020465a98c309c032d6ea6210a682f0c1708410c8247e1bc08880e48860431240ef060c102041532cd7ac27a4888a20845692a80923888a308160865419426282c108b441430582111e0825cbb17a9df1de40946171450c6108221090fd30c2a26d3aeb62219632b286105c10aaf182e08340fff1583c20580d20821415cffda0530098a0f840f0422d4605c2078211434905c210422089f9038a09ef0240a80f9a2c0cc14e402e102c10ac8102210784a1cf64aac2ba2219625181f081e085742c230828954b1c274439910448641c19534878e204 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w43 : PLift (Valid 48569 49937) := extend w42 228
  0x5b50961040a818415a8790df5846a30c209821104c613052f2c5172c63a5082157d2cd104220cbf8881468609148cf36468bcd18d2444505821552d27087d4e078211051fc419614319921809a2040ca41c286047485734ed7c4b903082e0846c1ce1103c914c0811083816182862070d961408664fa155f7c5630b8a386308410cdc80e91c886121280aac788160826349514182639741ed0bd4a17b241708410aa3a16676e8a183c108b08410682a7e11aa8e90aa261a8581632f08b5a58b0258d103608540fff68d20a04c3032853c34413cb28c2da4440c27425eb3cb10f46128c0b042379c8189aadbebfdbe308360836608c20248430358a7c5f355165a60c205821190f7c1602492ac9e2f0e8a2083635861082c12084cd2440c930818104828610b0c30494b3d55ba2c0e68c52068820854b8209e8d60e1900c729011a1411c314c40b245602081a74f20edc1114588308410aa6c42d413a408211041fc130a28c1066841cf0811c609cda69818c4238e0b041b51860e490206503040c1030ef7d88d6050c17082e0845ea134588308410ab8f285630a182c10abef4d481e0835a20820d2e0825d14588208441c7f4085dd1034863130d60540cd0544e140c09d305041954f3d547c509a182e1082157451840b0422b8a0ba20e18821503ffc306806d7cda1fd943084108ba30a88bc607821103ffcd308 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w44 : PLift (Valid 48569 50165) := extend w43 228
  0x5450ca024bb387f491a208215a8931319514858104c1c11081d11130d20c2870ac420a2205f386103c108ac8e2c405a18c2058219588208351fdd44711c1708410a82a7ea0ca8a6044b061628841cdd23c1606a30c207821188d1530c61073d9188be5216a88b205882863081e08652a73444072c50c410a8227e42648a2040dd97baafdf134940f041a09129c59b4351870c4108b93aa957708a54a05821507afc306bf73629704c516206c108a2f0e5ae30841088217e2865846361bae2554116522a03c106d4105040989ff735b1be4088a386286208641357b34864a02902c106a548148c2c410432829305a90208453058ea08e412982c10884f7e210f1c20e18b5592d136c6bc980b84130422b3a9a0b8420847e18d40219c1d25504ca34130709010e082b25ca88864140611c1f08410aa859b0777852ae0ab0be96d218ffe802c10c8417e29010ba4260f1658c9a582c108de1ab445a6358e178420846204c1c18480856083ca40f1860696669d3de1c309820d531c6102c108dc2161a36ecdec8e84a09820d9853100cd6081ce5076c21100810501d610438a3442cd04c18d31858716dc73900ba3863083e08452e40c210423902da4b0218c098a0648210359baffb02c407a183c108a2282c106d61a72a65587366d11d14260846f08941f04840f0c3b99b75412247d3173942b648a18c205821d6290328e3860b042a0a3fa039e09860eb70f4a3ba30826083621895c358c0ce78481f0891c708c3c26d4fa026b4c158c29181708410cd46d20cd030484a20aa2418ba62ce48c2058215610820d4451c31840f042a0980e60836589e383e102c10aa4e8e5415554a417042a92b5946d8e182d0c6107c10c8aa071407e23c49060c282c0a35507001b4340cc1372470c50c6103c10ebc173841068237e0982344868eda8111c2263b386108211c087ce04c485214 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w45 : PLift (Valid 48569 50393) := extend w44 228
  0x160484120813033442d70452df2880c214b767574c4b250a18c20982159141d6b36fd17470de70cca588211d8a60b1c51100d521d69830097f99f97051a503c108823fe11042630c1506887ac30bcc1840f0422ec60588a386286308160877c1d309825ac697008365c1baf8d45dc2b8a97306dc91a203e108221072fd10c57b042cb02624c1c3104233868251e5dba3fe938438e70b5ca1c31842087411bf1084c206922a15616a40a185c108a082658043e12036c60430825070d511329920f2d961339d0430c240b48a44c3ce30c1811041820e0dcadfaa0f6b1a2262a688ef922d4813c709821d5772c178620845847184208441abf40c485103705ef012c0262f49585c5111450c1e086410ff2c10447cd54b182207083432e70bdc9a298e1704232b0e246b0226e8a3860911f186ae0ae87735a1840b0422c5204c5078211047fc50addab298fed7404106ac407c2058211b840d181680a7f306882c41430782199d328531a2c2a7afd4875bb5116c33460250ef20410cb0a360ac894094041088357e0b6b344863ac20812280632c228382610f0cc0608737c82d58128c2c41840f042abd04e1de40d1050c1608650640b8a22284f0c610821d060fc604d0ad844e98b4ed298bd4a10422e8a28620847830748c5df24d7036411130441da2503cb74d3070426652c5652c431c588386308410ec880e302186795f155192260a184c108ac405a184c108e632a6680edbe35f284190386208573090081b41f2e65c1ac707820d5aea7ab0a158a2386286308160874153f1961471ce05428270f4c11080d51033c120b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w46 : PLift (Valid 48569 50621) := extend w45 228
  0x604831a54c1cb05030b34c2ca74431228c098fd90bae088a2862084633412c9b2d3d308c999a3c2cc171450c610821d7c5131450c410a827fe1025bc8a03c596236482e10821572e50ec61714160857d1443c2040c1026b6a326d0e99220835959420834782094104b441620e183e108219042fd3576a22b0f461c305a182e102c10cd03b428206de7d1eb89e38e18a18c210432ba614052db3c70c6102c10c83423ab62b83860b84208459673c4f5f17acba42ccb3844902628e18c210452188dc39bf940d99a1ea0cc94e1a20a18c210432b238e183e104c10af88143102061b71a9a621a4898a0f0423118f862a0c96257284b902b1844510433284bd12e985c22232859903a282c10af01ac58d766ad11bba4f157ccf18e40821506a9dca220248bf205a902e28d1050c17084112826df5a02fe48d1017860b4310432c892238e35185c518413044a028cc195fa0e1cf201861df56951a1c43bc81c31431042a3c104e6c9243ec8a81e3086148c01b451060648840408282598844b036e4501041ad54a1041aa182c106a98e278e0b042208df84f472e95ba0b840b041b14019c3b275637b62a3bd0ec8dab30170826085411bf60429520c4820419b64da90bc42e28a18c21042ab09238630816085579e9ff5b1366cf1ac717144c51840b04420edf82e1649840649aa0cd0842e30add10beb8a3a9a3a288211a4c0ca14c0d007e531645345c50982119d220c28210708615048250b4825440855e0febb0363738503e70a461042bc882062bf75f3a7be2049620836a0818204083b3768fa6d8817081608350640c2104222c104af1861082114451c3143098215170841068267e40e518204120ec881d787c693c160836e193b9421d28651c7451c31431043b210d24098712218384bf44163705c505820d88c1cf48d20b6484df0984c364c3c222da7c20a2e21431840b0422a18820dac1247586203092eb4ee0bc3e28e182c108ce09222608a20449a206151480d31d3cb184130422bfa90bb22e3454850c26085414ff34931f29d3026902127610de081b17f9e23f3384a304c108a082667480dd14318124c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w47 : PLift (Valid 48569 50849) := extend w46 228
  0x1c930c3824ea36f46f0e182c106c4c082a3a5b487738511041b18442e98409746b44404aa02c40582114104cc4105342281840b67020a1c138d3cbbfe016b940b041aaabf405ba50a182c10abe28820d59902e28c21042a349be2f3f581c2f9c20928419022282f0c17082608851d94251850c410ab081e08443d2886ebf19e9475ebbc0b842083626041c57cbd0bb020db288820da451c648d0c2789ce6b0a1ca07c20582119955130c21103cd0812faa50176cb131470c160855c4705820db0309c993450e508e38d461042b18261830ab0ff6546f8f8a3084108cc406b84c9ca3a6d89d79a2c41840b042b702426f3061ed223966a040c092f9e10860651082e31858c12d5d0bec8f0da78c2104235228ae93aa2cfcc1c318413042b40670a6861315d23a2588531c160836a3481050a940a3d61012444510422d104106cea86181aec3889ee01c318420845a202e10821144a6a95905b101708410a8287e194688214728f8e498a04083bc2ff0d814305c20d821170e982812877c91947184208751f9ed31439437c81042a0dffaca8670421839220eb84e7386acb8017d18688308410ae4c18baae1812e2c2f15c1f145c510423322c0671ac161049c1b521038e80d1016084662043c51470c16427aff539af0aa814016862084731c110c3d630c58634419560b3ca35c2852581c260c08540c5ce64358910708e09a13c1e8f00a182c106c899c09a40e92898eb087860b8784090a0618206eadce17b247a30e184c10abde4ba9684106bb1817441842085413bf4430c6043 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w48 : PLift (Valid 48569 51077) := extend w47 228
  0xd0c62010aa0678ec9c65d6132943d185c516202e102c10ee4e0870edc9305fc91a8c2b18610821988810f14c20b04c0c204910648c10f34d2176448076810d2189203040d7419dec0f3920f041af4616202c108a3527a59783e083414ff5842cf2410cb5431d6b0a2258b1070c410ace6921960984250ba19ae4a183ede205c21041b314a865a442031229013ca065044087068c977504a92c431c61082159853034440c738c102198091a712a0e894d205820d9c204c31a79540a15410364410b25d10a5841cf28120224576e2708eca13c71114610821991368214f0c524f7a140738a0447852432c1115764b5621b10cf4a191247490286308260874113f1d105c08e10c18110738604849920c4c624b1558305bee0a739a3518588208572094f54c4a8c437d6cd41c310423cb061651858e7105bc1101842a860e11060c2aeffd86c8829b0aa32b28745111470c1e0874117f3040d08e711644c51c3078211885043040d6b1fe1db158c3084108ac7a6898a20845f1470c1e08440fff1c911709520c791043 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w49 : PLift (Valid 48569 51305) := extend w48 228
  0x7a11180c94502c605848110b3e17072c52081d914b0824b8154c7a6e70e3204108d261850408a9fc4698d101f86308260856419e30b2824fb8bd510724431c6102c10acc208302606114a86a083a23964c1d141e084640861470c104c19cb0397d74431c16e28b106108219c995470c514c18343c9b2b0f4615820d9410cb47dbd11d7134531c61082159860ee66f889af8949cd085e1840f04220915856a08a922860f8420855620c21042a0d5f869ef8d211764f179cb078211b443c220c2910547c90c122e3b4870513c7490308410a8bc309820dd044da2072813034824020e09c58dad712274c5714307c21042ac209820d5c51c310422087f8e28239e2982a932d019c713c711146102c10cc810c62011c80e105502670bc61114278620855c31041b3bc088125dcc13924519029187c51c305821da861073c21043827b420e1b835c33850650e182e108219e8c0ca1841037430a0833d912e91785f0980b840b042288658a34a1a202c10abc85a73ae8c0b304108a10d38611c4a30e183c10c8487e606302614498c04918fae3b7550aae25061a620836a6541c2061560c6a9b4338e238e3860f841704329cad3502e083587b55cc700ac61c3058215075fd840248b93c5c5a70e18c205821589130c2c540b69524c6c204419d04b7c2476ea0b6c6e65098a3860b042b6885a411101e09060e0c6a3573a62c8e2b185c51431840f043ab8a286130422d667e6b8a31a5506102c10a8317e68a40ca8a3840d430c47e5f13a40d4617144c50582196880b8420847e1a03c679c1d348120a18369bf010ff108638946098211c4b2c130808905c3dd243 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w50 : PLift (Valid 48569 51533) := extend w49 228
  0x810dad715571fe134563098a308410ce038c1021b842f30b626e48a18c21042b4143a05dfd416b9430826084622101991471dd6080d2138ad71c649c0f041b3820a05bc22838435e0c14c9dc43aa69e31b1384a308215060c18272161f5c4ffcd1041a3c104ba1281786308410aa860f041aa6fe4aaba35e48d10410c856fe6a0784103049244c67d6205820916860f041a95f3e98e2382e88386286308160884153f7027b84a0293284a30c20582158811180ce04338104479a31f0dcdbba7d6c42f5286108211b9620f6ca088820af06fb9606d1c70c4108b8620835664b1e8c28620855d8c22288211045fcf48214b0ca0473c204e42b404c5270ce382c108a74f50116ecf1ab4b10c7104320abf8240e6baf9c10357440642f0c23888a0f0422b5b9098cc2220983ae3e8cc13c7058219076fc860218131729c3070d0ff74446650ec607821188d1c55d653c533983c4805c21042b31a6a0baa6387aae869020ae3a440ed2ac0e1bb2d94850bcd1620a183c10ace512a140a8e0c8a01ae68258c118626a88585501a708f54e158c3082e0855d1416860f04239ac09818cf085b6d02dae0c0184c882261106160aa42652fe78a7b6297538588308410adc48ef8e740b2298159587451c31042bb865323b4d108040aa41c506451fa956c0a744baa2169629c81042a3c104820fe384f3ad396045d2c4106c63021a2a7b8bc758041250c2098211b8111c4de65309611b1c12130860482c204a084d21933345880b840b042aed2e785a14190ad64170816085417bf10359521058e4070d1303 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w51 : PLift (Valid 48569 51761) := extend w50 228
  0xe110406308424084b90b7504f1c6882860b8420866410704411324460b3480c70481d61413c33501171901c314126732d4147314474514318420865b101f735f1d1441088297e4201a13e67c3600982098c60435c210b1c245dd34c545982614c18d244f4916471c3058221045fe01d73493c206866e788452789e38a183c10aa77287c510423b8228e18a1418346c76216c609026285c108b084106b1481c3104228209e820615286ca424e962c418413042a2d0c61082115e303e102c108f01962b040e08c085030cdc82d561eb26088a286208556282804c106b441620c207821504096218bd717f1fa425196308410abf8e0b8420845e2cb1a20a182c10ca92b16a88864a213842085439388713f1c20948dbd62e0b2382e10821198120604911668c094a7b095b19c705820d8c715031a1410266c8fa16c44f9826282f0c6102c10cb6053867650b8a2628e18821d722bd11454b178c208541e7f0431c95139dfccaad6447650b1070c6104c10cdc70a184f02a0e308626108384e8818e10a20c49039e69a082a6de4aa89839a3aa960b78c344104320c10246a7a096c5f903084108b084106930412c20582117f1c50c410883a7e5961061c1203cc1332469903d185c51431840b0442e78b1b60407982f1817862862087428e4bff937e61128d68f6459902518588308410eb863084108b51d381e860b042a189f9678c1a04f4e4e600d82099433c741dca03b928170836084623035c047a36c16c41842084641d540829604c19230808910769664c1855432cd0d58572a0ac61620e18a18c21043b2263a269e11c08830270b951122cb11c7058211638ca020248c5206102c10c8237e48820693823c69258ec9c85ab8e5d75505a72c4108ec91861e33a21e69a7825d338f55d111943d185880b042af0c2d560591c6103c10a82a7e102e98934606b94690324747342f08f8a3a288211ac540913c60aa70c004e1c31042b69042429a204e919a37fcc101cb1430582159c5048 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w52 : PLift (Valid 48569 51989) := extend w51 228
  0x60851de4481c726a482a20fa20b106105c10a825d4b2a820ccd005820d711c688386308410e82d7e50861ae00ae4d5e13144106c650a83e10881e69880e139c7b541d240e18c205821588830f0d3b2ce25b1a02603c106d264018a09858697f0d56065dd5119359c2b181e0857e1036a9aa0350e68b1050c1f08410cd02910688de3136c23084106a862083504133ac1343bd7626017144c505e18a18c205821dd0f5850432d960b1920476c249dc0529611c305820d94c3c673ccd172660caca131468820866b35020268c4d26440da19f48d2c6d06105a182e104c108d88063084341104141857b04d12b943a28b106103c10cbce960f041b8c238e7104163382261283874304a03dbb386883081e0855a202c106d618b716451187c9447f1c50c410aba28e18c21042bb0409011a69859a42672409810c0a032531386bccd178c308410ac490843d0987b4708e2e498226987453beb59194705a1882116104c106d428e7022061326263c2626304a4394b60489a70b104108d20869826089bc68819a21e9ac125e26c90be36248820da0b09120f094d9b55711e7345882084671592071410571937119710a2a58c1204c51c305c207821d5a900b041aa1b244a3c224128410883afe818132363d41c13cf1f146108215a8631c0c58142c1088b43ab7ec89520611c17441431840f043ad0f3058820844117f5cf0813ccda2fdc1d4b3417084108a31694768531c5c51042a0a5f88796088122c9ddccbe3adeba60b041b9842820e0d16212a0b1f5698b1061082157d493ab0b1070c610821916082510e0eafad6892f8b3920b43184208558420835431041ab104108842fe21019a190368a42e5b387fa508638a184c10cb48c05419d660d1ca1b124611c6103c1108397ee981a44861a4b56dae22569e344078211ace14b4d2143285050 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w53 : PLift (Valid 48569 52217) := extend w52 228
  0x70d1962809ef307451a203c10acc21851c2981a2c065c1a260d485c92c5de506c108bdf285c51a20c210432d4614309821104cfc23497db08c0d614c11754c7c30910c2798dd1194cb17141608462082a252a03ebe259f387630e8a17842086458209041fc130729c0dc2fe80f9923e28a183c10ac6104fae4a9882ca16471714160856904828276a15d511463ea0820da440cb0441de081a9426b584c6ea02c414318420865bd6cd544a2502c108826fe826586825952d70608714c7022d1160f345c51842087414bf151c0e5ae5f1620e18c2058215a031c110c0856500dd10408b5e4506b0f862a989fe58d3207451842087410bf70c682443788451591ca4098a1b042358c13f1d58357840e5e902c106e26865822ae30429879c08859ac0e99269e584a101820ae87940667d3c5c5104229292286308160855cae157b428c805a183c10a82dfe4b0e045820ce3f1fb6078902228e18c2104322c104a48e3081e0847660448d1031c91072830609e7cf354691aa03a7e688789a30816086519247c50b82116a304c10682efe29090241859a22e512606304092245356e098a3081608445820994121238c4030409d59c95718389c38248821174902c41c31842086498209043fca20409a2482813070d3182a431273870c50c1e0856744d60306c6927ab8e23892383e10821546a0a276c02c40f8211053fc180b18260f6e6657c49e13c4932c16084792134c504748d60c0993040c204f0c13031c242a254c7c26290820d9502cf24410e1602d654c4da44180a3440c72604cf14d2022902d7a43404c1c3184208562404 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w54 : PLift (Valid 48569 52445) := extend w53 228
  0x1024a9145ed0fb3304106b8620836a190407084302630d3c6f72c6a30b8a2862086670888354604334c030fa68fd1301e084528c30826084528c0b041a09bfa818eaa062489821e282538fdaddd1b3d9dac2860b8420855b4c44d646103c10882b7e6a05826101a40867ac20830229850c808902c98d0228e3989b443e7de1aa99a42cc8171470c1708410e8217e0b01820903924087840d3ff0052df1e7245c50982115ce5a736c4b12c58820854167f1445c620459544438221329280329e50b7ca14448130c4895480c53071812431924081c61026d8ae2b0f94a1620e1882159cf3470a9206d561b9943081608455b244106d879c91061ea88784120c73fae3148148c0b0423282404108386482d9eca05a610a40c30a98688241c50880ca3794ab8904a1842084621810d208c455e788a3df12ed4f12e4086388215ec37bdcd1454b1b1241e084630d660680adfe7888a0f042328821e12779d015be3862083624443820437c5040c102458a1765e1196c680e18a182c10aa860b840b0422c21041a9fe8f5016083534f9c3e28b10410a836fe21030a620304081036be6f6b088ca1d1450c6108219798a9f217c53f1c4d91fe1346e4980b04328cca17146102c10aac41842084424bf2441c154606882ea3df62108f0a40f041af8a286308160854103f0d514319bd1b52c0a8b3070c4108ce93863410a384a0e8855a10f9cf18420846a14120f09497c6fb4323962083652433835b3cd1b9260d29213042329038689041e2840d0e894444f983a28a18c2104328e1d3185e127132a0ceca058215061fcb ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w55 : PLift (Valid 48569 52673) := extend w54 228
  0x1471298e48881e69a626510c0eaa0786102049baf752d8acca18420845154b1842084458209d503070880d34fe80bf207451430d821590715021e1412e4cc1329429c8128c3860b0432e18820da8c60629531208c10f09dda6bac22924541fc710423888d96322206e8a3b4882b8c8409ad61facb188cb1059428620867718c1d279820e09c3ec6435f14889c388e0b0423a981b20393dde0148c0f041b406acdffc4ba3f8e3084108cc282040df692d546d1980b842084458209671c5630d10410ab026689e92338e3b1870c410e82efe60abc0ed85a15c8b444106d61342061354210ae601431041b1842085c26040947ae1545e6cd05c205821178900b041b8049201a42864ee52bcdd1ad0ad309a18c2058215471c7a308211049fcd0c24d9e14c6dc8a020836319410708450f498807249103081030cc4e9a3ce48a46171450c410ca628e18c21042aa4d2a2247938459020854138aa68adc1bff0b45b1e359c208443a125cdec8ef206105c108b5186102c10c81a8f086fe408194086382a9030420650c210b9a21011408e18208838a85741445807c51041b2b0c048ae0c3208305ac898a2228a183c10ab441c314305821545567c86f0ec614305c207821905cfdb18e20b0817470da1433827ba68812f0df29a226282c108ea4081874010735be11e738776456302d0c410a8f041208ff8cabe1054aedca835185230d1070c410cb352682cf1c491c6880b0432097f8a187168136ed2d8993f298f392286208558e4098a0b431042af8a2228a18c2104320b1f8813281050496c7350463f8a82c405c21042b712586488386330086d411c8cf1c19347490308160867a35418130b0c93d1a88eedb1069dcac38c8111450c610821d040fc70c15440958c8531cd244c518420856205c2d318d0ca0493021a030f0d14789ecbc170413104eab275044903e2888a2085653065825cf2c4432c494918240c2058219a04 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w56 : PLift (Valid 48569 52901) := extend w55 228
  0xa0851c624c10a581317143835432aeb09023404f1c1708410abd1e74858d85113144451043215468dfd713a402cc51a208215531c4108846fe2205041413486c86c8f471eb60160835f5b34ac3522e6a8ff4a1042a0d3eb894dbc4238e3a285c108b5e488638a460582191752e2f6fd43d214c31364430a09cda2ea089add5041fe708211d456c63540938426d6473cb4ab0e8a2084744d4dd975446c918413042310c618f8469030a096fb260e2a7dffd41d2408e3894616208219ac216f11a03b23d186106c1088ba202e108211c9c0d76440d23481c71444020980da098aa8dac2767aea8d2922918410af2420116bbca1629428c81ac71042b102386185148fe8a228328688286308160865390832b43bf538671c410abcf4501e2402e10821506efcd0d7152d985aae0db922083652444c5102436014c6d1cd1a20b10410ace19409039a4963aaa36584aa9e1afba308e0b041b282406e77f9d613464a42f1850c46085775497c71525a05ac37d58a620836934c0da20f181239161f8d884f491041af8a3084108e4a8ed10012b8df2050c1708460856c1067587c204199b45bbdb1b4714305c21042ace38d1070c16085587cb13144108823fe2ba93d272e88bf304106d2aa0f9460813461019660c4eab08cca1d8c286308410cac8a684c106f40941542250e9dc420825f1470c50c6102c10ce01ac320984ab838611a60e306912c9e0de1c4709820da0c0926971eed84591c50c160846b2443db04d2ca082419af55122f9c2c41431042b42630488679aa0631a49870c68810a3a02d5484a902228e18a18c21043b218182040812c7fde45c1a202e102c1088b0412820961e4d186f0a6382c108ad1fa882e108211062fc114c4c2452ac85a31082098883c30493c26841c308140f48d2c204aab3d21a14b1d1450c160855a20820da8e2440c930f182524bdd7e6114f4d3d71314160847d204 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w57 : PLift (Valid 48569 53129) := extend w56 228
  0x39262639260651ce2030ca909a2c1870281e13480e19228e7b2206386973e7d619c711142e084654477d160429924c18a2440862072c170c7c110c0d2551d15d8470c260836744121728c0da48840f088303095f36a43f9a5018a40f46058215c4830a14137e9ca1418850c4106aa9f3362e016208211049fcc60a3881cb1d52d52571338bd3171470c410ae2090b9b038194810db4498736d305414f8da42628c2078215b822040860436c204c39be1280bf20471c6103c10ac449040688ad431a22c92688e18821194c0859d06e0536015805b09c6b09cf9a2860b042a8c922863082608553144451042282c740651c410883b7e52080c9123ac110986e8859c490636b1841c2a0c0409038c518c1430860e084097a8b4452b982e28c21042aa5a8521840b0423c201070e192f26a7647451c305a188215702e75513f99aa0a46171468838620885e9e6088a2c405c20b82197b438d5b8204a65415a3cf184707c205821d155962fbfc62070c206fae876e1c2130412f992218e20847530338204092777a4268cc1c305c205821574900b840b04220998fca4225eb485c51430582154f1c6108215066fe080349010a1481030a2c1aa479e3ece68f461c318420865e7abeec0df658e32070c17081e08756d36afebc3d03bd06e88df158b2208553c716202d0c2608540563837ff6980d0c159544cc91a204c108c810a6081055cff5d513a402e106c1088b04133844181167cfc47ed097e4e14310422ca38e182c108edd0275b869377c68bcd1a8c0b84208542ad3296a1d8878902228c20782155e4125d91a202e103c10c8457e40e9ba28613a206f822b09044040d421ef546b1c7a305c108a0826759d044 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w58 : PLift (Valid 48569 53357) := extend w57 228
  0x20d468c4ac351375405b1016084722080850430efc9b9b606d41290a72070c410aa38e286308410a8207ed946086a21c99e860171458817840f042b924c08f849d792eddc2260f3cae365afa6338e0b042a0a5fa820489adbe30a8040dc6b9c26648c238d4618420864582099dd19b41a3fb74491c7c5111426085703ce18160704206a0e5404e12c44505a184c10ab249d484106f2c2c30219609820e12a22c33019611861609821e133fd387424d178c0b042312060c110c16d184061084060909e7ba774588308160845de403c106dc2aa7946986368983b610344c334c64ba704c106a5d92882c106ec42090289013c08e18221813f71ca621e48fe3882118d520c3da74c3ca4045d524b1c63070ca30309f127351bc20f668820dacb496dbf59171470c610821589030a14c4c2755417081a0d7a2dee8e182e108211160826544c1850e095aed44497cd178c0b04229fb50d61b8942c405c20782190cc28252b8874a18420845c1026a09238e18821908dfc347cfb0ad0e6920f041b2a618a4d843cf10124539034405c210432bc618420846e05078d7105850481c2b7607dbe5113144108876a9a5fc5d143184130422916ea561847171470c410e83b7e286b0c3dcbe936418450c1e08353146102c108dc20832f04b486ec916471f1417a28d1070c4110ee0aa61aa6cd4060902f186104c10ac4918a141a44b49584082a03860f042350a857c8a8d807c51041b288302a1013460630a9c2741def8d461041b282da6c88806a309a7b23e28d10360846708410f7503c70452d30a020209188b4b5df1d8c20836530818d20c182536aa02f113842d2c160846920c343bbae68d7922b184451840f0432090f4eaa0ac89a2862084506828097205e30c205821d066fc624c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w59 : PLift (Valid 48569 53585) := extend w58 228
  0x73442cf0843c30c84a15b570718dff2d0d1050c410aa246a0ec83c10682bfe092a241856d80ad75f1082094c51c305c21042b710f8e1101841037d398301cc10c71c3184208645820995420704ce5decda1b471c30582115f6cd032f0b55adb6d886923081e08641abf0481d368109e366035745a9030816084683cd0427d75bf5c4f1c1f0816084641811df064f1a92cf1a8c3083e0856c5ce2411da3483cb1858024443ce0812389883b62748178c0b04228209a9c3020609ad85d29745ca73c51e33c4072c5c510432ce15404e49128c3441842087512ebf5645a4dda83b185e30a18821d0a7fc304c10e3bb20fc31041a3c104ca1a8215300be35e48c238a184c10ae81a716688ef305c511141e085634c531009e1042997531920482d104819525c0c65080c640c15ab216a0bcdf298d104108d60aa20629a1862a8404f0841e12060608861691840ef10186a5f35cb22d481c31430582159c610309650247a5f8e5d1f8a815474510423b8e88a79e292134d97d8b78413983b18588286308160877848950408614708e657081914135e5516e9434418417042ac21041ac205820db9e11038904419d2043811043c20927e9c571bf89c20836510b7813ca1860ebf38ccffe219fa92b7744f1c4c51840f0432c21041a0a1f8e18a60670280810428e32a43010c4883820e8e3837ad8b1016860f04228244a23e285010422f8a3862084413ff3455f7f04d91f3cb16208211a080c91436c105b1923083c910718d24652c4a959195360ac355bca60b4318420864123f ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w60 : PLift (Valid 48569 53813) := extend w59 228
  0x4aba81e9183ac6907961831a0c1311641d8101cb128c13431042a2e10820d16860b841304220d8c0701db10c718420845c31842085563342ea1c424534ea8b55ee98ddf9a2c41c30982210c9fc41cf25d61214821f28c1027440c608810248c30754410604d2cb3491cf2451da2893c705811f54110a14c0c704831a18140b0c138b5d4968496509d2070c160855391346108211f8150b04430a156902a43e4963924898a2c41043371a60611020c912394a84d244e1e8660ae9228630816086681c358441734c1c32853066812cb68604aba7d5da18c59d314310422a1bc1d61026280b1016860b8420874183f30e29131718d5bd405510c71d146103c10ac878e112204d0218412e6478fdc1d6e4f1840b042373062612af8e302406698404a8a204848d156167247c51a20e182c10cd688c09cd589b2e08a922228a1882154bd7c9297c6f398308410a82c7e18c12f12432c8bc4540431c4a30b8a2228821df506df3501cf0c30777b75eb034648f8a38620855f3cb05e18c205821558817041a08df98c1ec8840e30ceb16789d205880b4307c2104332081a295be16b8944a1c307c2078215a82688a2dedc02860b041b20e58a61e31280e186e9a60032e21b5d6757148c0f0422083f8219411278e490804282a06d0b79d60586382e1082119823571d92040963032ca348 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w61 : PLift (Valid 48569 54041) := extend w60 228
  0x992810d9220690a61e382abeda5c3faba26ba68f8a20846f3d1050081054e15c56d0ecca12a403e108215588386308410a8b0413d96adbea23d71c31431841f042ad4607c2078211c890c64891021450da4c12478c0a4f088aa89aa2860b04220940db13b4254805c20582117989824a48f8a308410e83d7ec1e9c222613596a8ae355285c50582119ca2070863504c22501893482921036951131860535ce3145d53070c122a09e236488c92286308410cb4409820dac30a82edf7b362129a60d461840f042aad4ca21b041a09bfba396b101aeab2470e016204c106ce58ca0e384e7c9a241284dc91c31042b1081243694bb62c41c31840b042b21e1a96bcd584fbea039b962c4058215d4d5c70deba8e1974431c1e083662440ca807498845157c77c910c71a20e18a18821ddcf04d5076884c37817dba51c260d63898a3860b841b0433104858656ff807c51041b29030609f7f47545017511a8c3081608554ea604c106fc4083b57fe1b686615a03081e0846e144090f8658eb002d8820836708170f48140349ae22b0b14a11d940b8420856c0c91030d087cf1c7660dd922e28e184c10cdc519016910384a58375b5e18d244106ce9970e4d92125314694386286308260865c31431042288a28620845a20b106105c10a8217e0981820981329735f6850fda020836a1891c32d472e808f530611c4108c460858c408285040948c6809c730711c1608455179c3084108b26315ae358e3a28821558d26d0b7c5630e18c2078219082fc13083c22030813b63e8883b1406290308410aa48e26283f0c1608540fff4842de05819677776c098a28617042319c2b2194c9058415376e80ed867898a2084584208366044092863625b176e609720160846f0890585c269bda6c5d1c318420846224868a30b09a19d69e06c0d1070c168620856410614287060d4f45a4310b5007820d610820d4eb9f4c6c8cd1431842086577acf764160c81c31042a15f4582595f103acf1a640b10410aac418413042a44bdc723f8280468820c29a8043069d13e0170471c6108211903 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w62 : PLift (Valid 48569 54269) := extend w61 228
  0x6830ae01d4063aa70964a1842085557ccd6b4397e82a8b75995076c951131470c160884217f2073c7457a4d1871082098840c629040e0c6261c28895258ac61f1470c1708410eab6a40ae2ba489238d1070c610822105afc510714c7c30590c7141074604d100a608d920b840f042a2c104b5a13870c4108f25a7dca88fc4a14640a461042b41890420678a61852a48ef8aa946ff606d45f35c716508211e4841306800d2cb238b27d4155cb1a20c210432083232fe8d813144451a204c10aa86308160845c318413042a0e5f8b0085aac3e1922269020903a4a0e1049a28153705fc917b24531c4a308219e5c0c2699608e1c034418420846658c2cb7a01c314109b57ac4db1114170816084646c204274022d5c6649148c2e28c21043362c7283af58e8bd785883860b842085681c566cd3c539cd12c943441042b49819e9086048891b0770441f9a8256668c9258f5922086413ff34830b1689ccbc5a16a40c20782115230e182d0c410ae6902996e92194108c064888060d00a54466c0a0338e2e28b10168613043a3c104f4682584d841b8b2271cc1f14160846b097daa655b1594b1041b31022632018669a784102677d81c2c02860b041a820994c5df8481cb04c10a35c4cf09d6eb757126e9c3964c1df241708160867e21b18349ebc93ef0e185c106caaae121aab6fdc1e6d34160836a5481cf2450c20812a403afa308c205820d596bd4c7b59d11842085412bf70b6816080ca30708374d0a90c8a9a2cc8098211a902ce0841c208291049bf9404692c7ae503e108215593ca551e20cf1c31840f04322e104c10683625359b0351d2bae273e68bf6589d2050c160875647148c2628d106102c11085b430cefe408502686f8c28ef8440631a105451ee03b826b8a88e18c21042ac7206102c108f8c041aae4ba634a48e182e1082158915ca1c1854bb9be82e11a683c6db1512444507821545903e28e182e1082190aaf581436f8f5fb407c5184208553ee88d1f00b238d461a202e103c1108133d074fee0e1ba084ece15505695d119924160846f2d524738a1182c6248 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w63 : PLift (Valid 48569 54497) := extend w62 228
  0x70492cb68e5087922b481a20b1017862087670810db34132c321584b735117b9344a302c10a821aaafd7870621840b041afe3898a0b0422c3da8d61a8dcf1a173447250c2078221026b6101fd80ce45c1260b3ca158c3863081e0866254b2856040d230c0861571ca04f0c504f1c204356c7fccdb1354b111450c1f08260865f9b9c28f4c0ba182c10aafe7385c5104220ddf9858488862c12a7a44c260e4983ae112d84af069d607785a90a9a4a2338e2f18410c823fe49239e8a021650240e34021e2827a2e8b577c7e1670e5207a30821547e13c49650f8a20854167f10809bd1346b4982dd284108c6298c0a143026a2c8d95d1bab8aac28d284108b441431840b042ab1041068a0609e5c9f544bd2c671c70c6102c10ca5184c5184208551240a18c21042a9139fbb2308410a8557ea902265184161050a2d06fe4d713d66098a28620855a20820d78209a8215e68d792308410cbf4385585af6c551842085421bf60449e44438520308104469510809d04c28362222552f0a73d52121d345630e18c21043a08df84b2f0698bea9a33c4c131416085710c61851d308830f3442cb3613031452022810c35fe87ab099b9a23928260846f1902034008bff6c6bc91314260846b54243aab4c6c4911640b106108219a07082596906ed02d190388e0b04238a063e08860ade33d507a30e18c209821588504b8cecbb237cad01e74b104229c205955804341583af0aa803507d2da020864257f3470813087c254349983a8237d50102be80df204c518420874103f1c981c18e3147ca1556b3455d2c4a30e182e102c10cc880a092796a27f8458f99b117c70b4d1842085571470c6103c10a82d7e2a200763b6277285c51114410ada6407822040978660e6e589c923860b042abd59407a302c108f6124c0e90420830ae15bd0da12a5c5316af3458820857d1171c115f1c21482860504892134d234c0c1714 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w64 : PLift (Valid 48569 54725) := extend w63 228
  0xf92216fbefc3449601cc0c5318240c20d8215042fc211b2da0570827dee6a83a480588a20846554b09dfab354664907e1882119c20446c606c7ff89a6f8b10610821146c912471c305c210433d1218e71841e58a04090e9756a700f1ca15b246d1c16085412ac36bd81620e182d0c1608545b1050c6102c10c8bc31431840b042ab116baa218e3081e085425bf34f28230b2d22073c634c2c120809421f4457e53c79c917e40a72050c160877b6892c239920e2900c2149854c34e9098d4e15dcb1fd24471c16628d1041108b78c344104221412c682d585981a551885345e30c210432f8a30841088254c734c41250e2382c1088b840f042a02db41adf9298c10506181820415254b44652da03081e0844582094104a7aa68a592308410aa48e251850c6102c10ca5cd49ef7844518420855ac93405b1e6260e23882154e6fd0d911c71431842086409b3837bf10808604560d25d51639347a308211a025455da0853c27441114e04d1fd9423648bc61a20a18821dac914718a2200d2717f571fd2470c2e084670553c634c2c22500da14d80b28409bed0eac298e3b184108c610ac28182a96331569e3404c128c308410ac44a2404152a50fac2e5963d1817081e0855793fd31840b0422085fc22107820909822961a241e104baed7561329425184108ca6063922a8f8ccb8182a86384e08122268d415cf95316202c108d670221651a204b3327884b678b8a0b04231aa29012a61e3bbd885ec8b7923081e0846614105040d0832d31c5e60d4618420855620a182e10821545903081e0845e1d3dac0b041a98a20834167f20f29a0d44acaa0897a78c210423216514406302086584a0819220611c618d42210682503d355c5d0ba02c409c21042a8121c317050c4108827fea98204127f96a63b185c51c31842086622034c3060c12ca8d3777848250b10160845a203c106a9d4c1c1241708410a8255259d518dd680fe3888a0b042a8f76d1aba23f135414994238e3e28c21044a04d841dbfaa59489a4064c1020e743aa81288a54a1a8c3862085504122d0c41068b840b041aa18820d6a8e56b0e92068817841704320d3f51aac293960b8420845bbd7fc5b129e9c2c40782190b3fc1703 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w65 : PLift (Valid 48569 54953) := extend w64 228
  0x1e35030344560f35070a34c7061601c20d939fbac3552863903b18445098219d411d421345390218e3a28e18c21043b20c0a839e71821468c356f421d71fc71620a1882154ec9dcd9111450c410a8227e2046a704036c8eca9a3f64c131cb184170432085faa62c898dae69a4164b059e10a1ab99dce1f88610820d9026a010268c50728830b48871f04c2c35445123843c72441ca44c0c24f4e690a7b4e110cb128c20856f5883c60e0da7dfc13745c51620a184c10aac8e0b840f0422a18820dec541c2bfe1c0218e2228e188215b5460214121b041150fb3c1646a3098a2084630983de10f984439602897c50c16084410ff34c11e0841c328120239481b081bf44d8d8170a4f544c29834418420865f14160834117f21c09930b48174b19210f0c104c6924530c24c7edf0b8358c5005820db4c81a39020224c1c30c5021e196ee4885b1a56dcdb40f430982116a30f8a3a282d0c610821d43491f1444514310432c41da22e28c21042a0d7e5a814f00886582f0c1f08410aa2c81842085419b884a7f2131812172d23081c540c0810432c2820686886a7b80745143098211670ae11b83081608456724688208458415506300b703e56d8c1b9a278e2628d1050c4112857fe0b812fc9fef6855b9a00b041b586482986920614a2184ff6f8a1ca1431042358242010a0a6136f1f70ee8b8a3440582119c56431823070c644719d6442ca142040c1055fd6a7daf0c692262882115c505820d61491c47078211540d3c5c51840b042a88a20834183f4860530c1048 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w66 : PLift (Valid 48569 55181) := extend w65 228
  0x3024207ba20818ce063842a851c21e1826be79e8886d4e12f9438628630816087700c605020f0851057df47b16c4139820836778145b883d32e094c5e98820dbcb2501c324c1cb0413d304c11f09b89434c815a402cb90308410cd4420127b66ab6e8b75cd205c21042390c61e38240e10c08819c40409372c7cd9c43884c18420845a8c3084108f0d162812df9ca63a4819c71d8c0b042a83c9a30836084428d631cbee6f0964a78a183e104c10aae28820d0c89e9daa21e53857a502e10821577411ed905a188219016fe0d9fd85c774c1ca2842130927cc4981c438620836560b0d564f38b0a9c22b795e110cb1a20c20982156bc91840f0423f181ae69238c110784c88a0e6861d0d6e96c0a461620e1882155d81b236c1f0841088227ea0c1205b971dc10c705b104108d208659a0881056d7d7d51d4b4a423de68888ca1c318413043ad1016083413bf7891c3082b571688d4613144451840f0432c520531c17860b042bcb861411012168cc5b18816082634cd3043d12033d910c15274395645c51c318420856225040314140f0414075648d76d0ef923a28e188215ace5087853430812584da10b0ca30409904818a44c19a3130c20618128706a624dd3870c16084548c3084108b5185881304220d1805a164458ea55c6108211671c41088397e23030441639c89e3a0dbda6271a948781cd171416c41431043a07ffac40810280e9042b9c0a888144e11c710423288d04a36392c0e1aa3b1b268bf92238e3a28e1882199203c1544 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w67 : PLift (Valid 48569 55409) := extend w66 228
  0x182041d6809adee0e182e10821145ead4c1608358f5f220bc3e28e18821505dfd130f14140f388107185bbdad01efe60a7f306da50a18c20b821d707771dae11e28783ae04e10821507efcc11318840604109460f446a4b3c50b2c6108215b026548dfc64f10e94358e291850c3708260877418276069a043081204341362693debe239281608357ac9aa0b8a2084410ff24120334130724c5c648c0ca4410cb4c8d3c4e7cd1a203e103c10acc108e2689881ef1a18409279cf149940be8c20845dc79dc5b15e942ea48c52044903e288221066fd55531c22180d16c7af64560826234c4172481c654c0cf048154094209287ac905a461042b3a669298cb0a18668240e528126fef8c5c1c47111470c160856b08a6072823184c25043820a9609a3c1cc15e660b10410aa0a6b22ef886e62e4d91816a6a0f8bce1842087421bf4435de757001b2c0d919a3862863082e0867040b04420a3814c644831615abf4afcbc0b6204e103c108dc608794610182616504228d0420ab226eed6f8f3922228d1070c410ce618d0301834fb6290fb920b71450c1708410c8b8420836e0852d318c10b0486c725810318c0da15410b24560f091ac9c29648df2070c160856240f3cd21c08306cc919ab8a638f8a2228a183c10cb084106dc42690a690d0a8afc36d704a3d2908792308260857a50c1c20c5d6f660d1017860b843b042aa18c210422a2056982c31c17860b042a0a3f88c3e92060468204db453ab8aca58c20582115fce70df3307190308410cadf96278e3081e085417bf24b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w68 : PLift (Valid 48569 55637) := extend w67 228
  0x124a289a240630240839c418192226b0a1d3211a42d4805e182d0c410aa0826570c1d94100de35808d1031992040892040c53086822024806dab0e52068828620856429a20f28a4041892041c20edfa678955305de50a18c20782195b56cdb96105820d04dfcc10f09520b1892127881c3598fb96b310f4618420846a04110735c40f0990ce1410d234830344c4c364141a784602141050c093034f16ccb1a20b1070c610821d170816083520942e2882116072c74250fe38a461842087418a784dcf15e1100557d37463491c314305821917b181e0835041a173fc0606f1243e90839e118528236a626648e8a3081e085640c35b57e6b02d5960f041b29880e4b812b32817bc816471430582159024f35c0db611a202c106cc110384c207c5f705c505820d89a55008d44449605009130f1cd10438a10c58e24318d847091502670c9a58e8a0b841b042b302614110584c32c640ae21d540b76456348a822288215053fc6242652636b0a201baa20836b0c50430c26a9bd2b6c509f3c7a302c108e2216f1c80838a28eb32406b0229693a3a4a6fcd57089ef3050c17081e0857440b64121e0493030833ea56fae3a648c238c21042ab714e160b9c20844117f343091044 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w69 : PLift (Valid 48569 55865) := extend w68 228
  0x160d2c6b6ac2f1827084108c420e194a183220863848401a01734d1e01182099c960408340b9a172f08c104ca686081830a09731e756e0a638820d5e3088a308410a8bc309820d5486f4c7c51c314305c21043a0db42949d744a30e183c108b24b0a62c8e238e0b0432a1c540178617042204e0c217f9408a5a6d2079e102040c5851a9052c953c22862083504129159a0bc314307c20b8219523088a130422b101608351640a18c21042ad50e788eca1c305821507efd5081024412d1ed61150260820d54413c688308410ab92482c1068267e312216f9c2201822187128103aaa3012093646b634f19e26288211b815172d96043ca4455b0dda6af0dd923441042359e30882e306bca9a2014c1c314309c2104332203a282678c69e38482e122f3c54104a8ea0fe38e8a20857315810a34304081b0ff9e38666888a2c418420865de6d6a02c106b229384106a270ffb6844ef70b038c8171450c1e0874233f0c62835afec4d37c4b263c1ef0e7e2eada1c36dea0c2104320d9f9610a41878a80813220ef040a66a8730b8b62dfd1484dc91d14410af40a06164882241249b1bab63d181608362158083825852157ab10ef6482afc23081608457144106ae282c1068297e0aa12aa914879c91a64082118c23496070811db44110b58430f1d3e62607bc2e282e10821199820f14480b1c10206b426a23d728611c5c509c210432c205820d5883860b84208554640e185e10821504efd820e1811c204873a3da0c23e6ffe7685fc91c31431842087594c5daf5f05820d06bfc50482b4d21c333450c6102c10abaa2aa63111d481f082e085414bf10c2977da80a8f9a0b840f042313441078a2a546543b63f8e38620846530645d61a94041c0386308260846820206196442cabf00b8a3862860b840b04324c104b441041bb9ae20784a0e102e0611c6089a260e83fc3d5a101247c510423394113040c32c96d013466088658a18c205821959e4fd51f7246883862861f043a2e102c106a863082e0845d84b1041a0e5fa01a612040ed2c826fa988a923e28a18c20b8219a0748d10f4893170891030ce204 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w70 : PLift (Valid 48569 56093) := extend w69 228
  0x48214c0ca04f0d240c18d157387040db194f196a60f46131461082197762da80b431042288ca05c21042209df901bc2e68b279a35e48e8a13042b5842b040cac018361313dfaf0c6f8a234405c21042af6ad4062902860f042a0a7f8ee9a60611a186e559059706cdcd1c318420856e2543035812d7180dac2ab284a30b8a28620866c39280f3d929d44471c7a30e18c2104331244901922a44d3872e509e3888a3082e086682034bfe055911f9280c2104235146206834dea70e95305a898286308410caaec9e2f74c1372417081e086414bf0884072814cf3550da0944ceb5473a9e90aa258e18c210433b42802db6d0c225db4ea8e6922863081e0864113f1c25ff2161b822481430582119c204141a31d502c8dd923440782114c52755158c386308410c8b04123d3f5ff5b78458838630826085566e3e73b008af9a308410c8338f0957e41e5831aa8a15ab22772850c6102c10a8263183bdb83972816083530de80c238e183e10821d04ffede1bdc220b2850c41088254f23a82caf288c210422c2098215027120cffda10448214c082afcfb558188cb1041ae18820d9da0dab892a0ad2074509821190f3c53030992484da3043ca044081a5b826a8d64a15d24454911640c21043a3e10820df861040d37b345c650bd92338e2b186883860b04439bc28628704081b5c42b585fc83ab0e8a3441c307821952302c106a27960b041ae8a286308260855947e70ee09f14e1ac942918410c849fe08880ecaa59e1383361a9e35f281786286308160866438d20c7ce8054b2f1a83c20548745104235844b27a40825a45103bed181a40904160d40c44eb4263cc13146108215610820db8124c0c61072c110f0c1282e755841902e28c205821560c7d11714445143078219043fc37555b69b826b28588386308410cdca0e2ba54c122cb13c71f146882086661c1b92adf587311a90a184c108aa81d4568610821104afc242b639d91eb304ec0820dc47081241fdc23786da502c106ab648bc6131470c410c81ffe08240468a59e1022062a0122e88ee9be286308160846419849c3adb1fc7111450c1e0856b3421a9033c42ba389cc1574b1431042ada38a182e102c10a8227e204e882161c3820aa154fb4ba3d1861082115880b43104222dc51041a82094104f411819c52838245c0d4c5954d107246a302e102c10cabf4e88820d043fc244d0cf14d30b1850e0812412489b62e7962f181608445c205820d642e2059182fcf1431042a820905dfc849130c151d2085fbc39a48820d9ca04b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w71 : PLift (Valid 48569 56321) := extend w70 228
  0x125454c20818752794551a019a423f963862085545d16e99844aa8feb03c108b0503486ee508211089fc41123484135826e06fe1dd161241f08160846c1cf0c13640bc756012e402c10697041372020c12de2f487630bc605c205821588960704810214c1d9f1ab54650d2902d0c4108d878409e3c220e1ba206cc1d07fba2e28e183c108ce13a4865048b5c7582f89520651c4108da22e9850182a71fd01064b16b940b8413042b50c206304404e0a11f2d8b0922748171450c610821dd1368255acf88331088a2860b8420856c20318c0c70945f1bbb432443358160837120c0c2830609590f8ac33669e3081608451640e18c21042aa18c210422a8041f605bc91a20821504afbca2220f384f1c160845f9016a0ad920f042a147fa480610245a48d5117a603e108211160826728931f6854d21d5b8f35447dbd11c318420856a7101917084ce30b4954081d71060d645ce50820d8c130f0826040dd3030826b869acf7c56650fb206b1c745131416087410bf560281203040d3f5b544f002d0c1f084108ac2d9e2083548c2c40b8211047fc71466a92787861148c286308160856c20f4502130442ca1814c7655c4b5c4b34d11c71f14410ade08843430a5a294c113cb1b1244451042b186e8347b951f6c63b980f041a08127fee541f147451a202c10aa0825abd9c281962572859903081e08841ebf086a1fa6892ca105943f8e286208654c705820dc445c15031c25440f9bd7c7f1c17860b04236bb0149a0b7561567f446a30c21042b72c4181ba4203c2498304c9810b52c4d1c24b158c308260855c305820d9c50430811d06f18a4b1ba3441c30b8211456983e196286308260865431041a29f98435edf1c305c207821104f5f9caa223287c51430582155dfeec5913466098530410e86b9d117fe4c02acb7c1d1e01664083204108de1948385857d9c95f97c40a1e90f8a22282e107c10cb41b3873c919471841304320cdf84416b860dcf9ea422a48a4611142608558420836a6081c580c181bd08fb7c601fc717144450582152294da164ef82d0c4106bfbf3874507c2104320ddf946183b6af8016871900ba208211a893100c51102d23571c624c28520f5d2257 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w72 : PLift (Valid 48569 56549) := extend w71 228
  0x1c23106c27e8c90d911b244106c4886d0223098242019c60e13932f485213d11c30582119c260c2923040c580418a3df4e60a2a588c92308260856431218347d084b0298e2860b842085641d20883cb3440d0cf3b24184617982861b0423a0ec8859e502804998b92bef89cc8a2248e2f18688208640fff6896c704c30318d50b3a040b083adf67d2c8c292251870c50c610821d50bb22ddd15dc8bac291870c410c834fe8081040d9632a595f1ae4b1842084458209b810d228c6ca39010614c1ce748102148e30eae58070c6105c108bce9629181708160857e05120384c6ce090f88f53df15789957112ba5315a40f8a0b04320abf9280e12080e38304bd87076052fc511124b1064082151e08241866c02d110f49c386286308410cb86286308410aa2ad32d81d4f4f1ba660d85307290298e2860f8413045a08ef4215f902049f946476c22095a88ef201f08410afc69818c08a62c306d84b2eb8994a0b820d9430c164b51c7a55914e40b1070c410ace7022203b420679e09402bb545bb4d13df34431c160855bfa4f17f2470c6108219052fcc1070a09896a66b784651c471c7451042a8209753ea020c81c31042a09ff9ae0818206a4cf9cf6f82e10820d58b76ab0ca38b1050c410c850ab981956047fb69098a3081e085546943862084563f24ac08b19a3b181f860b842088405dc833bf74c51644860759531a08150a1898020a2df27e6164618e70a1882114104b85e836c8e9096f60539cd1f1444505821d073fc91071920457782b5ab822479e20836b082a104c1594b17e40f461042af639a21a482c108f61022bf7e5b8d785883084108c818704fe2e9ee4e21c9245d491431840b0432b3a54054f4d124705b106103c10eb88e35186108215076fcd6132a11130c20d30d680d979a27041b296107571a7092922e28b1070c16863084110a88b9e2083772858030983cb74471335d31b79d0d714410b34430765b1346b820ff3826862084732880c3af15b48644919471620e1882196880b842084705dd208 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w73 : PLift (Valid 48569 56777) := extend w72 228
  0x3244a0504088184e35dc0d7806014a03084108e462e71a408304a1e58208698448ed142b018c4885126162820608134b4c122cb1a52444509c205821974903862860b042ae920360835cb2da425acc12524410aac78d3175884c563a83f5285c51043204f1c1cff94088d8ac2e7422081ba6a6306e4fb29890e9a2e28b10160856934f5862440913033c210b7993081c540c0c10437811537d21043c656d14a8238e3e28c20582158822ec93b97b234a6b484534d11f640a182e103c10eac40bf586102c1088327e1a50910363021217676a8fe923860b8420856408b04944a1cf246149158c0b042a8a923bc813c7184130433f2a62e6aa41ed10604f0d229889af5217145880b042b70422011229038c98f5e23706d04d14f660c21042bb101b46c073eb08909be29184451840b042b60470858c49099c0aab84a9810372e9836f9622c81430582154104c67c228651a616f828a61b17c6b0ef08c609a358e0f0423ba428e594b867d2128c3863083e085626046814041d28a54d645c51c31842085622414061612c342fabfdf610782098c61140c211f3cd04438263d8cec6f0a638820d94c7815a027248e8a3860b842086641c708512245e91ab080decd6178c2e282f0c17082e087410bf1443133607da24410a6a10c70581c22484070a0db47171444505b1070c50c27084110ae49620835a20820dcd6610 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w74 : PLift (Valid 48569 57005) := extend w73 228
  0x7a10c126ef075ebe3860f842084531450c6108215c082821445ca04304181821a09123a9da5f05d638820d76650b104108a860b041aa509a3d181e08445a18c210422098b164f6e0a312cab8e238c21042afd99401608458ab7b0b4286308410a833e30a27e3329b7105c1b89426e48ec61c31840b043bd0c2969146081b24081820a9218d561dcab444106b68e6888a2084531470c1e084410ff2542062903cf0821a8228f0af621fe943ad28459020855212a80e182c108828fe58e10861e33038611a7be2a9fa4eae36c962f648b1070c410ce28040db558bac20a4c07820d49743cb020837c2d4b494ec0936e6aa394818417042bd1c13d922d1684c07690e182c108e01861835c6e70ea4a05e185c1088f04132881024efc1d5169d9c2083543e60e8a208474082b310d01cb534178620845d321a40b041bb8ca9878c151492d310a81d31840f04220d2b57c9645f902860b84208552c94f17c9438613840b043a0e5f981410206083b80174847a9822282d880b840f04322c104be54c13c707e18c210432b3ca17b24610821571b4a028c810422c209820d6246ded961158c2228b10610821d0b0fc40854cb6fa823ce68c20b821198430a0551d2090778352184453bb4c41b2a03860b042a08df82d9e2a8c0c11061c53a606ca078ec48eff606f245118413042371461011ce065b2488112c0898420870501810cabe52a80610ca8638c4887940869edbc1a5e1fd2602c4505e18a18c21043be2e1256f0e56849650c20582119982da29c09baadc8b43e28a182c108c638304e999698a0ca128c3a28821548cf243de11a203c1088206adcd63f6c2130412ba2e78a18c21042a09eeae837745399d105820d5cf2c50c6103c10e853cd0f17e310386c84fee61ab22084c1041b290314288f22626582220392a8e3850694442988840a2268668e8a0f042abc61c30982110ac98b3fdba2c405c20782115112c6108215076fc5085aae27a63e2898a3863081e0864582099435ca20438924818e44c0d240f09650b3837b54feb0ea56a22b181f08410ae42b8b04094ce12cdb1bb244106a69e689e38bc61a208219041fc80ca04c1ce28550204130704470719430b57b15117f660d105883862086670d455c16ebc3e28d10260846a243 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w75 : PLift (Valid 48569 57233) := extend w74 228
  0x70c185069b3d325de1e5da80c210422979d698b104108a0c811146880f042a082b6ccbe65c17ccb1d99426288215610820d4190308410a84d7e226184a125ed61070a55456c912471042bc8819468278e6a041c50841e30220c28214931982b8e4c9a29187c5143058219699d34ed0d320763088a308410ea201febb629eae88b1070c6104c10e84b7ec2e112c08d040964a97544f4916203e102c10a8b041348821c908986ac040c0821946a020c88204fe2ce1cf244b902c41042ac5e58e8a208451ba6097206103c10a8257ea061246101028981825bb0d0591336602c106a667d4ef787c50f821104ffe11030cd34c18d1540820429b5e19ac2a77055873b8f4c70c6103c10ca25a817bb08d0aeeab8a592308160865c305820d08dfc431b0812073451c215498da42ad89e308e0bc31042b68a0980d16a0ec6678e87306fe9836e488a92308e28620895b255a23bc2bd7ae5684029511668a804e106c10e85c7e38c11220432020e1235a9d4154334574910423482234e9a5be3122834afa932d0f4e8d219c70b82115e9de022f0c2058211058fcf38c1ca0e141324f9e29c8158c2c41c31840b043ab173405880f8420855247143104229caf404a903860b840b04320cdfa2406f0c216102160c8abdbac5684a30e18c21042af767d2111450c61082196dc9131416860f840f04328907f5607a6e70dc4a164711141f084110a130776578160834d9f8971ff5483c3358307158b689545d756a838c81042388a1531a2d3133cb118cb10422d8dbcc95e18420844123f3161883c31950ce0982c204a883a3ed88a89f6b237fcc18471042ace7e78e18c21042a0b5f84183024090bfd5d05e18820d5272c5112c1f081608556c1ef1db13451deb42228e1882194e079551f14160844257f4180c23141c96081c230c48130358955318a2083c130f08e408342ae1976b6308fcce78f4610422a940ab42c2277074865c982d4813a40e18c207822508afca30f3ce20c1c23070c91040c240c0d0c19c7ff004c104c692a604e8279e69818408491ca78b520591c6880b842086642c2049e356561ac711c710422e18820d9c20473cd043 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w76 : PLift (Valid 48569 57460) := extend w75 227
  0x240e30a090582c2890480e9a241031a606102a1850a0dd0af531bb02d31bc828083201708410ca8c4c1041a09bf8899ef0860ec8902653261e8b24162b2b42889d6582e104c108c4e04cfecb8b6f8c238d10160846b1c9118097fddd3179f345f903e28a188219bd9094d89c75b106660c210423410132040a6372e68898a28620856b5452c62851c2578851139d280a1882118c506c453089de12fb9c20c5385880f042a81d678c520410882afeab06273c9e218e251870c1f08410cc45b053d10278874a73c7c51840f042bd1881c5a17e3bb5c10c71041b11860c704a07890da158c2628d1070c50c17084110e058e52821eb2038613fcab8ae207d384106ca69013dcb501204b158c308410ac41262dd43d786ec91f14160846d2180c5302659e70aaca1072476302c10ace10209810ea334a229496248e3441c318420876a4441825100ce31429e402140996d5ce2f844c51840b0422a18c20582114209830128531c610821904cfcf18d3cf18c30b04530f245588fa02ae9622e962084653c66447160c1834415e2cef0a2a11561ee09c34648b238a18c210442096ed34466cd1f145c51c310432a4f9a291870c1e08650df41764170841088e45f162fe61810f060c2876b753c6990254805a18c20b82195c51041aa18c210422e182c106ae28a183c108a082410ff09d6be96774540983a28d10170816086766073c244f7f74b82009d2a8c389a2ee4c1a8c2086413bf64c7da20c3de10c0c3021ab19e5d09805b62eb5c50c6103c10ab860b041aa182e102c108b861b041a0a5f864542515315ed4f1ae4b1a20c20782190482340237041250c1205c50582156b573c5883860f04320fdf8822c71821c8a819ec90224692b840d63bcd35b07b10260835b20a7ac0a7df02b8e2a2782e10821906afc3434e6b56c51a50c2104233208061055c2055b02b18688308410aa8333ceebe3165501c31042a0abf848f9de98f39223648f8a3860b0433686b94a08129e5a35814640b1070c16085674424243155c711c4451620c2058219a1309f31c9ac238e3e282c108c61065a6dbbb02ba48e1882114c51041b49a22ec909941832e85377a4de1d1416628a18c205821961e47f097c67b9b2b0c72074513146108221588308410883f7e6361854d3fc55c4f813c610821171d27a813041a07ffa440429275db3bbc210f9e3863081e0855b459c308160844113f58247f45118be60952016084654143d534f18a217 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w77 : PLift (Valid 48569 57688) := extend w76 228
  0x6988361b9c6ffae26e483c106c408e19a1205f868b62121b2a89e38b101708410cf83824c248e87c038620835ebd4f1041b9a60aa414b10606110205092f8c11822cd121a96d3dd8120942c40782119ca04531348430f09b8b6565b158c3860b0423288624092a1c498384088a16f08f864983b4b3818e09497697eb890473aa30826084705c70981c30410ca2492c306a4084fbaf89fd3050c1e084478209ca13020cc6571506b250b101708410a8b04133962b841669240ea8a78631a62e6c258ca9a206d1818e084cdfe4aed89f53016083687c20d07ccf19b94358e3e28c21043332260c12861609210267d1671dd10a660a46058211766502c106f65222889022856d44202d097ca1041a820994c09a40b775b1b72468838620856b6442031590c27490d28507c708851644411a5882d378c6ca34410b08a04d30b9b6d8f1ca171450c61082194659825186104c10a8227e38e5b8c1c75848d982b0a405d5041f983081e086413bf1033cd40c5c62482a10502c12081cd5480d28a2cd71fa94386130423394c0872440409569eb38300bf49a0b041a8209bc20c9899ba62f8cc05a2308160845df246108211f952131d22fbdd712334f16202e103c10adc48a7ac310b8608103592fc4b5d148c286308410aae28a18c20582151f081608350d241e083410ff ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w78 : PLift (Valid 48569 57916) := extend w77 228
  0x491c3181502448bc64dd11240e1882119c104328204e4f1087d80170841068b041331901ea8819e31a1ae7e3cac8bbf2298a18c21042b804b1060c48428123e9bee5c146d9c3081608456202e102c108ac41c310423e0619a0885021877df339db828d286a30a18821564e54652f03d0c2e0844163f4c25441c38649d13a82b7668ac61620c20582195ead9e02f09f7304108a082415ff2c206018220c09a3082c12440863100c1070ac74ee7ad898a308360845e2b4f15053450c1f081e0865349346cd2c4a302e880bc305a182e108225430dae23e11f6cb1d141708410c8597e8828065186050a23a708a1840822060c1024471f4c4452c6b1c4108b7ee68c52050c410ababa68b1061082156b8539cb8248e2c4078215077fc16044960dafd7dac21c69e0b84208468085232e8a63cb53817862860b042a98a0f8420847459904506a377e98ba2b40610821176ccd16202e104c10af8f1c60811221eb34a8890461818a69e53a2161b2a96305286d1c5c51842086622541c76943070ac36978b2254816471842085520c8b617445f73c70c410a82bfe0886049144a236fe682e102c108c431898630657363fad080e81506f72c4c505e183c10caf6488d920b840b042a0b5fb0804088784c8a206b1819629a5bc09040e2901942922164a05b6702186092dac0a859f0a021e118b84282b64afa639d4c1be4088a308410cabdd288c20782116880b842084412bf64c20774431a0440ca0484065450c2081024524fa825b6a88f12061082155191e82f710c2922c41430582190e9ef38db706fd08551a8c286308410cb96e68be658a187e102c10e84c990d8fe408102041812a7b9e23bf386883081608547a18c20582116102c106af406735c16bc424db1c20b446da502c10c827038511ae4b16470582114008cab0d1017862086431ff04c30f4843cb149512 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w79 : PLift (Valid 48569 58144) := extend w78 228
  0x192531ca4433c2650383d911c7128c2084650437812440c10304a110ed618618a43084108ac407820d50c16083502fe80d1070c1708410c8277e48843c1207f1f2b787e0b4ab02c106ea48630228e19420e90a610302a9818304c36540574915a40a18821574902861704225c104eed104060850204c1ec32b8bb658863882115880b041aac605c20b821154027098a0b620c2058219610820d05afc13030d8f67246e0dac9406108211b952472820530810546fb6bed092f9a291870c410ab4416202c108826b2e386ef0e8a2e28e182e102c10c824d46f5def0d1f9a20835eb942e28e183d0c4110855fe102804e4fc6ab89f374062902e28d10410ceeca280c50687ae718de19321d31043944471c44507821904dfd00ca3037c18184c20470962c3a42039d0171416084671416ca0945026a00c34c6a6a82dd338651c5c51620c21043b90e082837e26852b838a7384e9034407821544e89eebc00b7144108a0752cd260125244c51042ac207820d092fc91130601cf1a03123476ae635514bcb17a9428620856c5c7184102598f28d5d16f241608367199094b09036448013c58820846b19680f0891072856042ca60808d5486c2626cfcb0206465418471f1470c410cf4086130b5f4ae34c81c31042311a210d1222610c0985b421e32c8083922407822065a420e92c0887848042c18273e2d1d914a943c481c305c210432afdfc072c20bd1470c1f08410caf8a06ae2b54d0103d346d1c70c50c4110aec6ba6c8d101f0816085406608353f1ce4041956440d629a68b7471bba0344078211cca10c4825457e59becef088a20836319fe8deac2068375817441840b042bb2a09859ae1631a61638a226133abbcf2e8e404e1647058211cd10482c344f85dd6c779013041b31081e91019671040a1418267664711c026199e2dd28491c688208650640ac61d1416228d1070c2e08851b837d64694e955c16628c209821941c9178c2e2888a3081e0874265685eff ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w80 : PLift (Valid 48569 58372) := extend w79 228
  0x70858e4b039e50506d43fcfcba3f107a639248b8a0f042af817ea8580610821170c6103c1088357ec062a1360d581b4713144108c60903ac4821860a880e08a20e2b85b34250158c34405a18c20b821991e0a02076844c31853c6060d65a59ac0c953050c61082155883084108a1af384f1c6a30e18821904bfc131b0d4f72b63744a302e880b04235868f7adaa39cd381e0836540c09058a5b5b10aba809461a208215cc920f18114e85415e895c7630b106104c10abee48820d4316d2b0820d045fe058d2070d13470cd1042a6041418a04cd9271aba218e0b041aa18c2058211610820d7e14d1041a098ff59481c43a32abae0b041ace38e18c210432ea4a1e8c38630826086426bf2481cd04092b0b865b185245c51a202c10aa3496208342ade99b585bc93c55598308410a8304de37698fe923b185c505821517084106ad3348fb61b84208642a64860bf1480c204bcb74061ae708b79a251870c50c1608754a4b1041a083fb0dbe08901e3a9385012fd345c5058211898313040918d347cf2c1ec40582114c51842084585595b9745630b1017863081e087416bf04911a0547c30cf63f9ab8ae8ce1e8660e8a0ba20c21043a98a30841088237e70281e6881841b8cb59cee8f826a98e99231481a8c0f0432093f88e1e1a0d06a620c810c70782118901024cf3279f6111c71840b04235226985c252b1e68b9e58d1058828630816087641c30881ca3815c3040c336b11a3b6388e386308410aa860f041a9284e1d2408211165185880f842085415bf0611075413cd048b63a988b20588286308160865c31840f042350a48890443e5240881846ae3324a618347dba02eee689e38c21042ae18c21042352a61872220699c42019c40e12261011a288384886b0608302060db6361d6444903084108930412a5e5895ca16203e1082194814e86ef0e6cde98e18a1882194b04935c4106a451dd58671c26084406628367f1035c214c1850d9066f96451d695507820dc042d1544082a5bb4536e8e988a22228821170c4106eca860d9205db6e0bc6128c0f0422c21041b62611213ae4c1b46609b922228821594c1d9934f171b9c24f7386107c10ae411042e08a81508a2abb960b3c71c305c20f8215912288602 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w81 : PLift (Valid 48569 58600) := extend w80 228
  0x442075444c304131704511b0dbf2b6a69c42fdb381786130423c84b6a052112409238ac61c307a182c10ee061610408b07501d49b97c6103c106ac41041aa18c210422c8b740621ba02c41042a0a1f840d82fc72c09ad678e18a183c10aa0826f15eecb1994b0dc207821188610809515b579f5711d94222882119443c23434c63ddf24729034407e182e104c10cc821e4a219c12206ab7b633e514816e2898a0b6202c10c8217e81e506baf1f1604049184208462542670e511349422a4882118cf84c4c31a8efb335a16eb344106a861b041b786dd6647607c51c3184208562086315f401e601a20a183e10821560d2c16083780c63508070c199b14f1085346a30a18c210432ff34e14307c20582154225c936c449026282e105c10c8357ee9061428304bc66698fb2077900b0422a8bfee8de118f4de6e0a18c210432085860e992ce1647111450c1f0826086511450c61082155bdcd1c305c20582157a30e182c108a08342bbf10338130f53b574c5ce5a0221960b4309c210433c0e30219ef0419c7af52c08692286308410aa48e0b041b6a0bb22081020e44139077485ced3c4cf670821141048f8413041aca38820d79a1290bd29a2c41042a0c7f8422078463611a52392694dc1be40bc614305c2058219c0c282207092079445d491a20b1070c50c160876718d6c26841d30903ca3495de0443021453cf0413130584cf1441d23483df4852c7083024ec05574c03a3cc14640a182e108219571a70fe38d1050c6102c10eab5e85416471444b2e70e182c10c846fe80893c0b070ca0e30ac36b24618f0edc3a2cbba2dd2054119943860f842086410bf2441d6d9f0240c43bc81840f0423714c9e19a8e56a98f461d8c0b8420856220c5ca108086307281043637cd1f8943a28e183e10821990b3452024410d25a04024844071850c50a0c1a84225b6842bcd0b820d563094607821146e5a03ed4c13a4088a208656294208341abf78431318c10314d1c3648207 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w82 : PLift (Valid 48569 58828) := extend w81 228
  0x4421e48141a08941378820f15c0c34286a03749386882c40782159c284b58984418a6470922032a160c1c22085d21034c124b0c10304d8778561a174f12a4b10422a184c106ac41840b0422ac617141e084412bf09bc1d2e5b113cb112402c108dc68e58ca8409a079c388e248e218e0b840b0432c101405880b0423d966b022612e37f7ec8ac89a20e488211b881030d7704f1aaa60994a1947128c308410ee4a1813cc261842861115851b26b83863081e0845609345e30ac61a20821903ffc230829a3025070881df1088a3084108d0384095279c3b54c152942c41042aee49406a24d1b12458820864147f1083da10b0812131d11430c610b68a24408560308204368d3043da10728130338950c741020c0832e7fe88c39d405230a182e1082196102c106b084106a3010a60b041ad461c314318420865372470c170826085419bf09135ed54f1e8942228e182d0c6102c10ed031461099a42878ac2610c87fa52150dcf1e8660c21042b7024042ad6f5d41359425c81042329858c2837c6cc551087341786308410aa5186102c108e4608d8491666988b20169184108ca48618506c47bad6116402e880f0422bf9231481042208136f1c156817a282c106a48e2863081608550c7078211073fde30808206e4fa50a980610820d6102c106cc418504606384a040c12473a88f4617144c514305c205821d610820d417b9b6d0820d043fcf7411c328c0d31c5830409319a9ac288c5007c2104228da4d205c210422ba41e6b8d1070c2e0855e0b0d305c20b82115a7670f46148c2863081e08740a6f8367f2470c530339d6501da21c0c204c938698bf201662882117f1c688308160857230f08a0447820485f7298f1ca133241f0816085458209b494da2503cb18c407 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w83 : PLift (Valid 48569 59056) := extend w82 228
  0xc41690df9506412c4c51042319e8889b45a238fa623b281f08360846604b285550eefb6c6025098a0f8420856e09ebb3449491e8c3b187451a20a182e108225c0b150290e0b7457363eb0f8a308160857a0881d35dd1eb7461798328e2c41042b98651240408898e9288042982aa036a6238214858820846848275738343c73c40613c4a30d1026085697432c541c4d214458931c182068c55732ef8e8a0b84208441351329f684a30a182c108a8cc501b4716208219065fcc5c618c2125840c6749f78ed0e8a3441840b042b3048587bfad88e38e182c108ca40658c40435b60f4763009151a939807a5f690923882150aa121ce97805f4451171470c410aaa53cdae233285e30c21043a171f9e28a18c2a1731f92601f144106ca086584b2d6b6b88692308160846211748ba14c519038628613840f043340e3ad9398e9784490386308410ad468e1a4a9e9844162af099e24869e386308410ac4d0e0818204c23e47ad897e9a20835f6a60c2058211170841068b04121532ed575df1a20c207821157a50f4614305c207821d07cfcf0cd0571ca10b085aa8805410d245190308160855840b041b50c214fe922b481fc71c305a182e102c10ec831aa1610409b60b44471c5c5131450c16086504132903ad08901e08843ed085866b2cf94858bfa02083621042d130328655849d14858504328d20b049ae6e18ef89b49a3e282e10821550c4106ee1aa1312c3aa8c7207630f8a286308410ed879e31260e18255def3797c6102c1069304133083ac29820611aa0cc88814b08386688ba2090d84d1fdf1a1e49ac0b041a9de7405c51c31841304320a5f848c39404834d131461082158914062441c264c50a3581c64c2ac6ed48662ca02738d010422b092248e238e0f840f043209df821bc710606c6e885b2249c14817084108dc508584a9012897385849184716202e1082199020cfb2187604a25089201f08160855f324160837a041106 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w84 : PLift (Valid 48569 59284) := extend w83 228
  0x1caa0304c0e7342203844087ac408103498db55151660d1061082154557a797c00b041a08ff9a60ad10bd6ff804e902083684c30689a7f36041900f842084565954444a53c5c507821504afc91d0b01954651c7451620821590215f52815471ae70f8a26288215b4150a6550900a60e520531c5630e18c21043b2040919e4f17d29c2b9cc13146102c10ca04a0d4119660e8a2085414ff28510f4580d21442c24881ca44b54022faf7c16862083647060410c20c1c33166d01fd24531c70c6102c10ca092879c9104222e10820d53a6a0226d9e2084416ff0dbe86bdd744a90218e2f1852304c10cf24089aa20810409a8fb53148c262888a0b042ac205820d9815d23851c70901c23413d225050374221ab028513870c1e0846b2841c31500c67837c35915c615f5119bf9c35e483c10a820fe62610304b645a228a963ec810422c21041a94658a6382c108f261853a61e106caa58b9658f8a3a287c10acc21639c41e1849a26a988e9da2308160846610329230b1c234315280c6ac2692852309461f14410cde1914d80af3b8316efa634c07485ade2909b6278892050c41108b84208341bbf096c144ccdf1ef943e28c21042b82e384e98186b7c83a68c22c9313ae0f041bd32404325fb1485de504e10821188c5c709d20706ac7f55118050c2608353144106d6d0219612a45cdd81c794368e2084692171cd14c091ad8a6db1d0e60820d9d134c1851085850c0d8d4280a313041b2c6390344058219542a2ed91d141708410a8704cabc2c6ba2c8e0b041ad8a0d205b104108aad2ebf68483983860f043217bf8a386b022161259c6d4181cb1a640f461714410ce2690135c34ea8a01ce1041b19220e3c2218184ee8d88b2268f384c51840b042b72a7a408840c3bae268f173074a982a896362482e103c10efc088d9a430384808132b8947278dbe582c108e281011208650c4085824103c2090b86e5ee9a5de1d02c8b64584913146108219046fdc113 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w85 : PLift (Valid 48569 59512) := extend w84 228
  0x61480d9e59c39248db923440782159891472da0432cd14c18915d799c3f8e238e251870c410cc839eca063ea9839e302206b087a609239e718184e5047c18c20b840b041b322406532a849cab8aa32c938588308410ad0384218b8c088382218d4281e716bc32a4c5e1840f041b11a107061c38755fdc1d1c0221e3485c511146104c10cae28820d4c51c310422a209a22228b101e08554be0d546800e903d0c410aa1c8e88d101608442aff1d514869214728d2082d6114086069d186f60491c5880f042298a3860f042371038611a40408608124816a627373870c168630816086412a81be99f886880b041a820d43e23a8344184208541b3f202150aa6bac3974c112408211a440ce04171f18920a09da2d941f84451ada82083751c1b4a18d82e0113aed316fcb13b940f042ae1a2e9887923860b43104320d9f88102182060d50070292c43863084108bce9637c80782114104bbc818420844123f30734420f58d7030d4c4a80e6922e28e18c2104331021a4118984f283848b861c13820629838c1d70c4b3c855d7c4451a20e182d0c1708410ebbc8148c3441840f0432a182e103c108a862083414ff5a00c65452cf15d46caa09a3ce1041b102786fc5f9d615b53417860f43098215cca10f0d04f5954421cd1852450c260856f3503035503033810504aa9e788a7ce164709c21042af3922e28c21042a874a1a202c108af186883081e085415bf3040865081832c844c5eb8f8a2e28a183e103c10ca06c3f568533980f04220a3f84ca5c2ce5e148c0b041b28878a09f4312f6461ca703f0c4108a082715034c242c23bb5f108b20711c16084713050a99da83a76219053836441068243edb55184a6088a208442a53c7e5814de60820d7dd6511a24544761982c8e3441c305c205822d019ca0ecfda1453986b00fb08c9c547602f081e08457cb0754410682cfe29e78420610a04b75515040acd1847184208559a23ac6e09461c31840f04322c104829fe488b84288fb4c901ac08823c2a801a35813b36754477983249627e962628821d051fcc10634d2d3 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w86 : PLift (Valid 48569 59740) := extend w85 228
  0x7842037c0dba0b8351850c1e0846744111204c0d9828b2b436e602a88c92358e2228c21043a089fa6b3883e2b842e69078a929e548ba2c0c6958445cd11314410a823fe508129057fec895205882084640c247822036c749035184c51042b688604081bacc5005b1070c4e0845431840b0422f44a10640b8a208540fff78d1138442c328420204c40a0842d25901de141339350103d3416c41042280a692b23dd4c541f1458820864167f34f1a10d9bacf18e40a6384e1082159084c9113282543498b94c6fbf6903c106ce3041410e6a093aed0903140610821178e5088a2084558ef0bae0f8a0b840f042a9902d21e6e9c369960b042a11bfaa804129c8bea8ac6171470c410ac4e8678460658c8261342a8d02a9839a4a0d840973cecd711a4b1c305821152eea02f186102c10afc608b3a4ae32a04c120942248111450c410cc611858e11021e12d48092b62dd284106ca810506bd2326b88990d216a4098a308410cec4266850adad572b2338e386208450412898ce107e60c2098215042fcb0408903040c1b92800db6386178420845620c210422a3dce1d1416860b042a5c104a245d487d753c6883860b840b043af6945f5a121e9c34405a182c10cac6a501430582114451a20a18c20582191b9e2376fcd60f04c2c20a095f6e80a4ca13a40a18c205821970c170841088b041379480e78c20858a41e1b8d77bd686a30c210423114808b1c08ed1a0861422087ba2b61292ca87c70884a39506108211d812034c12046896026c913c6b113c5a900b0423384bb49a60ba3a5963084108d4106751e05512eb2a43081608453b940b041ba8283411c5d89690d105880b43184130432dd2bbcf7078902f1870c160864147f1100ca3032c1094d2ba0b42d72cbd810da9c2228b1050c170841108267e18e10902c49078c08cf8a45dace21620c2104234163b24161aa8c4a62f96689461c3098215ac20a15e4018fd747c51041a89c095048793c4c51620821904909eb5b225b69e238e34407a182c10ca2fba5413336808daa78b1070c411081ce9076fea0ed9a08611a40e314e41552b89db4e163660e18c2058219d88803441502 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w87 : PLift (Valid 48569 59968) := extend w86 228
  0x68883e48238608878e30820ed02c1c3825b3e6d5918d73458820845847128c3081e0857a30b4c920b0d09fb9fb43e288c106ccab0184153691d0b42518610bc108a88e688c210423f1449098c4a0d8c0c2836c1c44add1c309820d6fdf6f36e11840b0422a16ffed5805af4d1a0cb16ccb13d24531c1e08858b7dd7bdf17e40c20582151aa522e2fc44c31846df3585022851de0900cb25c20248d0c63840c24b9e3cf6c5990218e2518160856f15eb06aec0d7ca16a40e188215b481df18c1c635820768410a7992032815c78504134911d61580c63491075590c26190d0a161115ad53161c9c320cc15d2440491de408b207630e182c11683b7e30220cb186042af69eaa8c9b595043ccd1714170836086410bf35818230279d5aa80bd1470c6102c10ac871280e107542cc6b080e58b8a0b840f042a191b8e5d714c8cf143184208558566b5474c912471c31043a0f7faa80e302c201123a67963be489238d1070c1708410ec8436e8a80610604199e63ed3bc2f9285e302e8830816086567ced311d942860b840b0432359559d8ee098c9405880b4318420865f1450c410a8b840b041a13df82a1608820639309b3ac09e38e8a286208541b364d0135942e28e18c210432e18c21042a09dfa42a6b84d753a817070c6102c108c41bd257410be21a4888a286308410ce040e11061e30615f354f1724b14a940b840b042af9ed8d607820d041fd03c110b481157181056719828a9633248c20582155e1251152941384208550f9cf143078211057fce74f0cd10b0c128717a2c8d1a278d461c3058215659db4c5630a183c10a827fe1210fe6ae2365fd41c31042368a60e10a604f04052158260e182c108c4128487bd378671c4106ca636b8c60e9048be1b2486104354179d314640e18a18c2098219451a1616c418a70b09220854157f1440c22106cd32015713886c0902589a4a1714688386208777 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 24000 in
private def w88 : PLift (Valid 48569 60001) := extend w87 33
  0x1ea903b40921841b6980358769cd09c21042351838e51a18432a80c720cb1c315884d650e8a2628c210433b104041036c87db61b10f4617141708410ab7f7288e188211045fc110a0c3024598290a88278dee582c108b77f71581430782115ec907820d055fc86ce ⟨by decide +kernel⟩

end TriangularPrimeCheck

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro n hn hu he
  by_cases a : n < 48568
  · exact TriangularPrimeCheck.w37.down n (by omega) a
  exact TriangularPrimeCheck.w88.down n (by omega) (by omega)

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
