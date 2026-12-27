import OMAReductions.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H1_R1
-- Credit: @ddanila
-- Adapted from @Kay0k1, proofs/OeisA231577.conjecture.R1.H1.R1.H2.lean (35495da33836).
-- Uses the interval split by @walterreade. Original license and credits below.
-- Replaced the data, certificate format and range proof on Dec 27 2026.
-- Each qualifying even n has a coprime decomposition of 2*n+1 whose sixteenth
-- powers add to a prime. This excludes every prime divisor up to its square
-- root, irrespective of the residue condition in the target.
-- Low 16 bits encode twice (n-x) or an odd tag for a certified skip. A positive
-- row continues with a primality certificate for the sum. The large links
-- replay PARI certificates with the two point coordinates normalized
-- to agree. The verifier derives the inverse hint from the denominator
-- product, then checks the replay without assuming primality.

/-!
Primality certificates for A218656. The Lucas checker is adapted from @ehsanmok.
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
namespace SixteenthPowerCheck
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def table : Array (Nat × Nat × Nat) := #[
(0x5951527043c3735f7f95ff6808ebbbabef12fc4925085,0x0,0x0),
(0x22e985e08434cfe0e182edd878040bf0555c98564aa51802b746768f,0x0,0x1d3efbc234a42708cb1a7078aed400bda79faf30b81240553d601c57),
(0x22e1a54348744151943171c07f18d70ada575222224ac1d2ebea83c1270281f,0x0,0x1262b132cb44468b512152690cfcf08f4ff4127ad2c75e864e9ba70051ff35f),
(0x1279e2744aa5afb334566929b86538f3653f477a7b3db4e16b04f5d53a51091cfead3,0x0,0x97e27cc56522ffb6e91933c7fc59c8070847ae2dda1168bd7e25fd3615766fc52602),
(0xefc06f1f7f8e27a4362fa4000156b466f5ea449cd9b8b59d7d4743a5e7cd683ae53f6101e781,0x0,0x3eb0f0f7649c2c75012bf14817537f04069746f6dc07c9f17c0b869e63819dcd22c46148498f),
(0x13081d6efdd9ff212c2ef5d26bf630879b65b81dff1190785d,0x0,0x0),
(0xda74a5da84d6c70245a908abd4102452e3197fc9c79f2bba990ef,0xc50fc6e31f140c839877d1b0927da5522d61d979060093fa795f,0xa3a44582714a663e3cb3aeb561f7cde4ad84ec607fda3105703a6),
(0x193b97c3614bd9e1527918e9e91f513fbf35e2a5c9de6754296560d3da3452d,0xc11724ba0d76ec839253002b001ed6b85153cfcb4939bfbf5bdeb98d129637,0x12250783882c3da568e95660cdda70b380f4faac5dace4b2b5afa79fd8b6a5c),
(0xefb89671e3a3903bd6ebfdafe7b40006e293562b4822f9768d809f5c27f20e630bf086e6dec1,0x82f6c5c035ac876f008cd783316b7c7e92b0ad7eb5a584c522f334905598d829266ba893673,0x90bfb7518629a4a3503b925c5f706864ffc0f450a2f2c178483c9dbca2161ab74f9544949ea7),
(0x903235c494c00ab3467ad05337ed7d59117ccfc9dfa250ed,0x0,0x0),
(0x3523a554be82ec606ab3d9a797372228ca9819cd23392ea53814ac9,0x1864af05172b3046955fa48e1b24f3bea7fb7dc6640c3640604b7e6,0x11dfde2a7f6fd9542f316d4e1230c15867695ef55d9f9ad7749a0c4),
(0x22d1e672a2818be1418aef2bb7aec999bb76470d09921e2806e35e5c61a41,0x0,0x1a1317ae32d203e123d57eddec62ec51f63e868f569033f9e33ffd6da7eb7),
(0x4f6f3bfe17a84476686aa223d997277819a7aa1afe4b0812ab52863e03b242e043,0x0,0x8c906aa4e23ad86afb7f3480020d42774008dd4db4a4be02bd70a00010dc697e),
(0xefc3f9329f4088f070ead99753ce70b8a1858380ccf3b82abc0bf935af32fbd1b44428c4be41,0xd629ff1ed6d2105f5ee0475d5d999a5c462bcdac1fefb46efd82b5d05b4f86e1e7edeff50510,0xb313374c02cecf76aefa65d54e1bdaeb2a6830c3550154912879c76e2efefce4c4bedaf772dd),
(0x3d8ac5a61a84e4300e0809d533f24a381b15b604c940cab86f,0x0,0x0),
(0x910e98c334e87906fe805ff33c39bfe7eab1746f8f8f24c191b343528d,0x0,0x54110222ee520787a689f3c516d9d3c56d7d89e8c0fbae1bd0fcf57f76),
(0x85ea76e13e9db723c7fa0abb5da35f84c272236fb62cd46e507057d800eefb191aad,0x267ffcfed14412c8e9b0575b25b1e442558c25b96afc06f1881002ba76b5b70b1678,0x361f8db0627bbe2e1d029f0cf0cecc19440b3a4bbe4c98d1cacce9edc4e41b598c0f),
(0xefc1a738abc6ab7820f687091d58dbbe372ccec831490ebe9312b2618c67113fa90f419c01c1,0xe2f595b89366de91bf947115606021829857505ca346800a025b3e40babaa64040e70f4744dc,0x9be0061f6e80b9120c3b0fc04419787bf8cc44eb06d14cee3f71150fd7ca85e5457cbd48178c),
(0x513edb7b384706bf81575c5ce6d1e450809678515a1cca3,0x0,0x0),
(0x144954c1899466c34d9c0a9d1d1609245d34c4fe3fede3438e307,0x250aa2ac0347492788d1ba0cf5051e9091b720e965d18cb8d10f,0x27f4c1785692d6b23a300b720fbec7b26c16c558294d509737b8),
(0x583f3050d10672b862454e6b00511daa21fd556d904bd837cd7e625a565,0xce373637942bf0b7a0f85d821bb312de7b20103214b9534c104c09567e,0x3f1488277fd1bb2a0a834b2c761f1963f2f6eae5571f07b65afe29b1cbd),
(0xefc4697f8c039abdcd73c0deaef9d160ec8131f2c64758fa148b52ec4da4415362332e7ef001,0x155fe5395c83bf0e3c5cf2028132d4cce4dfb1dba660240914b734d1b04972027a8eaa339d93,0x2911fa3d2b94306749001aefba04aa4e7ae24d520379b3c39e4f020ac5ba16fc7af567c30870),
(0x306c7f07c430b20e982bc63567c83487337508dfae44f91b89,0x0,0x0),
(0xf5679a8a56e564a5f32fea2c5f16b4ca668cf0b95e36679345ab05976147,0x0,0x7ef872e21ff58ea95f6d391ac370f54f6e35d1057284a17fbd7bc34a7326),
(0x1ab9c6901038e3577bf3e9525b8fb183367bb596927909001f50c970b7a10d7d21d4c5,0x0,0x118033e77ad1b605e68250dc9c5aa8694f1453addaffbe74547d21cb0b86fd910bffe8),
(0xefc84eb480cba614e4263a97dd64930fd14ea46f57b4fdc0447a4e65685db14366e6a6dfb341,0x16f464efaeee5f9e01b26eb1f29b96fa688fcfac77d14bb6bf3d32090245e353e76bfbf39679,0x32c65a377cd1654e6a5bb9fbca855a92c58f6ab0d4b20b4782f9c4b25c6a563f5d164c3fb6d0),
(0xeae5133cd00abd5848ceec87365fa5656b4ca07d8a4d1697b,0x0,0x0),
(0x23ae8e2c8182a35131c42fdbbe56dbcd4bcf15a6e6278e2c7c9f59dfba3be557f3,0x0,0xc3ac483fbfd509aed187cf4f34761bb66e9cf6d748d7f44c69a01b7006ef71c25),
(0x732d9e6b0758895ec1cd4f9fa7896d66d0f72c1525917f53c9c79217c87a8a88f1b03d,0x17f403dae61139c14b50fb27a636ed499b2c8676cdadadc408f0266750c276a4ca909b,0x1d8ab45d5577ab2d6d88c48a416e32e5f78bdd20bd8f621864e099f45fa67e8e9f0039),
(0xefcdfad4d64b5602498076c767d120c71112a027cbc2df50afc9ee9ae6f64a12e892bab00201,0x4f36175947d17145ce18d01c975629ccb236a5e7365a5ab44339d1f45ff11c84688166f4d44,0x4e321f2f9cf628ff9dfaedd06f050131649432250a33f431bb4b20375ff82f8f186df1931480),
(0x25c29511d1c3c01ab4b946d24cf89e7365826220b9c7c9e65,0x0,0x0),
(0x581d7480a68beaa65f8c0b020479d41146c6cbcee9e64745c4beb0c59,0x13198e942105ccd22c7ac8efd042a33a223fab9ea509031762e15a32d,0x21563d12bd5f94214a8827ca254962985373c772af9965be2a9d0386c),
(0xfff41cf6e6eb64ec588e15fc83702312c54d31cbae713aabb62768db420e8365,0xf47db8afa502f575d564ab01a3a1f652376fe3b7cfea4a7f5c306a8103aeeb7b,0x11b7f9518c9d259d5d72f7c4c0f314a23b9596faec04acd3c4361697c623ef6d),
(0xefd0d08eaba05b8acf0d96d0f218b35d0471017ad452412f4858129a91cb59e22b5e1aeb5bc1,0x954462ac1865f05ebf15d54c060448d5fd653763020fc864a2a7284d89f7c40c4194826980f5,0x7b2015178e74f19504fa5e136899e6c2c43d14f10265ce43725c844c6a3bfc5127389461bcfe),
(0x12146e7df0b564f6b8dfd00622542f91c97fbf89e98c26b,0x0,0x0),
(0x302b718c89b57f863b8780d8f2c2ddc61e21ecd3f2132d86f3c6591adfa45,0xa20a409f986daaa88a49d0ea82b3cff4a32d99b87567b8a9268421fa90ea,0x25fdea689e39370e0bde63a32b37143e789b82dcd32faf8beb02740a8c470),
(0x65b0d7df67cd2f9c1e1de74e9a2f1b0b2b81428241c62cff2b8f9a0fbd2902186d54e459,0x3d4cc7e586fb6d50557f3f80ed967eea03af13af460c73962d7199bfd9b97de242e1566b,0x3cfd4cbeda13afa9b9cc786693db75f7bc214ef8d67109bc486aa6746add3cabcbc5d8f),
(0xefe6e2459af19f815d4cabdefedd80dca9f242bdd6091c19efafa84279a88c822e0d4d1e5e41,0xe36107a2d9eb97c73d6a12942893640c192e1ce01cfc7047a3cb0e454926d65ad30aa883e3d9,0xd9ff79874913108546d5f48ae0fbd5efe678c4b54993a495e501ffd49ebe5e502e531724111a),
(0x2f771ca299e2c482a704b0fcdb3a8fd2b84328e1a66355ac585,0x0,0x0),
(0x14c41c87235335f929120d6e9f6c14e8ce4f4a071035da0922d3,0x0,0x11466c80b3b8e497435f1ef71fe84a01da759d96ff41124e077d),
(0x1b21bcdaa53cbd7a04bf2b4b5a52673579f65dfa3df52e7058ba887ef71,0x0,0x13fbf09642835be9a629cf754fca1ee2ec9049209af439a3a4313f97ac8),
(0x10c703f8225d2519fc2c18f53e8cfeb55df879a3a8ac4540c78f8883f3c6ead95a15,0x0,0x7c176a030e09851ba2cde2b11a740994a2c756dadc734e51e8a222bd80dadfe7a1d),
(0xefe60fa16fac4a1340b2cf863f540c7a8808da7da262e90492b0fb762f8b7c66864866b23001,0x0,0x93dcd11cb29188862b2155359497c690db5051c3eccf34f13fc5909ccb8f7142b36102756ae),
(0x3acd9f5c725d8ae33b999cbf765f9afa949f64f73afcf,0x0,0x0),
(0x159556ddd3803f771527d1778f410866af245f91eacfac5da769,0x0,0x129df36443053ba325c855e45bf46d29e71fca194c2625b60817),
(0x3173877c9a945b60f05188d8fe31526769a6a0c1cbc2c0f97a3d0ad259,0x0,0x2991d9c99e831d5b3063a8769c5d6e51396b62e8915dd617731a70da3b),
(0xefe3eceb060951425a5a018c2f283d8e363e23a32195717371538f478723d6e4f815bd5a37c1,0x0,0xc0a173794aacda6858483f52c160988dbcfeb098a68f42b3c2709cfeff954a0cd1de0533e4a4),
(0x4935ac47a20efd420cbb32e8a0b65eedfaec88f47b86f08dc7,0x0,0x0),
(0xac0169678638f79320153f95ddd6a368d454bcc0ee6188ab914aeab1afc9fd145,0x0,0x526355722bb1c4955240878431c433a3e97c12cf77cbbcb0b4cd064333c594d32),
(0xefe7bab31044d8d3121ce4a92ac387360c8831bb3de0e4fc3680b9af91033431489858ab2501,0xa826be64fc9722fad83334a43bc26183fba9ea534b3ffd334fae5e2a32d826c880f037ae34c9,0xd5d981501e37727d4b080b9d4a6aaeeb3bdb2edc2648b3c27a057d87f438b5eb92e6c6e94d2d),
(0xc1683335e6cfd1b5bb5a56d04c1229f638832f5386700968ad,0x0,0x0),
(0xe01ea62fbb09dc0bee2dac4f79ccc665512e48498abcae83ab32f5,0x321c2f97f4c2265511ed3ce457686155dd6c548ee66bd28a34ae27,0x3422fed7fb0745f414d15afb4043cb2c0ae5470993f47a365b8b32),
(0xb3d1d7c88108e5fc70073fe445e46f18fd178e317f7b2e6318ffa2957c4af,0x0,0x6974985c885e80cc9ba671574475b4cb70587e443e29e4ee83fd71638cda1),
(0xefed31edbfca2944cf80dcaee858e2deec0c3684a760045e776c84bccafae752e892bab00201,0x0,0x30de34c9e0664c89f196178e2085a002c70349b2ee5d791695402cc18659c88b41999ea3a55e),
(0x15bc06988a0e2457e333aeb4e579c287df7946db62ba7ba5d7,0x0,0x0),
(0x3530f7233b90e0f6cd3d45f37ba5f53943a1a4ba4d89e1ddc5352d9a53ad1,0x0,0x2d2cd04b7f28d6f735025f08ecbc35bddb249358e519b224664bbbcfd74c3),
(0xeff1051d6ca10aa6c91936d8037edf979a037e4f905e4b8ba39821fbb4df63f6790ab71595c1,0x3b5e0ffe8d942e8dffb7773d1b6c7914c5f6151af178de88a7330c7e772c786995dd06690bc2,0x68254aba4b22eacb2f5f9ac70fd4cbfd11ccbc84accfdc98982a4db232e37a07d590c55df022),
(0x838822c8a839518ad8177f4d95b49999a78f92c550b5223,0x0,0x0),
(0x70d9356fcdac2540b243b0dd6afc6761d7f0e79d76f71c76ffb,0x686c797d1abff281c39e2d082f94bc1406e639a1f3754d596c1,0x495891301a893d0382180fd8d64c11aedb91dc29ea37e253e2b),
(0x1f7a119ea07209fae6d4843c3000bb825147d4b8be5dbbe4167fe0524eebbc527,0x16b16a7e45d1d68313518c1e4dcece74e78963aa6604b8f74a4f45b837823218b,0x14e390fae1739c57e219399f1c217766bbd6362a293960e2be82c58459aca7e2e),
(0xf02c32e044d89da9cfb9ced39115db4f9548c892d656755da8b8782e382d6e8a7852d277f8c1,0x1bd4cff60d322168d440d7f23031fd2efdef17c66bd4d101ed767984b3f2bb950f353749159e,0xe8e347ee775af1339eac00069867d32cbaa8600e235a04898f7c2b75515373f8704449dc4802),
(0x35b5f5961df8dbb6827cb8a7b3e5bedc11e11719b5b093d2465,0x0,0x0),
(0x55ebb9b4e50c0db5cb41d7528c766615ef1f8c5fe795ec3e4aebd5375d1d5069,0x18050be9fe413d87a6d1eda234dd0748ed0dd43d1e3bcf3575ee2f85cfde004c,0x61aec20308793a3faa814e1b97c55200558f9812dd40c1115e6b2e71c30f872),
(0x3979effa4238502bdc37cb49f87633ca2bb4f9cdf2a64abe0f2ec9bd7301024683d,0x273efe84548c3aae5f2f6461ca9f27b67341d2433b6d516b818213047ca4d97da50,0x24e4db9f449e803e01ecdac6cca909ff329d0fdb7370ab7c8e0869c256de7eff82),
(0xeffd11001c9b30630c55e42525a5617acc547d873ecee3c51d619c135e4884006f283d8a8e81,0x685e48fde28e78ea21dd3aa8d43ca3d386176ebd3b9b2dbae06b4deb33aa2cc2ca87f07fab76,0x2c4086fa71182c6fb12d0607fb0a3c90144df553cffe913182656b429892329fcac7b3aff20e),
(0x15e9d76d39a23ce9b490fa345b2661197cd2371669756df5,0x0,0x0),
(0x539d6ec9f014128640c77977040cf32bdb7945d686641c024066e6d49,0x2c6ce5cef19bb1daec832bd6f652bcd9fc1671013ee348d886cfd4660,0x2622ef09e6a26e9191a1aefb2b1ac4cde4ef5ee532020295eaf70a6f4),
(0x51156aaf530f76f6b0516f89a9ad8f575bc356c0d15d52f438efd44424b1,0x4d981ba37a8cf69307ab335af2fdb9db9c1009991826227bcbd147c5dc9,0x26804acd0d47733b07f68af6d897e9714c94225c634a2a72e99e6d257675),
(0xeffb79760c0c1d0647999bbeea6d64430605b6d412bc337295e2f873546161cee8e6f976cf41,0xb5d3935ef0e770a5482ade20dc78f1a0ad6f19f88545471f0f64aed6127996efe94edfd20eb2,0xd0d96e22151a78b31cf84e3227e72ffbcca6d78da0680abe8a8985e9a40830e6a26a1f56905b),
(0x3282b4a0bb1355c7217c577ee9edd73d4fef4d9775857,0x0,0x0),
(0xfdc923d0e79974b25b8d766f90ade46d9e36218170ca9149d32a087,0x0,0xbf84c1566c2e6dda45043159cd3913e00d2b1bf9a59cc647616b2dc),
(0x1edaa386039800ae030a0dbec8331ddcf18edc99ae30036fd10f93b168756c7895d,0x0,0x503377af92391c59cd659bfd08ac2b788177b3e1a293cdce85992b4fbcc10911c2),
(0xf007cc9e95c5f33cbb9aa6efc40e03088ab1959ebb4069d64577b3f7ce9f559697dd6f15aa01,0x3357f9bb4f75fd4b5ca087e9b1e81c77e5d26f539d0030ea3d99749744b14bf0c241478bfef4,0xd86a9cebf5080ab74f99d8be372720dbf98e0d846577804a50641b54bee54351720f83713fe),
(0x3a7be457afa59012e25ddf89655a281c0c384406335f33907bf,0x0,0x0),
(0x380a8af164c20e829f9b4297159a4411e59f8c5a230dfa45a1ff6db4357829b,0x246403fddce0744043d696bbf3b7957ee543568f8b7bb71494b2c9010925ed1,0x36a7e3f3ddb18f69889f5bc24c07ba2fe70805efb9f8c57d2445f59e9edc779),
(0x58955c05371c278eba7ead3098fffeaad239d9df23a2f56b8f521a32a07c306a004452d9,0x2cd1b3ae287127e2f3b29d4acb508cf307352559a4966da4fe2df1ecc0ef0c033d082e24,0x8e80f88d8eb3dcd79205e6307396a51b694785228c335c67ebb877a64a5cdbf1e67ccb5),
(0xf00f1ab47e1dc34f317384551fd0556369df167b81d756acc4ee6bd7b75aae61bfb63121ed01,0x0,0xb1d247dd08c3b34a2a80ec0799cbc2484f7e72830d7b290f33dafae0fd17f08d4faf6de3b3ae),
(0x112f54a18079fc83e50d80005264b4000acf929c6168c2b49,0x0,0x0),
(0x2bbe19cb96a6816139e87cf0d16472e6b4a1d024d986a532b413,0x4d6ac397cc349096394f787451b64795ea31405f72fdcb8be7,0x80b2e2411a934f190bfc33649b62070ccb593c067269125bd71),
(0xf00b2b69fab14ad88ac35a8cd877e82a895f7ee9d54c8521a5a39f245bf19dcdd626a286ce01,0x742f06b79c98f03e5914d44582190dc8821181018f7450592c722ebc24b32fac0ee332c6e6b1,0xdd3f5e1f86b76c07c81ef67d84a846335d55bc46d1ca9fe8c338cc603573fdb1fdf66f99723a),
(0x4acc50219e656b805a7af67527f9321200ab955189,0x0,0x0),
(0xb5b4f31cafa53dba18ba8deec5855a02fc7db1d2c3759cc0f90e5,0xb358854b94906e414b39ce448c93da03ce495168074b951f4b441,0x7ef7bf4fb04f2bc9aabc475e991fe0c9d7fc8558c2e32bd0df7bf),
(0x2f8478e1c2a0918baf75c10f9d1776a2c43dbcfd767f29f350c8b2c39116e2d,0x0,0x6beb6e65e9d93d0001639eb54e7c2424634aa14caa499bf9dee966f8b2bbf3),
(0xf0113f503fff8ff3f54072c5b4947e85dc7a21e803aa46332d2dd1c6a24562860ffb1114ab41,0x0,0xe175142d5632f44f5399b8301a15bc14dbda791f6db3a9ea093d366c6ba9b268f033d718de7f),
(0x491d27c626d750db4a4588566b73d6cd43643dbcef6d0ae7,0x0,0x0),
(0x388a7654e50f61203daadcce164bfc4fcfd325a62a6103ff3bcf721,0x0,0x18ab448f164cbb042cb0f1fa10f650ea247434a7772ae32cff85127),
(0x4fcec9502d7f4d863963a54a0608c079d80e8b6c541135a4c955f72224a4a3b4139,0x0,0x30bf819afb1a67a7a3ae1ecf78896fa84502163b567466cbe564447160e661e2a2b),
(0xf016321dd30b9001207549f6884282579d7c23f418dec622c9dde324444699c1b7824c4e2dc1,0x0,0xe50b62fb294c829ef789df5e8642ad77944f1a91751c7afe2490c4681aae34c7b0965b6b89c7),
(0x9dbc6da78e1e80c1ea673e15ef2b685a626aa3bbf204490a5d,0x0,0x0),
(0x29c22165a59c39ab655cb7d933a171b257aa9401fd8815bc5f15199ad62741,0x59706302907c58e012241a3ea45871b765e2ee27f3aeb3122bfcb26eba8c,0xd132f6db82a3f7fd82c1b316ce1f3a18a49cb78851902441da178e6a2952c),
(0xf0262d60937ba466031ed753c750edf28dacaaf1ee13df9c85a80c99233beae165cdbe73cf41,0x44e8c3edec0f0e67fe7fdcecbb9756c6e6fa877426be1ab8faa3ab5fe9e9c8f3613e4f2ddda8,0xcfe263d5b838654b96cfe901947bee2b546ff5e98e1455ae71bed1d80adf4c3c69c720e4cd3b),
(0x2108891a14ea61ec822a94459c4d4f3178566660f98dcf,0x0,0x0),
(0x53771e54282a017a6a296f2c4ab62b5f3360f9acb5bd166a60a9,0x0,0x44e4a475c656d26739dab860f9377722c645167d44c73fcf9b1d),
(0x8e26dfa754678a847cce91576f547f5c6168d89734010d771e6149,0x0,0x6f874b735699e20221711c3ff7912b33765e58bb1213b5f57ae386),
(0x11e2a63b3b98717e6b6d7c6c759f468b03468af49f614c927bb4f7d56200a7f9,0x87de215ed166d3e28e6703e64a1cd82591d451ea62e9bd0c7797d550726e8f2,0x49b5f19254bfe00c540fb7ed48a0937c7be1a1fa76f9fa12cede8902d6416d6),
(0xf0261ffcf243cba4d616d511fccae85b81e9f8abd916222d4ad901b4feaccede0401081e4401,0x1336227101caefea6c825a357f225ef0265284da64b489d3a57b93ed39ab056d762e62a080c6,0x4560f09f861429e2164babd48b367519f86af80fc59dc40d0c11854266e41f64b7a16e06ed6e),
(0x65152fadc3bda5fdb25d5ae3e2a495d921c9875b7b661309b9,0x0,0x0),
(0x5f62280cbc5008567263e2a56fa539d167fc8785b45778bdad63b07947,0x3526b3ce817ba2859f224a0e3a37a68f66e6dd0b8a34fe9e2cfe71988b,0x197ba565b14e9a190065cf74e183a765f8dca1d51f6c8b1675b4bf8889),
(0x2e338b662b36c409df6861c822140828486dcff9a37ae66d9f300a3c2c371,0x0,0x225008b6e78c017d2b9cf7623f07f2507caccb542ab2c9b78d855d4887fd),
(0xf01f3d1c2e8c6ce6e53959c3e429f58295c14fb03fed7bfb6c9e8474df19c67a0c50bd0e5b81,0xe4ae7236c3bd54e426d6cd1116ee3a5d3467f077b35042ead58483f32888277f410ef72b7548,0xcfc67829df4b361a898caebd40601c74f7f47d6ab586ed9ab563ff096b4f45cd6488f07cf309),
(0x25f29bb5237a3cad0ff024187fb9494467d5a653642a4e9e57,0x0,0x0),
(0x18b4d5604f1685ca57bfacc4b015e735beabcab98f98bd1f182c5e3e957d1,0x0,0x4f35de953aaf2f79b72999c226d8486f81b2e96c17c76bc02b0063484254),
(0x3195b71dbf49248618f2e1e06bfa17846cda59f3dbf9ec5a53723e8a12b7cb4876b9,0x0,0x18ea8866b452f2e9e69cf0c5d5da05b91a678f34c92868534de92225f1bf826a2958),
(0xf02f6c4b2bd23ca73f26f68f5eb642651f2cce593f29aed01048a46eda67c58dfd25cdb0ec81,0x66652ea809bead7b944c968992aac461b86a2c0a3235ea38e80d0d8d084edb5e117d4b56834e,0x6aa73a5af1748f82c12eb93e2a4fb20d3e3c4100cf2af8dc8bb41ed826b07d0dedfb04e674e9),
(0x6dadd10f6baa2d4221e7f477039540034e7b7ee7766d030b9,0x0,0x0),
(0x11400ce9a85c5aa13422409a8a13bd0ba8a74633bc00fe2c0e2a353404c06411,0x0,0x84e619a7e42eb2e744f8ae9f5c97afc421d5f8f39ec7e096aa02a67b01f8cc),
(0xf060095d8f406bb80e83ebcd0f3ba0efe643a713df9e542a6ef754f87bd24dba7c4bbbcbf301,0x4aad772050c9c7a9df5ff3d38f4b89d0f7e509844cf6dbdf3cdf0c2f5eb40e42c79bac0f1e55,0x49d5f37554ae86dd4870ad3636c02f777da2fe5737053eff2ca42270a9ae2e2c4a589af62041),
(0x2cea46635a94a7a940a87b9e4da7782f3f2d1d7a907c5504fdd,0x0,0x0),
(0x1340e8ee44eb2b22d87c7905aaf04b283e859d40e24b37a2f3c9065,0x0,0x852354b69252dac4a846be6f76da712465728856878d267bfcfefd),
(0xbdd22016f370a327e770da0940f1becc4e78b8e1588ddf310573003288a799617,0x0,0x659399588160219856644f2d1444c0b3203ad3901525d9e1c4dc698db2e881734),
(0xf03c37fe7d03e8ac355379a86f54f6b5264eb2bd2cd2e4ad5921a9a606ce376d114dca2dd201,0x0,0x8a64e6f362d5fbae41b1854fd50f722980307f80575345a9a1a0f3f87a455420b72d3d20c235),
(0xca07bb060069109da6f50fcfdca465220c2c9b1baef7123f,0x0,0x0),
(0x3ed4b9da11cee7524abf794a35b818570437155d9046663ba7cef7c1,0x0,0x27e649d9c157837d168874278bc7e340eab4b4acf213d63201ec0f6d),
(0x1341d0605462d9cd380367cf51c860b9b407513fcac34fe531132aeb6dc85d09c24c93,0x0,0x93298caf6888c9ff02e343219efca2437064a8d15c89c96164fe9b8614738bf23b1de),
(0xf03a714010515d2b3a82b58f3b4d944c6276f17c8f1fd2157d946107e144b5effe924f4c3d41,0x8ce486f90ac43ff4058760109f11cb9fdf592c9c3960dcdabe1d66cebb59f1b51b27b671809d,0x39c868088e6ff3ac432d376a42623b13dce2d0b651beed836e1174351b9ae0b61ad3539736cd),
(0x47299d9d13d8a21a94ab83a93e53f3f30eb8ec9e049fab3,0x0,0x0),
(0x181c525bb5325e5c70f495bdcacd070127b792249e8079c0bd99d,0x0,0x42c8d7ecea7c4a8a1fb0ac075e3dd72f9e8a6342e6df0180a07c),
(0x2563ebb837ff1c555b2b4c375381940ae2f4af106029994a787f491,0x0,0x12e72c53fc3de829048eff25d937ea3eac771217172467062d8f6b9),
(0x6bbb2a0f64c2a388b895d429d573bb2f9f8def250fc8a090d78d7514acc7,0x0,0x5d46dffad5e8b7af1eee97970ad3cc6caedf6c040c9eafd986507f9a65d1),
(0xf03f144a9dcc98daef02834eb1ca24004467cacf2054cddb06d8752cb2e4832377c7798a7401,0x0,0x4a70a84feec22069b7f473f8579e9bd0e9ca83296e32e64d36af3e9db1cf8ed7fd224608b815),
(0x11c2849c29ee8a06235fb6ec00dbb2984a2300c54f3,0x0,0x0),
(0xc1fad492f0a4059b52537c1db4543f139ae1575da9f291a666bfcda82ccb,0xae643223ba7aa8153d31c8b6b49e5789e3c06015890d2954b355be043c64,0x5a5924006fe3ceb343b42dca7bec8180b0eaef43f10af298724846d709f7),
(0x37218bde6b087ddfeedbde2c693a59947b605ecbbfd993f5a832e97405d9416b,0x2ed2dc25c530c943c2f50af654f3ea7b9c22eb1ac58bad40b12373cdd26d53a9,0xecd55b3f59ccc70d9c9d4736ac82c107ced028b701449d1cd8b5ac13477d3e2),
(0xf044b1e30d9a8b4e83fb21aaff9f0ba65076a59f4fbf9449fb97b7118da48e128bbb90de23c1,0x0,0xc1cf560bad8bd1ce3b2970556387a918b21f7a927c6696f3a3218dae17d99d92e5fbb215014a),
(0x5ee37c0feb1fb45d389bb8fb73efe4ff8201da371ee865859,0x0,0x0),
(0x17d5050881f7169dc83d3a288774902ce4802427bc05af7775d8eff73c87d,0x0,0x17bbab3fdd08d84be18d3a7f1532fdb5864360f15dce3c6f7e0817e9ee5ce),
(0x3debca6100d56adecffc8a455fea786ea283c8c7697febad2b45f6f2f4e5c8902223,0x0,0x7233e80aa8a58da89d6ba088d819aa12a3529e5e8ae319c66c96fa16096964b9e25),
(0xf052450c0b2872a521c346cd5fa5cb9aeae50b5253f98c18d22391f6fd0494fb2f29b0e51c81,0x5faa04e840a599ea1db650a730d8a037959daa917e0fcf8d226fb448d74b9aedf95d2538c8b3,0xb10608364ff866dd3b9a33c42095a64b8339ca8b667b42e1d1f64a8500874bec4ed7ae311255),
(0x8f4155ac19de4cd42f45bf52d21736b6af424dacd515f6489,0x0,0x0),
(0xe0c39e57f04a348eb9e864fd869642a59eb38c3ce74527e75b43903,0x5bc1ab381c921355d5aa6ed866b0e283a52dda47d30ac79696e7cfb,0xcc812e19bc26751819d60071316384643b4053ac86285e203a94fe3),
(0x538770b750b8c87918d8b3bbb2bb4707596a682d22ce051a60c9a8f5a0b34fc531,0x244a602a2f6f139ce12e8dbfd713f856896c9a43bfd564bd1948407860d90a4d3c,0x2fcf85d85e41cef7a3b2c864ce8c99dd8980eb51ed0342cab13ed6a05589814248),
(0xf04c8412e1a1356eba89cc914ccad24eb762bd46cc252844d9f70300ad74fe5b61fc0742ec41,0xa4a3ebed6edb1367d7da11ff7757f692938496ff9b2a7f6efc1915e231256aed7b091327c133,0x3fc6716765525177f6156d524562bf5b29a3f4e983cc1d500337063979f78786a6089cac3b09),
(0x1383bb46e29130faed59e149bef1b6598f5c32953,0x0,0x0),
(0x2d58dfed6712425aa74a65657fbf7bb6aa912e37c0bc1e94d0695c7c3,0x0,0x15189400f029041c1545768a25a4de3a09ff04d99257171ec34cdb5fd),
(0x2d2f02661dba4308f8fba4b3f48bad1f588295b734d796dc10a2b9564f63407629,0x0,0xe1b174eb85c96124f7f8a888f27ffc548c62f3bfc63749acced42894635dc8179),
(0xf04e0c7ecccf60ed7f45184c3be83bc15959ecf0e2323aa9a986d5d6429561c2f767465cc781,0x0,0xe660622768ce18fa914aab4ef86b8e66eb07e22cc15c16e4ad2c9e7a37143d286f0412cec131),
(0x15cfcc8249b206b425c711caf8f6aedaf224387dad6d3db37,0x0,0x0),
(0x12fa2353cc0d63800e922e585fd12beb57533cd52f1e0457702c4af52e4374765dd9,0x73ccb9034e4c41c0441cfecc4e1e261988826aea00a14defe9108421c9fe042b0b8,0x11e27a0c84fbb382c7a31cd8e958fe8df065d2622bab60dba2d32c3c336531e409a3),
(0xf052ea564213203a967e98433b5c2e49f9906afb8c1adf9ce83e0f4bd0128bd935fce8a7ab81,0x28d424e6965d26f27909af88ab22ae7831438b5af9b8016350545840ee8415c3f90d40496596,0x90a4ecd87029360ceea2ff6715634190f6bff11dd3f9b4f8ac597e8f6c396b1972e3efa71fc7),
(0x3976a3f7ffdcf6ea7dfdc1c4b1d101f186932f89df2e098601d,0x0,0x0),
(0x4b0c6d51ce9495acbc71d2384150390bbb45bc7d555e060c2afa32be4f,0x0,0x73bbf9344632c329a82e22ff8adc16c872719a5e3e66216e3df7f63d0),
(0x6f812396f44670e61d32e4e5974d3ae6544a381a959004e0fdeb675dfb5ec0ab899,0x0,0x61e794cef3fb2f96e91f4688e6e15b549c859724178bac1b184bb111efb7b0509cc),
(0xf056dfbde68b06004ef48b97e5c7eb6792d496690f6ebbc0c18299075263e454e5cf8ce320c1,0x95f0f12847aee08f8503a9a1988a01c88dc51ef49edc18d829863e49bbe1aff2f7dc88145a12,0x8e361a5b21e96b2441195d80cbd532d218db3062da252b1722cfdaad39a6792ef8f1a679509e),
(0x7795e6ab260e0c210b8b414b2e733c636dc4862a3e32825,0x0,0x0),
(0x340368c34ce51f53edc93240fd4cb379ff2b80849f8fce0b3b2b73bbea47873fcb,0x0,0x227dbaef85162d411a318f6f7c47eca373092ae72eabd66d737750f6aec74f582b),
(0xf05bc38905114a90f242f4896a9a25ebe18e1660aaa9bae4904bd60efe8333835fecca2efc41,0x0,0x6a9711c5db4da48412bc7f1495497f75a480c987b2d5d5d064fe355633c7850336aee1a2a961),
(0x15bb43f5106263ec6205a56a4bf1f27c9aac739c1e8db3ab,0x0,0x0),
(0x251fdc3841f0657eb0e4915853499f02e52daebfba9841bb432fe91,0x227dee7648dcd71f5728ec7ea1624d33d1139dd48048fc733780783,0x1f2cb93e352f64d4a4af77a8926495315870723a8b64bc9b4177168),
(0x947f70e107c195fac39245614d298cb9b4f3222099ac8a8647fd255,0x6d82a6a76829a5ef25cfb38605df7f79120b1591e63189285dc3bec,0x3e39af76dc667eb48853341b3c4b1fb3ff69057b0c0aefc87e41795),
(0x131d7793b77397424b74b0164a62bcf1b831c62db71b596c2c132056bef9,0x0,0x64837dcca18e1ae7600b9731343eb9641722057ad797a6b02d0c997f658),
(0xf05f536d17d75117e4dbfb7cd2bdb3f7447a2626c16a428e09a5710bb25ddf3579909ffdef01,0x55e73e2d0ae77026fe1ad938c534f77de8e54ae5b3d62c0bf37c8b4043d2bf3a8c163477c82b,0xd3f49644f2e0f4e65c9061376ab9e153d0c9f2088627523f681a84594788058759d35235323f),
(0xd0a5c28d1b167a4000c7fe600d28f768683ad397a9ce4d,0x0,0x0),
(0x78feeb23f46ef01f1e16e54113934384c41737b649e119714a77b89c79,0x0,0x6bd3bac4b31c6777c5125eb8e302a6282d0ac619733e2697ea3cd9c63d),
(0x9f8cb32c2a106e79a463145f23324abe409f794b4dc4842e7c0839266e6124f,0x140679e54dd057672f9812c8717c8e93a5785a725458ce9e537d1f3edf711da,0x3be3b84cab053d8440cee5aa3a1081d61b0c3f76e3371e0345a3c357bb5e552),
(0xf0648274487fc5b5af3cdce184525937c92d7661aed701aefb9f293d3b3a37a334b9dba50341,0xc5d220a55455653e6e40c3f79e1f168307c41ffa6f91102f0c1af7512a8b7a2a908f4672d3a3,0x82532fb625a8e88d3c83bef9ab9fc0afb27d9cbd0f029152e7d601f049d602d5e44f70a048cc),
(0xec0261439fe1cafba14d988e950efde494c91e347c1,0x0,0x0),
(0xd4867fc8cdf47f594ffb1edd5da8bfd3a8e86a885d2b76a6f490978fa3,0x0,0xae3c76d9a9ec1d769a1913ab53269e99daa3feaa52c594405a131c8d3e),
(0x550d6fa25b2aece594b17458dabe9dabf406e004c68ce6a31c1ced95fd78baf3,0x0,0x2df3da52688df7dfe22786f69eae0c800b39b04bb525bc5047466fcb64c9bf61),
(0xf068c450721b538650478e44be3cac9988f92e6445d7d6fad646c0a79e8a8e3c88ab06c5ac01,0x0,0x5c8736321cc00a7f59978fedc674016075d8c6bf1ee108c08c5d6f33dacb6962efcb790d8627),
(0x14d5c1e4f9413f958b7e1c026d74c0502c0aecf58c4e765cb1,0x0,0x0),
(0x2d7f1ca022f11caaa638c53dff192ffdb2e42f474ce9be226373af91733,0x809b92e883271ebe99dc318cb7c2b0854eb2bc2377ec8bf9f76f3ba4e3,0x1589bdee405ac4e20479bec6d7bcdd7c24d3f133a85db1ae30936cb6012),
(0x8b5547aa6b0267ca9d0ddc0ddd3d2420883025dd66aa50cc0d752687d1b5,0x76aa8c9fa179590012d165f91789b48393e3162b73a0d044b44259c6d726,0x4a8a4e36fe2e098c7b7b95029be7d6b66c925cddbfcc6829ed65770e0487),
(0xf07058cc5f973e516c6c37ed226d7187cb6483cb327506ccf0b9b7a362c748a831cded733941,0xefa8138b87eb9d769b1eb3430e7c8f58e008bb441b5e3476837a0ab488235038eb76c9374a5b,0x56f01af018432f637ecfb3d922598875b0d47ff3756984ad49604bc60311b49c58958be2dfb4),
(0x2e4cf4c5598ff15dd1ed4825ac2a23d491996240aa42c282931,0x0,0x0),
(0x1170eecdf525149d8631ef19df3644b0db28cff5808aac925c31b9b846fc6f191197bd,0x9dc4b9393fc5ea60561f205bcd882e2b7743a90bde1f68bad35193f0d3011556181b0,0x1a4fbcfa5151020a7c7935777783dc2ca95ee1a2f1b7c9d437a4d2b6b3946c7ec2326),
(0xf0722f699ebab9f600d11f18197b9ce7a1cda10ecc42dbb683e3fa24b5111bd93fcb839d1441,0x5ea508f26e2f0e98bf408a815fc721ce57838d9748ace44bc94673c4d16d0cc771fe11bb9895,0x92f3194fc8c0af4a7b837481d860e4dddb99f74bfb76d3d0a5ebdad1807dae3e90941eec8ad9),
(0xe1059caef0d136e475510b6b012583b256e2877ac95ccfb879,0x0,0x0),
(0xa0db03010e258e3d4fdcef297e62b0357f835cc697d96a14b8c1,0x0,0x8ebcc01bd816de635db2934dc9f4b2a6a97183745c1e669b54fc),
(0xe3ac89fd732d9d8f66adf459a215b144918cdf912d7e045e0aed64b76f94d,0x0,0x4594b1cca5ff7a4fa4b7a71f5bd24ad2f70451ee8d48ea0fbaa336de56e2d),
(0xeeaa2b510089f1587dca323b4988f2b8cee2086b9f0ca899d439c287e5cbff00ff,0xc2cf1a10543a267f2fafa65467f19099710f867bec0784a915d074d0526b69a491,0x22a208d0b29a3a21eaf300a47921341c67c5b9fee3b84c5ad99418f91e190d274d),
(0xf0865dab04f1f54ad3b480a6d943fdd4f80f3087bbbb6ca1728bef57ff3afb94e5f5427e0581,0x596a473a2cc5d08c561e34eeb6f280bfceef0f6d99143e35739e2d11a2d4b0f44214c81e74ff,0xb1571db554bf49943137b324412ce10df949a76b3c3811e2c0296aa01cecbd9303656309db65),
(0xca67861261ba42be206d9114b2e6ddb6431c29b2186d7a8c95,0x0,0x0),
(0x878e6159a5f04397829af66b2360d22f6a9aef4c352701eb7f1f62d9b085,0x4ff3aa45d4eaa9bb5bb7b9e0bc883e31367c5db04d74d6239705bd16f5a4,0x966ff71e0b88ba2516faf550cb8fe468a894a5ccfa9814a959479c8ff0e),
(0x1a835f7f40cc32775c62eb2fefd818120039b2d7b86c21a8292b5c53c900d7709,0x101b853c625b6b5d464d2b4e4aae8d4964a139ffe60287a7f4f164f6c03d22ebd,0x121c9ed42ca31d0332cdc6b56ff5d0d19dd26d4029e21775f207ec0698af4b960),
(0xf0799c282d5e0a9f65a460553b938343bc639d3f3c461d363d0866d65e2f4ff05c440df5cc81,0xccb7a90cfa2e29457c6bd354999636ee3abc2a18ca8b5097b6ad9c0027218edeba8a1a88c46c,0xb07eb224df7206cc5520899de3808765babdf711e21673bc0ac36668c6bd23f977e7f99abc21),
(0x587680f02530fc97043258e5c61a1c79e4ac2922b6b272066f,0x0,0x0),
(0x905a57845de0409c79541bf9e9523ab668326cc5da0477211dc827,0x0,0x1fb96bac318221b746e62d4a7457c6e2ca5c02ac7794746cfc9385),
(0x27ce55a6a4a0b3017e8f28a7b9003541c198e419bbc1cd2dbd52d500ad11a297623795a3,0x0,0x1f1f39bfed676173814e3ceb05aa618abc5210af44226c3b6d1a02b64321061512f1878a),
(0xf07db93d929a949a66431dca17557ec16e87174d1dd768e74d3e84d6efeb8c278aa65e360fc1,0x0,0x76c3b368a91fa8b0a7a6619ac9ba28f9e776db194d037372149b5eff5c8f921f46c95b015025),
(0x2ab166fc257529acaede3032203c11d6712798fbb5b793291c7,0x0,0x0),
(0x801434f4705f7d060c9a909662b638cddfd9ea806d52fe30a45,0x0,0x74f1eb62fddd4f1882a4858f547f8912ededc44d1992c591b10),
(0x2180d8d09d8c73ab2516c7a34f254672976b940bce546dfd086f3c4c0564c1,0xe67a4e0f24236899f4483298a8f398f010d5c9e97847f6aa9f75dc9704793,0x12715856d46122579299ee59f6974cf1fac7fad70f2d49d6eac21252739de3),
(0xf0902537e7d3110e53674cd8cb182379e6353254351d2378baa9908d879df1bd13e2a7f56c01,0x197db62f9c03ef6fbb7301df497838f5ae73850058432e66bca40326784a50034d48deb2f1ae,0x1ed401857aa1eae491e1349beee807203694f41b76bd08013fde4aaab7cfa7718d8556c1dabf),
(0x2a37423ae4db49f05a2f8eae2e07c91ab349831b228cdd67cd,0x0,0x0),
(0x2448b151055042b30ab968e38568d8393e2a1dba6fdbb94121e5aff335,0x0,0x21ee04e5ecf330cd192cb0db2488891c8f09ca2a5d9d14f794773d7635),
(0x5cf92b558f5f743a7dcdda7ca998e6331f3c0ad2500e1488b14c9d285ff3771c0d4b,0x0,0x5aa548ce13fd23e5adbf774779fee385db5c84d2e415a58c64b971942f84db46b20d),
(0xf089a95f664d2068b79228353e5f0b5af98a6ce7f822ab3c330d5561bc7ee7dd7d434a3ef001,0x0,0xabde50cc76d2ccd98470d297a3482ca79e7ad4f52f65c54d08c4bfdab267bb909b16ef827eb7),
(0x5b2d93aa4fd9866d1a93c85454e343e68acdbb1333e22dd,0x0,0x0),
(0x67960651e60cad5a00428802b70090006f8d545818086a0c13f549,0x0,0x1683e4e775a0a8e07baed832f4425f3b93853dfe9a07d614ae068b),
(0x29213f1c8afcbb4bf4aef9269afddddad13b5d676b6c321ebc0ac64a2286ffb,0x28012f94295c22ebd078c73ee69ff2d234798e720b732dfdef218794cb84cf6,0x2b52a56cec27aebcf82b6361bb6d1fbedfdd01bc8cdaaa5b298946cb193191),
(0xf08f92a2c798ebc492be17de76e286d184e45f93e767ae32d9aeda28ca8e3f3d79f57fd996c1,0x2aebd7a2273af3f9b75234ce53b80371f98f7ca8767120b9de906cd6764175f3944604da9014,0x43d7225e01d818322181db08e747e302689af3c8860f922e21295b9d5802098a92962eee7df6),
(0x1c55a94b2eae9664d4ee2f6a2ad68d784f00f73037e7d5bac1,0x0,0x0),
(0xa5aa050102b7fc1dacb7540219cb5535dc8bfa4e9dd5c2cf9b4bd684b1de3f89,0x4393127ba645482aa3191c92d5435a1e01b6d56c60a7c0f7c8d696bfbd750ce,0x701a359b85a1d0fbc4db6fb749e63bf23e2f34a344c77e8029e78a3959ff2bc2),
(0xf0a0346fe60f2be2b4d988c9a797d21905bc1d5bb54ee19a7f014e5ae340bff5724dabf79a01,0xae99f1d9980488eb151c8907355021c0af93b0c85102629d9217025f15721359b0c6e1a66bf8,0xe6b6c9276f2a48b9baf374708c274d00e947b05bfbfb00feb827f7b8374838a504c29bbb4d9c),
(0x169ce65668aeb6c26617a28aad8642d024e3ebbfd944e125c97,0x0,0x0),
(0xdde3942fe332615389c7eaf0c75a2cd96b758a90c8f97e25560f,0x0,0xa0421afe6cb122379917f844b577314f1a50cfe18a9e6b6123c),
(0x2c439fea48cb9d652ef72acedc4b890eb96827dc4d28ee6d3a46549cb9,0x0,0x12e7411937ca870aa3f0b77b5d13a2086ae7dafb5106f93db0cb31c8cb),
(0xe762d5f40836481f004225c1209ee6ce0362532b2410cd75aa48aac88bd492ddf2b9,0x0,0x9daa4df1919f2065fd8cdfbf58651c4fdc05d71660267d87527085931af724efd619),
(0xf0955d3d7f860599c4fe8d53e529863383dc02a186648532cf424534eb04742a8477ea379901,0x0,0xc895ac4e23776f2c45f7a366518967aeb1a3b36e00208228b433496d0372b4a94879b33a16ef),
(0x55249f51104a3049aa8a015a40848cee52b38dab36b,0x0,0x0),
(0x557512008db1b34df2be20cfd7b8ac7b2e95aebf481c7a6356b178d,0x189c5aac6801e7e6dd5594142ecc04e7a4534156626a555b278d1cc,0x215fafb206e1704b64bf3d3464b195491b8a3fd2a626ec11107b4d3),
(0x1cc820707ed1d23eb208f6d4a3224bde14fd4def7df7e07c78546f1533ebe0ed58f9,0x0,0x1133ad6e5339075129b33cdaefee2c7898e16691781d55e574e30f47ebdb8c660658),
(0xf0abd1065859a88ea006ceed0d189a38332f535d02d8aa2ba65852aec64dcce686788e1f9c41,0xe2069b82585b7d1597e53a68e00dc202b7b3d7484f37bf1660994f208204178544fb522bf934,0x7648c3f60c9ec818f12020e2a5edaf275b0b70b224e3b9d8fce70a140ebe5798ffb24f3c0b3d),
(0x80a9f87f8c92fc8e9e1bbc1fa4594aeea931e1064a9c294637,0x0,0x0),
(0x1dc271c84d0f1caa329e10f7fa54f2d58315a9bda97df21bfe884e6c3cf79,0x0,0x1807f278bad74b261599303fa19a42f3296dc7ee9a44fee1ed2b9a824bb52),
(0x1bc28b3d405aecc300d90489c0fc5c308d29e450d4d4eba9b350d1fa05aa22730dc3,0x0,0x1b936dc412d16fedbeabdee1f3e5a3056c5cb651889e33adfb8d9532892910be0c),
(0xf0a06cb9d5a05e1ff4d8a274009410e236f38abbfef16b01c0e63b001c11ada6ee89d881da81,0x3140c10f0502c2adf61999306ee0de2ffcac42b975ac5b34d3610f642ccec7fd008e3ce9d1d7,0xb362d74555d0398822bf2e418234bec3c886c795ceea0a427797443256310c5f78dfead392c1),
(0x4f227e00397d25228a1c6dcf463f1ddcecba0b22f7c1,0x0,0x0),
(0x6d2f841b807909f74426a9f5985789d6ddd82635d0aac0dd6ad035,0x0,0x17852d77a61f5fdb93edf9a8bdeec590109e01b0d23843c9e26e3b),
(0xf0a399d7d402dd3639a363cabc9f77e9936820527e10e1a7739f5e894c71874041efe96a6501,0x0,0x60fe2377d025b1f4d3492bde8e61851b06f74c7270dae7bb24746334b59b5a9813917c9cb5de),
(0x4d4b2dbe7ce0f1d6a7c87ddaf4ee58d57d48ca393b81092bcd,0x0,0x0),
(0x7cee9c84f4e7a9eaa42b336b9716cfb502b8f809f88bd25b2751d4f500fe71,0x58e8c016a85bf156045408670d8c0145b43d7b8be1c9e2e99f6e97eaa0b9b5,0x1371698d6b9dda0d1a4b03f71e21e29a9ef37c1c475b293413a7367aacbcc9),
(0x23231c0564e127c9fe2c2676427e6a6aba1a9c94af34b79c03cd1400d7e34bc9,0x1fd8b2f5cbcb523f4fd3ceefdfa9a4484053df07b69f8a371f6d4f61579c2510,0x824f9ab25d282bef20b54612236b5cbe571ad3a53f2bbfdd1c3ab7f8a8fc9e3),
(0xf0a514167d4a93c2f03eeb02b9caa9e2c2c00ef367ae1c2040bf5be050ea363b1a375f8c3d41,0x46785a09f922511eb150eb76f9cacff244e772219126f9630f10520338fc5dbdbe432ab67ecc,0x8a395b33c1b3e65deadac248902c9829bbd09d16c8a94b75be23dae9160a42a81e28f307e504),
(0x1444d99985642b7b8179ee12ef9a882705b803743f8bb9,0x0,0x0),
(0x92818873c86b35d673579caa1b19aaa6434e087e8792a172b92bc0151cc5,0x0,0x10e0e8fd94f30ff883dd4629af57969a968b5aa3bcb9ff7aef9d26290c82),
(0x8d53b7cbecab78df552952c50aa0e77f6fb36417350ae9b3c24fe9efacaf585a689a442d,0x0,0x86f942142ed5926abf6f71716cf97a44ccda4dd1326eb173026aa80e0563d85ec1991c03),
(0xf0b295074f1409dc5d0a60f7961a0a450a3d87d811ce8bb40acb8fc1fa9017541869446738c1,0x10955bd029e0465836b08fc0d2f9c275393e973b87ffa6ca608a4c1716265b30a8eeb6bfd0bb,0x49292cc280ea106172d13141f232fa667e4e3a166ef4158a641a86fa974749c6d65d0e13cfb1),
(0x58a62d199ffab7565ba93c459576f3396d2138e7551b1f39,0x0,0x0),
(0xafc13f79397e9ca4d80e41eadaa169bcd71baf18c6d0a31f3037b7024ab9,0x0,0x8986d184b4704f7371fc596b7251b9c4d0c1e199988453edc7b4035854bc),
(0x14a30b320e76224bdc6892f28ec2fada0f28e4f2fa2778fd11ffdd5ddc069b9d06b48d,0x675056853ab9adfb701e9ff0ed606d78e63150752003ccd992c6e96ecd3f6fac9c278,0x1d8cc635626677641dad9b246df89340333839b8dab8ce3f252feea876f81ba077796),
(0xf0b47665298d04a6b41dfb78060555c3c7320d48f090e1b4f6ef9746423f433a77c208d4e801,0x0,0x23d605807364d5ab4986cea0fdaf839da22a3884b4426bd755e1c7f1e455ec7acf466c5c01df),
(0x126ac34da258e066294133e10560f5081fab0bf044d208b,0x0,0x0),
(0x5d1221146ff6b9186a18a1a1de84d58114e7a56cd6e8575f56f656f3decb1,0x0,0x4897ff55d351d2279c30b3dd6dfd4ce9d8f79ad99943125a4d9c72c43e141),
(0xf0be4315480ef12172119a0bb453fc14a4f9852e41ac422e1d708268be9784a439761bfa4941,0x0,0xf986ff8397ac6d6060f400876f0119819f79afa4366293c6f442804c14d0b04d8640496a380),
(0x4f2d009604310ab10440ccf350739f62551023df8cc8dc5dd,0x0,0x0),
(0x3e2121faf7db84b1fe44a26338eb64cc2290e6143b1c7595358fbd,0x38be37f7eea408ea43d206a78ef014a7952786fa006e51a657b0fe,0xff425077b9c4c430ba48beeaae0a5bc3f48c04f5bd3989df9e316),
(0xf0be81aa0c37ff2aa0ca0d2eee99ceedea6c15d35e9e6a17fdc5f3c7e2a28862f97cca68f281,0xa768fafd14567110958dd6665d2de3785fbad22ef22246e45d172d6b2a75c506de40bb5e5da7,0xa289670f974aec02e950851e0b6bea16b1298decbd8327acb2c6c1f5f41603fb654ec461feb),
(0x187e661495983d7ed8c3a63b9c7108f0a7212dc1bcfef9ec5,0x0,0x0),
(0x1adfbdfb6bd27cdb403618d492cfbea119f1366417f2d3f90f3380e8785,0x169cf0d49f3565e9faf6e0b73a7e9deb241f381d10b4b8dc00afe4cb5e2,0x14ac480d29380d204359e95007b84ddcf4f4244c40d6ffb8580d619559b),
(0x31dbfa2dfd00878b802f4851a239127c011df27ff2e4de9a764f46c87522b99091d,0x16d4be8a7f526b9558069148c3ddd946abebe72491189e8026e286f8c886af4bcbc,0x2a403fb42059548ec1d61e3427ef914a03daf1fa6df54ea39c87bace9a4ccd4e4c9),
(0xf0c620cbbc68727089563bf79a806590624f804b924a2dc94718263e097fd8c7951f50fed8c1,0x6d34e82dea2b9c5d87f82b7dfbbf51232169a85339837599fc66af47f7bb60f5aa24d0d95499,0x61b42a6a9d49f07752c3c3f507ee241bc0ec686d1c6552ff1a1d5d451b377b93dc9305bc490b),
(0x128d9c8da8d129e475d1273304703c055f2e6b1ff5e45a63abd,0x0,0x0),
(0x323f1babfe13dce2c2c2b71134805bd7d23f57206010d2e0bb3347bee805,0x0,0x69102aea6b8f1d6740e9265802189803e774bf5dbd977660223f7ea4ec9),
(0x897fd10fb058c10844792babd2df22a65f1af9a9f4a006c0f2ba20153c150c8f6f,0x0,0x5f5a53d1ba03f9af9ed43d22a6806dcea0a4286eacccdac2f48d1eb9d4db417eb3),
(0xf0d73cf7eed5e60b40487c73194f5150d26cb9858106373430a757ee0f410ec65084bf1f3681,0xe37b8d36cf0d2d84ec8683e846b65dad0beafa86280780f6e347fecc13037384d1cdfc21ff64,0x6ee5066f3cd867a8274bb719aebc3cde94261ef47989443097c5e0d77ac3e400c8257a812658),
(0x1e5f11a8d7b99d7d5b1532b533bfd8caf11fca9baaa468a08fb,0x0,0x0),
(0x40f93fdfa5abc8531cdff58aa8606f0e40d445b9c3153aa267b769656656eecc7,0x30c370283ff85d308fa91931ef2a3c2094f6bf12e1e5163799facaaf348879583,0x82634c416595e5c254f62b74619768f9acd74a3ea6c35710f3e6dedd4d559b85),
(0xf0cda82025b26a832f75eb08b14fdf73bd3bcdc4438e797a28df1a3b22a52f505fdecbf3bcc1,0x0,0xb24f5f14acaa4910288fdfb5a7e331a6bfd0c299187303d8b9482dbea0d822ce9da30f41b9b3),
(0x1860a23b08415d9fe76d7b235930195c37e83c0f26c35a1,0x0,0x0),
(0x103d09bcd4e423acbab5bb6f17c9bc013df7b5733a105f3b0cb9,0x842e33d840c82dd8b752bb706f032a0073c2aab76563e9611ec,0x8a53a48f7b7776d2273b243f71e9b22a22902b9a2482b09324),
(0x1b6163595650f97d5a74242fd08396983f25e95474d2ef292d6b0d909f5b811f67b8c0361,0x1960f2a327efa0992f483c31c3a49033abeff0ace52dd5a9cf533bf0e672f040eb8998cdf,0x1945beb096d588e22fd5c023bc44a0a79d2422f12cde280f67b7e6b059f4bf289ee108d7d),
(0xf0dcb5f5e35052bab7b5ae549e4590c34b817f5de09b598cb749888a03319bd10958f4ef2241,0xdf49b540505a16e417700aae86d511f167dd610f7c6fce339381911b0e824f7ee6b20d581db7,0x9ff90041eb58bbd42bb4639a0207da996bcf2fd1ac489bd2564e5dba64ad8308c520114bb944),
(0xb2521be664e6e2a07e3f221272285a05bf9b5ba39d6605f2a9,0x0,0x0),
(0x5fed778ea7dfb035edfe923a28f1aa69b7782795305a1834097b8f69,0x2f90818a6ee89b6b307347f68ed8cf1eadc123e9aee67e04c44fb52b,0x238c645c3ab2976c895c99ce7a4b3e8a64d36f8ea1dc822eff927d54),
(0x712e92480a200325f59a7945f7f5c5b843dc813485594b8775b0c54e78fcfe06f1,0xefe1776c77d8991f7d43bd066f174ec5755ea9db5361e68e9a1a48d0795903a28,0x22fff9d4897d13260bcbdb373180e2061b71ab334fad535ee43af0dde6c055a70),
(0xf0d8ea3333abfa4affdcdd6a10cccd9ae434383e77ba77c3bac99d907885f113517ef3242741,0xc288ee60bf17c0f746a48c068b7fa1af2b1aee30657d5eb57280535fcaf060d5e03b0a89d1d1,0x77dd5bdce3b7b7749e8b8d768bdcda044eac670728c3668f319f5576cff90b0d00bbd7ed8688),
(0x4d0a99f94df5cae832de52a77034ef311596bb1a88c94d,0x0,0x0),
(0x174c6495c2db2c2af32f8d2ba4ff51941cc78d0955c1cb63a9bd5a5,0x0,0x15fe307c424f416c3faf7a83e1625081c076d02cc0c5320b2858e39),
(0x6a0cc44d438d285693eae21cfccc81d2a9d92dc182dc5db9b3a21ff009d8a7fecaff,0x0,0x5da85ac45a2e97bfb9c2d18f92bc8f6dd6dc0808f42a030fcac47b82c2b0bb24d7f7),
(0xf0dd9a6fa2ced97315bfc33029b0ce3a60e3d033b955bde63a3bbc287eadea88b6d7f6f37881,0x0,0x8a615d29f3b2d4f86534518b9d692635483d14efbc8468796f74b3f79af2e0526f8efd2a2a42),
(0x37657fc216c3f4a68e7856f2b691b63b956e17f9d97cd8bfe1f,0x0,0x0),
(0x5fcb9ef42a234cd038d6af7b9549fa580399418b56bd4a9b2b2cb429044895,0x0,0x242e98d138a4362b6fc24c25825bcbfa8df42ffb1ba7cbd774d959e5a43592),
(0x10b51d5b0991641798c9c15f07cb84ff770323649e143ebbc4ac3781cc82f8e63d,0x63c01c61f059a660a101b38e46c1340f914e9da726592da1fd7aa72144d7f950f,0x16200cfb366bda453ba40a7ebed968937cfe31356de4c6e99cc4c3554629ea01a),
(0xf0e74ee2ff4664e8c65c0d3a6c7b609cc16d6f748671ee85d2b8a27588c8e4fafc3aca417c01,0x6c7e9aae91d879ac3106d134501c5063b802b6575397d3335fc3120f339184f9d94f93ad976b,0x3813ac9ebfbc82e5b22380b9879de0150b8b2b94c6c83a9449f77d14b9b870a3e325327b6dca),
(0x8dbcec0660dac7d0441f97455380c9c725be9554d738839d,0x0,0x0),
(0x198739a1a57252149c8a79073306cc720298214976249170fb9be9d,0x68d611e3d16023c304f7e1ff31a7c9009c4b805e2d9a9ddd2c71b1,0x67319dfa19bed91ed7e64d5f1e982aac7b68a9dbc15325136854af),
(0x5b57da3663fd0db1c01f790dc2949bd56b90b4c6e97b0855c0d48eb75,0x179a4cab74d8398b2da0e147a127c8168f64c2d49902adce42b4cc122,0x53ddf053eed9b0a387b608a3f8f5e885fee5998458d4ba28e169ac408),
(0xf0e63316a11f67ed4d5e8db9e2ebe9ae0daf31441ddce5c54dd8809f79fa02e7e045d513cdc1,0x0,0x74a61ab553ec62a57f774087b1bc3f69e1995659583b62f80cb9c79ee23a0d4dba14de804287),
(0x296b8504124703f45cf0d7f0bb03c977f97e1dad7fd15d2f,0x0,0x0),
(0x1198010a1d985465dff293082de0b59c8d588b4fe47e81cdeefa1d3,0x0,0x8e2f894b8d743a145caed563b38c46ef26dac647823a21c5f34190),
(0x39a0a9e1205755ae0048ca529a18c7fe4394dde3b27d918ac0c37a9b2ed0f501a8d55015,0xf1b27d8e39c2db2ead09fe17d25ed565a37b4c59f218ccbe7ce78313d3cb461c112d64a,0x113d6d3464e8aef4cc30ba2b29ca76f1f3cfb25d1622106b61c55c220c5beabcd38ee98e),
(0xf0f8fc9bea7671bc1a1c6055ab7103b80da46afc7182af89b37da75892cf2b51a7433c8aee01,0xc0849f086caba87e50cdce2650eaedb1fc6b207ac7ad636129ac5a4ea5abff0c7852a810fe32,0xcb2117a17e4ab562a0783b2841c9e3e1427050bb610ca2bac1cc27e10e664deaa4085d2a0776),
(0x4a401cd766661a3cb0ff275d88539607cc4ea3f1c3,0x0,0x0),
(0xd6bdeac7c22dcbb98b7e2bf8ab6a070d0e546dd26f89fcb41ead,0xff1a061ad235edc12e03c51daf1fdd25531f4adfd0938b37841,0x2f48e51dddf260a04c56a8e2520240d1d78161ab7ac19c1d63d2),
(0x1d2995afbccce6db92192cadc77013a6c1d3450b9c6e4e8c88755c2225d133f,0x0,0x1c56c4f3af9e77affc6dad3fc40cc7a924bc4db60672481f1548f57616fcef5),
(0xf0f03a1dfebe92dfe80fcd22a124e6c59ba10a9a7bb76559e07fdaf3b18f10b083c96ca24641,0x9a1622dc16072409975cd421a16300b9eb7aaf34739e65631957433bf8cd33e427d168394e4d,0x40f113a2107cb1a80e683ef4a4dfe99c77d8f333e13dc5a9c11d9b222dedf62d4ae18bd77183),
(0x36dc063739961d6b01b6d311b41b4ba32ef102c5a6b611af9,0x0,0x0),
(0x5505d78eacd22af860c36a813db766c087336f22cec6a024ba7155cb0d25e81bf29,0x0,0xea85c6653f4b9b87d5063fa48fdebf7bf84133e1f39cbb5121aefd6e16c16171b),
(0xf0fb11c6ac0e724f0b2e82aa806142e6f80c502a4291fa8ca817603093cca3ace536fbe7e3c1,0x0,0xb2e13a57ed2fedcbfa78480b2720589b1531ff226429c4a9c3eb7a96519b96c3e4bb9c4d4bd9),
(0xb95ae1274e4209eda849f08498a4ea25afa40cee739b9d8e75,0x0,0x0),
(0x80f34e39e05d4304dce1c4e1cc69faf93e763e07629a7b3d2afab05d180e841d,0x3ed2559e3d812b1a8ac41e4c813d29565db944722f127e4def4381dfe1d44600,0x632bf601974e259d67110ed6e3786894e77c62bd715a4c2fbc169bfb9373692b),
(0xf10c7d47e4aadd99171c54fb915fc103221c4924682cb50d16a04970b9f118ff42dcb4532701,0x73192863e63062c51cb2b84ce09154c24d0e4c983e61e2f302926e7d62ab5b7efa9a602b6fa9,0x6dff59ec1b988dbbdede02a12828b3c98e033b3074691f8bf7b3dd912a86e9f1f7117f77b67d),
(0x176cbd62bae98f13d1df0b7e47c4b2457c8b9e870c69ce805,0x0,0x0),
(0x57f8f684eac2d1b7bf2b0e087c3da43fe5f8e7bc822979d1f1c01fc07,0x0,0x37509bddea211616b6bfc6aaf349264ec4113a84e074da0661f6b30e6),
(0x26a8c21adbf39e1a4463c598d267dc40b88ee610b0ee420e13780303525ad162a426439,0x0,0x7267206c26c76caa42798ed7e0e527ce167fb60fb475ae3411ccc7b8ac9f5e963fc36a),
(0xf1041a1f7342cdabc25e03e4bfbf81237e9ae069c4570fa2297dfcc5c8fe4bcf702a87de2181,0x0,0x7026db0f577adbadb8416c8123ff65d074468747e8c4d03135c9fbe4c5dfae2000565012680),
(0x1651165d5d4c781d419656bf52826d9dc2bc45ac7c75e4a5b3,0x0,0x0),
(0x235000ecf54995d3dd38cf8083843c022e45a51cfe934b64b39034bdcb,0x1f151162d73bb7115c1f8d30d7d23630038ddfa43e5bcdd752038cd1b0,0x1a7cc59d15495010d9f1745981e731236fbf3b0252ce3104afa7060a5f),
(0x1b92927145c206c81e0368d9c963af392378a1d1209913570f2b365fedeea8af5019,0x7389e5ddf1e88342fd0a0a03f848f2b133407bfbd130ab18e006dd216693fc54d39,0x62f74587386bedf397087a1739da8efb4659885245c95319df271e8fb2d650d89e2),
(0xf1203023480c194a0617d2a67c47210703be0287486faebf579b025bcee1dddb31eeb6c49901,0x5bfabc2861836f5fdf72f20bf17fb0bfb55810ef200bd4f29c33ed5ffe603805cebaa542782e,0x9bd7b8c1a966b2040b2cba951159068e0931cd62253b8163ac1197c17cbdd14e619e3404c0ca),
(0xd0939ddfbebd8518a05e5b0e8ab5bb87b5af4b5a10a3,0x0,0x0),
(0x78d0985d68da12e8bd59f8408883fe6d26c12543710f0cc0b788d,0x0,0x37e15ada29e8bd1d6e0d7c216376362718a21849fabc059fa0c8c),
(0xd4539c3b3f420bc601a95074c58f6e4ab1b0f23c9c72bceb5ac640c097,0x0,0xc1067ef12616fbb7f21be92a1f94934274381929247500f1a9941279b7),
(0xe8821fa264b7cbf6398e73119027381f5ff957540cb941a664dddbb2a11f45ef5,0x0,0x27132a0818a624e225159203d4ed9e5163b7d91b42c51db4c4d8782bb135da0fd),
(0xf10bed3d18c6a4fffd478a20a800a7ab7dd89e43d77bcbf6b5445271078e5c5b7a8b7ff0c381,0x0,0x271379e45e03658092af507dd36cbc54f0ad5f717e53bc0bab9d2c7ab12501efc53555c97a51),
(0x631a5863703179e7d3048acb9ce1c973e8ded7ec6d633b90db,0x0,0x0),
(0xf97ebbd1848a90b477ab43a50ca3d9012a36e020ccd72bf04ec26a3d10a69,0x0,0x336fb54ff9950a4cbb6cdde210907297dec2555b7ef99854ee35ccbfac379),
(0xf1122b665951b2662c03620591a5e66268b4ff642c8d85785fc3239b73fa505a91bec45b7841,0xc345b69f11f878689418a7f11468134a1a7e05118cc9887e839554b4fd27e0065bc7c6137ada,0x7970b26dc3069179a7c37be3bd28ff6367bd3a5afbabdbb77c90a4bd64c4d70be189ff0241f1),
(0xfc1f98a5ef9c028a702c8e6973e7b65a4e828fcd7827d7e26b,0x0,0x0),
(0x985f3c69f0c2220d1870fd853d06d3f14673e74db435de1f393aff,0x7886b2b3124148a06c1fdb41976c2884434f925efee54aa2bdae60,0x507efe5c9e28907782af9f6740b942d8594cd449d89bb4adb74a5e),
(0x704567bb4a9ee8480143fa2682cd831031b6fed000b2abff485cb1cb74d0733b5,0x766b62b59f46dbee834d46e95d6634a49b937ac9fe8735d2567c7556ba4dc4a,0x5d3faeabf91a6fc826a04add62ec9c916cada790590faf865020be6d665e49da2),
(0xf110121c7ac5452c9c6ba2acec11ffd0d13438d48a6030073acc7708d3f0acd7b021d474d801,0x130e53407b7823d8ed20e193299ee9d379c7c758335593d02e861f833e073844de3e4b6598bf,0xa92f779f41b7135acdca984616622bfed9469b41cf62719b1accaf1bfe533ad73c1d894c6f69),
(0xb682e56d2296e4bb6e4f41f2af130968c04d577f7ce9f1ca15,0x0,0x0),
(0x8c9e8c1e4ebebf36563ee62e60b21bea0a1a3155329b82eebc00565a598751,0x51bc7975fdb950908a15c18ae4c9c299b767586dd583f8ed34c8d4be202185,0x79b8ba1154732a4c5409b2a7b4a698fa257c6798371068d0c01d002bc8a398),
(0x2327a30793afafcd958fb98b982c86fd766d452fd12d402ccc07a0f86e51aed,0x789f85e5d5e2946fd7b97a819f5bd952473e33c3e825075732d8ae0ae86614,0xdc36f48dcf98da49bb491e105890e964ad473df8c90141ce63bf3c14014286),
(0xf1187426f3efd6e84bd666519674f5ec2bd2182c42f6ca3a03af32f2da0c4090731ada0cd641,0x0,0x9fc07d090e77ec8e0586a2a902799a7524c6f41c62baba5f9cd8271dcbe5ddde67515da620be),
(0x2845d15d426d4f632fd6b303d16f093709d888e45a305,0x0,0x0),
(0xc159156f8e1504ad640c318990b670aaa490dec2b0ad1709d1549,0x0,0x944632b98fe0f558c9b3fb4d65aaacda6988c93cd9656e5167f19),
(0x14b5911dffa11a181a127538fe6021e32ebe8c4c470335488857d260f6537f9,0x53be6d3a78ac4744b9fb64bb2842e0c296ac70d2d66e850ca68558759e2180,0xbf8627624ba213d3945f0722b69bbe636394c821300a7cab31a6252f52f1fc),
(0xf11b10d9a6db061c3ded6cd816d026b421d6472891dde021d6656f2cfaf5b4764a12053e8641,0x7d78cf7ddc2e76fda7f6e8da55607561b5ece5a1af52bdbfde2119e1f697e4873d66167e5afe,0xd8f458432b472a311e442f58175a67595f2b0190f75ae0cf4dadb4c92cf20b8ec4b064138ad3),
(0x3b3800671080837c9f0b754170e40de674a974c7,0x0,0x0),
(0x26a87b74b92ba7bdc055132e8c8cd8a6ad8153c76b1cee5ae895d7,0x0,0x49efc2e64b18abf414d11432c3b0b13254165a53809d2249f2bb2),
(0x1010b9bf35e72bf95c16a71f55ebda6f8717977cdb47f9ebb35ef55d4659,0x0,0x5d80040ed5a88f31f154e432a2b9d4c6987a3e5de6d19cbd8601b0ec80b),
(0xa7d9a9de3e4372aed63d718bf254b4babec8847bf107f389d3163866203212e3c93,0x3fb6988b7841b90c653bfccd047197bf37d917fe0b6854ce74a771141d95ec56837,0x3ae70561acd9f7338799998c642be4d725ff16da214ff14e257622262bd2dc71a1f),
(0xf11fb05d9dfda4c074c7ff8c01d0ac67611e99e2ade8f6460d1e4062ebbadae4dbdc9d1fa2c1,0x0,0x6c8693bfc69f9fecc6cdd9c7451893507eada663bb16712ee3427ac2ea653d51f991f1045694),
(0x18d428a0184c27270e6f311c12beafb381fb02ffdde73f5e3,0x0,0x0),
(0x1986fe476b0e3731bffcf65e033a21be64c14a02a0c583d0888fa32b,0x197520e3283f2a4c6d571784a78efe29d08f5916f63a365a354b6784,0x71cce66fe3fa20917e212a48817b55a1a750da5727fc4cd6bb9df86),
(0x27442dd24b2475d67e9953d6cc66c3fabef93df058814c1d888b5185b841,0x1125bc4c3ebd2b48d44f19fcb3ff5c19d4a8e45d98d317c26972d6f4408f,0x12ceeafab24025e2431354fb8c8da80eecdb1669c625c0335fdc091acb23),
(0xf127ce3e16ffb2ad46bc3bb03c14c15ebaef7eaebb1bc901bd8a0857a430ada55549e4d52f01,0xe6d7d9572e654625c876f6accd9cadc70a911af8eb93062b6bd32ecbabdbf4c7a4bdb6131ffd,0xb0fdec9c57ff66f06785d1d70dcbd23c8514f97fa23c81f40e2e9429c75542ab17e4d59c684a),
(0x24b3d9e3276a25194cf7b90670d7a89bb0eea843130b133d23,0x0,0x0),
(0x1f70138a5ce2b6e5032055c27aa0dcac056111b31405ab1fbac9f3c54cec91,0x0,0xfd4553cde55c97d7d37b2c4d334da323e3401500e3f97a3a3b120eb2249b8),
(0xf12e21e89eb6003003c7a253bd5614b5226db86548d1d2c3435c9eb71507c347f664ed3afa41,0xbace0bbe2c9bee32992fac6da59b4e5b444d455a095f89c1d4c680c91c666128fda1e41fb201,0x38ad6620f3a4541c9a4731e891a1ce44266596ca440d7e1892cd5f5ba4f506526ec0463118ef),
(0x1955b69b66c115b66e83d17cf8932ef1fa4dda2d,0x0,0x0),
(0x3c65a925fe281f58916c1ab780de13efd80c5d90f199bd6645aed0c9,0x0,0x2ad3cc4eefad6019f14650e8f12a9cfa23c0dd73a5158c8228ba9051),
(0x57e9fade922d6eebc4233a75812b5915825505a80d602068956a0acbbd386387396d1,0x0,0xe910baee8ce2c59d80dc70c2d934df9aa110d885f19a7c12075fce8e36a861181667),
(0xf12f0287de18d1bf12e25e4944084eeef4131aea486cc79f616cd3ef3e35f8d9ca4a61c7a7c1,0x39d6c7468872f453db709d5a0720834389969c3c6080cc7242b1bd6e6af299c48f777293f8ea,0x93ec8b21acd50744dcf2cbfebfd248003c17f67543f1786c08225235eba1f1d3af7aad629d28),
(0xc4d4fec51f93d41ee29b578ac49b54f3527227cc49bb1e9,0x0,0x0),
(0x690a000718f37bc2322c3bffb49dc40a5f9f585c768536a7edacc24b,0x0,0x6109cf803ef3f7ea26c2d358d7a69b151f51dfd5b8a4889b3b9a2ecd),
(0xb9967b2c8a45b2998d45c7c23acf008ded12e6785bbb1507728cebf7f35,0x8b7fcb63c990b5dae407a74107e385970f5c663dc05a883be34d432c940,0x4ffce56126afcb0081e7779aa4f2d7a9f5e0e3c4edd91b9b9c154cb047c),
(0xf1366f1332a69f2148c4183126ae4dd25a6c85533a7fdac54c5b027e0071636963feb27493c1,0x4dbcb9dbc7bdc5d5244fc84c57941d8948b93356e219117835d38790d0785c3b7dd57cd1b970,0xa625a6edad8a6b9570082f918a138ebb94111f55c1a108989f98823f988402ea074975006f60),
(0xf3ba4766551442d8613cc7b18c6f3bf4ff2ca4a9d0de57bb,0x0,0x0),
(0xaf5b963ef05683d80e75eaed07ba64a0d479c17f8d61a780287,0x34b8fbe9c589636ce82c3f80a116781ca3c64187f0500626fe8,0x2c5cf44278f7948f904a3c2067afe7d47647aed1edd5f5b9eb1),
(0x13438d169ecc34ff3a29793a78cc95bf02749c1b831f35d85ae5cdaae25ff9f,0x0,0x12071bb28a227265f30dc6ab7f648b17bf7fd949241eba66dd5eb9d23d3e9ad),
(0x1693295682174e1b18289a10858fbf7bc9cdeedad5592373c12c03ec834463663,0x0,0x135b8409acdf85855eeb310de2f02d4c69628dcf2db7cdf66b233cd9490206ce0),
(0xf13ebf16aab623e9b49b5e8a298d3cd16ab344e499836b45ffb603eed15874a6ab3ba6c2ba81,0x522c67066c87030ef4723539094795a95f87644036470328654a1b9c8cc0e8e3c0fce626f07b,0xc2c779f92d088c978acbe399981fd90eb689e1f5e1d5d7d830875e3cf9b34b22290b148aa61a),
(0x150b4cd8609f8fa126ae6dbe31765b41473d76f4a8330d7a25,0x0,0x0),
(0x160864f295f7098c36062273721b8756b34018e3bb7e83269fae3589fb,0x0,0x1456b134efc25d4c723dd774f91b4fecdca2c3905ab4e70317a58771cb),
(0x282bce0d4aec28a8637faf4ffc4bb12ca248e38b2262539c5ac5fdfbf994b,0x0,0x2258c5bdb7fba78d0638b53f7efe69fcaf6ed376c0a939ad9594263c281be),
(0x41d4d5c8ae145d5f0601d97ffe58dbb78156d118adcd07ef8af072b971e4fb56bcf43,0x0,0xc84d309df8b59eb54f1ebb923a6c96fedba98598f6c1975446960e5828259962be8a),
(0xf1428929ea8a2dc4006479bcc8d7e375787e4f23d4ba8260a43ead51b92b6a268aa65e360fc1,0x0,0x5e79ddada8cec9eb99b026ddbc4f125b650b0cd0d42ac81a9d39c46ca70bc337676e18bb2c19),
(0xaa4e79f23bc6b0699cc609d8243fbb4012e850c098429,0x0,0x0),
(0x8b30cd6b8e7f58cb6e77ca09b31270d6fc5d4c5d72d023380eba4ed4c4b,0x0,0x6aa73bcb0cee02a00a59ffc7ad2e2e75978c3c6174cbe0af9bdd0164965),
(0x1edbcd26a754eaa0f47d40076a5c31eb6cc78fe6b6a973747dbff99bf89bd7337375,0x0,0x11bab420cf127f939bac98c3656d6b49385e0c5e6c3dfc551a7248f189d173448193),
(0xf14a9634a8c88a63989d024642d52164816515391dac1f4127dbd4d603ab56cf269250bc9541,0xdcb6cb7070efbdb889b2edccc11bc65dca3911867464f59e1503761a2b97bd5f26e0b55472ce,0x10e4519f103048c1269ef1b38b1eed954fe1259f7d23543e82ef52e0b8016d7e06506a32de19),
(0x320c7612bd052e41a633c54be456ae675f67f8d323c5842b,0x0,0x0),
(0x7d8660e25f32ce5386e83804a8b53ce070ecd7ac7a5baf44af27,0x51d53773361b86ce2a1c80e8b8c200973b8b6cc8de1eb94639b4,0x703c7213030d481e892bb124587a764b741d5535c4777a73b29d),
(0x3687b71a33a861dd613a9135fdf157a6cb411025ee0acb78c5e4c3e5dced6d,0x691307fba3262fd0b38accb1f50c95a08d6b593df2f545ce33e990ecc2406,0xf0ca6fe3f5970452b69e01911d9686336990805b99bca10f5ae6ee86735d1),
(0xf14fc56de1a39b5f320dd6b34f4450e1ab7ae84be264c0d90115e3a60aef5eb9f64bdbd21c81,0x62eb8f6b1a4309b5ab25fe77e87edbc6d27194bc6a4524fee8337b9a49a9dbebe54c6499232b,0x5df1614c566fc58da2af49a330253681ba414c18c280ac0f755dfb1bdc2a3ece15a39c02fe85),
(0xc4ebf7241f297c59febf48d87abfff654aba652bfe39fb,0x0,0x0),
(0x1b93ca7bfd5f96c1ab81e5230b034d7ed8d3c4c379bd5c1ce3c0cfef,0x0,0x13292e06c9a8adffcc19dfc84ef3d02dbd470bfffd630d636722cad9),
(0x2beeab30e19b785f0953c22ba632a50bab84d36c61b3c994825f35fd2ce68e197f,0x0,0x29d59f2c6d8a8077205e3ff281b4af2fbce88383950ae78acef13704871272480f),
(0x7d0d4501284077dcd9b77fe263d5cc008441bd16ad41bb17d3429b0204be9553139e2275,0x0,0x16c3abdd4def4e796a3a56c070c854fc85b52ba5eb5f5091d90689139f9d9efafbabba8a),
(0xf154faba32b92211529d73a95b60d9d8c33c88b8ec9816db91f3b7099f611fe1c8a4d68a9181,0x0,0x9304561c25ab8610db50f16d75878c378857ecb4b24417194335a8f5cb59a0544afd1ae14065),
(0x16c89fd80870288fb1aad4e53f92a2ddf0afcd5c96d9c38689d,0x0,0x0),
(0x1917825dbb9a2d8d91148735fdf494dcc8e43b2b843089fbd72c80edcdf9,0x0,0x809363c7136c09433515ba25bbb0a6d73383162050f66e2e7025fbe715c),
(0xf1564a529f3a1356f33000d261a3f57d65da69d39ca9ccbf6ad257fda72680a1472f39792d41,0x9e15e66114689ebd6a085b4530065fdce73c8ee3423401e87bd39687c0381bc4d6e2050663cc,0x186103f77bc5135a887765a6a463028e5cfb03224979b62a34e0b531142061004638d13cb7ee),
(0x9e176453b33c05068b733a16e281fb71a74b01d8300413,0x0,0x0),
(0x5e7831692d20ec0e7f3eaf30495c0f1d5a094507246e496f35ea0955b2d,0x24a75e852f27a3e7dfe2dd77dd63750af1277b6553bb282206822880ec9,0x3973056869b4bc238b0fdc0e2bdfa32dba7da4c2c676385c340e836238e),
(0xed0aac9f46fe2501c0d2fa0d4aad6c2317a1b0176556d65f881408dd69aa8539061,0xd8004f0ea42384335da8898d59ec97695b2fa982d6e560b9f7c0c1847e3ad09df5a,0xd8863c2a68ae7949e7f9a579cf4150bc18b4c0fe5eb7727bcb66436d802b0035056),
(0xf15e55c06a45a2162e4443ea3f49a103a69cdec2714d04723fce1111bad290f2597d1f19a401,0x30f43626e95d9d65d0815fe82a05cee95f18ff548eb9895990805380dee799e41443da3b9f35,0x9071c2ae850af44a6428fcb0e65a94cbdd4dfe895a4ba0895c2044e20ec42c35f3110ed70a),
(0x23ca9419552d44604d9ff7c0f88797a8cdf6d44581bf,0x0,0x0),
(0x2a0572614fad71af842646953328d4a1170bda5e61f5aa8ace1c65d9,0x0,0x1834531bb752f56c436746a71277af5eb0e6bec214c6cf55dd3f09ed),
(0x18a2c643e963bfd2ccf99deee8aaad4e460fd8463641377d60d9cb8dfebbc1,0x750db719238ca599379eb08c27f11d0c95a53ec11cb29bdad55700b76bde1,0x13b7652d88684db95cb862393b10748b9258d094dea21f7ce237ecbf194c4c),
(0xf16792da5a661c68eaf3662e12bd6c61a9923b9b970e09456676b58c763f83d26b1db9e7d381,0x68e1fd1dec8b3bf39bdbd0a83feb2e28e06c7ab8f58d14a50843ceaab7a6c293b6770aaf59d5,0x898cd16f92a6e8a80ccf3dac1d97e6fb9cb0be6c6c582e4bece7c8f449ea8f2e1292d6556298),
(0xa1c89e6967320daa81c382d51658575c2f206d,0x0,0x0),
(0x82635ee98e07ff95381c667ef11fd0319f1bf2f2f11d749dab3,0x0,0x7d23e307f36b74274f1a9409f7de5cd6739be0ad3e741e52678),
(0x11c910fe6fd09bc446c149fa113343ebbc71a8c88d70cc9b349d5b13d45,0x0,0x37451f0e6d127ef4cbbb8808159a8bf81dcaf4befefea740d11f292c6),
(0xce344f78dbab2795f18b9e71bdc91bfced88e4c291e010e794117f49a65b6f53c09,0x0,0xafe94e186d6dd96cc82f642049ad81565e2baab3b78b7bcaa2cfec5ebab1496c933),
(0xf16dd6e981577012ce3f78ce61829fe895fb20c0bdb28e2fa58bcfab2d5d8ec69cf35b92d741,0x7bd02744294523096508762fddca59362759c64e9004ed471fb3cc9dd47b7143107642053607,0x89e619b2a1986d565deacfb2e2a8c1b71869afe6b02fe0644c2a16b9e653a41bd3e024318671),
(0x5ee1fa0032d86a1d4e836d2fc39d6ef37dc2533a0a19151,0x0,0x0),
(0x3fd7f69b62e547ee4c8d14e07d1a3f3de0a97dad47b2f65f839fce0511287e56bf91,0x1fed841a6bfc32bcd3c848916f039fb51a0ac4491f31b57b355c9deb4d0a95fa61bc,0x18c30f36faae557aae938fb73d2878d21fd07dd5e34b6b6575c30972cba308261c8e),
(0xf16af3a491541f6bf9b33025c31f43d24351d68ea1b36dcf2542c40269c10bfb6ee5cfeaa301,0x82b0d6bfc0a5b3dbccc0d580bc898f2fce7d843649cdfa45253263612a39be3f2ab2c76466be,0x1a7e9e8090194da438e6b6521584838d00ef24384a6b94913f03b01bae263cf5b672c224b8d0),
(0x489e848301c4c22a9d96f1feeef1b7c3c0a5f742bbc67425,0x0,0x0),
(0x2ec28a05372888a25ebf0ccc8e2aee345c7f169a24f7ec0bb155,0x0,0x81e8f3e1846e003fe7f720c43b5d2f4a85bc578122aea77b4c0),
(0x8f2be1b1a6aace60d49e552ac41f11e46196f1e54ec3550bef3c20fbd9bb52785,0x725409d171b931aded5adcb5e3334754da718f5e1295baab66f232a3f7ec32fa5,0x52c76cf412d9c943550b636c7beffb535a7561107177505c179fcdae540207ea1),
(0xf170d040b994bb54f082520a99ed8e255b5f1a39c773f2f77094d0fa3d70e39b6209e4627ec1,0xbd285d888dfa4b9164581f8c145db7e52601b1f0371fcb33c655462947fd533ae668bf59e8d0,0x51e01b1a2ebff1b6133c7034d126b419be4f91b87e590835b836d0d91e4e0e3321b2924c74b3),
(0x1a5cd1786c1d7db5b6aa99436f720d6609cc007f0a15,0x0,0x0),
(0x61614c7006a169ab6264c3d72b82f47b64448914425d58d2c27249,0x0,0x2b24314bedda52ab45fe914f9dfeff2c8a0a739d744aa43cc5d90b),
(0x3763a750c76bb3116f2a9c1fa0d0d7790a34500ebd8e765736286254b655be67477e7,0x163e18cdc7de6ecdba10a7ab9030a0a61b04f8aa1ed74cb6be46179a4fdbac95632fc,0x2b3e41600d06836dabd773b99d520e8d8d6fc672e43e0c75a717e037c99a9e6a55ae),
(0xf1b7095d06fe2e4b7fbad960bf9f040e8f872a89051107747441edff9610dc78c5ba9188b541,0xbebb9f37c870f543c8a85c14d656f8f4d088c535b4782e1d05521c0b93e6b935c66f4c302e22,0xa6e4d6e53addafd4f1e696e606936376b581943451db48ab7e651fb8c488262b8f3d74ab007a),
(0x756afccad6915ea359db7ba2da5244a1e10ed1f87d9a5309,0x0,0x0),
(0x1546638c7377cfe16cbf32212a7cce8b22ed6a9895aab07084d96375b,0x71afe8ff8f4d59fe552e2e625e51beefb284a7bb393e5fec4c1ced90,0x5c9b8512b39b988549fcc6a9d64d3663d86022c1367736e0a66fc879),
(0x94ecb8d72846af29f93a5ee829697847ffcb443890dd4c2fdcc9fae2b,0x0,0x57f30f10214ce088169588447d4659f6cd2553f99d32c5b49958caaa7),
(0x640fddc30d6ffe6deb5959e6832a980f6167bc03b352274f4c9227006350d931db99af,0x0,0x4f501ca771ab5daf383bb972035f04418dc23f74970f671a4bbc095193f68fd8645fe3),
(0xf185f73678ac419cbba55378c73c6d8cadfc629020ca41aa17c1713224142004a36a99ad74c1,0x0,0x8f638e78b1056b31d270206fbeaf41c11483c38d6554e9c681d0c049fd975b06d6fe33eb6c4),
(0x2ad78c6011168b221b12bc9bca320a819a7466d0e17,0x0,0x0),
(0xcce67c5b6ff3d338f16e159fb4992cbaa90392423097825758cd,0x0,0x9f7de5a8b147919444856fecab3ea4bd421c4d483f32634c9691),
(0x159c4f1da4ceb74701769c47d8153dc24faf1e74a942905af9b7a9,0x0,0x108549044692de0998070ecc8aeb7c80d33585b8faf8bb9b8a8373),
(0x5362ad7eb9a3ef3bfa0eb8f05a7416fbcc53abc628916b5f4d7e32fd67632f6be7,0x0,0x26e9a0cdacae6dd665fc54e74759b0313c5f4e739111445067fa175e2830150f99),
(0xf181df816a7b6e577ff427f9e04266a5de0f421d2b24f3dba1a0c55dea414b68c092afcbb981,0x0,0xe0655092d0d305b51d2c77ba3e634388ed96161c156ac0f45c4c02939e712c16ff3d9e3510aa),
(0x6c09274cdafe78d9f8cf0c6e84281c1ba7da33ac664b363617,0x0,0x0),
(0x5909db3fbb4c51a1c4aac402e53b9c922ea989430fbabf58dff60b,0x0,0x9c10ba3e9ff931d66db99e48b7b47c4cfe90afe23d82c96cfa29d),
(0x54c1414099a1767d3f11e5a66276584fa98266a44752b7a9707c31ab3f78629,0x2bc6355741ec1c6afc3c65bbeb144507c291d49222f74754ba76c7b5277cb32,0x35abb789536f9a2c545de84d78c241065a05f9e48846363bd6e58b719610889),
(0xf18c7aed8142c958649d6770fe22aa314261695ee6cc3307b076c451a7d78a4d5872d8963501,0x979861b3e5b25ff7f9e22d6b165d245f24c306b330a78cecdc6331c5fe7a60eb66a4737a54f2,0x8319c645ca2de2c2738afd14641301ef0eeb3280d4c80f664456811a8692ec186003551a5917),
(0xad200c1e4adc9c60ecfb9e7ac97e9a2e8fc156c83d4ad,0x0,0x0),
(0xcdd32f74084b2812f7bb11750da2e22680370c00d484c708f123,0x0,0x22a6fe382278c385bc2295f036e8197b1530ad888aed927d6e0),
(0x67620fad85f2543e3c1f6d14c5a6a2abfb70859260d250506a4e0aca4c8fc1,0x0,0x2f390beb2cc924c6fe256ca08b98c5e8704a1d9d28d35bf159a1468d36e08d),
(0x2eb3df500830622b63372a7dfdc1593ed033ea2ae4dcdb6a0f4b27fe53dc46f20fd3f20243,0x0,0x1b1f64064e0f2d14929f656fe9a0ac19ade32bd374d95b1041087a65eed3ba96bb9a43b68),
(0xf18a46f1ea5a3bb865214fc39c63f990dccc807a86664e294808a23307db3f685bc80e992941,0xda58a0687835372a27dade22c788532b699283fc34f6a8375a04f837356942bba55d97d3ef19,0xa0d3aa530a1079e048dc8a0743d74d1e728b645a514f2face5f1f457ba3daaaeaf69961d4d99),
(0x6e80fea50a27061e0bccbed325793ab7dbbd560f2d,0x0,0x0),
(0x7f742e4508ce5b2ae284b5150857cf3c7aba08c5bd86bfd3c35b,0x0,0x4de13e6dad9edef4068caef1c8dc7ee72c113aa929037a9b84fe),
(0x3052425d9068eb4b7bd07a8bc4cb0426bc5a70df6921aa9fbdfb368654a9,0x0,0xf7a0159827bd7b32ecbc7369c8a792e991421a92489e02eb24e01f5224c),
(0x5af8298b979be77775337f500e5cca642230735aef6e1e18355c52063e69b155f3c967,0x0,0x53ec2b05b2b9b82d05d38bab71134aaea57a9bb33fa1d724f55331eb382f31c85e0008),
(0xf1917c021db951962918b2770ae09e56ef93f93ec768673791a147004d54216da4405b017581,0x0,0xb87a117e69d580aa25fd7f6a1a9958aa47b8fabdc01314fed3c18fc7bc73f914caedaf9afe74),
(0xc2bd6568d0e05bd899de17d442c217009a937dea1fdbd4d7ef,0x0,0x0),
(0x35b4d43ae835d1e59a07188951aeffe09eb785f294d284bfaaf58393bd00c4b,0x0,0x26915f6755c93d5e607bbf6f243d7aa24573e2d88ccba5f4e011914a12d132c),
(0xdd89eb72fdde01d31b5d453670f1df7cb721a616d79145371e6d5bf0df90af43,0xa5809a8cad7cd64b7ace6c55bfb57048ccb7d271ba2cfcdc592ab83ec3128cb5,0xb0bfd33e2b519d929955120267e10b778b323756940ae35e6d01acd70b295e86),
(0xf1a0996b625b59dd616515a74d5abf6b6f66c7b073cb0b9b623485223d31507f771bb86af6c1,0xec38eeb0f6011b5f00e338298a4697da32e7553529910b5c45d74cd35c3ac5c91419eb5b4460,0x4a079190507a619cabe571c143639a9b2ea2f2bc4d1c5912c98d5cadb2c2de94b97e410c48c5),
(0x53efcb88184e2e2f5e6434611f21da29b5a20ab92cfff,0x0,0x0),
(0xc420f436897bd39b3c20ed6fa376e84934a5604b1e5dc3e12458468f95f99,0x0,0x6a790177f8a862d57906c48ceb612d3e37d1db55dc8f788fd803bfaf64116),
(0x57a8072b95984b47f6baaaa43389915303b46543973497f1bb7b0117b2522c3911,0x0,0x2204b3210926730568e731b8de469676690c7a5dae539dd43f29966d76391014a),
(0xf1a4588e009ea8deedd8052b58fa43905fb4dae2149874a368b8ee2bc96c62f4cdeba242c081,0x78e5e7803fc32d4139f1e906f896d5e041fbb252cd59a2ca7a7c488cd832caeb844d398d842,0x70257632a1e699ba5d61a918b2f79c11db86961938bed1d35f531b5183dc729ee734895720e),
(0x25d5caa07afe433749d2b166ba1c34f5c56ddd9b740c8822a71,0x0,0x0),
(0x3539cbb71502e8569e358a3efaffc12b8b70a4667c643330b31128c9d8a9de8396d47503,0x0,0x2b60d6b94ffcfee6c40498aba559abb7f27559edf6f53d7149ee7148298fa6817ec08a63),
(0xf19df3c581ae69e7ab41b52773f15bc9068500cad9a58f38283544814d3eec66724d7d9cd241,0x0,0xdda5cf4f4949ae81af9d1eacfdbe90ab0db8b3d7e6ce46fc6d54b3f925f6e84f8cf42f3faee1),
(0x35ecd767a4b0a26f8c13d5374988f6c649aceafdb64b85fdf31,0x0,0x0),
(0x83714d0ca16e8befe57057b6c470f2e39980e6c28d8b447c4639,0x0,0x6013e129f7d94194b630f94fe88be1f211567c150cc9147e94f4),
(0x14181a1e772d6ef4d938ba299d91e265823b223315284adddbf66d179ec7,0x0,0x131cd64631ce47fdd789312b2dd4fc2f9e6f39404fd325ab251f1a9e2de4),
(0x3a7b398f9198060a18bc0e22a6ec5c48a183dbffdfebf11dcfed624eed12cae21,0x0,0x202999c0fe7a39ebd6a74c4ec5676cab9a6bb5bb13115659b34e1bd4039bf2799),
(0xf1a6b5086029bab500f0a4ba21ec2c73ea7220d421d16f3eaf983541822700e20bf9f72a9981,0xc8ee02fa260dcdfd223a00409762fb9528e3a3b5f790d75bbba5dc03c7f628fafa923c7b83ea,0x9a6f76aaabdc773fc11206d9091b858c1166882161a142dfe046f3b3dd8408dcc2f1d120c384),
(0x7d4b3fcff5a374b62be5fb96e24ad90acf248330f5bde601,0x0,0x0),
(0x28f42e298ab1acb7f2b3a8d37e06cabf7e21b6990faef59cfdafcbc13b,0x0,0x2671d248deb060aa63ed47b7fbe9ab7cb6b45ee4b0e9537bd5450e2372),
(0x1cb483eb745f8700a05313fe1d8eb001736c4170b2c592e80fc427a8838ba412273ccc7,0x0,0x3b9969b4161a7ed0802574eb5760f5a5adbd33361f8cd26836f1d114a42835b3dbe9b0),
(0xf1a169ec212ba5435ecf4b0ce1f46aa17a845edca8373e1906a867b58b86ff82e682efb35a41,0x59469d367e2b264303172736c737b3f48e1c83f7a40fde63714c6781b7dbfc6b6a9508d58bb4,0x43d417ff117cf46e351192bdd72b2c2a0270877f3fb90a8fba3168e536b72252a684f0b27119),
(0x2394ec9e718ada00ab1a29b03e092d3534018666eabac8024d,0x0,0x0),
(0x1ccd7465cd574a71e5a0cb8e0c49154b7516946d9ac2ea3e27adab7,0x0,0xbf24e4a1c343bd2f020e798681cec8cbd488a7d1a2da2d98c22ae2),
(0x683c334a7855b1580eb68b960a9d0fc2aec502f73d41cf18c10082f0d36d1,0x0,0x5a3135f77985db82bae0c8cbbdcae873173daaa9d1997262887ababa15ed),
(0xf1a9a9f0896bc60b3cbef6117ba65063b7fe55afc90be27c2436ef90922f6779e53f6101e781,0xaf10269345969665eb60be91674ad3dcd93281e8f4dc13cf77bc1eb4a481a9d0636ee926f7c4,0x9670ba3a340d6094f5f957caecef1983601f8f180caff36d75417ed78bd3bf4a76f7302b5023),
(0x1df7dd63044c9da2726c38a3cd27f759f6f5a230f2b6797b3,0x0,0x0),
(0x35af119318686a75b5c5fe38b4c15d29697be99ce6bbe6715ec530ccdf,0x0,0x2daa266594b2d54fe99b666a5a61c7050f6b1e2df076eb7635181230b7),
(0x87324067ae5b4ab4494fcb2967e0a953e9bbc115c7ffb6f82484c1d075109593a9,0x0,0xc24a33554162dcc6ab453786455ee605a2588e4d6b55734855695d7a1bde74920),
(0xf1a995efc208863ea7df4ca734c6b2cf3f06e314a5e5480526b4f2ef1c4b80077a7a59a99c01,0x8bb04a4ad4c5939daea21366c1da30644ca0af4ca65e66151d38e9b850dc3c9329bf1bf0de53,0x2b0a7338785230140d4ec8f0ff85aff26ce09107548953ce1c14bd416ed2c48558ce86457c71),
(0x1e2c63d4bf9343face6798c78934106b849f7e214ee64b1,0x0,0x0),
(0x2a2021e5ae1d356410f5fbd20a5513a7eab9041f45a9b5e1259e9e03aad,0xaedc60ef093299c0af4e5956bcda5234652f45461738617d8e93108deb,0x1ff54280831d5192e03f5f21cf6c6ec5963aa269afb9db7d869901b1347),
(0x1acca56f5c1fd8c85d9f90067efb072f861d175bc0ec30dd94f6771627a10a5f740b7,0x165a3450feadb22ea64cf1371c889e70f6600fdba4b585e95c59d6f1d6e68a4dfcdf1,0x16b1f639847609e027f5ca7cb471f6dd84991b1c34b7652af4c17f2cece0c84f0e302),
(0xf1b1b72f91f9f76440b1a8d9b163c9b03d1b4faa59e20ff1bbb59921e19e6dc7881eddd5f541,0x0,0xab0478b02c0c2108c7c2ee09d8144fe4ff7a0fb965e9ae8231b7858b60d78c337c0df1fc81f2),
(0x283d5a9609c64c63e30659723d40f5d04ef16cee0e8067,0x0,0x0),
(0x5309014951cbe82d40f5cfd23db0d3edea9ac60a5c0a5c982bd,0x0,0x4344ff6f79cef55f28b30106289f74d60565c63475b224e0ac4),
(0xe576c0b714046be0bd3e70f52855104ddeb23513c48e186259bf9ff49e4435dd,0x0,0x14b2144bd5cd4f1573ce4da66c9fdf7c5b37a5fe0455f8370bef1d6c8c9bac2c),
(0xf1ba43f4e7817333e45610ca983dd56441d2bf6de99d22bae2ca15c96fd80d0c615363816fc1,0x0,0xb8d2db139482164ddeb054d3e64e3096dece66c051c500b7c1643fbefc4f1b3577a6bc987c34),
(0x71917cd3d1fc138f55f621e930717887f2071908fe708548db,0x0,0x0),
(0x121716d0c05987838803566bf6c3be2504a0a3ffa2d7ed1c298301752f9,0x0,0x84d54a64ad0997a9571fe125c1eb6be1f246fb7be82a6c7520bf741acf),
(0x66e351c345fd32bc1592fb860b7948796064fcf30eeba5ac158b4e5a8fed,0x0,0x1048a28d97fe35525be2fa36f1b724b3756aeb438993e4b174fb7ff13699),
(0xf1bd34fff500cb584da01d96b6a71e70f959ef5a0a09ea50b51d92683c1f27876bdc2ae8e141,0xd4f0d6eb5c0edee608682b9152d2933cfce08ea6d026cb12ed777c550c29c2fd8f9ec0d4a554,0x58ceb2eec1e1fa9f007c6bae5f9b3c6166275609bdb87da93a9c233a7a8c3193fc291398ba42),
(0x15e2091f954d6259b4863c2192d51c424218340101817cded,0x0,0x0),
(0x18f15403b3df6669682fd4bd723d059c52137c86c36c30fb6d5d5d63c01c3,0x2ade6b26587382a0495ca63a92bb47de2833af7112e8a4706e3aca54b252,0x52b9627884abe54ef7ff4be7a12345b7f2d4cb38626ea7a11b9ef0688478),
(0x26e4eada8ca53fe6ce89a199c3e85fae18880c522152f0f51ff59a850fd68f78a4fd3d,0x0,0x3ff17f5dc63fbb7e961185958e56596c574330b24c5df7ebcce59acf9fd35cb250e4a),
(0xf1b9e00c3e8dd52105d424200590dc3a07745b3c80cc4ec9012724d5eada844066eb559562c1,0xbe1506a7952653eee52e463a162fd24cbfd4127eeac78191a3cfb90463bf13c21e9c6f62d69d,0x779980c3672d9bc35fcbc205fe67a6a59a8eb173685a7764d164c649aa9a6bd1f95f0418c26e),
(0x7bbc16b2afbca367b7ebade978fc09576feb5fc3e9e23f5bd,0x0,0x0),
(0xbe2d4588ff09d52d89d249857a502a007ba74958847095deade49aef45,0x920c0dec1a211f00e5a9c5ca6deb28b8cbec544945fe7905be7a52dc01,0x74239f7c35f8f50fed6a44ad9112f158d134283441d65d834eab13efd),
(0x4cc3e57ae09ad2998a1288e93a2a6045fc8cf8a2e92084a4312994ffb7b1da196bad56d,0x42a8a903bdf6d36d5a8a02035d8672f393fd41b5f17a0a5ee98ce812f74bd7121a9fc4c,0x38c9a03d0716a7a4dec2d5a3097daba2b3fec6d1104e5f5d3f5206c15dcfd2af2b75585),
(0xf1bd231199342401d7f3da8adcb60a705c6ac8158b24a84145fee6b26687514d506a048a6341,0x9d091f511ccd00dedb493ca8e318da4b89ac00e3c1e9a582369078cb51075b15e949961febfa,0x71d8ad14089fc2ce7304360ed89acb6331b637a983292ac3ffed5d64eea614323551d4c09da0),
(0x6dc6bc52d8321dfdedacdbab7d03c97a69309fc94cbcdac0c9,0x0,0x0),
(0x1397bd118559d7c936ab2d3589a1dc3f0bcaa0696e3b17c23cc43061d,0x0,0x11d49918ee3d1303b1166b0a473803d041df8eb89d9b9602e31f7657b),
(0xa17cea4f57bb7f90f52e64b3a69e5ac302bf7333f4cfd3978ad4e23a529c29b,0x70bc36052bd97bb765b9ff2ecb7fc8621495930777886c141f64389e5a4073e,0x3ae39d5b172310d063283b7520c75840fd3811ee07967a3c24c63f095b46d64),
(0xf1d99f7e028b5ac90656d3432df40ba052b36afffc4a58bc73c93751c0dcc3cb34a7c29be941,0x91c53abfcb5db22919df4e957076af0a6e708620270556c3442b09c00d1702776f4c1eadc005,0x2d6593c4e522ef6f6a9d88c4ebf935336e54ec185dff443963cf55042cb898f998616da9541b),
(0xd6951cc5f92fc4417f5e2df04b1086906e5442e6775115b4f,0x0,0x0),
(0x9e243aeabca3d5a2bdeb1e44a78ee1a6d8f817902af3a11b325686159,0x0,0xf143b9eb9b340a7e55eaa154c0c495e4f02f5eb09ece2c5319bdbccb),
(0x1e3bc655b47aa6b6ca88d8a8c740549e1850c7366f8109747b74c2fbfbeb451,0x14fdcefa83d95c860ba89566a0dfe45cf1757330b46edd1636676ce88db9018,0xaa8f506d796ea9e4be8a1225efe9d672e9d27472b4a1dbca4a8ed1ff1257a4),
(0xf1ce688f6bf97807678fe49f3fd997590b942d4709de803c4afeec458f15223f02c158b09641,0xca85715537920892781e700f62723f8ffc7e981b4ff262bfae396e419cdc914d72027a870d5,0x9f0cc53447ebf0ffef214ac529bceb302669551a5b8a3c9378ca8d14c690b0b043a5fcd7a686),
(0x2a876c8c99bd2798da115f210ab0d75a36e1a09ccd11ed1,0x0,0x0),
(0x1c35320257b4aa915283d2add58acf12224c34e5759c3833200f09,0x10a4085fad3026e409da572d3cdf6eb670072fb8eae884b8d45548,0x14520ee9f6734a4eac937f384a1787f733e8a3ff6315578be4962f),
(0x2d0e3ad5fa56d7c93cece25b6d37c1858bc11ba367b1d06f05e4a205aa402582b7499,0x171502b22659801606b9157965129d50327f22226b9c40a53b6a3711711b361d86023,0x12d767f900c0234016b136e60b3017800845e86334d96330f4e16c39dd9da0fadbe9a),
(0xf1d15f38ae1623e611bd3c38ce3d237e85dc3f89b7acf267b52faf863fbe7440fda0c20c8d01,0x72e7e920c432710a092f46dd4fbfd740c13a2cac8a970be85cc97c2d9b1cb377023e27b05bdb,0x4dbe185499c3c8a9ee36e6a5e4e94e36e5220d5f036e3f096429824520497816b0b226ca5c03),
(0x2468ca76d5520a60b124df0505d8c54916382cc7e978ea8bc95,0x0,0x0),
(0x78bf93c85f9d41edd888a67ca5ca23709a3f962a901141d95008d8b1e8541,0x0,0x506d9b3c555b908a6cdd539e3a57563bb323561c83a16a8dd0e8ee49b2aff),
(0x943de2a47d328652ca5833b50361dbe646f2ecb7431791a32a9fbec9a6154dd69d,0x6c9be3dfce2a188bb2a6d56fec4501f19cfaf28afeb4ab77c57eed5341d7297470,0x10793566eb55a2460d83bbcb193518c5022e2189db7ac7e7ed627cd83c1eaa7cff),
(0xf1dc565981f5e95007bc250cc4f3a2787a4dea39a6878363d9761114b90623aaad51f10e7c01,0x0,0x40172942399b9a2136123e74bb614b41b04d0cf92a0ba6fd8873cfcd666448f29e8582bc6171),
(0xac091f4b0aeb90ba5cb80f2ec68ca332ada368c238a1c76f,0x0,0x0),
(0x7690771effb8b795b9c38f2391699a6dd7c39a0eb912ed9111fd528b,0x0,0x6c9e8175891d51ae61920bf9ada39653c7801d698383793203a64dc),
(0x17474f669f7605e979bf2df7962b549511a2a09a5056f0d27b4c237a88f0927,0x0,0x12fc1165c20a23742235001788f4c44fa03b1a7366a19b6591b0f544fe6423),
(0xf1d8e0370e38b68e13544a1d93ffa34dfb9dc8506db104a1b579e681db0e2144f9947c8cd541,0xeff2d238cbaaff193e31e9f23429c371d39eac2d6b418dd152bf68b930147b08cd5379481daa,0x2fa4bcfea5dc80f1d61fc1ae7ebae96618a8f0101b1fe2e75b5a776ba8fb7e013df9cdd6008b),
(0x3a4534e1b22a9fbe5a685636dddc85cb08753c9cbe51c90ab59,0x0,0x0),
(0x81a357c3ad87a3600c45c90476d71dcb7e6415d71b43e90ec2a135d275ec7cb079,0x1113c22dc0fda06740096e00cf210e23bbccbc2ae79adc4358867e1c1c9f9765d3,0x5f8e36856bd244bf9b4a403aebc8b1a2dfa568615aa9a9d57bae2eec2bab77b000),
(0xf1dcdd6af7e60b8a2d9c39431d3db58b73ffca7432ad3a0a6e20183791c5904acc6cfe635d81,0xc574b59eab358fedf3c661c7a6831a8db60b01320d7d9185741a53fcd48c6d3aae7271b772da,0x1d495059618ba581689bd6dc8042defe86ec42b0a411b7dd6643a9e0fa7727aab47726420e45),
(0x448ec5a1d258be9d8d2dd5b892e68581e34c9cd4ddf462fa1,0x0,0x0),
(0x7f6118b8a2973ce130800a18385be4970a639fb56058cc93cdc77,0x13321b0fc5f97e49cb34bb2f3a084148c30f020a4578d9ce77b0d,0x406d383f510696a775c50843e459fafdcf5df9c16c7a2b9f481c6),
(0x49646aa9d0a2803d5a5bbfe1e11394b69578b874957cf1ce5888e5ff3ef2d96e39d,0x3bf54365434d5a7ee50aecdb8e158bc871be033aaa2f1812ccbe0eae3dcccc8e03b,0x19b8d034abd16147d6bfc12d49d129f75fd499942056c5c78c6179fe222addc1ee8),
(0xf1e0f8432ad3a25c2e895e5b8a766b9b6a538185c0159026fc706531131807874581eb23d5c1,0xc2a0f94ef69221770fd9ff3b9d053c5d1a53ac72e0e9c2c8b21bc8ba1711e60e4dbdcc25cf01,0xc8b3c9cb0a78048cb7ce23658a1e84fc3895409d13ae3d8f5b1e0c979f1e0b14c2773dee7397),
(0x1e11bdd137835f45e61d9d8603a88d794c72bb7bc90952b6e1,0x0,0x0),
(0x2331ed2628b335e5804854cbbefa29180c827e2bba6bc048c943aa7d,0x0,0x1ae74b4a89f2e8abca60489ec8d07039a8e05cbbb1cccf2b62cd63b2),
(0x39f1a5f9e5fec8261ed47e7a99f5abb58f2a1bbbf97a23cee0609359326822d,0x0,0x2de60d3dd007e01a6fb51cc954b3f3c5f5aa86d55f0a40c43e4ef7c89ecccc0),
(0xf1f18c9141cd0c02b9a694435ed7b4d37a4f3bc8904fa884924b115dc4e91f777b4f97b2a8c1,0xad199896f9a34380851497233163cf8994faae3949317b7086a8a7f8b9c0c7fd0d6a6c8a321f,0xc6f16cd0e84b4b06a4778f5c1fee1932cc7309c92727f895d561e32513980c4f7968b1d2031),
(0x1343a7a116307b7c6b63218e94eea989b1414705d75ad9c5ab7,0x0,0x0),
(0x10d11d0ba2a7f30db6dab8dd9ec73bcae1a394ec3e6c0f61fd8a5cfd36a1aa662e32539,0x0,0xba8d9213d3443d85f0dadcd4e67f4e150712b5afb3d8409bbedba20dcfe83f46abe0f),
(0xf1e9cf36ba0ce2fbebb0fb0871331ed7d9f35905a0ef79c990ff83dae4a18ffc8105cd9a37c1,0x0,0x37b39edb26b24981e12640f9ab13624e9033b563b4a2ef233dda17475ff24f1338dda171c51a),
(0x30a9d8492387e09b00633d7598679bfd2dda5d6a63c3869627f,0x0,0x0),
(0x116fb639499dbe05a92754fd667dfb6e11f6d345abbad49d4a49cebf3f2e910294db,0x4bc26339108c8f2b27947a50149053d4b6dfdaa6b63cce6c04bef3427708856b283,0x96a81afb4967a824ed4d252f0c2c047c160c880cc873cda82305a314944eabf5a43),
(0xf1f7488961a6d2e1174031f458a766fc227dd956a73f7373e099f322eee1fd106fe827862141,0x8e660c99c27624bc16de04711c9bce011f628fb1b3d21856501f7a471145c51edc7b2366763d,0x8328906c6723036ffeba1d706ee77fb13570dff3ec1631b75f62d25bd9ef879987fae5fa4fd3),
(0x5adba1f3c62e73dede43bdbd985704f292f38b,0x0,0x0),
(0x22456e8e2690d6a21d59c7ebb90fc3793df2dd72bb7799657b6b,0xaa3d304335f83afece5d87f092163acdb4a15674c03d7d92b45,0x1b32e8a304ac76be1d8dd59a88355a2ec75b3146ca921f922279),
(0x9777634e2f923518cea338d03cf5c72b4c6211337103f0df8733dd6da2d4796622f6c3,0x0,0x6f2573a0dbb8e2c05f5b5c28a1bd5355a6bd7a0853c2a77ff23ca5e525e01eb4cca3bf),
(0xf1f55cde5cd2773750467fbf71e7fbffebc48fb89db08fc8491af277647b0290b194a0db5c81,0x0,0xccc6355e4438e4124280e4893ff55929df4b31b3c521e224094daf6c0d800fea04aae525ee18),
(0x849ef3304d1688d6a05e49b36383d89b5de64a578bc2f5,0x0,0x0),
(0x369ccf6c57ad2e30fd702fb998112c002b3fa7c416289d1ad7ff71,0x0,0x342a0cdb5b9a5a8e9e9edb5c78d514d2b4acc49360212ea2d70de),
(0x28f59b9141c1e2a4be1423cb320d11100f2eb101d94a40da212a39d,0x0,0x4ad90f4671e2e2f1f5c532b8d43fd276cf5ed013c39c25b871099d),
(0x88167e7267266f2603209aa7c588beedaeca45aa4a87e5ea35bf3740cd4d,0x0,0x7b8ca4eb995d04e46c02dcdce536c3567e7b9cd5af49feecc1103782f5d1),
(0xf205f2a3202529824f7695d476ea67ff85ac153c4f4809298a89cffe42efc1caa10e7ef2bf41,0xcc21b86eb9fcc5c69c3031bddf46afd8ac7a0620bd58d3893a5f9908068bc7b09130dd77691d,0xf0251fcb783c16233e880124e7c3db6065f669eb709b5ccfef35b3502f1c961b2c980e508d8e),
(0xcb96854af332ad60df963f05f4d86403a23297a97146d36d,0x0,0x0),
(0x241177af59fe654ab22cfe2c5e986962ea8e5b347bf82ea125fb5f,0x2329d83f227340a7f1a88e0bf4959744fa38832f0380386038b496,0x1a6b97145602628a1ba6ac32be9ff69adbe0eade8dc18c9ad9d654),
(0x32ef7c08509a8c75fbd1beb564314aa040a22c4912f37e7b5addc90691fb922edee6e5,0x5a56a8fe45d77431570b160bea0912b1f3c181c1624f63a14d49bc24c6b6f4a2db1d5,0x5819e1239cb7059533aeef49bc21405c4916f02e6101208dde271888df24020f64b89),
(0xf206d3ab7f9f361e43943ed392524207ecbe104f26847ddfdbbcfe8021418747bfa83a0307c1,0xca0a74402c460b45e9803abddb02f891ede27f8482cca677185f93ed28747bf4e4b40d8ffa05,0x8d4613d3085b7176db4679f1968f7a3c196ad53870b3d4b1a7f6bb46b1f5484fbd83fb316c33),
(0xd682072175d008a37e574ef65884f510c499a032ff06ffcc7,0x0,0x0),
(0x9683817b9cb7e03bece38e3fd3ed68267197bee4c25cd44972dcf75,0x0,0x91341eb9309ecfa1effdb04e13872edcdbb617be9b5ccf6cfc9b63c),
(0x46f22711707f09ac0f456d70b54ed598319784cb525ccf7e0d3793fd7374173,0x0,0x2b593f8a92e36319f04a66a995ece900c9bb4014403baf46df5c7ec843baea8),
(0x7a82cea47d0014e4b2f192cdf33be9da3063e86798a0613dc15493a9f347c3df3c8eb,0x0,0x128a53fe5ed64e0d984893f0f63d372060e08eb53be54c917e0659ca40cb069984e3b),
(0xf20468eae5817d70c73b1c2ca7094047ac56ea483375198a37bcc9e91026f979a362c5624641,0x0,0x7301d59a1783a7fb1640dcc9a9bd89f82b00fdd63d5a9f89e8c9b833ab2f93f50b04d2649cc3),
(0x20f722d1fddae0480284eab2df7ee0747101672e3d33,0x0,0x0),
(0x72969d1e697e082edf42107fce5b8f1a8678df121e1fba23c28b44e0bdcaabf,0x0,0x222d9a3e0423474980f0e5b794e0a9708b100962702b0121ba5f2fc02efae9),
(0x129ec1d26b4f34c8e1c6f7b8d5c8aa768cab6539d39cc4b7215f84e2077c838eb3a7debb5,0x0,0x45b6ffd6b3f6ead47215939ae3ff1e6b5ee0a3925ef4ee17baa66defcc3c37cbce6dced2),
(0xf20fd7af7305ae33771a9462db30a80524b4254cf4e8b906dbea2671cf8fcfba0eea48d51381,0x10fc9438067b5a93a69a89257b2943f9b0c2494d555ea80cc7d3af8c9a7216afd04d4b08161a,0x98b39d4d158891d380eff4e37e723d4ebbb52a6572143924e8a1e0ab991a41b233ad95b5019),
(0x16eb2a7e397c3199905f274f0467a7f343aa571fbe1,0x0,0x0),
(0xb1e0df4e7be5254ca3ef137b6d401094b8582c69d63626aa272e3f1183d,0x47d9026ea57d8569a05f8b18bf25976fc72b2e02036c8cc111d9c391107,0x4302d007c627684cfbd2242a0bfc054efb2bbfef3bdef9ccb10a9c3f41e),
(0x6f2c8b910d6f374fe6756c2d24480a64e1bde0a1d1bf269f66aaecdb047d,0x523b0289c5d7383c6b18b79e7b3223e24bb310b01c367c8c293dff9fcfe2,0x6aaf513f8f38e1309bcadbf02c8cb653f945310577cfbc7e8c0114c66b14),
(0xf21083eb55bc73783bca55c3ebb73970df5644b2541201ccdd93361b86f067be494fec257741,0x3841e2e84cad32d5e10586c9f211802e35c67fccdbf4a121946470e575195efc752978ccf2d5,0x84362fcfcb04d8158f4fe9d5f5692c7c366585e9a8cc09a305620fc160ffcc6f7a3c9174786d),
(0x21846afccb0682c428d89fc075979ceca27de4609388f76c717,0x0,0x0),
(0x3f67e04243dc5f0046d5d20c17024df7c0acf3b5a82ea4cae3a0eb5873b,0x2a1566675c54e46af762f5244bb948440b543f4c37019d40579abdab449,0x15b50c0d01c65924718f990f8f6c44a604a27ffea8b1623412ff25930e8),
(0xf21b86e2d5e431b0c19326710951879bef720a8298b0b5d3bc7a5cc2e9a16f41c47c80efc341,0x3a91fcec997af37f5a1bd4b81274c703c174fa50481aba65f41017306f7ac25e07ceb26fbf2,0xe12934a93959edf0d5927697931f1fa66dc407fd8f13642e6028248b8ce6aeaaad8ba2e9f417),
(0x60633dc9332cde4fbce72f3d5ba151b1fc62f9f26d4d02cd,0x0,0x0),
(0xd3397a1c233038fe21cf375dd09b051c84da5208e7b271e7cbe6c3251,0x0,0x32bb470e5c2b6f94006476d064ca0f86a62b4455addf4b16597bbdba7),
(0x167d36a6afb6d94e2b08d0bd8c06f770883643889c7838665abf9e40b4483644b71fd71,0xdf57964db138f35f1c338d2ad69ab79e62f4473f9529157cb28bedf1955faf781590f,0xabe00b024c09efc7aaf930531f6caebeb8da6e3c5c4cd23f7800a1fb4949a54b4b1e84),
(0xf221a547730215119129342efb0d64971466608888f6a4894b2ea26f41062f136f6d7207afc1,0xd24814b9aac67008fd94fc72c2f51ac0fc9fc9b36f1ce448015464e61e9c11f28426b9d8eb67,0xc5abd41550a0f6d5ef88fdfa27c836f0e2d51deb82d3732bacd310b76eb1801a220fae350b69),
(0x1945d78a63ba7f3f7cc0db769392a09af26498899afc1c1b45,0x0,0x0),
(0xc139f16529a4f0683f19c65e8ad9b03a2a3a5933edd7f71f1eec00f,0x0,0x1139cb3b2d8e021f644553a690b1b5b3dfb22916c3d6317a1f82e79),
(0x2e0ace851aec4d48d70924448715ac520ccd3bce6509c7340cd61a31d,0x0,0xea85735aa4c6814f8c1f3ab09c6059de15debcb961c93aea8f60217b),
(0xf22282470473f0ce4793f01acf2fc1c9e786ce2544c59fb8f2a72ed259d828b4f7f612759401,0x9b4b5a81c5a387f1ff171ce51995095f7721513104a3eddb7f1ce544cb5e72e6738e1f47a5b8,0x31c9f0b64cf935eec5769d43a94ac0c2aa3c4c99ff0eaad0be1bad83b8c91a8fb50b39e6dc5e),
(0x35f47c7586bb7296ba8183b71788fb3def7cc662ea852d25,0x0,0x0),
(0x166d5bbbe3951ac1f4b7a24ee41ab01f348664a68ba9256285f432f1f4fbd49,0x3d73305eca932b631a567df1150fcbbac816bdb02aef987e2817ad375352a2,0x102ba88c2560bb5b0107c07a9d2911f707990cb64e02f288000275da519e2a2),
(0xf2253566446aff262b06083ce36059a493a7a80181710d65b7199e4c1aeb72246b2b7371d941,0x367f744007ca4958be91a8e719c8af938804c50c1e21d15bb4fa20024147129f2cc9f841df60,0x43701980492c38cbbf51a95d3cd278c4f19290d72a8ce4aaf768d3bbb8fe21e46124b5a331b),
(0x1374d04a715926f5f75671eee299bca4d53fc9294cd602f,0x0,0x0),
(0x33fcdc51ddc67753fd108e3756b39a66dca0cfd41f8fec2448b846179e994599,0x0,0x27baf820866f0f5101deddf895956c5adba8533985bab288d08096d6ea284aa4),
(0xf22a2db3a5346e095afcfa97ab2e866a439cdc2572582f645a786c78643ebb0539294cb978c1,0xf46474dcbde8f975967e877cb67cc6088a160f11f3f5e07aa880486911ec982e26e6f0cb8c3,0x6957dc324b47a3334ac4a860a54d87712d26aa8a18da9e94cf879559a8df4f0eaa1c4739beb3),
(0x225254d4b65f36ad82545a1634b5a655630174b7e0589,0x0,0x0),
(0x15dcb9b06b53288bc44bd1316a7aed0e93c2def38552357148005ba8d639e697a1b,0x0,0x291b93bdfd1729e77626c6854e34edf3af51cb66f42465c7764609f43dae7321d1),
(0x5a31398ef0c471a59b314865fd686139c3571b970c17419e3e5cad5ea0549d79d5fa5d,0x115c8bff933044f9dbbda98befd5361654e88fc3939d8b5daa1fed31346907f7bfe4a3,0x2c080c99248fb8478b670d3c49b00a4b435bc018d6428bc00856f021ae3c3e5a2f4115),
(0xf232f7c4ace445feea83939e8141f036116347e5b3bcefc84ea860d982ebeabca96a6cafc341,0xdbf8acf398505ac5a686e09403c7cf715f60b070c5b47d60e0746fad64a8498b68be41ca8632,0xc8975fae9dc24cddbe6360880dd25ed5c14a286b728efd1e62a3c7be385d800e53e479f557fe),
(0x148bdca93cac9b3bd43a32df9f2e97aa8ad44737e29,0x0,0x0),
(0x2df06ad16a73238d6ce0700df73b7cd43f9dd4b3d04be8932707d945c3525,0x10cc504182d78994e516a50d2490cdeab7fec22fca2a4ac812ff437de4a58,0x1930c48363b5c96da325f9e664ddea53a26e0398e6630d826d655e52da298),
(0xf2305d2cae120fc474c14605447881f30d30089248aa7813c96fe517487226cc7b5765390b01,0xa7bea1c2ce23112f2659e4a9bb644b77aa48ebcb406dc51cd4509c069d7c69784462db636432,0x82afdc827c128ac5e6d0f85c1e9904854801413e7b5b442f79fef2c2bd715799a41d0d3d33dd),
(0x3617bdd7b0d6371418a2d26947d5aa243c3e9476c2e2eae5,0x0,0x0),
(0x16dfea7b28467a192a1f8a2b12ebf533027dd67c8b2bf261a1d48881,0x0,0x10030c075173e8ab4ae6f7e9ba8480da1ca29350b5541f652ce832da),
(0x385ecbb3b814348bfb21a995f5cb6a07d1a9a0fb05d2997ab30ac3916ce6b1915266b673,0x30dfdc004dddbd54a54b39473e1eaa4ea4411c3e83099b7fdc05eda646cd861a2cf6da1,0x2efd0c764a206597d1f567455922fffbfaa6ea59a04bbe571b4dc6225cf07ff1d9e4c220),
(0xf23753483af6d1c97b14a4b05c260b9998e4dfb2d5cbb2baa12194ccc9b6979549c3e03604c1,0x9fb38477f6ecd67b34c04ec914433e78a96cde21e4ef09e4e6580bf0c4c50bb2ff056626a5fe,0x1cd14aa391497c31e7b13ebe6a79d95c9417837f9723b00349e724dc56a24572d62ac00cda02),
(0x2063262c76c266243821dc452f81ed8f87c273004373c1678e7,0x0,0x0),
(0x5b5d187d5fcf34d6a0e93e39f11b87510c6e8f3a2a169dc774a7dea5b3fe0f,0x43581d24c3d6b585f4d121585a6d35b23de604c7a63072bc566b3263bf8425,0x493f946e3b34a0b0e0adca869fde90dbafc70de6639e90f69a176e58670505),
(0xf2442da076f074f14d3383d7d31fa198a2bd5123033cefaaa15f441d6540a37bba003d2e35c1,0x690d75fd43f79d779316346124465da6a1cadcd525657a2d5e5f7df6160cd4b41e2b915d2c1e,0x6351decda9d6575631c1b999abb7490f9d2505ea98a7b0dc3a8d87f2fe6e1087a278b58eaf11),
(0x3257d7a33b950d8cd93acbb1575d951596c3b1a8b2a49ec4bbd,0x0,0x0),
(0x20c6425606268bbc2f49bf2cc18fa17da22e79ec835ca23435dd1e929,0x14a7dfe6397fb5478360464b16dc1f0747bb8d4fd616dd70f05a44f9c,0x1bfa6f9ab0ad9625631cbd6cf1778829b64bc9059aa7f64a63bfd4589),
(0x29c8c885b6ccd9cb46c545d3b9e3e29c72b846af45d8a16fa0a257cf171a8350c2b5,0x18765115d04c9ba47fc5b2a6b31057243ad2456aa48002c6d8f482dcb3452a8206a1,0x1441066c5a1b04ef8c387e2e67853720d03f7b819da30eb475469dc993dd55b9aad),
(0xf23e37970074fb8efbea72b9a601d02f5ff2d33feebf4c0d0e737d537854df73c1d6b8c4c801,0x5c2678a0b430f4ef6ce8eec1ba3d79cb51a66ca2bfbb0d856a39c05f64d9345d570b7ba2b3ca,0x8bb5f90d2ea389bf9dc1065514d756201ee6d2304f1115e3464846cc5a12f19e394845b045e2),
(0x88a3321641c925d060ee4304aad8dff63b7fdbd7484aaff929,0x0,0x0),
(0x2a2325c54bd45b5fd76b31c670dff336375aa462ab306ae16ea05cdd26fcc2f,0x0,0x73f7205cb6d2c1b463e46066f1c445c66059a86e00c09b6dbff3010ac9727c),
(0x429f750e5675f3c926b61b849202b9369a0074ed152b8995e16a25f8a844e95c820833,0x2ff9d4bfcf26a34de9f2fad243c5b6014324582658c258c6ca270f94ea2c01ee3a2fcc,0x1e4f5dc63835a042c450a3925d898c78100f1cf49ec7bbbddfd8fe07bb05e1e7ecab41),
(0xf2425e8a39ab0148d347acb6ac9821d0bfba68ba870f0458fbc41440560a9b2c59c3d35a3281,0xdf573612b8300addb02858083249d483b08620cb13853b5f6b568b1c7accd4f7a7a44596174f,0x602c6dabf54f55e6949ec029116287412d0a6d794404af605c18d4704f4925d4f10d2b62dd78),
(0x5f4322d4fbc375f90cd1a9a9ca27953ecf3bc24e40b7c3c153,0x0,0x0),
(0x54d7cb05b03a1511cf6abb1b390298afae849ac02c200acbd463,0x0,0x3985c0087d9a57d28287670e27b5d23bd90ed77a5926c1943dbb),
(0x306a3ee052c7cace3f664e0bd0e55c8ab21f063543b3bf17810c090dfc991327e5b17,0x0,0x1e1fa52c5b70ece4fbbe38194a33e9ff5a7482c4e0e1deb07b96b5cdb3850441573de),
(0xf244bd3c4826659b84efd07e5324b00f606a1c3a33c3e3c22a2ab1d2797c583c67be42766401,0x7049f7e4a09ba6c16f96cd0d51aebb081faa7774ee731d610f62f0e8a7375a33b0774279043c,0x7ef7d8c3ebd66cb7497b967a0abeef132f224359d7f5170dbcbf1cc0d903bb3714d944a9d993),
(0x32f229b39ffe25b8141a1d7e6c1dab3a4268f58bc7c1aecb4d5,0x0,0x0),
(0x666d796360ead8a7eff58ab0d65fafb41f7251c8dcbc0a45a14483e8c3c4a1,0x0,0x55541dda7f99ef7b1c2578836fdc4b9966c23139626bb0ea0985baf32f5ded),
(0x4e8bd326054217444832faeabb64406c9b5464ff9ca42b2762fda444412a91305,0x0,0x188bf6c729e154aa55da2cd2e9bbca8188b067d37228e09041ebb688c6bd74e26),
(0xf24bf87e797597b2c97cef47d01b8ad7a15f851b3d0ebf623bf0318b132953a1e46a06c5ac01,0x0,0xe57dd3761feb2a017d2f15f0d942fcb5f39851451a54f6fe6fc75e7f61db440724b3770904cd),
(0xc2b4204e48f6b9e8aad128af42ad7b2667bd299d5e8b9224d,0x0,0x0),
(0x1bb68dda6c9ab2fc8939c14e8fd0b6a705e7ebf8501a3d4b1740ca77ff8e25,0xc2ef53c6ec3046065578642ebdd5412b2ba991c1a2c7e1e05fd6f38ac4892,0x147fbe697f880fff43f8b9229db8265c887c3440df8d873d535e111c50fcd7),
(0x288f3233cb2933f313a9121d4c8650d9974ebbdd6a941813760a875efa9fb95afc582c5,0x99a4ace6e93ba3b514156af642884dddd8bcf4859704140cefe69a7ec209d2e1b81d42,0x10eba62bfad75e67c2167bc2f58f443f93ae28510341ea819d9e8703e8dd420433d2633),
(0xf2563e7bbae2664fd05a212ed1c865bfc9018ed2b09365c6d48e307cd7cd06b1687fe9bdd601,0x5e4fb83ffb4f4525b97358627a46153ecd74b801133a0fc0ec86abbaca84c8ac9a5ed6ea25e5,0x8d4dd446f7e2713d7bd7288ec3e4a370cc09d630fdeeba05855e5f82572695d9d6d5392355cb),
(0x1cc22a41ce9c22117dba7158a18e3e0fb192d54a8bd58e8bb21,0x0,0x0),
(0x60cf7c3812044ebbed441928566d5d884d7f015f873f674854b253f9,0x2ea0ceaa81e05f4dd0062063e3ff46c7bceada935dc7fca995eac786,0x5af521395f603d96f49446af9ceff3da0320f1de79f24b5381f4d608),
(0x1db525fc534d30bbdadbbb7ff05391b036ca43751166d5cc2e1d4b643193f5ba8ed,0x188e96c93c904821f9b273f9ba9f1794d9ff726448d428a3b9bace21f41e698f78b,0xb7fd3f369e4a3cf51e728317a50e8aeb3d0e1ef6591cf28274c2021a5505760f1b),
(0xf256bf8c370a09839351a2049fd6d4843a3c683c4f28e12da0575459317b5f2ed63186e6dec1,0xa7a2d8371f84afa1f607f229fbb1ad06242cfde4c5f612a6ac8c0ea33783569b2ed4e2940721,0x746ec4c986e10522882b23fd5ce54f067abfb1d7938ef8f6fd42e7c60d35b2e45f5cb740736e),
(0x199950f2453cd0c2a85290df5fbd890d31c7984d775171c9,0x0,0x0),
(0xf5b4bb0fddb6f7d5f4c8b71889a048739ee9faf2dbdd547b4cd96e9e9caf,0x0,0xb40f83d41a7c0faf44330747514b4f0f804d5fd821b27d50b8093b358099),
(0x17ef4af8dba902c467884d55f3e80d0db67a13cde1d026e362b4cf9862423db,0x0,0x14b0856e5a0f97375963a7c274588d87b4b4b5cda6146174d0c01b31f078a35),
(0xf2585192cd5f4b470a1de8f04372b566a7218b1fdd0383ff085cd3271d2f82e6d8d839a2ee81,0x0,0x32656e3fd4d893ad362a33e3704ed108a798a5a525cb31a3436c748bd76f8416f8da6bf4fe25),
(0x4b75b96fee31a9dcce0e45ec8241d58ae25af30ac63e535,0x0,0x0),
(0xb4091d32da9d60afe8bcebb5425d2d0b85c416dd86ea04213f82c79,0x5c7d76fc9b5b3d9dcd57bcbb4d57970e42c4c27401c1a3cac2b2b96,0x88999b276cb712da4b938009ce2678cc4a96995a039dfff8467b741),
(0xd5e4f7c5739229997b9a3a9318de2da713181db9e2e25880cb163f73ba61b26d,0x4910c17a155c735b4e34db1cc1df614260743c5607fb88c94473556d432a8051,0x28412c10df59b7d282688732eef7e1fce46110af17f8b0550478f6c5bd006dc4),
(0xf25f73066f9f3b2ad1a5fa223ae23e52216d05495ee26a4177b3511b9caaa8209464139daa41,0x49e544853beb4674c952af8cfd440abb82f700810366f88eeab2c15155962f834f03329ffdc5,0xbb32b6b83100dead17285aee79f9e5f63ff3687f388127e2f9ed87f0a3e7c2cf66299c41f206),
(0xcf657a662456d68fb8c6a92c42e7fb8a8e3708271b9,0x0,0x0),
(0x2843ddc056546536757c1fc415a5824aa751c014c413e1bf2ff1caaa663f67,0x24685981ff53b51ffc2390e9419b819fd89b4008594725e7ab7de4cfcd90c4,0x15908b8f837296b1a2911f896775c531d2ca892105473695aee672ef03f35),
(0xdd4c9288ac4a594dd21f8c82051e5c5a89ab63aa11d1446afb35bac328fb178ee85d0b29,0x30877de294f02f6278cc140b3a2f4f8906c6e64eed14b23285e7721766826e121a425df7,0x2e40b099becf2c8c5d8064729996a551195df5ee24508211d41d2148a2d1a4359000e6c7),
(0xf262322eb9d49eb800389601186334df19f13a9302e4581ab19b55fddb4464f882be699b1a01,0x695e2c4761f63822943c4ef1fa60f48f68ca0485b62249c68e461ac0ff4b706b22481e409e5b,0x1525a7bd4772c29acc06b384923335f57c46e5433d39e8232c16cbf2173056f8477c1139af25),
(0x21ada85e8b0ab634232c92a4e87b05ac23935184468a8f,0x0,0x0),
(0x95f0073a89db68b6b115a249aab5151a7dc1512b3a8d36f0dbe0d01,0x0,0x1041c15c6b373769d032c4fc105e48e65c2ea3cfd8c13a8e8161949),
(0x2898e28a33549cce3fbcbfa0d7d22c4aeb00fe2221919411a3781fff0105fbe8d31,0x210e49c7086d598ae29e1902626a4716d7032e4a14e06dd96c505cd229c9e7a7641,0x9b27217c73e1924f7c6d398895b91f72d72aa4fa9b4647c9dc90cc4ef92a4ab290),
(0xf267b91f969c2a08980f71826a08bee2d0a76a9304945674c0aea54fc49c35096ff0d243f041,0xd2330c218d59f5005440d9cb447a32dc6b982e133937d2d18625a61f9bbc2269d9d81458a938,0x4a0af77dcad6d7d66b616438d50db74456374f563a7e5eebc9313aa8324089877f80c873d8bc),
(0x87a2e70e9554a249e4679373118535b4440f9db541eb,0x0,0x0),
(0xc3ac81714f43ba3c2b58c1554ae5d1e828900a3cc3476f282aee1393,0x0,0x2064383c0bca1f3fc464beff74c10b9901fa03033d3c2be7ad4b42da),
(0x2ef5bfada2a77d0cce507df8e769dc65b8caeef2b6d9139694a9b53e75a050d,0x0,0x10af5de7333b2153ca96e418a6b6a21633a5e3bd25940b09ed287536e43539c),
(0x47803f78e791cddbc54b190a0093542a258618d0bf26815684d9af5588b1907fbbef,0x0,0x31b093aa7207c7361b147d786cf5f559ae5c7b48c51ade89cfaa1e8e57fd063ffab9),
(0xf26ff7547f6ebd0655bbeda9a5ea326e93c9bc27a869d8c0be727a1ddd02b45edd6701aa9741,0x0,0x49ed663ff76979924f351dbdc2ccb935ef8688d55d9bd8c3ce9599cdce2b9f99247d77e4a813),
(0x381f0b6b2fac15fa8f4628a140da052a1d3bca3b2a5e3e35,0x0,0x0),
(0xfba3df1972503c10001992a3eda8319bd29208d288a4e3fc2225afd81c9,0x0,0xcf4f5e3a6e592a9384ea6c07358ed4052d4883774b1d1349f2189c60fbe),
(0xb3a33b836a5ac6e06c12416e85e7d17ede79158528889d51fa208442d4f9eb,0x4d64263d7c8222e24b785918e426abdb5a20aaa8742398adf30acd233880cf,0x7ad0d645c6eaca37ce237037f2b62899e1609c07fa011db3f5d8687a9afdf0),
(0xf26fd103e9efcabcc70266e3e87b96762ad3c20c828a83abd27856eefd1f1b5374aeb8d3c4c1,0x0,0xace2dfd51074366a5bda6ff5a845eb64f813b20b92f34eb72aa7535ebe608c084f4e7d626fae),
(0x881d1d1ac006c4b4867b33027bfb32a54986e7e0d03cc1e0d,0x0,0x0),
(0x1977a2800f49c431dee1710d48e75de90644e56947c384a35f6d1,0xe1d7ee5943de215bbb0a88935e26ef556d30e6e9df6e6f25e946,0xf892bc55e5f721944488c9cb07869c49011bb936b121ecba19ce),
(0x17f7bf48733351229ba4ec8e4bc705f7a9f1ee367646a089ffb59fb683,0x313e4b60d827aec1ca6c602c2827d1a1c5b521dc60ed5895f6d6b10b2,0x127ff413c35de8fba953837b939096b3513f3edd6d9a8e61c3d2eaccb9),
(0x900c434470010e74025992ac61a487504883f41dbe337783e0e15b274e4bc87f3,0x0,0x359eaec27df9513f6e63b98785905f0a9e35cf8e44290c8c5cce97698c7f27826),
(0xf2854ea05d31d576640371b0c0cc9d635eba8b427329ae64620d7ca2c54f412c3ec866ae22c1,0xa136eadb46f6adf6d721f96a3a143dad896406a07f8960b81325a433fac343b0ff80a92e0eea,0x41b1ab7aee666abe91d1c31429752e9ba46e45ae370f3ce28e125a8e3c965dd211b4f3523aac),
(0x13627e2427e3cf7e3474a8bd92202bc1f8d7a9b7274305,0x0,0x0),
(0x3ed62f90d43c3de5397fa77d42f0099057a19b187d178632ff1395,0x1b422fc00d6878ab48891f86e418f783c088314a6c30ee7785738,0x25c9da186062faec4c0fbe20799966b4ba7edfe586d082d562f1ad),
(0x14d61bf77248a4083aacc98f193a5c0742327e3129c8dcbeceec1e4e5e36c02ad,0x130d1c7279bbd6adb7f46ded1b10d471961dd2b6d83ff95c8076a29599dabc32b,0x10feeb3ab68ba93d13fa5ae6fd0ed9d0bcdc4b4bb35965d4089c97ee5efc2c1df),
(0xf27a074ca412e224ea36f2257b438ccef7da4b74e92b9875f64aef0dde23b8d3bc50b321ca01,0xa76e0ef5cc3e4d5a89c582c21249718ce9addad6f590288f73f484122e0aadc148f459abf507,0x176ad3af7ed00a2d55c249794bcc82e3354b5d77030c6869971bd48dd591b4fc1cb4b680e906),
(0x347ec9b227b6a54777064d28a7b0ed9be9457da6fbf132452b,0x0,0x0),
(0xebca7a926a3d572cd0ac89cc9f1c56c75563fcbad819255212f3984f9,0x0,0xa4c173c87c63ed19b52b79862f8d621fbe04aa9b96a5419fd4442a4bb),
(0xf292de912cd7ec723b77ce137afdacf7bc97241ea5e0ee87298c6415b24c5636bbc869b9,0x9b2dd934ed0008ba7fd9091427bfdf0aa7693d7cf35178fb8a7fb003f8b0147d8a24a902,0x4fd30ecb7a15cf5b747efa23fe8268223c5b6d74dcf1d4fbf4b66790cc999a8161f7a590),
(0xf292de912cd7ec723b77ce137afdacf7bc97257a7991f960c855a0ab46c9c01e7528ddf0d601,0x68ee56910639fd868e120e4a9cd660441217adb16f79040109c3699f147b54f5431aab5b295f,0x59d9fa454fcf180800cb8d3bc8cd578959f9dfa0b39c1974588c6dd9d4776fb9f49f1d67d5a3),
(0x5461d1bcff82c0ca44a2085e32081f75eb2509853,0x0,0x0),
(0x66d895949522c30537635333ee174006823878a96af3e47220c9,0x264014f343536b6c84f24e3d7d600fa9fd202220c268eb9c60d6,0x5d5c526fe12066848959c90cb4b73b5319dcfd64cda74155235f),
(0x22de73ec7bbd6ba8cb459913d2ab9408cc7ab3d5ada60507f1dec268242e73299,0x0,0x21895c0aaa6c00bdaf2858a7d8a56bd1a536a5eed30a59c1b7270538b8bbd6bb),
(0xf288a0a4860d194688ecd2fedc9e97e4cc509f3750f7ba66023fa5e117e5c2a8f8ab61215f81,0x35964f7df63394c0aadf6ee14251a0dc9ae76bac8be79ac65051c71899430c057142bbde5e24,0xc93b46073fde37003cd2839581fe1a27860101f5db5cff4d949c3a65d324112daa877bcae298),
(0x2d91d74008fc3a7eb0b4bfc36b88ed386a852c7dcea0e748801,0x0,0x0),
(0xc866ab208149a3338c394c4c85e37acc6e179c8557548f4ba86b0adfe489de1,0x4bdd96627386cc7e8ffb84ef7596ba1082b9fca479a472004202bdd370341b6,0x3857a90289a4c95f1d5817dc2e47f96db66cb5d24241e69ee1f89ea06f18e24),
(0xf28da6427523c560c72e98a6502aaa2f1f9519d9ba7b9eb7b765b408e1f0a6f2eab1a57d8c01,0x837028f712c008588b9299b16b00a9caad5f8931572244e1bd925e0cdc7cc959d34e24836a5a,0x3b1ab44ddaa8ac0c94e922d4a089e1e27d6eb032f8abcc2bfc2c7795d233dc3ca295ac68c977),
(0x1acc7f10b7dc351f67c35223cb290b1d2a1fcf16ed94cef9e2b,0x0,0x0),
(0x126f34f693a8afb03943a20984384d3b82a24d88bd057f6a477217d796857f4f,0x0,0xec00468c62c65c55e7df1b3186f417e1cb1647cfa45871be01ab87b5ff6fbb),
(0x6d4b5b3068c702af14c233ad0bf03137a30e16663f7daa93cb388d407222ea2c7c83514f5,0x0,0x4b2b0e95c00a5f4b086bf023de390f08b98bd4595cc7016406527848e6a0a5b23391ddd11),
(0xf293b074818d3344f6e2c711a2ef2a3cac35d386489539b2b339e53edb8fa06a6a06052d7f41,0x358e7d7aefa0d603ad6a62f2a8552d9c3e4cb04ca8a6ab64655428bb051b57c50bebb15a9d64,0x9f3e69754107a8fda332b2f7ae26806a1f26c2b34e339b1939108c20a6857665c6ff49d3e127),
(0x1070c5f38277cac522c3aa8c8cf60d8a8390641c0bb3601ec5,0x0,0x0),
(0x47604182030ce5bbad7e89b0f180110a49707bd515eb68969957dad8f84e357db,0x0,0x2928d9969b1e8871852ea5e357c4e215f5ff0c8285b97960fec1253f40fe2eaa0),
(0xf2932f8b1c016c65016c80e885c862cd321a2e1d3efbff96d18dea53cd3fe5b744a4d1fe3b81,0x0,0xd44ff4fe07f6bd99ed254bf1e05b3fc2c9f74fc7b8428dfd92eaffdb678ff167334f9b3d1fee),
(0x1fa095cd772dcf7ff0c35f20ac6074560a7c950e12709ccd,0x0,0x0),
(0x18a8aeb2a32b2bba092249d7a547ad5793d827c4776bb2f00e01a9,0x0,0xb1032dfb58e4e4d4729c39fa9550ee355f92f1e378a7c9581b546),
(0xf2995f6e02cbad6912051a3a168200c0be4ae3e4a0e29ff635e389aeea53800109749f60c1c1,0xcd7f89931930a2a2923d20e7ea2cf4077f2221bcdce2d41f2fa65dc9017bdcc258cc20228f,0xa3f90edacd2c49e9e8f5548ddd4a55aef8047262acaa6ed0af220fb9e237f80bfdce1c3645a2),
(0x96f99742d8266d708ecda26a1fa36a14af4b6f3864077a7a4b,0x0,0x0),
(0x447437a21bcfa654439cc185b17d37a6aa244e67f9ecea02fa822a37ef,0x0,0x2b6cac6b619307e48478a4e9845393e4bf6afd918d31da52e45d185a99),
(0x6a160b679e11a1c87e782278ecbc0a1d8915abe83422d2b2d3c83be4a43c97,0x1b51c397bd8837e6b7c67de639690568b5e948b754a9ca11ec0c65851cdac8,0x21bde9d08862088bbbb240582b7bf56b932534b0d3129d8c26a2e628609a8b),
(0xf2a10de9f594772ef95e7fa5a1d677d08f2e749c883b2a48ebd135305537757c35b18973c881,0x1f02429b8b3ee3f9a6524ecdfd219977d071914cb7b62221817a4c1190180663cc04eda55936,0xb938f3a166f69517868ff7757047af33bf2f3c440ba5f302f33d093a15d1fc624bf39d76b434),
(0x11e0828ec58f4eb7f8d90cb4956e58f9a5ab8a4750ca8f,0x0,0x0),
(0x4345321c38b039e28fb16fe39c687abbf8abaabee7c53c9aec21,0x0,0x41982301cd296aa3ea7aa8a03a362f8307b4e3f42c9d6befcd88),
(0x2d0b70abd33c6e775e4a15081d511a497e9cb4f66c37c7717d4f1cb6e7,0x1e516c1366dc64de83ee7118a117f936308ef1616ea729e77c7d67f316,0x2520c52c950d39418c6eea2f8d6ec717a124f99294af2e103b66c436cf),
(0x8abe8760f17400b72812ec70aac1d85aa63c48fdec19288249e68481b228f85e5eb227,0x0,0x512d174a583ec2dd111574fec7d2fca8dd51518be609832a01af7b3f74a0d10407dfc5),
(0xf29da53299897ab4b30e01d8dc3a7ca33819d6bb47be824369152dae10a2daaf9df673021981,0x0,0xd73dc4e802736932e82b6cbe73f423ac1293aa72f18446b0797ac6a935374960489fa69c41a1),
(0x1eedfcdd415d11154541958529c2951156f3667,0x0,0x0),
(0x1d70dc2d25ef93dd2812456a2ccd8b39df465dea8eeae5418a055,0x0,0x78b00470031fec60caca762c9f43d336de8c643f155856463233),
(0x2180b696cad2a972c825c840c899522f56009cc3a0d24e8db4da0aec03,0x1443bf2ad530a7e39332fdc6ebc77f6e412e43bdc6bf12ee67ece20fdd,0x1935dc1b58756db45898df6c13e9c3cb25a057055dbd43c79a4565873a),
(0xf29f23c64d2e65c7fc2655a4dd40fccb41b1e7c6ce5c08a531a1c86294aa168953a57d4e2dc1,0xcb080e786b8c0d0ea5a10be305da62ff89c32489b44307b7c447aeb0551509ab29a3d90e73d8,0x2808d6bdbfb9f7472ac69633e4564a0db8aabd29d6b905279e98ab44fb3638b2a7d805ee8a74),
(0x2c6d8636237e54b4ef49889b8a40f1ca88a9a7dfcd7389fec5,0x0,0x0),
(0xa1c9a07670b33872887aaf703c9ace282ba1cbeb1e5e954195d2065acd,0x319ea22041481135981e975e21ad48a8a5bff01769eec31940a25a0725,0x17ec17030307b59cd282743c37d9277e0941aff35d3afd171ea4ae0107),
(0x1c86100fa78d6bd760c7a838dc4f6a84a6a174bdf001d04720e5aaf0dce89a9cc14773,0x19f85b2c4bddb2a9a066fdbefeded838d5fb1d3c5f180281c3052809ca13f08597bc38,0x61995eb5f73f74f77411cd4ab2bdaaea3947d385dc64a9f0ba865dfcb2a9941c9bd8c),
(0xf2a97ae2788d8cd2e85d13ffad0d556a917634f889f458dc672bc6ca75340b8ad59952f20cc1,0x2e10f4d40f0cda43baa34a6f7ca8da099a553a9ba71a158ae48aabda634fc3ede73ddfc2369a,0xb3134409556b9533d4289fcb80b5bbf615084cd253e9f4d7c2f2ad42da85705a018422279b04),
(0x482fd995fd03a3d4cc0d071e3454c42f467b6d8b820f1dc0d,0x0,0x0),
(0x2eb69e18d1d18654a2aa4e7ca4bf4cd3d3fc7265757c2b180c7db2e1d5b7,0x0,0x26037ca44db7ce68f64af0a1151a516ebec44389c20a7444cc479d0815d5),
(0x4e389b79b1ccc3a12c215fad4da1b5f5616717014cc3ee66dc4de79b798eac0365,0x0,0x3c79d55a41143a93a7b16e44278575080c79cc8bc92f9be14b3fe4e854ed8fedea),
(0xf2b078975b75c2062aed1597c8abd328b282932a86ce53b11b6e68c2fd5cb0874aff35b22241,0x18da188ec9fe5ad63605dba53629014383d4e6d0654a83996ff526c6a73b5d52cc2231e3e900,0x877e3a7a046ee359fae6708631df715ecdf9663fcac64138e4a3ab732742f8105aa1e2abed68),
(0x5d0ddcbf6dfb749c1f629f7338cbc40ce980a1bcab5f60f,0x0,0x0),
(0x3b50a34f049cb9ed39307717ac46202c0c0c656aca18a24fe515,0x0,0x1acd4757f61a8317e627adc89cf63c474603220e1a6af6ffdfab),
(0x1251326171f7e509d004416080104bccb9ddaad084e99c717f47da04713cd03,0x0,0x10762fdbf2fcaa7ccf2016a16ae4d2f4ac5bae2dfed1d309bb48eafd1a36cb3),
(0x180a921fe5955c9ce10595cea815637c672ebc3f8dcabf8a0ac37b811dc265d9,0x0,0x128090e2f14c974748c75f4cb4dbc830c58832ba808a841fba8a759d607c2005),
(0xf2b079172577fd8ab9fd65d5b45c3b9395588125ca80286bbf0cb81dd674ad0bcdfdfcf5e6c1,0x3f71aedfc7c68e99e535b0cbe578cdac1b79473d5212675f680fcc35c7e03dd4911943ecd4b3,0x2fcd4df99a53a38329ebda85887f2adc3ded1afef4ca0a087ba79a2826f76f79fd9e917253c0),
(0x35e679d7abcd960cd060ba6d334fd6ce1a8cfee6dad6832a7,0x0,0x0),
(0x738773ee1c4e2d1f0ca33cbce04e349adecf41e1be08f8607a97363,0x0,0x3684d988734b59d3c294b71e12140f3dbf9a49f6692df5e4d32cb75),
(0x3da4981529728c8997b1d55913ca6487fc1f0dbf6660bd42a2ba3e15d963f5eb6b96b,0x0,0x3ae42b6df118c55c277c289e8cb484c9d9b1a2e512b39324e5655dae7e898d468fcf8),
(0xf2af99e962491457eb5a14d21d68f2391900cedc8e23b76ea9eb8efa3a63204d8ed10e3dfe41,0x10657d9dc58c52bad2f16368d36064a8ecbc33f033a259eb0017088456eacbf507ff643b188,0x64e581fd68503d6a7ce86dd34c0a6d98056146ceff033732697db92dfe1fbbb85ae0d5b0d786),
(0x25c2ed358de13d5051c9c9e997fc15892d72d78231fa22c3,0x0,0x0),
(0x318d9808a328ebc0ded3304bfd77c2da8ee0a068c4eefba1c2e1958cdb6a10d,0x1751ebcb8bd9a4b8e6182d23e55bef022bddd8674725317d25350b25d7f66bb,0x1910e418e8ac1dc5d46416fbbdf1861c2a6a9a49f9229a704e05c01b0af39ab),
(0x5be5cc5d05502068a1ef069de5086f116f6f9b01f4710eb99e7e5368850ff17362040df9,0x315d368d668d5416cecfe5229e92b5ec6c200ec102a649e2d84efe636911d1b9da0b808a,0x1139c5ecf9188aaac1422d0ec504106a6b754df392d82b13147cce7063b8c48d87af0ad8),
(0xf2b7bbf65f1c54d8da51f315defe7a79a8b65f1349ac70e41b3e4086a90bc46c864bb4e35d81,0x0,0xab3e0cc4ef05bdee42e8fb75c9c14258ea46664c52e444a0803bb19a5bd9c02e7ec151cfbbbd),
(0x29710a73cfeafecba4ce80d0cf7b61e8c79bea5a7167,0x0,0x0),
(0x11026b4bd0f7eaaffdaaad4368962a6597ec024466c6dbe6b07cae7636d7ba8d,0x0,0x8f80b0ae71bec810e9c19c90990e19614ef04be96e69c24efd952694d4203a5),
(0xf2bb07801ee36af87d837f83e6a24615bb2f142e8ec76689a103177c72892bf13b5c9d1fa2c1,0xb38452703b5f0ce3bfc2b41dcc17537f2ce9604365c4bdb6b5a9570946e0af55422c41aacb40,0xa312504e1c149078bdf6dd52d7ab5b024f483b1afba9ed081676237357a2ee1b79e39eb3d945),
(0x30cb437de4083ee6859d0a089ab6f121760a578c4b8371199ab,0x0,0x0),
(0x6dc957db41128d86aca156935b4660052d7f57974217949318f1,0x2d4a6a8b8f36aa38c64c4bf01ab6747d4e9bedee2021799500ec,0x4d09362c44f4464a280e8f4fd7eb4ffc33dbfe1969c9cb0af69f),
(0x9c984370d0700731d53d3e6ce6cb56567af00b41ddd65e1dc7869927dc45ba41,0x5554a5a21a833a6e6233821308564033413bf05ebd3925ff3c52a755fb3f4f18,0x8b53c724ef38f7f293106c9fc768f9496cfc3cb3208a9561c59e7809bbec11d3),
(0xf2bf7893d08d6044c5a41e75dfd95b4f13795f200f9356040ec574fd622d863c4b33c4c8ed41,0x52b3182be926b17902eb2435d9cb7d2776262fcafd02d8344d95989b2b4a8b696de5efb7330a,0xcaebd9aa7aafe83725ba056aa45db97ac0c4322d9f65d622a6d3c6f517df6d1b17a3c28b2f14),
(0x3660d9be310cb892d7f92a2d9a226f04667a1fd7853c1404ef,0x0,0x0),
(0x318a5febb4d29aeade70dad79a689ce92aba3ce2102a138c66f603869,0x0,0x21ac7858df3796541acffce7a09c15e59e5d3477c8726ddf2a58cec13),
(0x949f1fc31e77d0c09b529086cf39dc97949978274014f43f831ac92e19,0x864d706b45cfd4a5e790e319c3de7fac8e83c008e1ab8b30a8dab55624,0x4cbfddf4f2c94e24583348a76650a833c762cb99ed979e4b8dd3e59d8),
(0xf2c8dcee47e549c8e562b104a579275ac585770e3bc4ec2c9e9ea0bee1c4ca8982fa7e7ef301,0xbf11cccabfa7cec973e50fe2b968d04f18462738ea0441e2250f2309aa53cbbef2f28dfa6623,0x4bb1db4707ca4881bd2d4fdf70d94912d5a91252b61bcde1dc0ea7df18a3716a1fefc4ae125),
(0x20e330e4c63ddf9207b913261a61e81f61c0857bcec5,0x0,0x0),
(0x1416a862ef59f7cb463447c4b4f34ade0f7252fc959609c2591c53835b99,0xf3542b36d1af032e436ea49cdb107fcc40689753c9b07cad1f3f41dae5b,0x2dffd14241306ec47447fc5782f48b8ba245ed86bbe265d9d30abc2de1a),
(0xf2caec5beff6acdbe6c19e1c5705b7c18e3d077c79958e3cd4a1baf05ea4d9156a19cf07f141,0xe212387ff615e7224f01b9d9d9794fc54ea2727db196a9d2f2af6f61b7580ec2a01c1ab282a6,0x16f7757ed9abab3f8e9828cabfdefea2980e66c7f2c51fe8fea74dd7e728fb0ba5cf612b74df),
(0x199b975f23df0e45271c1cce5781ba9b564e69abb7f,0x0,0x0),
(0x10a3bae50701383cd84a2beb4f54a6e61d60ce29e529f135433f,0x0,0x9d10afd8079905e0cf10cf7e0013a361c956f1ba6f6f0e28397),
(0xdce11d527f26d8c19d0083376876436277d51ccc1e4d3352c4c789a37d675,0x0,0x32b15c6c20e86a8a0b2c7990970286e23e2490cc96aab831aa6d7485e6732),
(0xf2d38d7a53f53c75aeb8f66a3690556b1da78f2a27632d7c7b05ec347a2da4408fbef331c401,0x8763dbc7dd53eb76296a4d840454b9f51f5a0686276326dd317e103a1155b1545a819c32f9b4,0x7c41b1fef8cfbf98c156f77109ef4142ed45430b3abadec10905300eec0b17d992390ec7840f),
(0x32d42b2276d7369417f7d55d29411c9211c030ec873bb,0x0,0x0),
(0x5af8faac7023ab9c871f917d078fd0689d36ad6a79bd8b9dbb0570f,0x1d77d2392e3874e0c805bd8214db9ad9fbcbfab5a1db1597cc0feb9,0x522f22d53230d7c6f6496cbdff1f66c97cc325dbbd6657e7c85ce6d),
(0x2adfa52be76d369e9d28a4d0040fea0e9deb50f009c698417a8cf74524776f3bdcaa7f,0x5d6a7fe4358fd726aff8477bd88b6d4ff061829e2f8bd01513b652ae9a4f997d67c76,0x255d45d5c904ead071704b5e50ae7ee3851a841c193d7b8b9de10325a3148882989c59),
(0xf2d96b84ff8f0e31d012080c840264b56b60b6311d4befddc874554a7f6784ec75943165dd41,0xafb1ac86d0174358e3fba27efe9a8c7863772998ec6aeeb4b353d9e61157ae06840d69892ee8,0x5fcad83b0ba70ac98e76816af206050aa93e07251c8d1ccf08635965d3865b55fa90a2194cc0),
(0x616324a1582a8d9ea29b52154c08ce3b3d37e4c1b0b7be30d9,0x0,0x0),
(0x50a98c7893b6916f191eb4c7a8220347f8c84891370aef74d96367c3acfe5,0x3c1b4df71e4c2b0c91a050abbda6c75428dacc42facc0580cd7f9d112ce82,0x3a056cdc3e90254b6b4e208bdb53169d7bfdce13495f135c5146f519d5459),
(0xf2d7ae02bf55d5d537b691a4d928c9bc9431e3012934790caee72c7cc9f7785a869fea820dc1,0x0,0xf029cc1524806c7b8a86e7e85348ea725045977c1a2c73ace923845d960529db7da52db8a26e),
(0x1ee787b6a94186aa5ff5c577d345c6887a1856470631c15c527,0x0,0x0),
(0xbf9da728ac384d47a4e169aa941e7640ad857a7aae9cb9a4e2061d1b69,0x0,0xa37bf8f7baf4a8fe9634002f61982ca497cd14a1824603fc8a4371b2fa),
(0x10b09836919e621849a05ea8f9d50004a2dd191fe1f976963d4e142a9c8bb2d210939,0x0,0x2401122a5ac5fc3cac8ce6ae49520e7e0515247ad5e1e80436a35edceafc2babb9f1),
(0xf2dd90b64e28af361fc206c39c73b3363285e68d505e92f84f2e9d1626bf83ce7b0a61c7a7c1,0x8fb5f47a477a835383cd7d4addbd3f57db9bfd6c57e20755a7954735ab8322725daf304c9112,0x4fb10e5e32fcf2b2fb8ea8c1eb7da6ef8f942d8de6c5b5360080b1a7e41326ec3ea3ba8087dc),
(0x222e6abb003c3f6ed484522530232ebb9067e9e9a786efb6d,0x0,0x0),
(0x950c8b1d02efa826144b0381b60772a7f5bf682e8210d8c5f1242e93582d,0x385d2dca1c4a792225263640cb05019ff20cf325041c6bbcd0887f4ca78d,0x2344be93a11a0605424a2895c62d72470492a288a52e70169bbbddcd58ba),
(0x3d0042ab250da156831c9eeb8953d980f21d5f018e6b1a1852d6d321145cc8292c1,0xbbdb91aa9e09edf230fde9c0fe87718862bc6c6247877157d6b46f465e22e2e689,0x39bedf92df46d5d00c56d6473361423dd48c0ad5afec7348ee2cfd2ebae144b5fc2),
(0xf2dee7234197dc0e6e68fbc471e110c7645f43585fc68a731b70f8cf5f8b0b017862ca26c241,0xdcee75ff644569c419d9739770cbd4f17ec3cdc11dac450e7b76e3619a33e987802d99d9e076,0x72d7096745dd13d834b5be1890c8244cb0c4f52aa08fa5bfea8e0effa797ffa5dfa0db782e3a),
(0x74be9216bd137997ccce9e1b8f8e2d65a77008c9366c98f,0x0,0x0),
(0x27365ffa17ad10fbb0ef1a5262588359047dd6b80fe4ffd585592249d2afbf108f,0x195982f01389a499064d5760b861ee2cc556885e12167200cc596c59304c8703c1,0x2378b35fee6336218ef225b822001ab52c8d35c69fe62289175c035b25e5ac9b0d),
(0x2bc05942289ea76cf340279c5f9ec63d38505718b1124558c90e12df40e5ae5c2cfcc3,0x5fa09535eea8b95979e0bd609e9113970289985d602cd21ecf9073081fb3bf8d0495,0x22d2f4af5653c2775908ae3dc67cf57c7a10c067494432481bf72b425b53379433324),
(0xf2e62794a18c854eee0eb04461067365114a6109ea795547e47bd5d9795cf96f2f674315b901,0xae4536d33bf9c6ea091317af4f5debe19904a3ed0f16ed5ee2dd2eb7148d9f70e62f32e5eee,0x6846e1c45b76d53586c4ac185cd2326f9722d222541fba65eae164bea0738a214c3732e63147),
(0x18c3d7d831617f078413756c2c9fbca966d51500a5b0776f,0x0,0x0),
(0x758644e908209b42f561c85553552fa1dff84cc43d01eea7f4bc88255db1d85ee3,0x17b6c6af3e64a7c762e4bb309632254421a07fc6444837060dada2e3e344e45399,0x615e13e6a39ed517e253bf9de2d6e2f208e5d123b0c4117b6cb904ee6005f6c030),
(0x1777772d0252e28c99fb538beb80250c6c814dfd1ff4fc7628e550f1a7ff3655d58c1c34e5,0x0,0xc409c7d4d8b2e8e512babd5629dc26af3c80c4538812ca6d03d26ab2a0f8e95f800141850),
(0xf2eaa7a7ea0dfd2371f39ed663cc7f829b3282aedb084d815c744956a06e80697604ddfb8a81,0x89abb83c8a8c1eb29ad7ad619c52fa5d54d3228438a72e85ec84b9df4e0cddd737ef169a3622,0xd091e406df2404cb2b53edc6ad74addd284206a01485e4d7bcf4882598d7f4dad86b2ec544ee),
(0xdc0e599b520fdbc3b2ca94a1f9b3d715713576035815d1,0x0,0x0),
(0x263c6e1f597928bd5ffbc6f8a293cac3996cd9a6ce670b97a65ce23,0x0,0x17a0750345a8c6eb899fe0024ff17a3583895d6fbd8a5e0c1428da9),
(0xf2f50f413299d69eb3193cc14ad50fa54037dc0d31198beb9f9f8adc9728a3406d1fd0f39241,0x0,0x327e0da9c946ef652b8cadd9e92ebe3154a44309d3e2b342722f361676efbc3d624b52085766),
(0x674d6cc533512aa8d226d2bc5701e1945ba095c3f7046a1,0x0,0x0),
(0x459966084831705f7f5b8ffbb44127ed660edc03c279ea533dd3db0c79,0x2e04992855ae240a9bf9db8572467a35736459ed08de08b5ab048b8491,0x19be899ab0817ca67abda8d0bf5b1d8f67249a6e3c2527026f526ceb65),
(0x47a1d4537b9f440e0571a2651821c421909d763b16328f7d285641c6364e6cb,0x8410ebee242c58b99257c3a3588593f27b426553d0f5c3cd227a4ad2ea566d,0x240b6c039687c95fbebf03f37206bb4588ff844a327862fa542a20bf36b67bd),
(0xf2f32fbce02d9078505729bd2fc1a07e563a1e40418d49973ccbad9e548e8d641cb0bf2f4181,0xedc844427647808aa676449bbb290c0fd9161aaf4443c1ec52dfe959e28b8b829bea7d1a2af6,0x9d29967070194a0ee656b640cfd7a5f7f39e9fdb7877c4914211b75ae5a4ba5fcbc16b1dbd6),
(0x12d133b2fd9cada0ae6bde74ad5ea9c2ad8344d881937d,0x0,0x0),
(0x140715f09dad696b5326af1d9549086c4c3f018f7c670f3ab80a77,0x0,0x37f85e7d0b89d153d3442d44dd31dee9014477a33704bc03cbee4),
(0xad18644f556878eb2c47100d0cd2af7f429e536cb1a10a3a43005433347d5505d,0x939a512bc48f117ece578d68bf266043dedb42f5de319984bac6d4810227d0eb3,0x47cf506f980796158b1139421c27112755cbc1e39b79905cde79b04c0d33a806c),
(0xf2f6e0f928de2149906af9579d95b76e1780f0c264c3392849f47ee8874d9690a7c2f8719941,0xe5239abda02750dcaaf49028fcb8a7f104f401334ebaf79a50d6d9658290f452f24878f55a17,0xbf4488405a1fddb32f331a7dac044fb75ebf3299c465a23f5c2b6d86588c8507fce315511c73),
(0x6d745cd7e89bbd8272b84d7a0c2b0e56fac32d8a85,0x0,0x0),
(0xa3f8d72716e93a931f2017a160d9f4d726d2fc665321b0836f9,0x796990d4137c1d1b482ff90ad421c04d191c719906b4e2457b5,0x803fe5fcecf2e920c7aaea99581991a5b941154efe3b7f51624),
(0xfe57e02385ab0644652a90ffb10ca55aa1d4eacc6d69d69ab0af2c26d8e1,0x0,0xbe30d4cc8e442f5b9f1a2d8bb13357dec8ca85725a5711c4386514449bc9),
(0xf2fea412b9436198814cea8e2d538503d5613cb08b18554b929e29ed061976317d4f12e6dfc1,0x6980e8798c01286c28fe4e192c40e2c849c94238abd7841a38334b09ae0f2e57acb19fd1cca7,0x653b7866497d8bc1752498ad60f6afc005757a7ed49a7b5cacfbcf715a996c9c827c6e773240),
(0xbb540798eb1f19c0b0a8988bfd7430bf0596f7ea2e97a2cf,0x0,0x0),
(0xb31d9ae9850e0946961383bbf7d319b7d6a84363dccb7d5999201f93c2c5,0x0,0x5597a423d5bac54afcd15e5bce614bc1440de2cfb630b8b021e87abc69f3),
(0x5e772ad4fac2cc859cfa685c426111c0910efd8d5572aeac45ad923352af3c66f7a9,0x0,0x1a4834141a18d40aac7911b0be0e1852b1d644790af98479cdf5a2119306bd8647b6),
(0xf306db012ed8bccee43648b71c63433237633b0fcb0ddba58fd3b1e3323a6f3fc0d0a12aa301,0xc44305264b09b3037523a5771d4b3c0ed703301cd5b5402b0a15e0b9fb4ef0a4a2b9a431ef97,0x49e554b1659685c1fb92255a7e9d30e3e7af42594a1d95df4226be7b18d735dea83ecb134924),
(0x6b3e81fb1b1c3d9980b38a0a03c8776866ec4551cfc6e8e10f,0x0,0x0),
(0x2b92b66e5fd7c9c24885006f5b4d5044460754084afd4241ee29d3bac355839,0x0,0xd140de0ed42ad431ef5639460e95880701da2709ca9473e6f6e8c66626c9eb),
(0x1166ef5c659e63832d4c4c67892cb8bcaa573939ce708067d7f26693566f5b9b4d79007,0x0,0x524053ab8900f70ae6fd45435406dbf60fe4cc2b7b37a73c39770ab113a3b19115a09e),
(0xf30b51e602b3ddc2877492c0ee5ec42c630819b5a71a10fb5bf5dbd46968106da4405b017581,0x0,0x9ed62fb4fc5099eaa5175f3cf1decf7ff3698121d4b5e475de85b0fcc1fbb54dc62b015a422d),
(0x2327e3328b1286264db3fb86a29eefc53698c7b604e2f1f4f,0x0,0x0),
(0x2f4c0d72136891a11fa94c3c13adaf16c6532486fd4b39ff27e89d,0x0,0x2e29866b498bf69d64d34b088a8c3ddb8fe5f666ed50860524e55),
(0x4b90817b410210aa6b957acbfb6fa61539f18044a575725108415761,0x0,0x8859c230b0e2bd590c8ae8a4cfef0d0829099068914d24a6fa9dc7e),
(0xf30e947c5917142c663bd6c7d5f76b028d051aaa7e7c6fb6e2296c7b2e6f56eb18d1e1552101,0xc4c13b54455b10a16a9230f88745124b000943ad207716d898f1ab6e068d6c753b57f4ef9e26,0x53a41bdbb6d975332ea123ff510dcc27c2a6f1e30e181e30ac5d9fca3e522e9f0060457fcc0a),
(0x4d960d1b0b5152af6028186fd8fb3ad2dadc5f39e5,0x0,0x0),
(0x79a90d959d3b89163861a7000dfbc209555ca91a96b53ffa6ab8f79,0x27678602135b717d3f64f2899763377a00ace6334b8be430243182d,0x480cafe7aee796ad312510e61ee666932f264a12c958842a1ab35ae),
(0x6ffa3920d4d7ec0d13a4e1556cdec9ba947b3ba83d1b896c745d5c3e81,0x318e7afe4ddd3de94674016f7d06fc91646757f0217a63ca7c8737772,0x29c5be79eceff82bba810b86a6513eecdea780a8bf1224374dcaf3ec1),
(0xf313470eca0abfefcd72c219cd4316f449c1f734de6a497d4b973a4f4c255991c2ec96596f41,0xce61df5f7a0e4fb370c4e922eb033457bc4516199b4bf1346438a81a0deaad221b827ba17368,0x8689ea6354f65241bf85b318511e684dd23efcfd349633a9de4f0c2d71a96dfe1a7917fdd1dd),
(0xc77dec7c0b3ec15e882a7cd46251a0a3a8751a6ee495e58dfd,0x0,0x0),
(0xd41cfb76539b15e5fcde914fe956a83fc92ebb314f997a9ad4e13472963f1f,0x0,0x2e82d1896a55e14378e06863de19a77706f06664c7642c56bfa5795ebb20a7),
(0xf319c43aa3747be11606b7af9a31d4dd24c3dfab3efa63918c959dc2e87529b71016294fa581,0x0,0x416ccf5fb9190956ff5bc4b14611ef180e6e53246cdafeb4cc6afd788b41ef5b0bdf3e9bc1b1),
(0x16ea983699ac99ca62bea54fa8f013e6a63640aa73ef,0x0,0x0),
(0xc5b79dc781f1c641d7c249fa66cf74c8c116a51877806a2faf36e4325,0x0,0x7cd25f2aaf9e85a4ddd98689049934447757a889d765c04ca7a9e823e),
(0xf329d3c34e754c720c07861d31fdf1e8e08254a65ef1d628abe97fab1a6b07f5c2584a483e81,0xc002b965235b9f1969eba67b90b34221db3bbb13e375d1425fcbebacbe0731092bf807e28ef4,0x1f305f6e43c0b4183b47868c6280cd69602a92b7dd8b74193b634213da4022bf83008d2e643c),
(0x22031858732dde6d1f073a10e411759a6f88ec24b9afea9fb,0x0,0x0),
(0x1ed19bf44d4584f61248755e4404326af26aca218425fcbe09e7b,0x0,0x123eddcfc7338b1155e40efe74fbb36ddfc919831787014512afe),
(0xaf8ba90f84c513a3b60a9f23da452d64663a6008bdd78dbc04db29e84eb896b2615,0x0,0x4c1c7861665946ed8a89dfedba15782abd5fd71a372d33f782e22215ef3c5426f74),
(0xf322dec6a24293448712275e5f008a07f5edebe00581e8b1e5a713e16a3ee5336100aeb79a01,0xc19a7b09a1cca34916f3a682d89ab035abb2b09a08ff0c02d9875d81afc9d1adef1bf60c6055,0x9a0852ccd647cbb6347b386189b71e2ee2fedd0edf8024ef4465e519e7c5edabf494f50ca134),
(0x98d7a2dfd71825062f9afcc6cbf0d2925050be18403f8a9479,0x0,0x0),
(0x3786562b5123c5733f4b4dd437dd41493f7122d139fbd996b484b,0x1c1c99d03133ef6689ab868fee37e005a100d43a1a2f72082b68f,0x187ece918fb18c2d2c116f68b326380be30f388ea0169e85aec2f),
(0x234561eb8c55840b4d356fe2175ccb150a64b20b653b5f13a960f4eedbf639,0x27bc49e96650783dda4aa50f4a207a015f6efac552b89ca22a0b8bd85e576,0x748bab8438cbde97002c308aee33c4c3a55b96f8088595ecb106e31b66097),
(0xf32c105f430b27f4db85bd3fad07aabfc0ae99ec6ddfa0072b88a2f17942e595941403235cc1,0xa01afbfbcafe2e988baae99a136c6788e9bb436e32d093113fd23f87126aa0cee8d66ac4626e,0x8ab433423bcdff97b7515d8ca7a322cde550fa90975a3951f0ff9122703579a0e97dcddc6fbb),
(0xa5dae0f43b98d2387cb461aa59a241fd7917684efa12a1,0x0,0x0),
(0x897a8747ea2bfdcc2135661cf8eebb6ee6f163c31b6ba2591665731ff512300a87,0x5341c2538d6e991a6741f95067a6abd77b1fddf9cd11c812a2931a9a851bfca7f0,0x3ce7d334f950be1abf523eacff6e244cf6b30cb031af91aee9a112af31312c08c2),
(0xf33488d46306e5e453d2dab7d455683cf551a7a4ee9fcebe973a537762fe6777b1a6021ee481,0x534ef332225b08b453e7de7a33630fcafea1d1f3f2e7ea1ac27a344f50eb998540d560a84023,0x2cd007443cfdef1707833739e8150386a372d7444d39b89098c80bf5c54a08dc1a50d2adef1a),
(0xa29869e923f15c350fa23d31c6cfea75b4dfe51c6728ee9,0x0,0x0),
(0xaa2c1b1f578c191cf4bc575fcdfe619af04a68f12d81adc0834ac728e7aa77e9,0xa5e4c517a418b56ba5beb895783c3f45279e2d3ebe8a5db668b80dddcb4072ce,0x9718bcddc297b761cad45625d38721e8681b866767f635f35e6a4d6ae5c82cfe),
(0xf337b1c9d1f67f480d387d15a6df2f0c9a79504787b46fc5d95f716901e4b75e54284627c301,0x49e0541ca104d42b5590666f1ec2c448728a5a1a358e99184410e530206f78d20f5c9c9778ca,0xec930e3948eb83aacd005810679b86e958f70d59993833ed625383c5029d5abc2173d9e5d395),
(0xb9c22d511109ca083c17c1fc09d77dbe289b97042d744aa03d,0x0,0x0),
(0xb010bd98ebf04e213c4761b336814ba3e043fa7c1dc53b88804a00723f669,0x0,0x9119ddf5fff9b03f67ae78a74cbdbffaf243f094c29efc2fc5ac9d0fb5b76),
(0x157404f3d6bbaac5c71f761600b0cf0be703a4b1a9a351c342bfdb7b4c0828b6ebdb78ef,0x113828d4b998ab6b5e7f5627b3c7b3bbc833633981de616809581d2878012114d9efecf8,0xf8d646da9488ab4cc6ee00a0674268dd87afe0f7d5883fb56d2f3f2f037603c3c2b4110),
(0xf33f9a177807a7f4bc206dc0c29cc1dc08c28176dbe1d68cfb8123289cdba0494d2871a85801,0x26d323fe96274154c361a517a64c77825e9a2b796d01a0ebf05c56198e66c80996cf54c03905,0xef8100e501ba7ff8cbc6825e39a016ef5f9228d5c7b6e355d0f16298272f5cf7700ea917fd85),
(0x224ef2abc2d241378373d147d70cf31f7e88017dfeacbd7f35,0x0,0x0),
(0x4a0371fed77cc234009a889f5ebdeabd41f5c05739002247fd8f2432e2f,0x0,0x2b5173daf83d907e509c8f4c0b9955edd2f40287a8f991abc1a27b277f8),
(0xf33702c0e5edbf0845e99b6bb1c6ad06c791298a67d1404a17aee1eb50b254a09a745b8bb981,0x8232fb64a2b4ef5b8f9c55baebebd27bfb3152b1b9e5c70ae51ef6569e655f1033de59e17f36,0x87d98cb54b82af062369774eebb0f53c9765050d0841b8ab98fa0831373a9b056ac95a78149f),
(0x1071cd26703116d0587344e5d4b7b332b14579bb4b23f6f4b,0x0,0x0),
(0x360f13938d081b293a84d67201231df11a2d0a9ea29c7d3cc30bf561,0x0,0x26824ceb7b97b334d0c57eb46d82d96e674b7cd70688421a472f06bc),
(0xa107b3d425d6323e1625b51c3dbb7da1852a170d98d6aeae024fb47b102612ee8b,0x87f916940209d4cd840491e1808ab5b9393c6816457054849214030582b96ad836,0x256d7ab8c1a7043633ff3ff8965de2b8c524c2f9a03a07f494e8267370fd40f942),
(0xf33b6594e081a3c4917906096d9333fe4b5018827029e5d2f6069e5a83d38e68a9176dc8ed41,0xb4a242341b2c2b90c2baf18eed7ae62e431de46f196317e80d3c465e4f0d8ce35961889f83eb,0x447bea4022eb0fb897207814d61cb80a22976dd56b2374666f31c94d6d7a96c0619c4a91fc5),
(0x214299a9086817b748f2822d91638b49bef008d7267e16295,0x0,0x0),
(0x1c54c4c70ee979200b20b455783ebca07f6c39298877c0ff6b50cd,0x0,0x11ede4ec953cb1af91e88a3cec49e1adebf9f15a4989586c6d88b0),
(0x25a22e6038c7fc2953861029af454d9934f3b3e8f310210d8f6715dea01,0x0,0xd2bd9bf7f4f861d37783c9ea5e9417f8914e08a0d34c61de032aa53325),
(0xf33e503325cb1d0db5b70b75541335f8cdebc41b40024d0774b37f2420b49e21a3c35f71e301,0x22a6cc093511a58d1b56ed6bf846c356ed1a50eefacbbe468a0a037c444bfc9bf7b83d229f40,0x7b86dedde3a914ac9d917b3bb21daaa763d64cf9b6046ddb76d21f60eda225b5b7394e8d3b87),
(0x11596286eedefb353f1185ee523c5c771cf259aced996ee3329,0x0,0x0),
(0x6660586b03684495001dc33585b918cfa7f8a310e81b30b89980869,0x0,0x49ed3d23e2d042a5b782dd9e9c61a180b81b3ae36e5405f3240b04b),
(0x745f19a45f92b8149825b6e751eeb43a180cecb09a9b2d30e1b06c661ff4db854a348df5,0xfdc02f0d911b91fc4c9255cc36d527b7c55068d3b10e29abee7e5c23860ae7ee7188ea1,0x1599c6e9eaa6af1e89b1e29ea537dba453dbce400e2ecfec02e401e9bf56fb1c92be100e),
(0xf3464a8fd257ac57f56c5f9325149dbdae050eacdac5190242a031afed97280978035f71e301,0xe805e93d36d0abfde0c47ee99a91bdc0a83e78eef756b8efdb425103887aef79a9c0c55bdb19,0xa919ca94d5384c7ce033d93398f1eb18dc2dbb1258b3209995520f50f88461c0112beaf2475b),
(0x87fde5c64326e0d36fdd73e7a69ece1da490ff0e1a7,0x0,0x0),
(0x1398e8b25a9f0a397344ac6448b61c3c71d72d1149f777770187c15f1,0x0,0xa68a6ed662800f1b22bcd599c32de376b982f9aad1d1a45852d25182),
(0x284d93753efda3b454c47309e876de7b4e2a7456c7b01dfaf3cef939ae300fb,0x0,0x278e0eaf68fe96a7cd60ef7236de6776aec0dee1b5b6dfdc11ba43153ae5c40),
(0xf34a2af58fd259cbc5aa7546057597881949a9c323cc7caeb1069e378e11152b815f5f020e01,0x81c64fb6c3587cec8bd09ec8b4324944f6c20e99584a98b12f2b78189da0da02ef2d06b5eaf7,0x21652d8d37c759494f8d169dfb3f774ac63f754a91a6982dd7b09fd881dda1d93fb601025a96),
(0x118af7f4c5fb2415f9e13b50784b1cd3d9e922f66cfc85,0x0,0x0),
(0x39802faf03a85c016ef740df3bdabe7673411be97223a5d01138f9,0x0,0x185223fed947b96bd7212fbaf7bad0295982879c36023f590e52d4),
(0x7aadc9aa2e8f53241b5e2f124e384cb10006c4bebb3cef27d0fdd94132d5b22df02ab,0x2bd1d37d8c539180b7d29fc81f1cab0d31bb5d4c170ef16f9edb2ff3384a645b78132,0x3276f55eca3b98bdeaba720120e1a9b39455f75200b4ee13476e55d5c9e877d43ebf4),
(0xf351a4cd0fd2a80b6272dea520f348e3d85386d4cdae48c30126bcbb4dcd6dbaed6e19f8e281,0x5cd948b4b1bbb45969e73edb9f7fdb6ca791e0a2b38c009d53834b958366ef5f85761da68b01,0xed28f1bdaaced8ee0a784af9120e5d7c477bf84fd32d79fb73c31f1e7ec8b1af5ae409aac3da),
(0xaea2c388241be4041c6932a8bf424b8a0e87067fbca45a9b9,0x0,0x0),
(0x130dd33c87da6c5a47387eb1882bbe1a8ce8e7315698643b7fc3f2cb2a449,0xa1c4f820b24365c6aafab7d159452a66e79ab6af4eb948122f5739e830e6,0x778672ebc3646eaa67f94dda01ddacc33207668201408183b89931bcb1a3),
(0xf353413bb9f5fb27d21293dc49c384903e9588f9ad10524ba940c96066667c1112b8e5e96281,0x23c2a4cc22ab8b49f0bcb7d3b6f65d3ab897c171e6993a9974b1dfc83efb1f3023cbe0a2e8d8,0x9ee469f88b2ae2fc7391c9ecc438ec5d4baac176e2307539cdac6a1a0b19d874ccbe17c7961f),
(0xd028c553fa15a3ab5067886f1888861d325ed2f641,0x0,0x0),
(0x8bca9858dec2e93a961185306b4781638335bccbef707adb841,0x0,0x30aee029aed3e8fd5590fd0663ebd259dc4fa704f4cca3307df),
(0x3f903182a40001d7e411d5a640639d872cecbfebe1423006db6ad41710607aa4d61,0x33a462a39e8ec48d2a2a6458c6094a71660fa74590c195cba5289b7c34119302407,0x13f04dec4528451b88f5fa8bbc321cbf4e7c5408d0032730b9914457958511ef5f5),
(0xf35649bd75f9f6b286231b697894d0e34cba36ce5eec660e9d0f486b737a2671c0d7f6f37881,0xd748bf8580c9895cc4911d079d726cf49e666dd79732821a227a04bfd89805b465e53c9b174f,0x3a03b69fb4ae58681dfbfac5f388101434cc53ea33c35194de2b1925df81aeb5ac8a29e7690a),
(0x31a3dbf37e1814b18f258f047d1ef8ab5cf739dd8f7bc60b341,0x0,0x0),
(0x17d0f2a6f73c8f49e6f1f955ca154170f70a1074bb18e2fd5063b0b7f8c363e1,0x17682490478782b83ef76434bd07656122f2e54435883be49cd435074a1b2e54,0x99eb85b313cde480c982fea46515bba69541a5783dfc508ddca1b57904d1e8b),
(0xfe5499905d2645a8e07f5feaa71453895acc8b558b4e4d8a88ac927e913dc14c9a3edd,0x59a74c65ac9dec9056999335666918e12ae1cb9fd15dfa4c087f63a514b1401a22cd13,0x3f530b8862601510ef088b058348ec9fcc0213b944ad3b8279240cbce3135b3c7421bf),
(0xf35b0afff66142df5aef60d312e69efe8975812453d1ae7747900317d226f3fead97984368c1,0xe4bbd8ab1d427da42526f920e964b072b24e4be079231394de2276067befc967a176c8a8375b,0x68f4b43089a2b71c00832137c1c0fdfc16f4b3226bb70bd3a571e6c3c56b34813d4c9d195688),
(0x5c67419816e421fc357137302c87f9432d9e0e569f0a086439,0x0,0x0),
(0x5484ed3081130ad69c353df3204085b163a038965ac4ae81359f6f549172fef,0x44203cce246edfea7313d5304e81a80ab8b87a37f2f28ab74523e7cb92c59e7,0x51aa65e38ef79cce6e31401f195c10a218bad298621f2b8d49cbf8e89504a6d),
(0x17bd5bd5dda218ed646d439deeeb257931ebed9c5a25677844c10fda491db2e8f631,0x0,0x1216cf7322fe1f8a791befc1d06b1e22f6511b6dd71cc671bd4d1dbdb5617f1d1a34),
(0xf3633426e0eefa31a1ee25f44e8e27744bb9030af5181fd763d040d5524b8daa6dc00e3c7781,0x0,0x8d01b44d3e71e19e56741b5c3b64219dbc49e0bf53e5ffee05f967d7fdf17ade428bd1a6e36e),
(0x66dfed00f4e87768d073e81e87b5f6ab288a0a69380a95451,0x0,0x0),
(0x3e17a650cc91e278819701491366609081ba4e6970f7b7b1bde9e3,0x0,0x5176474291d02711498cbc17275528873f1a1c21848a8e9022532),
(0x6def5f368e314a37db709b06a1990b002d733cf9552f6f558123c65f5,0x0,0x451b25baa65feef2fdab4ffc59953d2e4ba389636ef0075421e48ff89),
(0x1dc396532dfd26b454fabcce33c08999653d50a155038ce676072be217c926d833,0x0,0x10dc605accdfe3ae0d0c15456bd3c31d6fa48727164abc916394c372f35f6e6991),
(0xf3622cfa1cdf64ad0872a8b88242b364354d197cac6890e7c169cca1158a405dadbf16b04bc1,0xad25a6b0c068f9728023438240da0571b1b27bdd269e5e3921f709414c393cefab2f9a7ffd9a,0x267b140d256caa58aefb31b443bb15cc80280acef99039a3817d742c8e57900c6727b172dc6f),
(0x108309aed5ac0a9e440f7eb92308e132d89fd048a186251aa59,0x0,0x0),
(0x2aa5054b23e044a9f61c2be32e5620b648a383e60e6e7f9949a9d62c6b9,0x0,0x15e3ea743fbe97bf29b7b34bb516bdb3ed706069fa1ce032edd5e742e66),
(0x12b9160d7554b233417b99713391c9594b7e6c19b500c6d827206f58976ca28ddf81,0x0,0x10f278fb349e61e83c956a618a13047643685802ade7b41468c4a09f099582740853),
(0xf36dc30df1f8a83d92c84e5d120b914f682e932dde4074fc4740379dd7192cd549145b3d5fc1,0x1b437c45ff0fdc69a7f61ef2101a0e44a2927710b900dcdcc8dea2755cd61901e414e9133d6d,0x439917852c4862e5f452ddda8ce27ab764bfbbe01b117cd6e546d7cbed6bc074356c4a82dceb),
(0x27eb799c564b6bb86179e8fcd0749be2b5c3639acbd86619259,0x0,0x0),
(0x6da8f9c47580354c1ad9dc7d465c6403865e6cefad3160fdd9d727a95bebb2d,0x8cce95dea4992f765923e7be56bacdc3b62a6512129030435375ed63be79cf,0x316d68f3e03c81ff877ce9f89ba74f5d2a530053eaabc1e9467de946a3d1bb7),
(0xf36e9a5648736cc01f65529bdf86db923b85cb26b957173d43cbe50b6a7d33aa1f59ffd85581,0x70977de781c45fd7fbf9999a246b97a5aa47523d30fff2c78dddf615aabc7aa857aca7ff73f1,0xa07772f9a9c6d7f41e54e7186319c4220ebde6546b0fea4ba8e4104332ea55369f491910d356),
(0x17d930ac29c0e9934c795bf5d723398037a4aafdff47271569d,0x0,0x0),
(0x1774a6b167367f8c1df4b6bc6298cba9d17e682592d583af20e45e376c3,0x0,0x15bc2e1f2218f3cc472d09a065f648f077721e6b6865311c8458e013cbf),
(0x9921a57ca40e8da3a6573abbc3df138315170ad3bceacff1fd68184cd18a7a531,0x0,0x1987324fe4eb6eb13f1b614cffce0ff0285b4b661caf89a69e235692c315aefd0),
(0xf389ba7be91adba7a3801344b243c9bdff9a1b6fe2e4dc88661a10706cadfd921e64f4ca8c01,0x6b5ee2e14916481b8ae1a88f09a82e289e4f97aad0dff6c85d27a53917f5d91c17cbb3278368,0x497608e9083b6090835188277ef46655512b4ca1956a35052c39ba376d34e9404e999e27ce92),
(0x269398735be443654bfbe2cc82c0ea37523f04a5078d2e00abb,0x0,0x0),
(0x2080c893c137366b63f3d1ee20eb43d9d460c1870834f5b542efe7a65da313e93,0x492d654286788f2950c6dc8589897e1cf4a45e56c20326565a259669de5bf9b3,0xad5738dbbd16108663e2668e0a39d25f472cd43511bfcbdc98a32fabf235ca33),
(0x1c649fb6da3b9c20c59b4035756fa4106c1fb48d8917cda1a427a744431c6dbd10887,0x0,0x41db799d5f2cb3583e4af98fcac1e6505eca9340aedddc30b28f63521fc9142ea762),
(0xf37de3d45c881184e227899642db78b0ce823233a96927fb36eb667d80c73081bdfe76cdbc41,0x25778fa369ac9f62c6707828e8fe8936cc3cede56dac1245e063cce72a0cefdc7967234b84c7,0x17d05410bc2e8131f291edfbbdd628905ae8fb049e1487f2431ce45a1ee3fae9fe8a25216930),
(0x168dda5c1f7feb8d57823836b0ecf9d90ee34a15abac6787d,0x0,0x0),
(0xd95f6a5b81db61ef80a4889dc2e7187752e387d25984a0d8cb2940079c405e5f,0x0,0x3d452e1ee50e62b51e3c6f41baa09518bec4e9e557e5ce4ce367b92210ee7553),
(0x1f6b9cddd07f0ec753f9b91c7f034e65eca500e6d5d2963e951c89bbff89522bc7c88470a9d,0x0,0x16f639ff114b11c1286b1ba886d6e839a96fffee42171ec96c8bad720c547a585e2c2cc6e14),
(0xf381ffb70fd8b288cacf5a9cd8599f95e9fec51170edd80f33164f64173ca5f18a092ffeb201,0x72e33b95c631472762c62615d91b6dce599369e418f2de46ca449424ca117a067cf097e0dca1,0x666aa58143d4e7e8058ebde6ad85ca2643b54470cfc38f581add76a7ec228b2e2576d568c314),
(0xaed1b085bd74b461dad8eafcca902df8fbbccb469d5fd25,0x0,0x0),
(0x2b982c3f17bdb36c3aa7238ac7565e19fb737d8da39181c7996917563,0x0,0x1dec4406f73995c11d0b6422fa03f17151d16cc70887ae9e9c11caaa0),
(0xd98aa7d36aa12581f25d7c789600aec37e2de40bb9d04dc2d3214654a27c3d45c6ae6df,0x0,0x41819c21d57a65c94b462217c6dc40ddce3613cc2f4b0067020d94d0d9f7bc9e5e464e4),
(0xf3952b7506e0f86e6bddc675c914fb0f15e3ce4c08027358aeb8d21837996bbb3906586f2b81,0xe9f0300b4d803fc8422c614be2de83e476ce005f501d95c144f6b5eac27bba36e9c82f455c4f,0x42c7355ed677ddd8c55d6bc9c05e3a6bf4bd90dca8d484910cd358fa7cb06fda62b1fc3dcf56),
(0x7eaf5e8bf3f91711359342cc26c15ec0cb2f74ef917693b,0x0,0x0),
(0x1bce92b11b5640e17375fb71c59d33d903a224d83cd6ffdd333861,0x0,0x27fd45ddc4765501f451294d47798b707cf7c6fceb60049cb02e6),
(0xf389e8b11195e0c5089c558d07f17e1c0b18ea9207652e07e23ee1af66fba8036121552ea901,0x117678a18baeee8ce4b1a1df61035a84947e8cdd1c477c686aa667f69b433b88a3a38fc8f68a,0xaa7c3fada35f013d3cfb1cf8a7b6aeac164d10ef118423db760d2b1585b84f17587f20ace1a4),
(0x2e7066a41f0bb04f8b0d7a34962073a61140b4702817105b,0x0,0x0),
(0xf0502725cba7bc9f9ed1fe23a74e5327152c982c4d2018a9f2f,0x0,0xef9cf64d95a11dd7ca45ae654e747a4ab01a24dedde59a6b788),
(0x1e05f1a7e1dba675e8436c1cb48f4535f26940196605a20936fdadb55ac8d8f0a9b,0x0,0x39e78194c4c921797c01494793c6ec3bffffed08f651e1a40a11363a1bfcdda413),
(0xf3910563da94f1288b6bba55bd1e916ebd1f03316b67694eeb59a03886e8a0a79477671e1b01,0x0,0x8e0bbd77c327c7ffe024df212feb1717838d6c01b8508fb02ac7314383930bc4c1cc76753f69),
(0xe8f0c8bb46266eed6c303cb52f83d447d688e28741,0x0,0x0),
(0x9aa1debb8915b14456c6bc4cac737b72faf823c71a2ef859c15,0x71758d46565aaee11b17ecf13734d6cac7569a929732670adc6,0x38fc0c7e433a9aa3bcac24bcce68e92e6121566f5217dfb40b7),
(0xad604233d6389cfd60119272432c80e8cad835ac81e9b0ffaba0ae356a8785b,0x0,0x490d7ded256b8a79bb8d5194999d72d2fe5a85f257c25232ee77a08bc8bbaea),
(0xf3a2d768c64758d60eee1bdf43782e707e1c07ef3ab3addd63507653494ec0361f7d997f8d41,0x183d3595ff49afc2e16bf7bf823c6106b99ff41ad1ff74a5c1cb0e1af91a76cb62734754046,0xd3ab9872afd18d74ca65763b547a4213d5eab3900f5ca0b8cd30b6bb6fab3e54f5bf81b2a443),
(0x723b54325ec826239d0968df30b40e70fedbc5201825,0x0,0x0),
(0x150fc6a9bf6a78a7395d13e24d8bcc60a33d8eb8fcd63f42c279,0x0,0x1c7077b940b5e3e4260309143ccecfe744e96224c4810721dcb),
(0x40f032d507f2ebeacbaba98d58ec4df2f319d05825aaede9d444eec6f5007d639,0x2820082ad5693ca88609fbf352226ecfc13dc3bd6594c2bd010a96272e36fc101,0x2253d975e241f8f1322f715cd6f0efd7006b9fbfc5c668fde9be1863e8b463815),
(0xc3f1ce3f7adaca8152134e8c896691418101c163f336c6c2c0b3f47f1676a50c38c449,0x41b86b5cfa9320293619dc6b91dd09e5f076b1bdd82d7cf84c378852f16c933fafe0c2,0xc2e9b721f6b03a11653cd0c93603dbcc845b2d6abadb847a1e03723715abcd39eaa55),
(0xf39702a0cad3fa0efb5068878986a05a9b60002314d8a7bcaa18946b78ce930dc2a522624641,0x0,0x9caefff733bdfe40efca0acd0f2b26fcacf086849bf776a1b437ca1367515258e75ad885df37),
(0x6e5d05cd14659142c3a1128331be92cefde20a132188d41f,0x0,0x0),
(0x37bc7c3b27a37cc5feb698af9c7db8679aff00a7683cf617faf6a7,0x362b6758e295bc1d18eff96e9da61387e0d14cbf54d185c241767,0x29a743160075d1fef2ba6018daf4980aac4e84e61654ce6024f778),
(0x1c15fa99cef961dfc55a02f07ddb6a21782ed81d928bf5368b19598e5,0x0,0xc1a6be7e6db111bd91068195a7977ae8854222fb9fe9903107d9f3b),
(0xf39ad9bd7ea6391935622750776a9fb819517260be14cae310f749a18f0783f567a57683fb01,0x0,0x581e3aad0a4070de88415a1cbf83d2c99ca1900e59dbc67b5be127353ec91622f43396526949),
(0x28dd6f908020cec5a1fa49992613d45720f050718d2aed,0x0,0x0),
(0x1884324c6abbc84ab49766992318ad97b5b284f41a880f217c5619,0x12e3474e3413ad2313d6e8ea48c32a3b408e34eb35f20eb1a2d40e,0x109183aa3677e46a86152b3df3ad4673047c2719ec36536249ccb5),
(0x151e56f11b32b2bd40727f1ab4400beaa918a3aa26fc85ea329a72f096f23,0x1519612ffea6462a2e7c3ef61426a365bb410b21d9ab41485a0cd4e46943f,0xc3ca2a07438eb47866788aec423d8202786f66696600c5ba0e4a7531c6b4),
(0xf39dd7c43feb9c14e72f8f6fb84f1d42501c590de6946a9ac08c4bbce2020a9f6c016be2c5c1,0x15369acff48c5414e387fbb113a3f4034296ab0883f1cca1733c974e7e7292be86a1ed289b56,0xed83e675b48af125c14d626333284e612720c529f6bfa6dcf39d650f8200ab1b6d5b7a094e79),
(0x2527fa165fcf97e35eeec940e0988fc6dba1a75feba09,0x0,0x0),
(0x16b6590e623abec7326460e290dfd81f9dc4618e2f547642e271b67,0x0,0xa757810e8167697886429d4009612079df979fa66be5682ed06d8c),
(0x54ed88fd4949734cb3670afb060475eb38e03aa9d74d10e6b096843bdd3db586399,0x0,0x4b484c9451ae02c6c225c17276c94d08b62bd18ebea129602caed22bec2310304a2),
(0xf3a66425454034f0aaa3fa92adf3c2446716ad1e9b9eed043d16e52637e7d0c79476ea4d0881,0x56733824c92ed3bdac49a5437493b6274681f14eedd68cf6ea1015501dc4650c54ff7a113b37,0xa896fb2060ebac6688d0c56fd95a618d8648415ffd9d179d21e11fb78137ca2227a0f804815),
(0xfe2901fbeb70240100df7e2d4b1899ae7e00f95,0x0,0x0),
(0x2624471406e613f4b84016b99da94fa8ca5c24b2ded7dd8306199a49dc69afd83b829cd,0xc396c7ef969d6b1d61c6a426fb12d3373c70229387336f28bd92bcf331587667b62c0d,0x48d62d8c5b546444fa88c8b829552296cb6e5547446cdb5807458b478a8e327495cd00),
(0xf3aa7283dfeb3921588cfdc9751686cff11cdf4190354638627379dd2b69717abc12f31b7841,0xca0c37e098ad38521ba836de535fe271b8461a0c8231a547dcc1350ce0a3510e93ccd53b2aa,0xa4fa485bb2688d87f86b8256d0649d9a8ffa71e83d4c5e4e60d11a53d63e4710d3974be7c2e1),
(0x2966ff835249e71512bca586df604a397e4967efb7f5633,0x0,0x0),
(0x18303a10b8cb17eca1510548d16c0414b25a1e25ee2093aadbf9,0x0,0x12fe3593cee803926478b19d13dc46bc127bf248a48e5f6f019d),
(0x7ab37b4e3e34f5a81ffa4d092abb1f047a9f038988f3c08a56db5ee3429c15ec9319,0x360948d0655a0deca5f4ec41c4c239c2c33596a977d462febe26b33a973c6ac85424,0x4a2cf7f8348ce2440c304b35da9726af25c66a7b83022eecf5a2cd77f74d96e6d684),
(0xf3afeeb6bd9bb4f91daa52e0d530aeadf332c84ec0e7a76fa1c3f16bccb5c8e6d0a51b6c8c81,0xa98097852a0b270142a590dedd59eb8eb4819ebf940e87caba224d27dabb27959a22ece8727d,0xe40687fc553fbe29e43290c9badde683ad9d2412300c810b8345dd8ae66082680017f46479cc),
(0x1790838a6613a1afe245121fe93333f0268aa49e6b34453c7f3,0x0,0x0),
(0x1c4f8d8fee0a4f8fa52d1d7225794196ba6a86c1b50945058028f5e5,0x133c30b2822c14b9c5fe06caab2e8caf974ebcca148652f38fd417fd,0x179cec6637bc1ea6f40a1b1c6d46d7ba50f572cf00f2e2fb8f2a134),
(0x160ef4d8f95d3efa6b4c72f5e075433774ccb883275db356d8d164ccaed84209,0x0,0xc5c3f4ee91ae277460e3a73e0d50c6618d7f671bf2c70e26a785bcbe14f660b),
(0xf3b26ecedc19edef5b3bc364ed6780beff63d8b09549123452a119c97e64f36b0d10e1552101,0x0,0x5b977b5a84141af8b82ab53c6d916e44cf57d3474c9763d23062c0d88dadebc70b53d9dece6b),
(0x695d2508bbe149e84eec808f5a1c61b94e798a8e31aa806ab5,0x0,0x0),
(0xbb573390bc751916d8187f306182b98adaaee7f0c257617c0dd451de31,0x1a7b5e266c5d8e739574c8b74ff8223f8db01b82a5a35a7b44044f0380,0x21d33dd3a3015a09c045163585b7ba0985fd43bef7f750ebf5bcaef94),
(0x19c82283dec96b99664ff397fa1286b501f7ff4fb713c8ef70d5e6b418e28f05455,0x14ae7bdfbc82af372c624d2e1d79765fb33255ab1ad8044f9d53dded6f55e75f70f,0x4ee601ed1fde4d4666229531fb950cce3ae1683237025a21c1b68300685f947349),
(0xf3b61f89cec181b61787b35499c9a2743307e08009bbabf370b015b98054ae148e83ce05e241,0x726651c1ad7a1b9271da1688f3ef3d430d9153bde59798ae922f91ace4934aeb4938c1afef2c,0x1496ea8d02d26ac4925547ba0a402887a2a0d53430addabb8d100dd80143f98086f8df42f541),
(0x4b3df0d6a4cfd71b99e881522a4716cfa4dc62706f8833a33,0x0,0x0),
(0x1fe45fc914c4142babf00afcfda9a73920b318a0c54c9d8ce3021e41fcb7,0x1375d8c31aa651c860e2f41aa285fae6294aa41ab5e49010d26804a17c59,0xe2aeda92ce10dbc5f8306528a05c331eb3f6e11e2123ec040d6c6c0197c),
(0x75b18cebd43e4a5fda176cccf92be1383c4dc097294bf8a837fc4fe99012b19b,0x0,0x6d7dbaac72c54f8f4db9bfab9a8e88f07f196b8d7c5e7855b94af8e1c174164e),
(0x24c77c09b253773df42752000dddb661c0aaaa1026bfa25956d494b9260e95a7d,0x12efe7ac14ebc39c9228ef89fc7a1a1b6671e35a2b4f3b7a05bffd4d6f8fb156c,0x2087bb0694618b1ef3258234712a045d0b7ffb30b1381b5a13efa32aa3503e5a0),
(0xf3c4bc95bf4f4bca43aa2cd25105fecca1fe3785cd0da94537a3e30d90a21a3a063845a44981,0x3a4bf20a4fede89efefaa9a10c7c623f9eb4ee5ff0cca9c24780ee21824d55366cd619029ec3,0x7931cda105739257b5c41895f7ef8a211bb06a6ec46b3c49e8aba6b78c60ee1e352a077250b6),
(0x2fc921c307fb0ae80fd42f5064c07f99a2a9794e323d062694b,0x0,0x0),
(0xe9dcefe0ca0f1e8f097ea1dc2fad01c5780e5cb74ec694d1358468fb31c3,0x0,0x69bd8cc10563be02fead4af3c36fb875919707b21df80ea309797077c746),
(0x36b17ac64162d4ae805082bd59a105f73db1c36294c2b83aa524eeff7c69df459b5,0x229183202a3313c48780b6fb1f4f34aff4c41bf309d3532bf435aa27cdd8dd2136,0x34e745857443df8ebea2e3c4d2eb5e15d384b612c112f552ed1f9e1fd019f19e92b),
(0xf3c5dd36d4939a93a832706f7da61da712352f97d42cbd6fad43d8e33d36cb8d5d5237e0f981,0x9e0b4ce79187e3493f59b5f6ad66e7b38d3e1179f61f4ecdf73519d5bd49a46b255cf9cb0004,0xcd4586cd5814d4a7f7a57ea9b7656ab9d28fb9c44489873d79ac766b2a97293fa354111d7a47),
(0x19c8a1e36efbafa00bf9c6aad5550cf65b4f339c09,0x0,0x0),
(0x98c4db4d918c1810bc0a3e5aca206dae6547e73dbe72ef8119c599,0x79f932c20aba304d184a899ef842c65f3c815b335c65f4758219c8,0x6f6b0619f3a7dcfd0c5ff2ef589685eb854a7a21a4c2f27b448fd0),
(0xb9bd6b070d0ced3ca1ad942f2f2a744759bbac4e54b4f6d76afb135a64d15,0x6de8eb3f2f16c1f914fd81db4d4fa3dba0162e106b65e22eee66b3f5f6968,0x38a7430ac10da9538564a82e1cff8c6282ca3b15dbaf0e6d906ec5d3d89c9),
(0xf3c653b855ae58513c2fd8e4389239a1d7562be1d586f273515037aafbc3ed26d5eba66d0a01,0x0,0x6e4223a4b6bf8a38c5e24f55e1f5e9bd9dc45ecb6575f654d5296d7aea606c681f1cae5e8a68),
(0x102689f958fc640e921af92a661f2da6d71b6a14296291f5d,0x0,0x0),
(0x4095361aaf0d0692fc70d3c7b2bea512994e1e88a9b056815805b97c6a79,0x0,0x544471e91729122a816d7997762163722a0891b70ba299fc699c5518ab9),
(0xaa624261a6d735ea991f4ba24ba4c3e3d4c6d0b05e31c0a0da4efa432aa6d89d639b53d,0x7a549a1445a32678df0aa8731b17510a313226ab966c121b5a96c118120ccee990751d2,0xa69428f4e38fdf050e176f714db34e2f46c747af83ae27e3983498172596fb9bf7e814a),
(0xf3ca30725a650bfef1cc4a73690f01b1a0bc63f0a267642b3ac8d243d4a92c47f022372fc841,0x0,0x8cbbcf847e1f46df932c409e19501db4ffd4e7ec4d7c20af36a11a84cbdc15f79e4f965e64e9),
(0x1c36391536ee373dcdf8197f0985435d4bde6b3d48ff39449,0x0,0x0),
(0x15435afd9bab986888cec07dbbceefc5a432d840375a1abf8562c4ad7871761,0x0,0x8ea07a8f4b8711808f20adf819b8f990bc66dec0d364d17a09e6288c18e4d8),
(0x1c1b08a837baec1fdb9b82a828cfae0b56e943fddfb196ad115355be6a0ccccb82503affd1,0x1132ec1cdeaa3e975f87e4dc798a6e38b934d53c2de7fd611095a796a04d7a052807f69665,0x9942f7daf6137ef6229b80f5b02e30dd9b003dafe9ca62768e7c03d3ee53f4e829068cc6),
(0xf3d68a1b6b80b29064442c8cea11c8f86105c4d122dddd185cef5d19ae73c3ef14ee331daa41,0x631e72536e648d8d9c95e5dd1cc89b26acbfdddedebbe7f2381cc0a2818df3c7d972b905b95e,0xc4407f65de0fdf56f522811fce0f2efaec63a3f9df11af5eb02d28724e1bc0352576b7934916),
(0x1f282f7157befee8647d12a384fd930e55a88989e8a3c9fee45,0x0,0x0),
(0x1746bc6e530f78e1a18f7d27c0d8c8589020969f3b9464680d76e472526e1bfe8b22b,0x0,0x52682499d7f49872aeb60e616e264b85d2f8b560965717460b1bd70d5783fc5e762a),
(0xf3df80d43432699e1b90c9458fb11c37fcd2dc2d3855690628681e2d4e3382e3b91caa724c41,0x151da0d13db2867a97991c9be2402e9732db1670d3ad82a45135696e6aa073a94c7f38605119,0x64bed7702a18a0a996e0b5dbf7e8a61e981391dacb745e5e7034b98e378c69a31953424c5f9e),
(0x2ac12045f246e5205f64038fb17aa2928385864ebcb3799bd,0x0,0x0),
(0x24a52b03a097e6b774ff3bef807d6f61400f10828d62dae380ec4cf3a33c2d39,0xf7468d4122bf86001a6de76f8bbad019f10d45f6ab2ea429f7d15ebd43c3a0,0x1c10eba31c751351acef429f9aa5a80f51453da62e32ef340c58d9d89ec734af),
(0xf3d9aeb8c9650f4ac07870488e3ed7182a8e8ef2d744986439affa3607a9cf20a893b4adb401,0x14cec348f03cce212c905ff93221d1216e5296c93bba55d4d5673836c2adf32f84ec2f5bea6,0xbddcea78c21654caadcf543b2d927e6ee0ef6be6723ad6264af88c3ed6030cd92392dfcdddb4),
(0x133f1cf31201b0c12d46f01393f62ea5f728649341dcd,0x0,0x0),
(0xa5c421acc9548e06646fcae8ffd69263e6a96b4a10605bfe6fdd,0x4c75812f642553cf2b98c8cee1ed3d1ca209f6d90a4ee3f2330c,0x12fc3095d30350a2e53da91f070ad3083331d50287d7e0efece),
(0x292d615835ab7058b86f5ba69fbd956b556b448419093854edefa6fc48811cde9d,0x0,0x27679f992bd96b91b8bd720d9449aecccb0593b92b0e6730e84f8f17c2b39d9327),
(0xf3ddb7d438449fcbe76c06b12c423f2ff5df0e1bcd217dab78234433f6698901997ccd390a41,0x0,0x4b5a1ebb3dc3675945bc9d98619a44b6fec207a252e91844dbd542372a00174535576b319f63),
(0x2a7a6e237a221bbcfe1969f69b9a557740b54f7e89c69db3f,0x0,0x0),
(0x21e1ae92c33646c5c638d00834acffae05cd94cc2cf65e4ade71eac18b,0x0,0x1d1e007805403ec286417e0559754a557172ae94c0750ef074e550387d),
(0x811aa05d2afa0ac7e045e313b4c8591aacb0d6f9c4cf8dd6b9ae02edebd7d87a2bd,0x0,0x238f805a30d329f1099a3497abd3348a65801482b74703c058c18976d73c0898b9e),
(0xf3e8b9e797959bba47c990956a06aa6f293d9a6fa37e674e615a0768374274102cf3ee04b801,0xf23e029011e3be10c5ddaecc792380b411b099bdc17f5293c778f4ec1b7478d7cc6732c9a016,0xdcc08e2e5d68934a8b22b42be43a76bc8e9b39b90af26efeff6e40d4d3e97cd3950c510b1b18),
(0xc57fcbb65db91cb0c8fce460ad92795bdead7683,0x0,0x0),
(0x1198a51f701071c6ec55febab5c34f25876a0ac58e91405ef339213,0x0,0x6093fa59d370f6b0c3dd3e2ca9965d50f2810df27444af15131292),
(0x1aa591a7a0fba12f0d5cd0c121ef030854c92a3e413e4bd3aabc9f73356ebbb,0x0,0x199282954d9ab5cf8a3e88ba09be96b3c953922997e97142830463405bd5c1c),
(0xf3fd258e9f4c346c257a7e7fb05109f6ae1345755c7eeae2fa24ef67465d2059e59281691301,0xea106edd4df4b1845035d287938c268c636354eb11a0a4cdbbe87f901d88b3b3972d1a93e34b,0x54a1da246d7063958057b11ce099af4bde3fc5825a54943a3f303d76bcfd06c64ece54a5ba04),
(0x504297aa4663a0e1f0e985c21d583942175daf0562f5285d9,0x0,0x0),
(0xaceb9476d1c6c1b6defd77c294e6ade1f7c1ddffb4c9e94fd755170ee5607c5c87,0x0,0xac7aeb1cdca26853451d2bbf98a159b778e6c68c0f256c3839d86e6270fcda82a7),
(0x335c7977d5c76ac510d9447be49603b80da71c36a6927ab4dfec012b3d72d013b2d8d4625fb,0x0,0x15f09a13be4b04e4edf6455b144ed43afcab7a3a9a48e48f519360c39c46e74d7c6540cb2e3),
(0xf3f740f937733b281008054c7dc891aa40d9c6063a833f719c94a4c23c4e2144f9947c8cd541,0xbd54fac33a67e82b7a3f183a1344f450c45c1e222285163362595f49f7ad93a4d701b8f18c89,0x7029c763cacbbdbffaea564ec5268ed4ddcd0d13c04489d4d4688235b1ee2bc29b2d4fa14658),
(0x5548dd55cefb0c893b92ca67ae5255cfcc5e3b30636e977,0x0,0x0),
(0xdc861e989105947383e7fdb4618b2067e644dca28043db199a0b2f4c20ec09,0x0,0x949c47af3e96a33a338d182fa5e6fad80738f19e18dc7ddbd61c95750ae268),
(0xc9dc63f05f3b02979c0dd4065a00ce41482527cdc0fef78d110e6346be2ec71ef00f693d,0xddc3d32b693b9245223cfa4955dbc9c854d431ea3a08ad2d47c1e9a1b1b2d2ab0fe5d83,0xb58ba8bdcc12ac8ce3de3a191ce5d81b31b5e9f376140848d03e787aa23402f5c5ece765),
(0xf3fa99e28479a89012234ea575443d4a331cb70b5f612e385184327b2043a59180c35d883241,0x5f40b21cec669f3ed1338917977ebd5ef9d775cee413ec63305df5992cec9821a4922474fe0c,0x23d7badfd2c4b59f5dbc9626e02f59c0ea4c7b3e553c71d3bb99f6c8ca399ca1785e702ada76),
(0x22f05f59020c4a0a119eed29e75c87cee785a0c8a4ff08fd449,0x0,0x0),
(0x13a735a21126e9a5a9e965679196f309819f18ec4f8f0beeb9ff,0x0,0x4a5489deb46b40cc139f4ee44b7327cdba929699c783d82f825),
(0x9bb09cdfdfe042ec5e04ef5075410399663620b7a499aaa80c6469,0x0,0x1080cafc75379dab6645a3701250ec64e75d92dca6ec22e0dde74e),
(0x681fd4ceca146654c10d4e38790de79b41c3b2898789be85d4a3960bfeee3d099ef,0x16db60ba07c920ecacf154e80bfce0caeaee614c0b1cffbf550b1643e3b8d274b92,0x24449469a8d5a2f2c1e6e75fbd0fa5b553fbc2021376f3ddc580a1689587b7380fd),
(0xf4025bfd24487a76b916728a0a663a3c3e6b18354999be975a82180b4d34d64a5c55b6489b81,0x47498619739aed94852691ac93cfb817e896df505470bf78e65ffef02cf99c2787c59bbac5de,0x95e153af052294ba130f4dfdf8c53149929cbd9ac63e82e4d81b8be07d45ef1fea1ba99780e0),
(0x52b711586da62df8772f8bfb311aad35a4cc7b4174ec357b35,0x0,0x0),
(0x9d33201948d4497c1d15f8514dd3f337ac4f38a5257663adf19f6fd5,0x0,0x71427e61a75b60640fe54b4773a5e6e8c24d8ec4dcfa8ec13b064fa8),
(0x2fd6b224b64bed6b2c00e0c857e439fa7e1115cd5ec59cb78c9316e24f65f3,0x0,0x1d02f7b0bec438104893e1ce8e7846fcef6dc640fb01714ac8101a47bb9cac),
(0xf403db2e3fce0484aae38c11ed825488864517514a9b1d15422a76cba283e6d07bc107379a01,0x6704f8d7615562ab73630650670f287c917053855a052df6a8ef0a3ca09df44f4f4bef0e168,0x595bb27bdf6315b7ced23a30a27f121e18966a0cad170d381afdd531ca392090409c8b2d3731),
(0x1389c3e8e3f4ddca0be1dc06d39042a16d4ba45532f27ff5d,0x0,0x0),
(0x3efdafb4deae7aec5dbef3b5a260635b82e462e44c9937e42c70f,0x25cf3d315f356ceb98564120693042403ef12ac6cf9fd7c0e1ac,0x23975b57cbe2604e7e36a2007f3e960bedf3b04f1be3de35103f2),
(0x87b60d3ff1e1baae87596742597a77f9599faa6b610251fa5185fb50f1f5b1435,0x0,0x6277397086b3ff89eff5fcf7d4067151f2cb0cdd8e9155bab4ce4df366caad67d),
(0xf40aa3141be6a6545773eeb6b546b209378cfe22bc32820e720f0d4e330c04695366b4767c81,0xd2c3ecf830096e257d3713b851da77f8c16ba28b4dff17ceb6e93c7b3bdf5a5e0bfaac790714,0x2df2ba53d00031527c16141f78f4bd269465dd5fb9a47c1b7c9f6e4e0e22b7c14000aec37143),
(0xba5d8869788ba8138a0e3361c28b2d27c86277715a40bcfcb,0x0,0x0),
(0x26d4fdb94cc87f25cbbf684cf291ec2c46500d93971e5e5794fb5b2d7,0x0,0x351a07e1fafb8a1d71da4f496d0c80239ff9b946e46e39140836f422),
(0x91a85282888b3d89200d732e9a7c2657c0ffdb30ab7c946ca266658d9e4ebee23,0x6fa96ccd44d71db3f487b0736de74509c0bbf2c67a0e7d64996b9d353acbaa52b,0x7691edc9a2405553891af76798be615218bdfe596b391c1d0c669080a7391c69a),
(0xf41d197b123d7ba23caadcf5a7357c97e58766556d4c37ab1b6ce08fca866781baf17f0d9081,0x9c31777f1263a536912fbf7c5ad770a6e4a9ca484b8369b104f435930a87895d1fa6e216aa92,0xa60212db24511c9b0636a126022e05ac373c60bda1818dce3461a4ea90fb6ce3f33e02272dd7),
(0x13517cc05d23db7238b1e3fe6e760e310edf97ef8fcbdcc7,0x0,0x0),
(0x4629d37b1ba8f4cf772b44252ba9342efcb1a18d4153d2f0f37e2e9,0x0,0x3c31956026fdb5c53faddbec76ff1695448a6ef7b9fa798f48add5f),
(0x5c26a393f73cc608b9b51635e365110664d49d88e55f8f117d7f4a2d2469,0x0,0x1548d4c7b740d56a73f24124f132013feb3d081a2cd62f9fa53c79aec673),
(0x82a1a79e58c88b283e365e2b55d8e4ff44286d42bd45bcb5ca58d5c6617543be9,0x3a875c5b6a874ad7863e976e58f20454ea7418b77df0aea19bdfe1be8b0c19036,0x5b7c98a7a9ca3db7103d55171f8500de73d504d4375023b59691411dbd8630e06),
(0xf40d9c63a06a7a5dd95d649d61c28edde2990172cde301befa9f3203746e6751bc89e4d52f01,0x712478be4050c899ddf30dd329a132533b591497682ea760a3687a4c3a0685fb9caecde5fbfe,0xcb49cb5711f7b7d0e2a6b0f9f7e0b7bb6566dfdc1756e374223523cf37502b1ae9246b9934e),
(0x997f769773fbbde7f711b222cc86b20fda5cd942826e48f1e9,0x0,0x0),
(0x6213842f12d0b8d8d2861f48176658e63c454d7011ad0badead4bd4b8cd,0x0,0x46a71d5dc74368e743081bffd62ca1be717f9c0031433a4373e498ab2d8),
(0x1a2e02ae4d266ed29cf9a91908c71c8c144efa5064a5b8ae66962c95ef3affc7684aeea3,0x0,0x3fb22dd32c861f4ae5dd0c903846122290aff4d3412562d95b5e9b194c763ff6c9697f),
(0xf411b4a44567eeac68ce16f550f27066fb912fa5baadc86d5a640e052b9853531a6f68f90a41,0x0,0x2f6c3c0e9c9f46ad0e8beba610ea0c3b214650edcc1e22442ac6a64218508110b0fe05cdf568),
(0x19e666a3c5ea5fe82e4bf7f97e44f5645ab09047cb5eb1778d,0x0,0x0),
(0x638c36499a564e6c0bc2b31575096acb61f8c671e6bd962d38582ba58def1b,0x0,0x41457720bb991b1e9581bf6babb16a2559dc9b01433cd19e66c49bb8305752),
(0x13dc9ce1d9ecd9c8132db1f29738a7c0824987aca50b28364b5bfa383b56b593b49,0x0,0x1297ffae156877ea10e203a9af0bf4cf4211444bc179ca69bb8ce14a1d73d548a8e),
(0xf415c7c3a9c11fc64299e3d6d9362975db4c52107858fffb88702f0ea6e6952c0c0cd03be741,0x784a68dd38132a1e9bdac097ee610da6aab9151a5216d428b9b4e7285b793007891d51227479,0xa1456bef02396d4798ba9f43b86fa1c8ffb6bf42081ba47f2517a07e38e8792c155fdb89eca6),
(0x1252e4c7a6c893ddc138e68d9602fabbe20c5de7c002c4cdb,0x0,0x0),
(0x115ab9e600daa673f65496d7849ed2d22f680b89ff7b929fb582ad66ff,0x5add9741a655f04ce86192ff57cb4b7b4073f205776c45b7ad52787f9,0x9a270f675c474b7ad53e09fdd2c42ddf52a860057e58283b68c5fcfc7),
(0x1d6b1d7d377c4a32a5580c668e6b4475b598c7c5d61fbb1ef1b5da8797f0609a7af,0x0,0x1d26bfe97d01c6e2d77f3290d87939370a0db3b9fbe9377cfedca9e05424e0976da),
(0xf419981d093cea74b8d737af06f67cf38410273638333e1db75e703673d647b3fc3d7f2ac681,0x0,0x1c0e20b73b524706a53d5f7df3234bb08161e4f389b5c4e626a65d1e5cba84c6f09ceed58392),
(0x1e668ddb552c5271027b3b79a3a3ccb4e9bafd45736bb6d819,0x0,0x0),
(0xbbd67b2ff8630d458167e69a1e8ba01295a74316cc849d8260243283,0x94604cc2fa920d6ff2cff6a1287b1f99da63b52df4360d201a9a48ad,0x746514917657623895e2a2b012bb1eef75fab8861e8805092e648adb),
(0xf41edff57b2fcdef6c8ef68ea37d5781c992e436a9e5f775511f41092f720c6726145bb32681,0x67a2d297748bae3ef17c7c6740fc8dee91fa547d0a7c905281917e2cd83033e2e1ac894a8a5e,0x42b1a00726b8305fba8e7a867678c061e6ae847f5c14a1e89f59f8e192039d4f551df20003ed),
(0x5a7bb80160bd6a83beb6087b0c5bfc73ab4d30740c101834d,0x0,0x0),
(0x1362cbaf4392f50713e70e172500c89b84275b2d3d9fc82b38683,0x0,0xfe54937f798b1b3ceb8cef948e087ed6afdf864450b4b590e01e),
(0x338c7df8d5e9a2bc16c06e53f395327421cdc9307aa8d6f4706a5fa6f3,0x0,0xcef99fb822249af5ed0946f6716f2f42534d53f89642c78d01980639e),
(0x3d08937b4b68f75ca17e8c36c7bb4d62625f39ba709ef5142d567a3eb1887a2a17105,0x0,0x1fe84143489c4a82d619bf343095be8c4840f6d2cad354f8d0f27494f541fbff74642),
(0xf4239666155caa8aaf3cf6fdee0906f5d13524a9edb78e95baf5b965e3ae77827817c3fb2601,0xb37d0f5815cc780ef684716011b945b0474bf2070e021658a469b30792d5a30d2219558effd2,0xb6cfbe79a9b0730b7388a122179e55f8c0bebb8bc21bb739d3b2e6a4f2314ba33186b7ba172b),
(0x2ad1f58f5dd6790d553dd4b2cf8e7a53888f223444714a5f3,0x0,0x0),
(0xf0263a9773fad0f5ef8a86e9d622e91991b9fc1d3b4394410806978073b7c881f1f,0x8883cf6e164e2a58064f70a234ae1d7fc097a8b9a56a3cdb917fd6b145dd32e4e6f,0x2f7b2aa1ca5c56c206fb83512d8486ddd9c8462c80f3f20fa804a60a8b9813c6fea),
(0xf4258e46496ce3ac948435b9bf7b111a24108995e6ccadbbf1e0056991ae516b0febe343f641,0x0,0x725ac5f03bfe5bf64185adcafd9bdc2e903084a61ba47d26a84a23586494fc20b32ff800aa9f),
(0x3cb1fb8ce6c7e9485dd8b19846871e118d0f70b04aaea78e7b,0x0,0x0),
(0x2b35b5550f4bd1d3c4cf846ea86962a3830334c20f5e181de3349,0xbfa5b288629292393c99acd4e1b834dffbae3441fc775db9d13c,0x1a124f6c2eea3af119002d502cd468a3fa61e53f51ba15eb3c7d3),
(0x125bfc975a547a2b504a8b9c6e1776749f290b938d6450b517e3767677aac2f,0xa1d2e1537847f82e66627ff1b11dee056f814d96525cbda40083aaa702045,0x1c49dc86bb64011d917cb1ee6ec18a9e1da8bdd7e59b5b9917581fc74c5205),
(0xf42da104ceeba049cdbf59f2ebf477b1f499333b67a47bcafa96f5a49f11194d8ed10e3dfe41,0xc8da3168ebd45ac8923cab00891ff4b7190b7d57b3e8326345bfeab834f86fd00fb7547af015,0x47b1a9ce6bf1d29cb285a263c80cf23a544a87acb1148ca978e6ae11ce014a914309883af9e8),
(0xeb38083df1f3614d6bd8cfc69d31d9f7302614c705a791611,0x0,0x0),
(0x171af5b1be400b7b17137fa0ba03cefb0cb82fd702efc77078d62c83b94b,0x0,0x91e284822c040e2e9e1bd2222ed457151d99f7b0f5164dadf2fcb3266b4),
(0x7203268c34b018a9edb39dbe298339f66ef1a05d41474e4c5763088b89da984b0e8b,0x0,0x1d746e26329526fa1e8b2be1dbe739b9114e8055f11a1c244d8da8733587041cc012),
(0x106662e44a8f6d5137f18e5e87b6c8b73a180c2c1492ba63af488d3e3acbac64746592fc9,0x0,0xecc7dd9bfe8efec350ee4a1837d5baf8d3619413dc1d60ac625be7b4c6540e58a09c69c2),
(0xf433922937fb0ed68ff56cdeb6f5495bd19a71f36db566eac31933f5bf016f825632c7d5b481,0x0,0x3bae106d224f94dfe9684cf67bc928e1f00f7551f0f569bf006f4e1518bca0ec34ca72c2cc19),
(0x4834c17504aefb5cbeb85e158cacada3e8177e9162ca23,0x0,0x0),
(0x2543ce9ae35201df35f2840d0fa54b99aa82337acbe44754233d03fd,0x0,0x1b4137cdc40c6f9b6d43d88d51528d6b1a56235ebd62ec0d8f194a8a),
(0x1b8ad44da62591030c96a1413b7f9063796dd51a5a5410a3c7bf05d887f9be89e9d,0x0,0x137ea99d6347a5e63b938a1692aab1142124af1793910dfa6ecb80d476fc664c7de),
(0xf437e87d9376ba43672063a36c1556f80e1226fbf3c13f84be4eef688d8d0d72845d13685841,0x8c151707c6298017ee1c70a335420238e43fd4e4d8b52e3d8c7ab186b0a830fca48c7ed430b4,0x50bf009d25a85eb6da60fba9cef40f6ced47bf9fefe6ec8917852cc4fd33a00e6b375aad37bb),
(0x5be865a6328038ed950c3c0d89e3b90df4cc53caa5f8a3,0x0,0x0),
(0x25e820a1d02b6575c73c1e2961cb9959151f011edfaa00c51252d0c1,0x0,0x250d0c33a6d176bb9913129504e11f2b4e0a91f1ec70d2ba20850cd),
(0x1634a943e97d13faeecf54f62e6065a3e3fa876799ea9342fe1c750f4df603fa9,0x0,0x2d3d1d053c1f133a52dff55c576b30f214c7a8318ec7aceb1b56f4ad88b80b1),
(0xf43af635cde3724dc8c790529db2bf72f35049b3b11fcef05d15f3099681c1b79ce83a2fc341,0x37a6c0baeb0e6f3d4552838f10b77a9dda358f6b32ee433d8875194629b4f226daf23417e7b1,0x685e42ce9d0fbe45faae6e661c62a8b79f25dfc3408490c4a831c03c28cafe8f8704897f3f28),
(0x8652addf22ba97c6b578ec32bfced697ae25714ffd7a52671,0x0,0x0),
(0xbb9cd1b5ced125012995512ccd8412438ba7f0e05ae7eda45f85715a5,0x6505482405c6ccc34cc6990858157cbba9d07d74cd624ee79d727f23c,0x94968436dd477353fde1adfac9e8f87a52549991b0b1995ba7a5e881f),
(0xf44943fe14c499be9a1cd53dc048d61de7973e01e330182a21e4f7e62b5fae128942adc4c441,0x6e53d539132f37478cc86f8851e5d62ebe0be6eb37773d45cb5cc523219eb212c062277cd477,0x1df2e17dfc3d6da15a344d5574ba4891922ca7c86fe33c96e0aa1b422cb98d5959342bf9d69a),
(0x6d3e6164cbe5eea8fb6ce2cda1b119a2ced8e087966153e859,0x0,0x0),
(0x1a56a3035e7489654c8da7d585363facc51f30b6422feae2d2190f85a9,0xecbd95d8fc56ca197c747f63aa013e30e74f1aa8601943b25cef04ac3,0x7df6b65903c42d836cb878b10775bce075231e47bd16c24f47c3de7d4),
(0xc879b57822aa27933643e296b03085872a44fb31b0443d4239365da2b14925fe7d,0x0,0x51833a2889a090b59687dcfab43c51d9a6c3ceaf7ac9d7c3f03fb50add53093d77),
(0xf449889e1c474b4925da448940070ee3e6d4caa58f508f07e7272fe6721966f27540b32947c1,0x0,0xd4578e2482e23aa1a749db1bd7815d389893f37a76943db8777dba83c39aad654ed6f64d3cff),
(0xe2cff0a3547c86228483072e0a8b1822d1b5b94b409d425,0x0,0x0),
(0xce9e1a1bed8631a6a0105c6cebffaea23376750c108000030eb764b3a78de0b7,0x0,0x94bff5188dccc015ffae8a84ed4e09060f51e98bd96b1179755c9130766e0c58),
(0x301617130e6a3a67a7a1f6c6a07798104356dbf50713106fdb7221cd2ab1abda9c8f29,0x2dae76cbc816a46991df17eb8f8e38fef47178c51fdb33fff02e0c8d43605d5979e4be,0x6b8b34c3534c61b7b01e89aca8c188b22b3cba64a8498c8c78559915fc0a5d6cdc685),
(0xf450d98f3ee432004284be13866184b566b1f4ef790a22a19e554f9b0ce65add3a3770f209c1,0x2efb453b87a42ddf9ae40335f5f5d9f4397cd08697047aa2be5b6ed6363af352a92d01e552d8,0x86e4ce97746c6f22923275e1a61bdb0b82d028ef0aa32ae4177d314b0dbb9fe9d7c3f0c6b6ab),
(0x4973df2851772f960fa73c9e67f44b4011b51602d,0x0,0x0),
(0xeb6e02873c8395ca51efe6aaf41bc7fffbd5db7fa9edef9686b9,0x0,0x3a67b5c6e9ee976fe05acc4c62945900bc6abd36253e5d229adb),
(0x521f2ca7353aaf02f93dbe0a99ff0d8ba20bf157da25662803c460134d89b7eb1,0x2f7885ad1c1bb4814dd88f15db0e26ba93ada35adbfdb156eb239750ac3ca6b07,0x509e693693326de4e84d9866e176f0acdd151da37eadf786bc0c589f8fe2f1dd5),
(0xf45cb76f0404c96d3d3ad8c9cd40c213ea7edf28c04e893622ee34bba6fdc1268d20e2308901,0x9cd16e2fe934171bc8632e0ece31717aad9eaeb3abc4fc23bf5a203e934d1282cd791dfc8a12,0x16ee567976757c50c4fc8e9bcdd2348442507efc530e65cb158d8d167486d5163ef01df52e3f),
(0x461daee0781ffbf3281d5cda72ce92e2959c45422b3e719ce3,0x0,0x0),
(0x161c779953959ecaceb63d3776fe22f8396f6ac549a5f3f8eea1e5adeda5b583db69,0x2d1202e11f4d0548a7ff2114bffbe982dd69ceb6be59d073bdc6ab580f6a57b79b1,0x1528ac0bf0940faf5c11998f26b547d682ebfc3c00aba3ef3ff1a6591e364e075f0a),
(0xf45d318901848baf79d397bad7a1e37c1feeff2e12c50f55c86a9729aa1bc182a3854e02c081,0x47efae59a0ffd3dd029ddb4b5888315755a7b3bc0ae8e1852e6fe7b729b9c3fc605dd0435bb7,0xc5403a43700d8d4f736033115c2ad20d09c3747e4e6d9e0dc094d514edcb17492a81f5298c7d),
(0x11921fc2b0b23dcce1bae721639f55d8a195f818ddb05dc57f9,0x0,0x0),
(0xf249a43da0edaa2478d5e5d4bb58256bdc6c568e60a821a9000874c6b92dca3501,0x733c3152e269e689d782c887350bdbdf83aabf49ebc430b7a7c5b5cce9fa61f26e,0x25cca287577af5c0a20d885c37bd2ecbb9903643c0c5ec559a2a74a3a5941f837e),
(0x63f7a263ed860f534c5b40f3e5cc3e70a0c269caf2deb94213c5b516fce05a886992e9,0x11d67312d2264e1e571565bfd7e5b54e8b466f3545dc4e6ca91597aef303f1ab7ccf6e,0x44fe9d1a17d2679440b212b2453b1fd99f77928cd4258b44c2e8bf7f8cab8570f9b7f6),
(0xf45fb4495ea10428d21d33904a064be0dcdd5dfcfa847faaa54970d0f61942c60eca505a4681,0x12041ab7e12e7611be3f2e120228c96a8f7671e4ad0ad57006cbce93265db3f64714cb568055,0x100d7e0266d68f9c713c496dad7ad144c2efa405309239943c3ffaa0964a28a1c2be20204dd6),
(0xdf1cc36e5bdd6c3f5a7e1e7ba0ca81a24d6c36fb48631,0x0,0x0),
(0x571f208d84826dc9afb78d649b9f39402345a633a8c78c04a013ad69af,0xf448acefacba27006874e6b934d3568f29b7e39b293502e42ec0d602,0x1c11897790136db93323077d0d1cbe2b7f86ca8988b254f1294d7e5bd6),
(0x292fbbd1d2882694b8fb4d6345617a14fd5a3e154ef621fffd9811bd9f9e24d0b,0x0,0x10347511238eed33bd00244473839d985cd5de47ae541aa17d8b171e7808b1c1),
(0xf461b0f9546fdd6a5664fc84a3eeb20f6228066c51f99e3957356f8c1e5b797b8db985250501,0x0,0xd741baef13ebefbab79660c4c7a02b544d4fc8e0cf5245dacdb46cfad21d152c10944a90293c),
(0x3d45e8ae61f1c850e3eef5a27e679b68f3758165ab8f3786e67,0x0,0x0),
(0x18e95bad08b38ddc0dd5072949b1034ba2d4b3db9262602df6442447253,0x0,0x113da7a8e87c12172f4d89bbd19692812e10e41e3f21ca30895fe77e796),
(0x10acce70e8bb1aec6470c90e4cc1e52a903e70e51731a783c0414a6b7c270521dcedb41,0x0,0x5ec7782af0debee37f9f35a0a8fac6380f6c756a64e11578561530dd6f89932e3c4e43),
(0xf468dcda6f30715f5b2e1eebd88cf7311cb7363d9d5c65089f2a209a22e715a58558061d2041,0x897add060db35b1c468457226d22420453bf6e31c1958e8af1fd85ac9f5d91ba943fe699175,0x8c812f5cad7caba3be5194aa055cfc445282e36559a7f8ac39f3da698383dff48abfc9300b6f),
(0x2cf10a58640d61b7335827ec0467f0c28055412b37c6b5f16d,0x0,0x0),
(0x79bcdb6ae64009545ee574ce7c61c662a4297f891430add46de71c65,0x0,0x2ef2b8a80e6bec737089e3f406c8ce3bb19d3a0137b42c3334ac78bf),
(0xb69b492059600dfe8e582f35ba930e38b0e112dd02a0937c81f9895db,0xad9f4fc55e0adb6db20ddd39f066e9526ce194a607ef3c0d859b5b3d1,0x2d368be243275498ac2bc80e7a51117654fa07b5bab496421468a60d8),
(0xf1618898cfd3922eaf2b0b1efd9f33ec87cb1f9c63e119a4ff22a5a310e3d003adf1e1,0x0,0xd286af09c6dc7f4f58972ebeaf3e2154c6c4639583cfc2d52e588a07beb89f6666e361),
(0xf46b2f91a2231f0be311e10b11b6ca9310119cf4dde7ffe657037c86e8706aa156023c5b6241,0x286c0cfbe0877cdc028399237efa325fab9a7812f77859d270cfa228d2869cd6958b88b155ec,0xc894a2a20f91a8a35909918be51b80bc797fbe18f7923b0428a40edecb559cf38118888a143c),
(0x461a6bd64929d2dcc9699b6e1c39a0f0f9ac09ee2e7ad21,0x0,0x0),
(0x2f59936fa874fa471d9819783eec1ee460e13227333ade080bab8e7d3761a3,0x0,0x816c63c469112785e10080d2dceca11ab722185453691671346aab29c8381),
(0x113a33284be62f5f07c06aa443c4a06d4704f45c46f516b1ffd5c34edc2ecdb21d,0x0,0xd4b7b217405e85fe3276cbd8b7e57d8fdbcef10078a701293f460d13a33dc8156),
(0xf474a8e7457bcb27ecc435f9a980b0177d6b460cf00a5c8f69790fe88bd349a34a8641d23cc1,0x0,0xc9f4f0291c9e0575899406ec8b29a274ca95207b9898d31c0285f8649c377f6f8fd924844f5c),
(0xd3e106b4d1fa48fedc913319d64ba936a61e2b5e9f9fb4cb,0x0,0x0),
(0x3141183700b2580ee58c51206de30e03c13ab4d62cd0f776df66183d49b,0x0,0x1cc3ac8463fc8973d5a0e6ec54eec16647d104197598ed111a1c58015ab),
(0x3825036a327b4b007b090239c742615acdbf316eb4e776591ae06a08aa3f6d,0x36ce36e7157492eb0de1dd410da831cb4b0a6d57f8e790ea789210339b7648,0x1f8e083d06b5384ae4c3e995203aa05fbe8d2860077e6f561e482616f03a13),
(0xf4728798ca446957216ee43ff6fb29807587ae04b0082a9cef1f917b6358f7497cf10d69eb41,0xae7d753273bf9ea311e0950c381130fa2fdb312f6209b8413125c83451193f6728950a68a69a,0xee3497219ba1bb09c9e78c647c1ea4e6f6e17e722b7e842b45251fec977db893ce67da1da4b3),
(0xb52207d4c9c4340019f29064677803be104d25ab099b51,0x0,0x0),
(0x20bdd6396fc86d2d284f7d5d3de239f7309e96c4e9d631d29c8a65,0xcba9f3f74c22b8f619f56fefa7ed02bb5436d53a6c4db20268e,0x16676ec23f73e709ac9f4b9882251e1bf6d3b91e54175766c55948),
(0x1dbff476914a9178474be20f1a67c836ce77e08416bb9b2ebc92375a229ed6bfd,0xdb2449dd026b89dabd1a85539dac4bbb3da30dc2b167e1c2c8d745ab6622f4c5,0xe3e5b72d3579d6a4eadefd5da4c9756a5c5966c070e5b01539b4d998029cefb3),
(0xf475b94d9f40e4d56d5685ab443aed9f7ff3c6f6ffc22fbbf9be11eb10afa3d1400a7c4629c1,0x98523972e6a05c484cdf5dedbf7e2609a556f76d371a4e102d0bf9aee54ce48c18f102492342,0x65eafaeb9f92fff264950d1cac0dcbd6a7f49b8e9b59ef6a6d1f1029f7ee20b834adf15a9e05),
(0x3687da76e0c76b7f7af2db0159cfb8024a431a106a43caddc19,0x0,0x0),
(0xbaad69f2404fe6ea788b4ef4ac93555be06abd537f186bc528995632bb72d8f9,0x1325e2116151d9dda06e207cf2c080db5197d7283fa0fa9d0fda2285e32f2838,0x7e4c0629c23bfb78a08728fe5ddb2568bc45105f8cff4a07fc97dbc551680bb0),
(0x12ce5d1612bb602f305ccd21c0357082cbd4ca7b8ce86d4979b49df4f0bdab56e89310b9,0x28d6f4a4e392be333ae28e21a19a9ab28e3445c7186426af77f7f6afd4ed1f7a4edaffd,0xa3279947c3fce51b60b36fe25ca055d22ebc504f4865f5e8e0bfe1ad54a1b9f4648f9df),
(0xf47aba1ef383e26574b66ab6c2b6b6a459ce49a6d0221b69180a50f31bfba8c8250b79d25401,0x581e2bc6116c551799494a1dbe5659bbdd814cdf3ef7e591bbb04b9cc1f654a67018230b1200,0x2229cae9e4d75323f40bf5698a47196c6cdf96b213ee27ef82586f6de1dd8030c501e483fff2),
(0xe2aa0948c2492ec9f51bd96398195b60f45906509d45672b,0x0,0x0),
(0x60e091cb9e3389571c15d471ae78c082257670df0b53135d04de2b273,0x2498c8c3b7517ec0594c3b61dba4463894e7b32289c78725896853bcd,0x2aa1f229f45f7c8dee4f552f81d4bce8ed22ab8b4d48987ffaf2c88d7),
(0x3f84f5127da459d6d8db51fcfaca773626df7d1a8ed454f3aee337caaf7b5d2e3,0x26ec750c72cab1b3cfb81cb9122a9223da0dbc7a5f2d22f4a57e616fd33adcf4c,0x13e427625317a1031ec8789343231286d7eb17f6f805fe9fa5fc85111d61894f3),
(0xf484258a6e0e96e55197e5abee7b3edf27ca83082a9d2e5f8e867bbe82845b6540f61ea536c1,0x39947de180427e59d43181d3c5e4c1b59011b4624e4fa441a3e3964f71ee92af942aaa18b1b3,0x3f746cd743c25f731c47c7690342d6304e38686862fda38e6775554c13d7704c5eb17b49e8f8),
(0x579e4edbcff593a309d0529091d2dffd7aede936c67a1245,0x0,0x0),
(0x4508e73a08d60996d157774d91269cf4506b7e5e9d25a1383fdf,0x0,0xd9e7159dbf86ecb929315c6cfb1d530bbb329f5b62bfd5702f1),
(0x355856c5137bf2e641dd8a65d732bdd14dff900bf0b36b5263490b8852e68ca7dcccc1,0x0,0x192d0b518cee6e592148f3c02dac74dd8f970c68c0dadbffffcbd9b0497c6df8a62021),
(0xf485aa8da7ff412f01953dcb3fd75b1776638801fa7e0c7da01c9daf66a6febcea9d29232981,0x0,0x18a7e3db9194c1aec7eebd83dd8c2fbe652c431d92ae150001901bd05479dad8fd5dfe46524),
(0xba03ea7bb8de5325a7d4fca9b5f71c8d68ba38354d251,0x0,0x0),
(0x49de1d7226dda98d618d498991c85cea39e99480d2ff81291e5b0708bd,0x0,0x432406541b80ae4de4eb023004df965fb8d18aab2a8b4fe42e636912a5),
(0x227d472f5a54d7ef1b1df5bdbe7c1c29d3af76791b45d1a1122f1dd73afa4163e12d89f,0x0,0x1052626b703a2080cc83ccce4a40580b6f7781eedcc1c3194440ba91347c6b52d447bc3),
(0xf4934528b260c1160adaaf9e5e6718b337aa34c079b56b218d2bb3ff1fc24778be75739b2ec1,0x0,0x683db6a889b3d02a787467578243a2d2caf69406b87a86b4bdcb7850cbe129365c345afd5d94),
(0x50cb58744474590cda7e1178675a83cba70237d4d20efd29,0x0,0x0),
(0x232feb669c03c8c5b942d339be3543c770166dda741abf84e1edf0f737f206525,0x3ac70d038ca8d21f0159a40df5277772cc678429da7e6f79e0c39bc786781880,0x15d98d97cea12f610ce1bd43cc5c7a292517e23286f5393ede01e3b990fb5ff84),
(0xf48da2121b6b92a8280d7b07c0640fc400a5c022ffcced6d912712904002ed0ca5d28b957501,0x78084cd094d379b2b1bf399981954bc22c68023acab4442a3170907a5a76fe516926123881f3,0x9cf1d6967bdb19646cf98877f993470fac5d17a7d7b79d75629d55e39fabda58bff29acfa7c),
(0x71ceacde1244a88577f1fb25b5ad3d6502da52a51b3,0x0,0x0),
(0x3b6ed215372cfb4fb13c66386ce5eb3fee28fb8c3ae35cc6e71b,0x0,0x71c28fa773ec9447d47385e9c288c86366e205570c9c7b4da19),
(0xd5370f1c46e7d2fcdb072584d1f77c30337ea719c90429352b64270a68aa3f7,0x0,0x8fafddac9a7c0ca388c0c7b429fa66437ff410f4ebd06193117ac534c152930),
(0xf49407bf3ae23ebff44d5afd2158e3f34934639a70ce3a37e6ae0a4d5829b69bf48c9ffe5c41,0xe577300974b30bd905d7ccf4c871606bec9c5f42d0e7dde16ff6a49cd0a3ae47e3d48bfa904e,0x912d08dfa1c801cd6d9451eb84b2b67841ec917d48350a44404181207454bf0af5e14ec74b87),
(0x1118b7c1b7924cc972f6b5821ac9c46db71c3b049a791ff,0x0,0x0),
(0x1bd0ac20b346970e2d3dd6e724c7bf34491dfcfbb925666f040e1543f,0x0,0x5851753c81fc9a507f8486214ee236aaa339d8fe448e5f15d8180414),
(0x390ad858d48e4d48fd7ce68a60530f1b0282abf6b8e026a768d7503f120d8b351,0x0,0x3062fddd511118f08128bdef03c05c0597cd3bbd1bb42e78720a77db188f14b2c),
(0xf4963c4d8215bff058715db761f7f00188142c857428b6fd2f68e18aafb2e5ffe945109f7b01,0x539c4a9295e591764bcefdc5b4ddd8daf9b14989da92f3c4fe9e34e9008e15918053ada1ff90,0x7d8e3e16bb78e24e71bc838b0c6f8209bac2645f48437da50fc2d0e52abdbfd701e4b4de3fb5),
(0x1b5e269046af0177838ccd2a5fcd175fbd6587a185,0x0,0x0),
(0x8e9e5f9e3cd8e90779140775835ecf4f4d4cb465191b5e2c2db2ea1,0x8bc0fa64e508599a65d54795ff1f4026796b676f79026915078c704,0x529253aa531419507707bae046038dd0dda989132b549b3b42426cd),
(0xa22c389301cdda64710b6d16c907b6912629d0906f8c50d13d56741ae1a410211,0x10ee1d046aeeba08f166e3abb5ed6cd37d87a9aec31fcad8343ea9971c9dcf7e9,0x4d63531c921023cb19f119004a728d4d7f2e53bd66ed1b507b5e047e030a5fce2),
(0xf49d1495f1b80291b9ee9842d149ad3af7a3d16141590dbdc232d2c9d8852f8660694450c701,0x7ee2be9e41abbb8b72695fa651a57426eca3d8dc32e5fc49983fdcec10af28e5976cd95f21bd,0xb3d063fa3f156634dd5ae805389834957569027952b72b46e517f862f0c707b7be22ab078909),
(0xad2acfb872bb4789cd5165888bd9f2f50c837f59dcd668d,0x0,0x0),
(0xeb0e79d4fd6de36428479f943a68200ed2708ec0945ef36ea8bfed8c9b,0x0,0x88804fc7b10cf4e87af4c1488efbb0ad7729db849c15188ba3438786fe),
(0xe472409de51165481e39a3f26247a470c0c4a81de868cb7f3b8bb3afaf1cbc1,0x0,0x2f5eb108d6b7626f73cb2e3d59e0f7c4fea03da12c3f719b0ee77e1f8b9afee),
(0xf49ea2ca67eb79c49cb81bf0b518dcaf9fc06d6388b3bdb6977edb4f3510627cd92f6a20c1c1,0x7ece3e0197c902db1528d9851fa18cb19a3ac762bad7ab57a915559c35852119875335819fd3,0xb211e9213a30b50933947b4a750da917e72f4e94f635f807ebfd374493d9d73d34d8900ef73b),
(0x42120f31ebe24a0b8f259370e49f4ea1badc3c40e9f868cf1,0x0,0x0),
(0x9ce8e071bec2c3fa1437a7adcc98c226e560cece9e522fc3672b13485,0x0,0x1af855eeffac4c35453e1f659c916d61176d3b90ae79762b01b9f1ca7),
(0xa79391c3fdbc9f18533bee18cdd3efecefb96e5271f7687a70d97db8194dcbb604d07f,0x0,0x78a9e3169a5db846808b2021f9852204540875c1429caf9d1b58b614682bfc67167aa7),
(0xf4a61998306466c9ffb973faa223b5d3922b726b639c070ccb2d24ecb3fecef550679d5efd41,0x0,0xf149dbb079da9b255e258eedbb8769bacfe6671a75b73a4a54473e257a7153727ed18a6a95ca),
(0x69ef97f313339cf9735b129dadf8d6b4e444a34ef281c89,0x0,0x0),
(0x42524394754af4cacbae63947eaf1510484c5c2c912b7178c08801a469e7c6031,0x34563ac52032710db16bad98099abb449696d64b142ee6692e11bfa30ec97b70e,0x2aed489de357e8720eb391331f796a9a27a0565f95389a468315376c8ea1db5ff),
(0xf4b4cbdbf2e99882190a977fa9742d3f6af093fb25e66303d435891a6dcc7d9569684af990c1,0x27c0965dd891da216d42c7f93a348795fa836fe73c6dff7c70d6281ef1ae3ea0b231de9e3042,0xb3951bc2cd4882b040883001d9931de90eccb361d0fc6014b1993d1cdaa17bc2afd20c900019),
(0x4afd2d65ad97fa4a46c845f24f099caa572a527481878e3,0x0,0x0),
(0x8583265759e82384e1cf366103b4ceb67139f4983c6724ea955ea76c5addf4b,0x16596f8a7462cf7a11ae5d5e59a6341c07e2d837c97a2be3c54e0fd0326079b,0x1de66791a3455754b851e811b9da3e483ddd8c6b59ab41065c009c5453bfc4),
(0xf4aa8e08a63c0d2557a3baa474b4a85cab5b2a108c0f6b5fc5b4a4b8f95ad0cbe75c422f5381,0x6c1bce3a6e93d6ec9719af55e418ce968bb71c9cee7b5a1cf952f0b22c730e993dc7408605ce,0x29c5c176c3fb053377f59c18f8183de72c0a1015eb95f9208b2d970854e4e9e460f75a71bf57),
(0x5885bfe681ff6166d5375b8c50606b73108afaa35f8a3fc613,0x0,0x0),
(0x11c66645f64c18f6913b87102626e23651d412b96e47d5e3dcc65e9b929,0x0,0x794df347f3b391908bb98140953bac9cb2d3b302ab0f90d4e1236b3134),
(0x2021627b5d5a6d847495c3782967cbca1e873ecd095cb209473c235c3cacb727,0x0,0x1849c69bf5e2695551a9eab2ff0595a8c80eeca8503a5e96f06f81709d0531e4),
(0xf4b22e617338666365a57a17c11dded974b1e49ae83cc0c2c2911d2abd97eaa2f71b4f0c0f81,0x0,0x1e55cce94b8ff505ec447f2e6bf1215c4c69bbd44660f1c41d20b0eebeaa84fd930cbf93b6b),
(0x3f88a71859e90fa477c66811ce9bd99726ddc702ae1da54e0c7,0x0,0x0),
(0x1106937b27581f79178b07f18cba8e67d27d3a80e46a795b867de2bd07334cae83,0x0,0xcba4ef81f0b7f3921c0e304f488c86b77235ae6b1e017759e6e05e5a6d119553e),
(0x678112162b260efe3c391f9577fc3d2d8e6764626280fcacf0af699b52f4485992b4898ad,0x0,0x2647b23a185ef2932e65d25511b0bb58c629c3e1998c458dcc8d704915ebc650c2d7f6530),
(0xf4b5e802e983baf293e20dec21ed1ba3f4edf2ba906a2a88c7aac30beb0f16a5d39fd467ab81,0x2c662a4e273d00f2ba23436678df57aab987afc11d139c2a865120bbda924275f26fa93fb431,0x7f86fb66218edaae2ca5f9eeeb14385fb18f155596784e2c29771168a76df8ed3eb237e42f9f),
(0x763ee02af6d1404c8c008d749b10323bcaa9549509cfe5,0x0,0x0),
(0x6be0680db1b342bbc9de48e91933e8cc237016fa69f1ec0d4673,0x0,0x68d7c95f5248ee2e6445e751fa1ed407e273074d49451765ee6b),
(0x4695604d618e574b2d243692b23fcf58e11eeccd3c6c2d1b4fcd1b6bc1,0x0,0x40428e60fd674ed859ad0699179a801fb8d9855184dfc89347ec7a5796),
(0x1b9a11f4c29245aae9db154745ac6bf9227673be971a2b7472b0eee48ef99d,0x129dcd5897e3ac6c801fefb162dbea23dde9bc4210ef9a6adc2404355c1b2b,0xa6df81fb338fc2c0f9862107266908277a9b5b512d80a9cc9d4cf8635369d),
(0xf4b6278756396e549895514d62b2b5fe199054bca771a6511d5d1ff89cb5b67de29e7fc84ec1,0xa7da3cede547e7db230552a3227215001b02f9ab70a31753a4d4192b5b7b9cc85315c78206e0,0x2963fec1bb13a7f36df5ba091d69beb729928995ab397ed15d061a6eb66ad66637622ecb41eb),
(0x97ac5c7d40d53ab8d5c35085cdab41c3550ff19fe126408f,0x0,0x0),
(0x3a66379244b455f675dda63067d20585c68b766e425402c0dd1b99,0x0,0x890ba8344703a07a9c1ff20ee529ba5e563bae94b0ea2308a19bd),
(0x50400e6b71c4d097d66218a3472f7a5f2437ffa0040c0f3ecc4fb1abc8a2f1d45de9,0x3b04d7492cec7d9257d1b432c12c82397156ed3b71dfd145bcd26a55f10799d83b86,0x15f5a412a4c48047e86b7155680581d37d2deec9db1f1352bd31ec299300d01d6a7c),
(0xf4bac7925c8f4d13bba96ca2d768a87c09efd51c4958acdb38354e5655e250aed1312ccdbc41,0x9621c28e042c06815adad850653bdf6fc4c989f58e9a1f75075367f0fa013c0d03cf11bd5de3,0x9c8e49997c06a316f9867b58b2af97c1d8b4b15e179b019d9d3caf189411fb76ea67addd542d),
(0xbee83a58c80223ed44c49279b0e634101a67e8e585bd,0x0,0x0),
(0x6df35ee5c17c547fe1bd33f7239052af772bed24ec9384274a09de3c8fbece5,0x0,0x57c818d83793e6e839d4cf6149939cce4344b72a5cd92790ebec264fdda547d),
(0x46530d1b8313e5473283368cb9ce57489694422eb4595feba564662ac307d983b710f1,0x3b7c61228999f3e699df865011593d33698fc2ab7e3fca52aed34e8fd8e8f1c2b4b0f2,0x24fc36cdd84e88f2655fda12d6f1b902f525d7478028a9f3c79ede03a450074685bf1f),
(0xf4be98f2786b9b07ce9ed6d1a11c9157d3179466a0121594286199f4d948de00c6b7c0ccddc1,0x4716220f406b6ae446b1cae7dc4e471f04a08896584fe1c09683e7876d5eaedc21ab80494393,0xb2606ad1b7fd8e76d5a685bc032aa574475e6f43c985b05998d6c4a977db65057b4580eb94bf),
(0xc629178ab7ea9e24e7207f6e48faa01de294b42fa602bb,0x0,0x0),
(0x122d221224497f2f545d2c1658e92706dd24c10e4b536014c2f0db7915c4bfb0f1,0x165e6f05b65627c392894994a3a7192d14f99685257de0c8966fe9b01043965a,0x7cf22564a84dd908de4ab3e3249ad2b39266042077e467906ff433bafa8009343),
(0x15a3fe7c376c4bccd761bdc5352cbed1d3f80d4db670e1fdc7b0e8b5037d6979f2542bb1,0xa2702bf2bf79f2608b2b0b33719fd23a2a5bd5bb8846c0cd385932d9297bab8537286d9,0x938430e9f89c0a02f478dafce9c2fd38ba0e6dd153f36b3c8116a22c50bb63424cb31f6),
(0xf4c1d3a6224ee4a67c14c473c9d35d07e86544c860d3ae9da955bf0bb7deba05c56d0c32dac1,0xb7537e2570a943e1e2f6653732c2ee03ba1f2b49e26eed47e93df26c724f206a71ad6a78c1c0,0xd01db7f96065c5e416887414e10787c963a302114d4decfd03f159a3ea99a08c8f1e0a7b1a85),
(0xb3150f596c296e4f852316f903b00f76299b4d5fdba370b807,0x0,0x0),
(0x3e90a79d19c9845671f1d2d577fa28d319e59392893916dbca43f669d08f37f,0x9f7bf29b38a7d52588e81808536c049e43c4ef615908a9c9375ea5c85ce633,0x2e69b03472d11b6b62d20115d22d95f0078064866771d3249c3e53c46366227),
(0x122a399c57d09de2cd336b19c09a47c53ede09776c0d3edb878cdb3f3c3c4034ec183,0xf8601fa1c0faa207920581d57e4febbebdb66d187df43d482eae8bf9d5e4938ae08b,0xac424a6bdfe7e938d4dc29743bcdf52019349bf50a5dfc125e567affa12d3a42dc90),
(0xf4c8e6821322af466fb45336fcfbfccd452cf63dd52de078f290fdd8382214f9902441270601,0x7937e3ae2cd577a40ed606e46032b9699a8a32c1a4b90dc7563c755eb3b76771f901192c9028,0x5a997be15ac6fa5f1cded7521aa1d2c4db435e667c11d2c45da14c530718c28ae1e7f4c1bd17),
(0x75c9db42f92b4686cd789479a22728f023e8e94ced38bab1,0x0,0x0),
(0xa658e67463859a1666fd14b82ceb41858c20374ef2cecd5e3e7cebb44f3a54c06a361,0x7d6021cd0fdc8b45d2a9f55733d83f70471b382def44c336f65d8273dc4e0d01f3cd7,0x2a9ac5b86bd6b5fc042ec67e8f64510a29c29b83eac3989c9bd5c15c0909d1064d31d),
(0x10e50767d21b91a64675b41ab48fe4a79039f88a387dcd1c21095e455adcb8a36a3767d,0x7e0fc745b57aa7016e3c68f6a3f6d6933b1a5bce85dddc7a1c070c2a61a3d2de889f99,0x27943df087d75e882a9937dbc16e4c2311e7dee7aeec4afd43ac1dbacd68f354154f9),
(0xf4de29a87c12ee6181e47c79cd1b1cd9fa281724f781e2fea37f59897a3ce89c513230f32a41,0xb20c5d50113f732f9ce9ca44e0e8117242be4dd9b9ce294a17798492ea63f0ad3a5b3d75ded7,0x54f18d91282a1882d5e49f622ad4285a339037b55e620618a4e746825a89bd26b317c31a66ca),
(0x4caeba8224e0b6a451f5d730d585b0ce990801c64de0b6cb27,0x0,0x0),
(0x4cc82ce8511a94f5bb84b1b94d617d9449df927a6f1467ace9af83cb4727d9,0x0,0x94715c2c12bf1de87d5f7aa563d4ce935638e9d5beac4a2beb637e25099e5),
(0xf4cd9c3838b1bfd2c97fdffa6fa3c2e5c98185b5a2a127f3ac0b09668a4f8990fd6fc01d00c1,0xb4cc589222ece85caeecd323ce429328fdf34d3370f9014ded829443760d1a948250fe842fd1,0x2d12589fbcf9269b77c8ed509e044f90e0064670d89da699b95ea87a8d50b03369d1d7d737f8),
(0x90ef57647fdd9ec6ac50e3f51361b04faaeab20dd,0x0,0x0),
(0x2682da1d26a5658a2523775665c8409165d397942d3ccf5189db,0x0,0x214b989cbac45a5d413e6b6d9baf281f5199b9a4037ddedb00a),
(0x3c7c72b254442fb5d0fcd6dd8cb84d67d0ee6fbfe11488fc8b4dc8a90e55294a1,0x281969952ad767cd6740e957f0ab15ad4f89faa620bc6373911011fb2717ca6bc,0x27293d993dd6fc33c5635250c8d392ba7bda0d62c0c25c359e54e9ed89adeeaf1),
(0xf4d616e0574ccedd6e082952b3cff0b20976420ec5cf81b223d5d90a7a6ad10751c8e4627ec1,0x6b6cbb4f731e936b5dbf1a31b20cc2c61e1a1eb1a29786e69ba94ccac88aaf9036b44bb6d53,0x7838b8d98ad4a5eb5902c8badc4cf9be56f125cb1f872d929db8afb201aa8fec3e5fa5197c08),
(0x3c1f89cebc41bbfbcf6dd0506dc8d97ab2e6e21b5,0x0,0x0),
(0x37f7f45c285f87fdd28725e6722308ccdde59a389737d9b66061,0x0,0x261720dd5f452294ee71093ad0297e7683d5c66c48b9a2145599),
(0xf4ddb623f0f048de559a1d1a53ae9fa478b059f3a765801197133bf9ef15c52cb5d4239fb0c1,0xa781f9795b74a9b9f0f295759cac3e27e4d7a333d61f19ce82563f482e114a4b0085a0808249,0x37ae7c98c9c1b23de7e2352e7ffe11e4d01f203d15babd3d560f7c7b10c1a6e0289880c312de),
(0x60725b244084dbf6201a7b6d3a3bb6f2ab56501766fa1,0x0,0x0),
(0xf5fa800c3932727ccbd5638954c74570953a6472de61b40de0e1b1e49,0x0,0x3bf21bc5a17e7e5aaebfd6d912f07f4e365e378e79f0e3f0f33700b33),
(0xf4df684c153d4326ece3f9c88474fe7ce3367b27753bd2a222791243f8e85ba8239ef6002bc1,0x0,0x64747b5fa127ca24cd31a2180f8472bc992627fb2aa5b4dceaf90fbce7814b02d7492b1b583d),
(0x2831076a7b201d006d95cd5f0442c2f186b109e84c954023605,0x0,0x0),
(0x25d64eabf07ccc3421151fd457e5f51aa57558ae752cdea5ab727d7005,0x14bab8caa85c11ed055152d6cc5957bd557b6d36bf5f5e8acd8c0a7032,0x170b3eef00008757204c5df2a0b2b3d8ffcaff884f3976612070d1e07d),
(0xf4e41a70a9add47793b2280ba39f3ad8626e939f156dd8eeb20a06d1e3444ef3efa562531d41,0x1a9158f29427f4fc942d05c1f52b02a6dd799995c83bc7f45a2296ce66a798358caa3f620007,0x69e96cce394c87ba66fa298670997081a69a1ec446e57e10bc02541284f529c54ec47666a114),
(0x38d98eb684d8c76a4bc15a73f99c0c068b00acf12d616414f17,0x0,0x0),
(0xc3f62b73691a87dbe23c5935f1a9b7d3db7973d2a743d5d7e16ca47e23685691,0x0,0x42ca527092877cbf1840277a96691055abeab83b62936c371f566973ce8216bc),
(0xf4e5bbbb376c72785a830ed54358e60197fcacd8571683376fae02dc58840725915e4044c801,0x31b676c7314f161faa4435ee6748e3395723ee99de36737f1655d03b747f51b52112633c66db,0x517f9b2e358647ab63c1a4c394718f985363b2922eb78d5184527c78d8c7c715bcc5b79ac7f9),
(0x7df89e0d11f3619663f268fb295adca8efd72f,0x0,0x0),
(0x144a1606a2db7faf2e7a8f567bf2bc2824e30c7d038800f8f047,0x0,0x43da437ce21a8c600002a7708605af3a69cdc69cbffd968bb33),
(0x104f65768fb709405f4e80a72801053e7d42185e49a85ac58dcb5e38826276281,0x0,0xa6af1f8b746a85557f52cc6861d5b6cce9a9406cccbc3e2804ca3ccad3997066),
(0xf4f2a63faead58bfc69965285b07c8b81c144d5671f484ff203f0ef6001a823e66b9544f15c1,0x0,0xa6edaf6daefb98aaa0ee7c97dbe070347b49a439df63f0d683a58a7c9d359bd100d6d4aab2af),
(0x3db962ca50f67036872acd721391f0e4762196dd0450877879,0x0,0x0),
(0x6b87145150eb6b3362e4c82715e1de1c6cb6554f3d7b3dd22e6becd35b3452b,0x0,0x4ec3d6ee4496b7f9a77cbf5863f381fbd291cdfbcee698fdf4d731c28e24b75),
(0x12be94f7ed828a04c9d92e65f8c37d6020f3ec90f848fb0a0341f6c026a7e67a232b8d7d,0x0,0xc399aace36af00f76c821fba9ff1fb2e166a2e679614846e707262a5f856d28df2f0150),
(0xf4f8ab0a730a6618389cd17b37298b06506916ae9fbd489009517f2e8d1a6c1dcc3ceb284201,0x33cc7c427e29d88be3e53d1e70e89d4a601903f28035385a52e8eafe6e405beb8ace97aaa8d0,0xe533bcfee831ccf41ea1db6c083f384dff429a4165b0a6bec34a4dea5f62d6be3480394aa333),
(0x175d67de3ea5d8e9a6682228c1626cfa2ec03651e186f02b179,0x0,0x0),
(0x388406e2436530ca56b35f3b6a1e690dd3d250cc92caf16080ee85cf7abb,0x0,0x2b639aa4d053c8649ffcf5bc4193f0fd9aec741b0f26700c7fa6bc0f5868),
(0xa6e45be14a729b3a3959398c7a1d9b3dcb0068f0426ec6d9fc4ce5f5db828dd350312c21d,0x0,0x2cdbcef2683d374a9fa77cd4988c2449d22d5c86a27782cb2d2ce91ecede6de4213998a89),
(0xf5001c21ab1a5e8069504bcb89049675a6928ab40d50f2a13a5ce92e4fa32747c0a5862d14c1,0x0,0x43a0609cddb02c2098ebe0451bb40c1f3b8b3633127b4ed45ceee0ab41da77010a20f006002e),
(0x3490d49858c8cbc1601796a2f3e577d5177a934b233cc85487d,0x0,0x0),
(0x8dd5501325ef7e77aed8777da33db12035d433fbddd4db14dd2b9c13,0x33fc2204b285c04f73d154236ed69fba5f799023f1405406ebc3043e,0x333762d853c05d040c2792735f3b729c0e5f75859ca45b2785847d22),
(0x66fdda5bce8505c5c6e46f590903581d1716f0f6b4a971d335918900305259,0x4b3ade556ed4e5e2002ae6b5fa362c65cb41565b8eee04c0d2932b8eba4022,0x179f980b7b1cbd48d48c29abe00079fc1a97b2a0194fb2321b977461d50647),
(0xf4fab1d0b4ace91ab6d0e01045e6ca9c55d5ffd77857bc5c14fe43256a36f14ae7d61ecbef41,0x6c4e6997fe3b248e6752820c48c2fd080fca7b9fb00a714fc3de14914b9dd584964ea9133772,0x63915e561d08d1d64ca9009efc2285c8998442168ba1d97806cd8409176ebc8ff4f35e345556),
(0x511a4d70e3c8daff4afa05a0a019dd26d51da6c6e0a4a9,0x0,0x0),
(0xfe6333dd932b4cb32d22976141cc80f44ccb3d7f87719379b44b88853281,0x0,0x578880203c589cae253beed71693660253dcf7fa13b32eaa8cfdfc0d087f),
(0x39989dbfecbd5f2efb381278d2ef5c5e41828b8022a060d24f1ff4e4a60936962d,0x9c13c0aeea5e78bb1529aa8726c68273df2e1f7ecb51400779b147537afbc1b68,0x1bcde185581feb8e9053f0a74569b1bb4ab99257515f9484eeb85fb8061cf9034a),
(0xf4fdae08b1dee66fcb0643772df9b36e583c3651dc7ab6e6531d1afa3b1068f6966af2d975c1,0x0,0xa60e113546d3bd09f965c7df8ce22125813a379c3c562d2a054c86eb0687f8dc1b4653bc1cfc),
(0x1312c6b8a720987390559b375f0d20571461a3e08594d58a15b,0x0,0x0),
(0x21410ca2dae5d1ddfd5b49dc5aaf5b2ff91ddbda3131845ff2f8307d,0x0,0x4269fd746a46661be991caf41191725db1d78333c5e5785b02c8265),
(0x244cb15c558f9b3c40105685e0199de75df38d84beeb74fb9edb08767c26467a2403ca0e1b3,0x0,0x8f7c8d16e1446a4bff7498b7b6e4f6cf85cf4b2e3e14e50a830a3675934a4e9afbd3864762),
(0xf505ad2f418957d6b06e4807a8ace9d9ba2bfb4012d98b4a0df977cb0ab64e5147c296b6cec1,0x68f039380d947749c62acb501fe0e142d5f0b2bc1c07a4b85ff1cd64327034bf9d3697a8e005,0xf26ba901132776d64640bbac1a75bee466b616f9aabd5a112175ab21039a121bce9dd0669dba),
(0x2f68bffc0970c774c7d776dd8619b6cb2a1c62d27b0ba68d89,0x0,0x0),
(0x28f926d22f1b7cca2e722cf141e6a48a4de6a38a5f68b5f063cf838cd,0x20322eed6336b4049e1515feba95587720dc832750b4c627729c13fa0,0x24ce4e93474976cccc3b3092cfb92ad4f870a85b9c59a5d375e8c9604),
(0xc6815a4d29c2c820c16d0f419711933f7c9820cf6ac07f132bc8f922c5b625feec89,0x55677c166124101887acf5ee94547f37d5dd5514ffe4833e0f50fd7bf682fff83368,0x460673796d2f870858c3f016ca02dfdc804127ab5c65d338f1229fb0d04c1bf6463c),
(0xf50abac85b1480dd105ef05b03f77295362b031568f553615c9b4754422e1eea88682bfff2c1,0xab67fa7b48386b9d43934779c6a0900c47e51b825b1527e6ee98f9ac2efd33e761f0dfa8cc85,0xe284bd9ba0630e76436b484574c2ab3c36fb2bfe6ea6c688d87fb1d4b6216966016d68e2aed8),
(0x26d670fc6981b91c0acf603b35861aec6b99cb98a7492b,0x0,0x0),
(0x6e0239ce9b05769b48502bf1ae5866f35b54a30597b5086d89a865f1971,0x0,0x84448eea39562efb54a48a7c6c13eeb5ee10705d5b07a5ef93bdc6d837),
(0x15f450b54add5de1711d38fae73eaaaf450fcd7ba9e6ddfdf77d4acc210453449,0x0,0x1f1a8626ee9e3f6ffaace491d7588f2b596d692fdcc1cd168ebef045497da3e1),
(0x1fe7054770c9ac6b985e76cc98071006b02c5d9d432ac50ada694bc2655d6d37c0f,0x0,0x3a1374b15e79d4dde5f655dbdcd2573ab7115d62f46262a9e526fd1c4c6e5886ea),
(0xf526eb817040d5619a5dc470411bbd7f2ffb4578a318813b664bfac8c2ab7899afa5b6141141,0x2134f2dc2c83fe3687d8f280167db10a6bf302012a35d9a6227dcf77406bd9a0b906e89a85bf,0x52ac6d440f25e65a8204c614741a38e21194113babc1ef7d4eddf95796a9a56cee14e93005e7),
(0x178ef8018521ddaf163f13edfe005c7b9aef08cef922d1cfe1,0x0,0x0),
(0xf56fdfefb84efa2c341dd14a37947ce2d8302e852c8d72f2fd9bcf06e858900ca5,0x4bfa918de60a39ebb097e18b5c5fb40628e64f41263b126b2694fba935d1d9d16a,0x502c560af592fd181beda10abd88cd2e21abb6409c3457a89c95c3de5ba83af9a1),
(0xf51cca2d25083645a46a50d38516b1a62a16410658e2cb057498bb49fefb3b351d95d3b75781,0xc66cc6d49583eb65ded407c8573a4a4ef89628842f86179f51cb7c8a7201d951c8e473589174,0x3ecaa7439dad69df8846eff0579222c5e7ce4b1c407d885e1747f66848312538c1bb313c1c89),
(0x7811fe847282f478c3349d92cdd705e542079e1b3e1,0x0,0x0),
(0xbb9e2ab575d35ee9eadcf6405afbee79a03415f048e69f8b930f727b,0x0,0x45891a54d0d5b43da1de11c2f0ff90d3efcffb07d76f077f12b9706c),
(0xf51f0d68b7093eaaa83489b5bacbba76db3ac2b0e4f3ea15a7f9f6c78915220e041839a2ee81,0x90c33e313f732e2ac9b61cf7bd6627225f08c2e62ea8a9889ff6f80faee6dcf23ea3b090e422,0xcdde9c443af182e3021dd8d8da144277f8cde2bf61d070d915dbe96ee6d27298d0fc9816cded),
(0xcc641a4bddc8fd41ecc4a7c0636d4b0806dc787c5aaaf52e51,0x0,0x0),
(0x27f00c2c05bf676e1d1ddc56089a4daf4af3d61ff01b7463eedeaa5982c9271,0x21d8f9a30b4221e0811bc3f007f27a1a8629041877f68590122e8348af8c4aa,0x5b811b48b2ef17355ba90da749889434956291fccefa586953e3d108323520),
(0xf525e15bac97e033937f728fc211f4131cc829e3f759303b6b734858fd183e41769efee89e01,0x582ba466f224c866100e25725a7aff29d1fa3787ef58882c3b1d920d7180fc1610da496eb24c,0x351e481efb542aca8691c0c074fb96b81be4f7b9e427e6ec1e20ca61ee194672d55917bb3753),
(0x1aa81cc7d7024f0ef500184c6614a6c174cb8e9d1fc0ef2d61,0x0,0x0),
(0x456b340443bd8ba9b3d97af7764d6285615a12c729db26e00e1362aa711,0x0,0x1f0b6901a193cb2fdd5f4c846a412b258c2825549f6f5165e44da3014ae),
(0x1713e26293dcb4c4b5a0e7ca7769160363e64c27d461c0feb48be47cd01335d095ed,0x0,0x77e8e908ae127f35ecebd91f2caa0b2fc4dfb4f21e0af4f87c71ed0400df5d5ae13),
(0xf53228420c6fe8bf97ebb06525dff991ab33be69370b3d9024c217e2385d2f55982083f9d701,0x449518309464a3dd089452aa920daf953e51ba9562b2423bf47d25958dc1f9f7fc07e8e8ec9a,0xc83f2174ab9899cb8a5fc6cdbf497e2fd56b915cc196b4190da7bad69c827cbf0a9783df6732),
(0x16f37366242c696a40e71fd9e7d83599d2ee3456954f317,0x0,0x0),
(0x3872ca27282d81822303b739f47536308b3f0c158d71485b54c99727,0x0,0x26adf9cf58027a4e02f79e498acbf4244b36b1db48cbb35fc925bdf2),
(0x3408c2115e9d9da6613b7352a693f332c8c39a9fa9ff8592f54cd486bf1e05be9f5,0x0,0x6a0d93477de5a92f3570fd4a0d725e217aa2521e7abeda31da10c12b3ab2065cad),
(0xf534836456e50be6d3b0dd7b3c4407b9f3863f5d098e4fbc0cfd885c4d8bf4598187213f5e81,0x0,0x4b4e86517d8a4ab49a6851f774daadca3119ee53a3ac4c230c5ef85bdf6a812fa96560646eb0),
(0x1c061b89033fa0a9da25afe025d594219e158515,0x0,0x0),
(0x17d380f798bf5a4eb78d933d8d916814a35662af4cfc71395ada2b,0x0,0x8ee0e5282e830f5e0ae04d4658906750c0bfdf19cdcc959f51b7f),
(0x14ae28f967c95e6f40db56e3b6074888aada3327e33b62cc080594c17f,0x0,0x6d79ae491087225f44ef4b795bbdd7b9e109005ece6683c5a8af76a95),
(0x54b563e845d066fc3f365d1bb2a5ee0fc105949762137c0f4d0d4ac5220e933f72d,0x0,0x55168f84a093044e09aeb8d5c19e58917424158e7d01e4ef196c3bcd836273b4be),
(0xf538f56968f643bc1e72d63443e6b3a0f9672326a2e6193b6988432f86e8f2c57118b8697041,0x0,0xd3b60b704cdfb2177ab2f08d60cb33cde495482f70ff5cbc8c839367e137e82e06d8def893e2),
(0x1506b03f5bb56e28e3053f86b35f7b07674893e6a2e5,0x0,0x0),
(0x17dd6772da7dcdc63b41affb9127f20cf41ef4e7d815b4327f6d5,0x0,0x144a989e8cb495c38c3f63982b35ae9e96ee98739d3b68e092138),
(0x17dd6772da7dcdc63b41affb912dfdbc30a0f9fcaeb89ffc4a8b63,0x12447ce227c62b582846643480a612c80908b98ad9c1aa37b9c4dd,0x159a974eb690d31ed940ee5eb83774b73c50a517cd1bd70dbf0c9f),
(0xae2d1de72ea49d85fefb7a4aa9ee0d525a4a80d780552cc26acfacdae92c3,0x1e64962718c7648f137fb4abae33fddd6b6774db2935b52a0fbeb5a49148d,0x9edc16df1eff282ff419b350b46160785951e5a787ed0fa4bc3e190970ee8),
(0xf53e627b1e2bc375d95a7513d09451f0f47df0c908a9d5d7c7b612441408d4a12b9c1e8ab741,0x19c6eb1a6a979f2db69cb3d07d46603b7de6113f00c088b9a4c9a98b1acaa064b774f51ad4fc,0x4838abf976b4d4823de93c5342134df3c92c2922f4c1dcfc718a7d6e7ee37e4374c22a2a8739),
(0x39243f0e7677b83a7697d3809053a090b0a1018520bae80bb,0x0,0x0),
(0x1dfb36cb5f6f28c7dc3550995688e41b4fc038f3c8cfd18bc1563a34e8847529,0x0,0x1406781b0b9f0ff29b8971edfb39018e27cf589f47d7df049ab13776b645cf98),
(0xf540050944aee4c6303240f563d971f97b71a9198bc5ef1086c47314a81e096b769d78e35d01,0x49d8139d96dd5a48fafe0e0d49d74390e913c14a2936e342523c21412c4b48e9655cfc12c749,0x449c430b0d7dbea45b1d26b038afadca2ad0632225ae82ba5128ebb3fa3f2a9ecca9b5ef4415),
(0x3e0a234d6c8818430c3a58732230aa5b682066b2097b073,0x0,0x0),
(0x633cd3ba88f0ec687d182c765c594ca9ce78293389600d5aaaa74b26a155b5621201e1,0x0,0x416d253debc7ea8e0e8a756bee9abb509662dc0fbeb757000bca97ada336467da101bf),
(0xf53f7dcad1a8d459534ba621d896177b90afb1a73577e3c64efc195b53923bb15326f27ed001,0xdd133092669fb46608b0ad921d5279071892d72f0301af74cb6b943603f33b362d55d8acf802,0x8c7e47c2063e53a81f4e876928b0caeec4988b713fd6f04788caefc7d2c4fd4cbb7705462e93),
(0x29145702b38474635c26704ef79aa8ccf0182bfa6fb1a6d78b5,0x0,0x0),
(0x2202a9d573b77f3833a4aa699dbd7ded822955267f16934a67cc69a774df,0x0,0x18939bb05875f0c5e77d6f40afc8b19c3d1088201dbdeda58cb84162a11c),
(0x7f32b29477d5f72c5ff58b3aa3263b2366e04eb8845076eb5fd7c40ced3f91a3a5,0x0,0x146b314d48dd543da799a9d0c74b7c8741e3e737adbd7e75381769ab8813af2911),
(0xf54867b97c6bd6f968a90e0995e72da9b4bbf449c90d94151ae5d8abc4285e07205a4f0c0f81,0x3fb9bb7f8ad77ca2a25c86a8f96e2c8196af68bc429fa95230435ff4e35d479dd83775be659b,0x6a23f1e569393bb9029c54b30a57759d8f29887869157421f037faff23c152d83c8d41a40d4a),
(0x68691438fae4419b91c85093b1dce74a2419dc4bd549,0x0,0x0),
(0x2813cae9f81e17225f483f9e5435795c49688185f35d4d064b60b6e9b,0x0,0xce6ac08b54325a2d253e8d78b93292c31f0900221a3f0326510dde23),
(0xf5464eebd0584d6a1307113de2b63552f188bfa66e45b0ead3c9ff9a86e7ed9be6e70e0e0c41,0x0,0xd0b8c2da8df6270962319530134795592733ac5e424aa0ad7c2d7539310d3b287c730a24bb68),
(0x396a94fa763fdfb66e578ae8434ed4f19efaa7c34742084d,0x0,0x0),
(0x4cdcc1f75a1479c703ae891ff4d90ce70152cb345b898b166b57,0x0,0x41a9da1d015a2463940e75ffb46ae3083d1262e3898d6f4ef36a),
(0x137c12e5c7c3b48a5787b8c304097bcf2e17be0464684582c90fab56e953589,0x0,0x17e9f06b5eda9c4595ecb5731d11ccf6641a7f3c905f9c318275a65f96665b),
(0xf54de65ac3127ebaea0c3d51edb7662e84abefafe29acf39fb99cca68b794c2b65291a498a01,0x90e02b8b86a9e84fb3ce0e511ac259b4b4109235d2a37d8b8554559bace831c3f764515d044,0x6f075e3f30f289c1bc3b31e6d99ccdf824938f86ce05f986fc867a97b10973df6513b7acd9c8),
(0xbac8e1f7d6ace5283471e610ed9ffd2b59c320d36ad9,0x0,0x0),
(0x1b04522445b0e96c5579f3876860534e940174db5eda79d47bb5,0x13ccf635a4d9ca09544eead331e321564e2e422dfddd791083fe,0x71f5847eb90f0c24fce9f3964b33d72989a9518c3d35a1b6fea),
(0xa5bc0b4edc2a27b3e9ea06d60270fb87d2af9a2109e7e197ab190bef3e025,0x7ae415ff1c2d62d314a1f7a8f3c0cd2579d8c00f20dde58dc4318265518d,0x1a74a703bfbd2fd4fdee2b9d6d2435bc7bbcbd44c356d8419cec77bd1e15f),
(0xf54fb3c6376d334de78f3631153cc563e5e69ec514180acf40b0c170e5f5e2b5a526b4767c81,0x6d0c56846e44bbe77f377dd3ddcacb1d1a940647bf14510a7de02b3879bde594e9a8e8165924,0x24fb7f4ff23b8e7fc431657723472c87be9e9a0f31e1e313cda0012f28ff6eaf1544abba65e),
(0x2f5a2c1d89077c08e3eaa44035ebd1cf6ce798a85b4c396a415,0x0,0x0),
(0x13a2e2d4633281dd2489fddae5d03400e6f3d17ea99a5ba3481adca3,0x0,0x7fd3505e46e26cb49703ecaf3921e701a4d5632668f4987c32ec777),
(0x8ce66097360e11203bc87c5debd7f61f10dbe2f85888275f12442ec77d33,0x0,0x67f0b66c9465233b46b061b4b95f06d2a8afa82c59364fb10f38fdd4f913),
(0xf55371ed6707169ecb80b9239bd33af560fa05655d8efa9544f4b26a8ad135c46121552ea901,0x0,0x2716d92308adf5878d2a5c5f0980a2ed4a493ec44a0ced2f6f1e806a6570206d55c36cf8fe84),
(0x54baf00a0ebe305bed5c5ca47ce4b9900fb2dce2254652d49,0x0,0x0),
(0x1b542d004b9dbe7585c5573389212a0ed50df42c9619c2cbc2448a921,0x0,0x149c61626605e56eabf5e85c433dfe97f14fb59caeb016023a4bbf5b5),
(0xf55df4052c86172fcdf63394d90e6170f9364e8eb020b7b299ffc19e00dc49a31c00bef59701,0x8fe50fa7b86af842b107746dfd03640861dcaf56f371c5ab7d608cce4b6dbb4545614a218975,0x528277221cf654d8a82bcfaee6563a3ad4d70a9fe1e7347910bc507f14ae52944d6e9a479c37),
(0x149a5dc0559105313dc8cd3808a74026028b1e3052d,0x0,0x0),
(0x3071f0dcb5d72d1d9ad8228d65ff5b04db524165beeccaaa402a99,0xa2f4aed97086969500a884c946e19dace3a2f0825563e92b303ba,0x271469e6d5cb244a056b89656c0b5e3d32896469f599b60074526f),
(0x3071f0dcb5d72d1d9ad8228d6600e45f972bda5fc176e752a310db9,0x3284cb051b0f1ec8d92706d4b738959e59b0c915bfed5f5d843cc6,0xb7bec05716ee878c1c54eb7bead26c7766b64039b48e6d4f1583f7),
(0xa580e5808305a4d433a16754e303e53f8192b2f2096642183f6f08668213aeb91,0x69099e6b39e3a33249edfad4e3e8cae608173c3350cfb3b51337e6676b3f2b0eb,0x2c003a3b176971c75eadfa17353815e4172af264a4d31a941beb4eac915ce1209),
(0xf56c52f984e14a4898cec1f731e81fe36dc6668d22bf4272e1341a75ef4804395e38504c8d81,0x7472c5d803ba6bdef18ca5a3f4e5ee1a7906bbdd5f4320ce951e1074b3ad7c59c2b341d20741,0x927ea94220458a0d2398dd8e0c687aa144f09cf8fc9d379013e9aa140eb5c098ad8619208118),
(0x6eae7d81e780d686b2218c61995d3bbaa0ce815e46137,0x0,0x0),
(0x4ce753dd5130f8b19a2bb9bf960b4ad09d487658ca4a65f4bd854c65,0x0,0x2b6bcdb06600b2cbd69d7036604ea55a600e164d6ce48305669cfea4),
(0x907a78eabd506539a3ee5068cd22cd828e3ef8bf776e5249ef0d3ba65ccb25bd123,0x0,0x6bdf4f0e9cdea8056bf7f9eda3332826ee06f4e0c8b47057b19d7acab5abdc80ccf),
(0xf55df8934a16151a3e1f3aa8e36a6606190e90b44e8bd1532e3f9f173ff0d20d994878a89e01,0x0,0xf19917a85ec07a2bc89d25a514ac6125477f77c2f25ecb5da7817d0ba3254cb489076feca87c),
(0x90906ec0e59df5fe33050fadc9096a79104954fe4fef1,0x0,0x0),
(0x231ad23112d0852d799d3ca99e3580567f32992a03b440d7abef2831,0xd4ed71e4f7df9cd73d4826fcce7bf9283de9be470a4d1e4930e289c,0x21e3311e390c13bdda48390ae84fd5cadc7d64fce195cb3837e866cb),
(0x1632e16ca0de8241afdf464be9ec25f0ccaae3036d1b4004216b34ef63e193df5df9,0x0,0x9fba1966714cc8c931598620a9adc0ee69944b695a2574f7a2e360a18bfd13cd412),
(0xf5652676fd8d7cbc8a7908c3fa6cbdc808f28d18f39b47d27fb1f15583754309a223456a7341,0x0,0x57fdc45da229cd9ba69e373af7fdde7a8c2e79957d1a7a87ea5ae57fbee9bd308accb34c23cc),
(0x18f977d834adc5e8b2c7f5e0747430b4c399b692024126ff21,0x0,0x0),
(0xdb695dd53c80d096589cb5f3a9767deb9bcc1e0715e36ad848bec2f,0x0,0xb79f8e0f5400f5c48bf10e9503e037dc659d895de32e127a29263d0),
(0x1a75037c7553f2a43507aa91b9e99fbe9ed1ca98e7157a9d66e3583b184b2cead2d,0x49a41e6d9f558d06f014e34edf87d294d8c0413fdeac568c06e8df4239b5d38d6f,0x10acf6c97e90ed63caf6562987b84eddf196b19eaf5a3370d8020899e35b0c39e2f),
(0xf5666b200a8d39813f5806c7f0bfabc96074b8bf9ede2c32b38359b61678a8cbce1eb5a53f41,0x8a0968da3def15ca4121f69d2472dbd36f5d220344289c2e390449e16675c404128f7fa57887,0xa4d72c038c511edc87cf09ed9d354e3082880695530aa937c9a8bd0125fcd32355b2ea4a46a5),
(0x9788a494b9c5456cd8e80d86dd85e1346efeea0325a14ecff1,0x0,0x0),
(0x18112c76c8100350f1cc555a9bc81c58a90c38a4c851f0f8692d5233,0x0,0xdac20314062b8c1f60e81c2e9464416ad2f7a83650cfb49d1934590),
(0x23541a5bb5b305c356a354925a7a9485dc130d2536222e2ff334180e22892b7b405,0x0,0x1d547cdcfd2767accc731d15698d2b96dac8e7d7e97d3e3c7f525f50684f5712946),
(0xf57ce84b7a0f58bb3ddec16ddb7e76ea5e9042b431137cd184cca1d81d0747d6a6068de15f81,0xa36ce8a79d7d0e56114a62975c2ddb11f5c55b8fb6cc8e4044e636412b8c82533498ab2d3ae4,0x7542bb2a24e8d222ff06048a70127a81e9e6e3ad0222487c6f7a936946cd834f27812c05584d),
(0x106352ee9ef53e017789e9c88467724b52eb76fef8fabb,0x0,0x0),
(0x17437ad9379aaacff598c0a3d2cf950422c24ffa401227f67609,0x0,0x16c5fb4a4ace8d4205f5d763b137a7e222d1a04f1645115280e8),
(0x5c30200f74689f79dc1ad6e7c82565786554e63881872566d79c42f7f436825214cd29fd,0x4547fc04ebc61739710b6f385735a654265f67f9d99ae3bd2bfddf3bc65b9f101b857fe8,0x207368556a06239f659b7f6f0803cc89a67bfa9bf31acf55207d6075e8364beeb2de9b11),
(0xf56e136a850e8509c1ade8414345273b5deddd9aa6278334a431e3b382a71a1415334740d041,0x0,0x24d955574097a3fa947493e51f5ed3048c2183de387fd72b4f1e5de086bd4b691aa8cad3e259),
(0x11d47b6d2edfc8e5c26faf94e582901f4f12e70992848722d,0x0,0x0),
(0x2f5d9befe436da2955fc43b52d049a99e81b71a7d8628ff6348cf692aa75,0x0,0x22f8913697b6f46e2f7f1495a09c503d6f09713f98e8b9b316ea88806f7a),
(0x13ae0c7b4c7981fe94eaefa1f7583b8eedeeea74b2ef09cc6f6a2cc0079d787939d,0x0,0x52230feeb9148a06531339bf105bcdd7af74671f7a219899cd2665674297ad483d),
(0xf5815b721345f47a7245386e71129519a24018cd729027eb839695ab50820a9bc05c1084cb01,0xf2d66078b789188e12436c303828a4f9146965f3721c6fccc48b02cb73a00db616a461eebe26,0xafe57ec70c8889daaf9bee785360dff5f48215c57c6c3523d3b5c2b858e13da4fb48d23e4032),
(0x55a5aec7cc04a461250784df866d96863e6f84f0782c9f642d,0x0,0x0),
(0x4e5cb4948ad4341ccd5bf50c8701f9c852848325641bb505318f4de7c2bd,0x1608185c73e242f070ad5f76b60e56f4de79d3749a09d549b2928eaf3124,0x2b9107672c1ffdefac4e4555f7646b46ca7bb34e2e443ed5f4587afcf627),
(0xf579871fa801373d7c246cfeb5ff7cf7f4f7d04ff2471eadb6d9fda0931fd48d71c35f71e301,0x3575fa8c488e5cbeff5c5a1177978d442b7e714ed93205ed0e55cdc791cf3d3422ac1299a542,0x86e28f37f5385dbfd9dc5dfd0c5480d08aad4f5380bb3dbf93cae160e667cb0dc3b755f224f8),
(0x5050b9466851341637c67383a5bac2014994be29f660ca2b,0x0,0x0),
(0x93a2e7c3ab43949e9bb4a92f1408846c5b8b2c25af83e706a697e81,0x0,0x2c52da0685b89a26f3059e6f7815e5482b3af4bab9f526e423f602),
(0x102965bb8f4cea4bd2843ef9845225f15520aca659b994329f3dfd810e691,0x0,0x24d1f4727b1bec14290ebee36c380bb0167f23f26cb4c34faf3116a8127e),
(0xf57fd87ff0632c05af1f657f20614357e15b391f1e5a7a7d2368044bf9ed7eca84f6d06edd01,0x677b0effb51a56cd8c7345e86a2671eb3b61c62d48e11188e19a8d378b2035d11dc9ac24ecfd,0x7306bbaaf7c227beaa1aac8ff7bb4e8dcafd64c7f48e365219e7aa75cfbca000473134290d01),
(0x16caa3a5959dfbcfa062e519f164623078f747984c136cb0b9,0x0,0x0),
(0x29da713ded612d529f187511f93935e3133a78f7e3e19081bae4fef,0x0,0x997b88ec283d0f53c808c4815e7ad6675190165bcd17c44a9d537f),
(0x5309840524842cfb60d0264a23e362769ea74b309d6bddff89b44754271e79,0x0,0x1c39d4d47afb742bc3c6f4bcc7842cead56f2343b9ee466d01d7e4489f8a45),
(0xf57e11ae684ff844257bafd59a5f3b7b69184b42630c36c1f10b9668ee48fc9f489b5f1fe441,0x4a95a14160eaf452ba58a4e5196397325ba734ac9b95f4135fb6915a29f9d8a5aad8bbd9c986,0x624b651d18376ca5c601cb1da483600113e1dc6b7b26bfad62b9ae816f66596dd3f1a30f0aa0),
(0x2f55c2bae9b4e42c74350aabb035fa4349290353c0e3a380a55,0x0,0x0),
(0x7db65c25cedcdb9fd53bd228f277749cc6048f54d915c89b236cd1feb437,0x53cce55bc490b28e62448292a7e9ac35a36e65c49fd1d50ca1590a2bd439,0x7b870b1f250883a35d791506f675b4b005d8dfdc45b0113e13431d43b196),
(0xa1339baa8f82e4449956914dba502a4cfdaa39891fd0ae6fbed5a60e42d64262486579d,0x0,0x5d387f487dd6494ab178749c63effb039760e9cde99813337ed2e30d4e01197d21e12a5),
(0xf5825c4d344f25eca5d4828df408055c7fb8985b06633dcc39448ceb5c473b8c4a14b598b101,0x0,0xd1243fbb250f077435dd3d905d2089c160511366334c08461252f9cc15a0817dae57a9ffb064),
(0x100c3379e1dc32e168582d2bd82055750139741495c2eb5df9,0x0,0x0),
(0x104883e598c7eaa0edae01b6ad4207783d8558700fad11ba123affda2c443dc90535,0x52c7fd56a3532f5b78b80ceea51c490037df8ec24dd922d8922013d6ee4ac8cc22,0x4dffabcf71387274d07a32768e8564d75c07496b42fc9edce5c3f82ba9220cb2721),
(0xf58b407021998cf126c8a4464d258455b3070418784c3ac7b2078dc28e6c0f67fdc1911ca841,0xa4d7229a130b663f495508c870c058e8066ede0afa9f55ecc493a94f958182810f495cbc8b1a,0x9af29a1b433f8f5111543ef4844f8831a92d09af63000b6a950c08926cfe8428acba81b03783),
(0x2c8108df7aff473cc2ab41947b22b75197387bf288e1a609,0x0,0x0),
(0x765e01234256c3866b5f5ce22fd26057b3dbfc665ed0721c6d5d55,0x0,0x447e48e2ef0d2478ff113496bab06fcadfdf7dc4c623ee94103072),
(0xf58f7078955cd31a08651526cb115fd118fd8294b0e615291dfe08976f2d5ab7da14b4adb401,0x5404bfdb3ef323478ab2b67b426435437ca476926f64f244aadf322f989f66ab08f48b76d2ed,0xc41e7c091e0550bcc1d05c50d6bf380f2ba8d7508b5348d2569fac381bbf90730036000161c7),
(0xa603caf9e3264c226e52c817787513a23dc49f17f6a7f0a29d,0x0,0x0),
(0x6654ea0db94e3714b6be59e283a287725d754df9823e79b59f0b7aba31,0x4183fe5ec1783b42fe28c2fbdab4ee47bb5003134caff62f37dc514fdb,0xfd43bb818a07c2fd8c12b6d90e65a11f9aa57cabb4c734e4b5d405e45),
(0x14ef09ab5ccbd48735ef241d3d1b1b49e39964f309849aedc98beb17717e4899cba1f39,0xf45a12106aef4e0b64de501556eded58c1996abb25f0569c0ae71399cb1220505b711f,0x13bb4cc932996736920740f5fca587e364b4e6c3bee50be3f71314696e57e9abe3cb5d0),
(0xf596fc6940a6415521220bc7de05eabf33ca32f5803f488fdc6de0707baa505283b40b2e8f41,0x43aca7ecd329f11eaa5f708810d0d507edbf147107aafffbf5a8fc715d1bd253c0711cf16504,0x4c1ca6cafcfcabf30aea9278aca05bcb8632f3cd49080097565f6787c83ebd2a7a4276c78ded),
(0x6962ec9dd0def623c60793fcb2aacf5d07be909caee6ed79,0x0,0x0),
(0x722cdbbca465ea99865c9cd84cd4e1776b09db2c3e267d6ffb17b785,0x6bc8664a7a1ce39cddc4962933602c14884d5b80a96a0df17ce3d020,0x91b1a3bb82c5e0045f7179ee7e06a94eefe900000666d9f01cad245),
(0xf59acff7c3cb7c054cea8fc83176bd2d884cf9cbbe8c50fbe802bd695a7569aae7bb0742ec41,0xcc5ffa843b0b7020086080bd82c4690a38efbb8a513710d4f8e90cdb62d7155963937a906f93,0x24d484b78ffe995ff2dff6f26f5da431aff6769c14f8b59d83e4165013f429ecb9488d9ab931),
(0x5e0a7eb782ff52c8d141269e6f5846629f047d03c7fccd77,0x0,0x0),
(0x2ed15fc2becc8cae0053c248a2738b36c64e19ce81fb39cd2528a3a6bf,0x293241c383d7761cbeebf6ad61ebb6873066ffdb06e48109e0a97e0612,0x2b906bb60d2e4431f73acc7843e2f0f1cfcb0d2f5c0b83ac8fe0515158),
(0x981fc5df9cddeeb86cc1ed51b46ce0519a5a28310d34f7c3f3fe51eb409eb887dfd,0x0,0x19711b3abb01e01cdb72bb5da693e8d2b00ef2369fe842a85747849f8d5faa74ba7),
(0xf59a3925b128f19c9a17021703de1913c0ef5af0e29b89abf66c8ac081c496fdb24d9e6a3901,0x0,0x689318354600829b33f9bc944ef4a5279940b89a87cdc26ab9147d17137b3d8bc0d34d354dd8),
(0x3a5134dd96ce2af964f8fe5a449fd25e448762e628a30327,0x0,0x0),
(0x2ca9e9778a774d5a139c84d15a2c98996ea4754b4e52bba2f344b80b7fce5,0x0,0xd6bb3d3d62c033d46f53ad298f75dc00e77e64d2dff86bd9c546d0b00ca1),
(0x27edcc9681b3b79ac33a0c777cb833b77df6f0db09354d12e337e60a66bdc1142793490d,0x0,0x1281017f80eb91320f51b12c8662fe78214d2d92e867bcb6ca4ac6485d0ae8c82d111535),
(0xf59f9988d03952b06c74f4747f1cf752ff45b31e2d05ff5578642e1b25a561fe4182d6579441,0x7e067e49580c151632a0aca9e07fa6856e2e6361cad03298492e980ad89295d1b60afbcc5300,0xc78becdd0b3a70d6de3c9b4c155987e737064e25d3b05ee4cabeac01169d1523de3763d908ba),
(0xef5e086d7bc09342c4180a494eb375aa155eae74cf3e8029b7,0x0,0x0),
(0x1ff9ac2c9f51134079234edf4b59091c87ed55e4c0bc42ab56514e27040c7b,0x915bd9b0ddfb550bd02992c24566a2152f5e4599d4edec58e21b256d95ca4,0x16cbffa548127ba7aa912be501ba9df5d55f76f6ef7d4eb5650fbb91f47cdd),
(0xf5aae6bbbcff3d5fef8760728c7b59cfb2eb735a49893ccbfb02a325ffa258781cd97c7d3741,0x344b61d2aaadc11d05727a1d12a235bd62d67cbd1da1856e045bbe2e1541b2bc05c766da3c51,0x2ccd2655677c169ef3e1ca150e5bac1c2ff923747f79cbb5c3b9a7ab22670cac44a479dc0af7),
(0x685df09b408d98c6f299b779dabdbc0fc3bf6c3a635f490d1,0x0,0x0),
(0x5f425381e998393abc8b666581b8615042b2c59723f97bedc059d6b02fe2b,0x0,0x2d8c657dec0f527dea42a3644691075351fcdacb99f54cc5a33a558ccb448),
(0x241a16beeeb2aae4d781fd394b512fc1437a142833978be0f614c000c1365a478a1f72f7,0x0,0x1259ed4350addd7725985b19a7b9a50dd7ac37510301b03809f40d1a62879bddb838b989),
(0xf5a6486f311c54d3d7e72c6e1e5caea9cecba6327414bf11e2415d4a393c334da9c9cfdfe441,0x43aa6453a4d453313ff9b786f59fc4b1a4ea9d739350073951497de559e5e60ab1649acebac7,0xeaa37a778da17a3bbb70fed0a6ab71b63fc509755a49f60757f9955a27e2f45b0667448907f2),
(0x431aa6a0adaa654caabf0ec05a50a669488a0c84edd,0x0,0x0),
(0x26946384e02ff02109afcb70556335d3acd738f5a7f218a61145c5,0x0,0x1b25b643742f90237e43ef6188ab9704582a4a6570f532fcdfabfd),
(0x209aa5ffb26d27dbc79a4136a5f4c8e2b5714411e1efab2c8d8cb5c9de57bbb5a95b3,0x0,0x4f10850e3a6103959d60fd91d6914f57c6b8c0723c5d272ed3e88694ef0dc2b0bc9b),
(0xf5b11b47c3a092dcd5be4d116071f9d636e7ba34f7a53e4c1222f3ce4ed9038eb408e70a6341,0x0,0x407951b78f29bcdfee46ecd1320cae99fdb82664d9839a31cb001c06d51cd00901e065715063),
(0xf2d2890690e42476bf175c7041578bf8ae08e93384e18b169,0x0,0x0),
(0x5ffad32337bc07706b140a6ab4bfacd3c9a0fcdfe9aaeb527d98061bc4f9,0x11e75fb2a4b5cef141bbe3e77ad18299d8cf3c24afcd0271bc7e3ca9f00,0x5bd29cd25469ba2d4e15d3b06e5bc67c55e43512f5ed676cac291257ed27),
(0xbcddf904642461549a8f472cc5c4d1dff8555dbcbbecdab9dc35b3a74b269995855,0x0,0x8ef79b10b8a9c145a63f55d4c70703cf6797cfb16fed12d36c94752677e5e74c99a),
(0xf5b7409f0bdeb92486f1b4f6b78eb6ebb269820552d109604c8e92985c698a34ff29f9fb03c1,0x4239981ea590bcd32ff1e80dec1824b8888ac719dfa599e33fe6189e4973d00575427cfb7520,0xe12d9f499cf67d89a1cf275ca3d44959d71ad9169e17beb103e3a24c37d40cc1f5da4cabac99),
(0xa6680ebc26a33193c95d73e77989185d6aabe353274775f,0x0,0x0),
(0x3521f07004c276ad86059a38cee9286ea170d7eea1334b5003dd5,0x0,0x2b338da4bee4b130a203ea11ad89a9d8eb18eb9234cac875aeaef),
(0x7b63cefb5c3d3b4242f9cdada2722bcd689ef069688ef172c7df01df9bfa2d,0x680220c4a961f585852ba1041b03247e94aa4eff5ca25e611d41309d9c43f,0x2e69d2b8fcf550d2925727c99d890e53211b5adc6b5028eae832e1383e305e),
(0xf5b92c9760559ef58635f0c8d80762d0ed33c6f23d5f99e23f50eb8d97f2e51b546e9f97f741,0xd86f63d12617e4d083b68572b750edb9f9546138b6dbd48c6172c1c60e1abdbdafff486f0bba,0xf2d87bf948c74a85196a01caf7abd30be9900c78449bca648c0f9d5e5d6c1e2f5ddf181562c2),
(0x3a59926045c5b60edc557f308ac9608550a7445b4b01,0x0,0x0),
(0x7cae6f317360084962aed2c1e2ef269ac49a38f011b9d66b6a7f,0x1e6dc34ac7a45f3e7729a80b8c68cae2012f63fbdf4d2a63bfe0,0x70b7336a60b04d3c7bab1c78ba56c474252759d12362642f53bd),
(0x6f301e0a6dab16f2ed5edf566c2d95ff59da86798d19cd670d6d827f57,0x0,0x65a1bfafc22b001c70062eb7cbb9a1bf6a1c6bf452c7cb7b68604a4b75),
(0x5a571868791b02a560dd157637e509c2b097fc9adbb92353b6872888824d,0xf3d22491aba650be1d1dd072ab2eecb6950f9826d246a0c6f5bb29adf27,0x3c5655ab85c89ae3bcfed1cea695c500dc7cf2da5700d8f413a0c8582ff1),
(0xf5cb18c6848787eaf0e4aa60eff42b5a9068cfcbab4024f0e715d93223a14c30bc63a8afca41,0x4ead35035ff5f56a6d5fbe4d05fb34611a2c3986489caa84ed84df52781f98797485be51b313,0x250f5cb88809c4edcc576f87f1ca2715db440566190daa4ac7f9c5a131c1fec106975c94cc78),
(0x1155c236b46d541d197cd31c198852d7e508de2f7107c75,0x0,0x0),
(0xb688c1f3c2789a525a4b13c3bb26457d3c012f9a43a8804cae82eb2ef,0x0,0x8c61dcb4c7089f835a9a97abdd97cff414acf22f09e1a6655596daa5d),
(0x9fb6335720bd9c7681c3a8f210f8711ab8d10497abc227b316f9bbd9dd51668d2d0db,0x1b2beb5efa323d6cedad52dd1180cc6119dae857aabff1c646e7cec9fc6ceebc786cc,0x7cd775011c27ad43c77e5bf7fa7870d11bcc543b5e0837cd3228b29b60bc177a95cd),
(0xf5bebc811e065726534d9863a3114ae14bf434509515e4d67265099d3eeaa15fe08e1537c941,0x0,0x3c33091cacc48207edd1a6aeb469e67b84943562bc8cb0f9c610029221a53a5900f1de01a9e7),
(0x3380a977af718d2d4db8c3bf169249040c5ae6808cc4e077a07,0x0,0x0),
(0xfc93e2f5b1d68c38a8966e8786d75f18288ba1212990aab5e7c3df4867db132bb,0x0,0x4e1ee556d453e2dd300e0275525d5a5e83a68aab9edcad4e342923e1c1c180ed5),
(0xf5c28c1d474fcf2ce510ddb4dad97a09f022e3c2195859f75bdd140e0fc9206fcb356cbfc7c1,0x0,0xce423a7373c086e6bc3aa5f4b1c63e1ce680373953d8df694afd82bec7415ae2dd73273520ce),
(0x1eed9c8980e7f35aebfe4ed04103666beb5c99149495a2e5ca9,0x0,0x0),
(0x44f0c6a4eb5c2893dc696e626aeee3635023cfaa4c01d9feb7e5a4521cd1,0x2cb2c656c11c77afc4bdbd8731c8a13e8ec98366325020a5560cfd6a3ac2,0x7987cc5617a07588bf5c2579ab38bf348c719aff34f3f8ff05a3b3f5667),
(0x22c99d7d26b67034c725f6142e74b934d49fccbee1f0db2486cd83bb337477f15195ae2a61,0xafb051f5d3c6f3686d703f14c53467bfa61105b0a781cf00ca7bc0a44b6166127ddd23712,0x840a100f73d24e5fa85df73f43dfdb342ea8317c150ad22f0258101568e21788f589de194),
(0xf5d2b1e15e8f2ee4f3433fe49c46d0be527d350db865ee3078597076c4acb2d53fe83ecf9d01,0xe7209a9a8a754c7cfa2fe9ac5f03a6ee547fdc705731147b5b59465859333b737fdcfb70b55c,0x409c928f66f480151584be4f0ed783519476adbfc1463d029c62325c272a654a0154b13021b2),
(0x595f1273baac523a34c1087d343b80698fb32a2620b0a4f249,0x0,0x0),
(0xa90880b642a0cbc576a6d83e4e17b69d22b58943c69016114501d,0x0,0x7a228eaa5a51d08d3fc8cf3a04c416405007cc5a363c3faf04c91),
(0x4e048a4e120a5fb26437dda6f5dce8eef81696fc88e2009d45ec2c416343,0x0,0x316139e24ddccce276eddcf907ae136a2e626c92d41df5383a02289a318b),
(0x476c7e119ada093dd36978e622633e2bbe0e0823ab76bbcbe5de332628bd7b2b,0x0,0x32ffb85ec24dd4320c8a48e8d22e3c6b274b0da514437d74c659358d6b944c55),
(0xf5d09c4b146ad08beb267de7530164a21c2cb527c9002577229f24729626500b17116030d9c1,0x0,0xab1cddfba5f8cccb0f0481116404cc0453cb631983d739e8dc8f43019b1efb442bc3861f4a74),
(0xa8cc3ba6b77f8abf72e84cc625ebbf23d5933df70731468d81,0x0,0x0),
(0x8e3f8f6ff5e5f63d5b277d24f4a287bc1e6b1272ef34f8befdcbca01b9,0x0,0x5d5adbe5de0f364c5f6c7fdbbfe6ec5b8db7deca3a8ca9f6fd56c857f5),
(0x140eefbab3e5875c00d29fcf4501ee6f9c3405d96f9c9d8bb07b2420f91d29d72e7d5ed1,0x46284c1810eaaf807aee408088114772c7b299d8fa9fa76afdd5380af5ad2310949c5a4,0xa3822a280b48570df0375c6f0e7f8ac8aace7250001e46249b3502d67d8b70bedee75a6),
(0xf5e6c446569c6313934e1b8bd93a17715f6f7d04fae5880b8e12eec6c1d51b3e68f63cbef001,0x242f87aa7cb08428db00aaf43c567d4d17a0b04801eb31b5ce4ddecd4b8b69ad08f0c562a75f,0x6679ef4b19df2cbe38f7a802dcf9dfc6545a9378a493a9436c0784e9576653eec37fdf1200c1),
(0x22e55a02110cdffca765cc390d4a82633ad6917,0x0,0x0),
(0x147a6edf5cdc271476aa1841f81382508fe864f8a238e76a533ff,0x0,0xa9d9a7875405a47f14ea2d7135d7da302ad8eb9c3504dd519d71),
(0x1149355de409e17dccd3e3575d8a3535f665d7e98391667e5074460621afca719,0x10926bcbeece446fa5da4db98875450b7888addc18c1992fb950c92da303eed84,0xe81ffb2ea23fd7199792afdde54ddc9f77e6e736f7f0207db6981794a8bbddda),
(0xf5d6ad0deffcd732e17ebd5f8563395d5a8202c6e3bfc3c47e07da911ae3c177b8d83988a141,0x79a913cdc1f05d6e7d846dddf261038abc0beb09871c6a64dbfdb19fe43694f7d16e1a6a6861,0x8bb7b58ce138839e448dff8ac5e288b9e3ed0ecb07bb7c029e3d13ac879e9b94c093c2669fc4),
(0x16266aca55d00094159f301786a274bffefc8d8e3e3fce83a71,0x0,0x0),
(0x1661ccdbba3822ad13a0bdde24d3d252f7a0c46f4482c0032f92b1ce65,0x0,0x10c180abadacf63c98dfc3526db4a56bd57cb02ff879cb42275e3bc708),
(0x33e39437ac1e51c762b228e9ad35e9eef3dfda70740061b98de2f88b8edd01ed1,0x1350a813c3751964cd3dc309094dbe2c7374400f54142995a86c34be9384839c7,0x6de1155aa91964458de050c5b76893544173a9e7e84d96f5f599bdf924b1aae3),
(0xf5e7271fe5e1c7bd9c07e90ee84b391a66004dbcedc86c5d3598acbb27af51ea2342f495ec01,0x13b906a3c6f23f2aaa630f442aebba7e2255f0c70b5425d4321cad0aabff20afddcc9e571e6c,0xb54292a9292b6643603440bd51a889421879d8fd297a87529cd386530d734583c5f98d17b75c),
(0x201d09dc2fd4c9d2a864a954d17b0988d07ee00a49325afbb3,0x0,0x0),
(0x6e4030b977848fa748fe51e61897a09ea7a80ae70d492b38c1c78616d3fb041,0x93ea0ec6eab62ec6b981e5b05fe54fe15c641bd8e44a5a72737eedb2392dd5,0x1a6ac58a8cc697e4542a0d9a8ede3edccdf205204f2f3e9cfd5702f389672fc),
(0x1c60e2d1c488200f5b49bed27af7a2f7a8467ed48138a4e6151c49cfa6be7e5a1bd6345e3d,0x1b24a78f878ffefeab3e3854e9bbcc59e493fbddd4700161335802fcd70c4e5fff9817ccd,0x1a4adf35f856bddce492b75e052a48b0dd3bd520fb77e5e11a362e993e4af485a5c7bba5b3),
(0xf5df6d2d70c365c50cecef4b9d6589f5b7f2c57b56f3cca5ec3fa026a7da00d7c266b4767c81,0x6ba627c6889f5113f3d36e19723a578b01af1260b3d6d2226e56ece1fdf8a45efb4da0bffb10,0x576545c5deba826e19d355d7a7d6b3a22a5176f7e04c2d2af9b6d06b027f15395dcb37d5431a),
(0x646d79cccd9d16e638ab6341d9f505f83970c7faff86d,0x0,0x0),
(0x1db3953958c75512790ca013b097291ed5e441deb3d54ba56589ff,0x0,0x151265790d1b8c7e8a7ad9afb22ae0fab4bf46460c03bdefd88bfd),
(0x4909e97ac7b3a8c4d300650cb603d129c4ab0ab3c4cbce9876a75daceda104f1,0x0,0x1ba50ee4b49a52bb88a79952eeb554c4c87ba2029d4718558c9e9ab45d0e79d9),
(0xf5ecc69602e79d66fc3394b0eb95bc97c2eafdd412534dd0e72e65adf80c1ed29ef3af994fc1,0x3b5715759d283f121c538dd511252be01f575a3856e03e1f9ed1ec506fb5a66263dc3e5daea2,0xb641e09e97b8ed7d59ad1d2c2259c3b939900e96e119bce98a655b04b3f7b565f1864ed1b324),
(0x2e1e622552c8a133b1fafa32b3e3c35d89e85111ffe14497,0x0,0x0),
(0x2ee4f71e4c7fcc2f1312338e1519816cfa3c512593ed009dd0288396f987860d,0x0,0x10d5c2a3a0108677ec03832bd14d9240cb369066f4d1e7ca7d15caebdb90f830),
(0x8a7c29c579e966fb0451c03f964f5235d8aa232cf497f6f83e303ed76928f5ade59,0x0,0x42d176c254c6f89f8263fbb5fe1e3a823768b720a219774578c6bab19b98256751f),
(0xf5f514636a7b35410fbd5c95aa36c8772e0351c50c2a59c8784050aa5d77e0a2e8e001278f01,0x88c961a8f37fba38403fa19ac8c790a481c0bc605231fc893b8bcfb7ca82d21c2dee1415093,0x7b1a0e3d21003ec5c74f1e6174a3e7424223a0078a54965221b1ec96b202411248272dc3c653),
(0x2724a6a5704e61f3841abc43d7a24453cf3a61133c760b041,0x0,0x0),
(0x449c34bc484b948d0b9477983fe67ba8d71fad86e4e50f0437c43c56153,0x0,0x1e9f361b5e07e28339ddc725f33fb758cd502333edbcea80cd024400335),
(0x2a1c5fde0fdf638d11bb7fe75238569938e58011306b255cff2face8ddbf53,0x26afc20f9fa2fbfb0071949dcc4ad8ddc05c43b44f5d8751825fef1af310e5,0x22c20170f407091116e26ca4dd24faed90aa3bd235ffcb065779bb39201d50),
(0xf5f198fa094ff3b44f987e48ea24f57901aa717b68b52f06bb749a375cd2c5b8d90e71becd81,0x9c9e54448613d7fca11fc534461fad20e13da7446067dbb6b7425af106ced380f98022db57ce,0x6ecbaab5f0e7d9a7738c369e3dab034dbf3e4bd1b3507f27565cce0109af29f468d9c1e6fc87),
(0x24717dc6cca0e024136c62a1bdb4682ffadca14033143b,0x0,0x0),
(0x3820cc01fafc5dcd394e26e0295d54d911cc49f5bd8ca3d73562dd3bc89,0x0,0x300d6735137ce342721b96eb761cffb7f4b3f6991a8b0587182a7127d54),
(0xe8f92b0c98a218bb11fff8eebbe4ee02d3943f57d547ed16dc5e84601fc0262beef3e92d,0xe734b1192fba71ad136076a04586f058ab3df9a85ed0c502d8651344ba491fb1c825ef33,0xb5802a50c7ebfdd6caf746598b470d0d3ce481a240ae8f28ed0d6fef34074f85b0760480),
(0xf5fa236dba9f14f0730f2c89bf2dc333c7f782433eea340494e361a0a317d04b84f6d06edd01,0x835413e1f46c36714720f4e42e59e3684f1dff3147a308aa29f83e79739b771a5c145aecc3e5,0x993db1f49b818a010f4c4617b43bfd225c23e77e18df47cd35f99fd41c2d3fd1b3614f5f34c8),
(0x198602d2344065e5e18368add14a9b7589eaa179230ee4d5,0x0,0x0),
(0x3c66a9efab52cc19b5e22334ca0e2cd7cca5d6252e0418a2d67f04452e39,0x0,0x2efd1b99b4527892987511e1f1501f785124499b8745d970af1dc5370e6f),
(0x453980e2f21c7dbe1b9b42a99caa4bb8fc7bae4c1828e07229a74299bf1ae8bda9,0x352009de03a8b69927572e96f85c6dbbf597a0ae75449a039f6f1ed1aba25a1737,0xe0551c3b61d4ed32bf93952b41b0507f06af5921ae5a67ed2b9796067fbc12930),
(0xf5f75aed606ac10696a75d6389f957c635755afbf74842ccfe1c97a91d75578d1de28e4b2641,0xf11f461b5becfe4adb6fbf467b8435837639c5500338ba9362095ebf0b1817f065d0be10105,0x95e7065e656149d138251d2b56fe3877195d7c7c3c96f4345e5f803ce75817c26b6491252c49),
(0x1cf2009a683a8ff919ca499c15cb821f859ee0b7226b85a13ad,0x0,0x0),
(0x1650d1925e509a93879393f8f3ed3253bfb7b47c3fca76d2725f8ba03185236b17,0x989197efa3ee8d35af0a5b58d2179e842a79b7fd45c6aa31350ba51d752332f06,0xfc443d1271936900fbbd343d3c7eaf6a427ae1735c385b2526a1cf72abd44899d),
(0xf5fb3097b3d3a86a1eea376113e1a3369a782783f5c756540e76a7c41c68ed460e019384fbc1,0x0,0x9eb125514010459019226f9b8420299c84318a3796dae2e1cbf8a2133f5d48a1cac932901d12),
(0x1df03625fc33e5f9a648806c8424c86b5f61e2af3,0x0,0x0),
(0x7e6f55b5e80a6b9b5a9d081459b973308c7a6b53c9b72f57873f,0x0,0x3a5ccea3cb790df8053a562eb534d27259496369516de4df9172),
(0x1cedfa1b76c5ab575f13193092aa16afc0efb79c97cffa5d9964022cc553c30ce49e1,0x0,0xb894c36de4d119cb4c5443192412921f36fe49da7bd87454dc320da04fe50ff092d1),
(0xf602b8746d5f2bb2d834a25a8a1313abc6c3e8921537028d378b79a23a5201e66d3df331c401,0xb4976e4a158c69ce586563be9c0336c262ffb54dffd9cfdec8bbc8779c80914b61ce63285c78,0x6ee63e9fc239ff187fdebc246674233785f7193196326e3435f2e340360ecf6062ff3c21c996),
(0x67bb33686f9d26c79c957e81de8720eb8860c15b87c291fd0b,0x0,0x0),
(0x3116ebc2d7efc8f348cef93730415a808dfef13bb79ee63832d3c3bc0948428547,0x0,0x155e129730c5c52c08beb83bdc0388120ff486d682a07519e5e2f95c01304fe6cd),
(0x8aa3bbd747da348716a089d6dd48929912202006ec3c931419136a49c979d5ce7a2f,0x0,0x3100d5b8ba22d257042a502339932dbb07d4207a4b5c5187d5976289075dfaf00430),
(0xf60df543ee59004292b0ce2c6c4126f8db942a27f06ed50f76f9e343e97346ce5f9412acaac1,0xaec7489693a4245ee26c437c3cd619c58d57154aa52774c1fa455687ee9d5fdea802c0025621,0xba7562d54c0be0638c1e3c316c4900d18b0c7f9695a868b53e7adca4baaee7949ab3ea84fe3e),
(0x22683cda127aade519d73a7cce768b73be7fccc59d,0x0,0x0),
(0x1ed56a33f30db6c5083820bb921637ec5d591a8ed478ff4d9a5f09495,0x0,0x1ad1f168524d98262263ed20fcb88199fc2d6518267802df957c8797a),
(0xf64123e94efa9847824dc5bdceace9dba94e8e8117d075bb461aab78bfb0210cd61a4e314a01,0xd4b16f6f79b657cf9cfd0ae86b6eebeb1ce47801cf9325207db9a0275cf4f4532018005fbc4f,0x562bb3ff4068fc81a446c4c2b95b62050e7804f863720c30cd6285e60c8f406794317226899),
(0x287521e9dc609b59de10c52b6109ba44eea1d4feaf38f,0x0,0x0),
(0xcbdb2dfdb1a78c03e0269a02bf3778eab77ec674c3cec28b23d43,0x0,0xbc26c51464ad2eb47913dcfc95b512f71a3489199583c16eccd80),
(0xf6169a3771ee4d579297fab280eeb21ca541f52b4543ccbed5b2049f3d8b414c638bf33a4281,0x0,0xbf09ed6fc80e8835d19ae4511664e0c1c5ab4f41096755f4481a496cd0c11d7814256bd27118),
(0x3906c8a25a9a3ad8329d431a1ada8b9550872e65ddd05dd0c7d,0x0,0x0),
(0x4fa57e5c653692508a25d1f7024769df75d33a61d9c8b9eba8ab57f358f,0x0,0x3707bd6cb0705422006520a069cacb5dad990fd257cbc2296f992739553),
(0x214d7a45cfc6f036eb98db625c82cb64cdb94572380efe1d546ba1b4c1ddc2c0b45c39,0x0,0x1650b1a76834e948c7a06d72e1e62f429874571b33b1f421865f3785e4b00b0b12a569),
(0xf6199dc8d4ec2d20bc9df4f67cab1d1b4ece771c58d23b4047184a4c33abb5b6ac8c98011b81,0x0,0xc796ec25d7d9df4b41df97a2706f4b2b4d241f9ba54e8d01d987af0e163530c717414e93e061),
(0x11759d81a7ff69f2f6e385d5798c4969a2eaa20f84bfab9e7,0x0,0x0),
(0x669584f4f653d51006c7e41ccd9142d91558ad496c8288e02ae4976296737d,0x0,0xa304deedb83a3a69c15502b0957999672e2eee85d4dabf28e004a48537c45),
(0xf0a622cd52563ae23f982d2c5d70128c33efe6efd40b9a8d7a30d815533aa95699,0x0,0x5f4802347be960e0c950e4bfdde2c9e54c5dafe4e765bb887c5e5b43b407d7baa2),
(0xf637e7742e4fa60448ea8760524d6856c65d031872fb7e5563749815fe458007981d92d12f41,0x810fffaa5f0eed5e3cc5a14d6317d3e8bd21e8f4f1e99662c4021ebebccc40fe141c8bde04c2,0x67a5d081376b000aa23b6d1331960ac209d7a3bcf6479ff5c226501847a646c94775e398f5f),
(0x5da5b2eb4a448b2fddcbc6432b32ea919f8b8144cbb37758e5,0x0,0x0),
(0xe078c20c5b8aa8f649ff6659783ed67ab79ffc966274147f87beb8bd,0x947fee6f764dc261b19028b06c1e898d523b604de27435a0c57d2c78,0xc7f065cfcf6eb41385222c101b438cf0b8e0ee6d4031e577ac698caa),
(0x1ee6899872ca101d688b604a261946ffd0668798ff1ad94273978bebd0c19543,0x0,0xef122c216fac258288b6726a7c2f1ca89f53dc4cbf35a7aacfb3deb54f15680),
(0xf627704d9053ce2061b7b955d6f286b4f025bde6014add18f77b7af39c9fbdbd1206bb2a9101,0xcbd4edcbc1d4da1c436924edc74710ec51fff4750e05781e362888e14cc4fdecafcbb6f225f0,0x4693aa3839c754707c5756a22ef58bb2a9bd6e0197a463f2b0be8dc1e5439a56d93b6416e08b),
(0x435266a86721b6faa3926b83d07cb13279db3e76c10f,0x0,0x0),
(0x23ee8da18c1793f4e942fa2561149ecd6619c0f384c1f0fee51888b,0x0,0xf49d738914c3f3cf7979cb59f985e319c80847dd22b3da61b6f03b),
(0x14d8e71cdf169192c8a4fda1e07f4ad6291597a9c5309a1c05b0cb9efff01ecfaad3,0x0,0x6e7eb14923eceda07daa0fbce6e13fd347033319c08fc5a39a35f2efa4eb36e3db1),
(0xf623644fbf691db25e7f21f0ea42a87c0a521ce3328b0205ec8b93f0b2d064efff839de8a201,0x0,0x2fa0135bb26845b06e93c159360145cd749f9e56796f8a78a26d8725e032c5f9e9ffaee874c3),
(0x3ca60719de9ec6f340de7a4351871c367c3b0afd44620f6ed,0x0,0x0),
(0x192ecf0cecad77797aca7d304b84c98559db0f6cd3b97d33ed4e918dc115a3f,0xab8ab9af0118511b9307c71f72dafa194f0d1aef552384fd892d5047cf6f99,0xccf000f0ff48d7ffd8efc3e755a10d1ee8e931dda4871127bd08030b198b8),
(0x4fe2a953be4f2c93d0d1bf403dd4044d29f5afc3bd438f5ad7dc8563d37800064243a1,0x0,0x48b15b4b39c7a224c9fda70eeff7cd1d829c05a0debb0447d958f725c23e615ff09e18),
(0xf62919b42f1996fdd83020ee6381c9187654dcfdaf2383e58867ce134c026b32dfa9b343f641,0xf3f606b0cdc0a3b300f7eea19b0350afc7087f4a5c9a893a47e3b5777d15709656c088613b1e,0x11b29e5510809fccd3975d3612117940d75e6ef368cbc06647a4ecef5d875cb1e786cad17b5f),
(0xf32e8d8eab9030d81b08074ab451666211d23b5df,0x0,0x0),
(0x2811486ffca149853fdffa7b00b62f65b7bb4b9219aa3634ac9a2bc6bd,0x0,0xa933b1b07cd970a7119399e6075a6d765361369cd3eeec1757e5bcbfe),
(0x28bafe241d76036af71416d99fd3a3116cd67d5d98f7e9ab7c93f9a9eca9f29,0x0,0x14a45ce6fab4f82210ff6411588dbaecfb96295246799b642e9a2ba52a6c705),
(0xf62bbc9011f55f49b7758e43f9dec2b3063eddaf60048d375d9cd78da5923c5ebdf7ccd1bc01,0x0,0x6bef82ffa4ad99c857f8e256b0fa866a2d84171b0fbceb02a22565537a2db273bf938dbfde92),
(0x84c1893f00578b5f3e6e83fe8f1709751afa0e5ed11e3113,0x0,0x0),
(0x1d3392ff3f25f8a482a60dc17d022b745d70aecaaed90743d1ab86f3,0x141f10c51af9371f55165b4c1b32ca9b5bca0dde32bda9aff0e02ecb,0x1cadd45681aab79ff88b6ea53322bf79b856e9a1922ccd1a4451bd23),
(0x15d42e858e0ad0d0597f9f685d2049c07b2cdead1b50a6c4c8902d7a36d6ba879,0x1392446a1c9037007c451e6edf2e49594996ffe94307895eeb5b8bfaf76928ed5,0xa3cbd0ce55c5d943654c39c6d46ed5825016841f73a0e16867b4a5a378ca7003),
(0xf645583fccb9ed3a8666984a8b210df2afaf10c16c9ea430e7ee4895de49cb30d6b62343a381,0x20b76ea7a416546a496fdd573c954d505533747e6c81bd11907c6ca13eeb6642162c806ed2b3,0x5b50bbfabb3fee10adcb4bb85821723a2e94c5b381c09f8368d3b711021de8f7a62ecb542d11),
(0x2bb2404e684a878dac01f616e3852b5e3a7999c7068abb03ed,0x0,0x0),
(0x2c0362bdb15b443519e1c2526e17f69ec49a8b679aa7905390658ac71c7d,0x0,0x5df5cec36ac49139f702b3280789aea76efe0cae54ee0b46bb9ccb79ff2),
(0x634e214934ba3a7a79d68bd7dd9d21e0ba77e67ad1c34bbe164bfe705d8478a918aded9,0x0,0x2336d6838b54c1588003ceb970fcc786a662387390fc683b415cedf93ecb27709d21b9),
(0xf637be070417d1505d587aabd8a42178738c992568b1d4ca31b09a73070a39b285c30383fb01,0xadb56a202e2415ae357416186ea0ddaae42f3dadbe9fde0b155250b9a8d779a1bee9e0e19bdc,0xa16af11148f38724fb2f570f48463abab82f2ac3b8641a2bd2fbc78b26dc9b1850bf125770b9),
(0x758ed2cc041886f38883c01e5df8aa6d2c4e7112f6f,0x0,0x0),
(0x112dd4170da7d61ae51465542a0856c377886ce7cb1fe06fd3493,0x0,0xa46363c70e70389c76dead3563c9250f5509bb82dd631c9520b8),
(0x2aa099f04aefe7a15c08c6318080a26e49606920d9e5acb4b2ff81d024c7ec47,0x0,0x18f4a28cbc994a02d11480915a22444c20de749d46f6cd31ee8045aee4766b1f),
(0xf63cd9d37e33188b7ea484d5b4a560430b5193733137ba3535a7ad0b1f048253ae3470a9f1c1,0x0,0xd3fa94da0bc993a61a53dbd7ccb37f69c13345f5d2313e8ee1fd866788a8d267a6ae91d0795),
(0x23b1fb429d0fb505522ef992f279adb9313ec6bb4d6d8c5edd,0x0,0x0),
(0x1a12bc005458371d79326c87c3b1bdb10b105bccf7845b4caca1faf5d,0x12900129ddf9c2ba774fc0a1a4d3067597ae7f14852cdad70ce8f8466,0x177f3c8bf69c1ebd72cd18c8b5bc54c93ff61ca57b1edc241653f1389),
(0x3d904ab617f059e2973e37c2a38593383c632ee9c82e409796e03a387b486e4e1b52d443f1,0x1bebb2afacbe23834b89b71102c353b5df8adf214564d25b822a996ecfd28d1b53ef4ed7cf,0xc8aefafd14da5b5d445b4373abba58f8e2f0b2399a31f3eb35ab1674e8c883872331bb542),
(0xf6412ad85fc1678a5cf8df0a8e164ce0f18cbd08b8eac3a82fad2fa33cf1b459869fea820dc1,0x772d3602e57c2153f72318e846f6c90ba51138bfedc351b91dd19482c408a710029e4d75a533,0x712d0bdbf7d64d6e626992c40f82e3271bace49c4ac2e5eb7424f9f3c4ff58b1320c11f26ecb),
(0xa8e9d71762ff289233748811d0b518d71ca9240c84ba43686f,0x0,0x0),
(0xc7ea350fcf2c1b3f5036af0f2927c1a58fbe775f455f50d0cbece8ed,0x0,0x4add97f4e4723413f764341ecc9239a7df8453d1cc671aaa0cd5d21b),
(0x2af7cee9169d611836e7ccd6b06eb760d5bc24903e67cb1f421fa9c886af3,0x0,0x473ae5324dc1c76c30ee277ad6bb29af285c386248644c1c576d9971ef18),
(0xf6461db2ecdc109e408b5552bf79a77d20f62beac6100897c4aba9d201b18724e3dee05ab381,0x0,0x19003981800766f0dce0a417f479348d277a098f36ed7fe9cc8ba6342330e7e1340292030880),
(0x70a137fe729b8b59d307646fe9008b8287df77b3452735fed,0x0,0x0),
(0x108e227bfd968ef69efdc92a56f32b8544bca07bd519c2802ffc1,0x0,0x79584e4f2baa2ac1399e910217cfff1360b4ef116bcbc9176354),
(0xecf24d8e9d7ade29c3904f2dfc643c1b4b4079240caa41b6909711,0x0,0xeb77acd2bfd4cb5855965fad436af0abd6871f5834681c21964f75),
(0x1a7c9aef928268c66988fadc3b859e30fceeb141a17718e3870a7b8863e4403,0x0,0xef19f31a7051c6fbaaa61dffdabfe98dee395fd5d15873aed7ece7829b3ca2),
(0xf64b257149383cc571173557d13672e216c46b8dff2ac12b127ffacf3df3cad8371959bbe741,0x0,0x7abef1eec820b1d2ba8274fce507b807123206a560880b23e4e362b8c9b2fcc9455da5f18b9c),
(0xdef91e5595e7c7f658fb8045d0e1221733ed21f,0x0,0x0),
(0x6f65caad47b1038ac9c0a689dfb5c618ae7feaf7282b3dc8fbad5,0x0,0x1c645cc63bcf692e0443afcdd5beb497066485d4d2cb1c9b31e5a),
(0xb6127aa77e54f5b4eadf40132761d52dca023e6e81af98713708c299ad095409b301,0x0,0x4c5dc9c09221cddeaf2845e22b7009fbf2090dcaa26e7771ee7ae34649e2dbf04387),
(0xf64e959f2fbdccf843b00d3d2949b0145683f478521cf0dc88e9c660f253bd3ab8527f661201,0xe76052258ae07a0d0b9e8f10446e3c21a7623699a985a819ab68b336f6435d0a0ed4121c7867,0x62fca05c033aceb10fc22f1b453c7c38ed08d9326651d75c1da9efbd3fb2f597e9a5a663f265),
(0x1c725a7c9678973fd0be3fd9bf0fbb7b49387dbd1673,0x0,0x0),
(0x210263377b48907111287cd4ea6345e16df6e72a0e407a0bb2c8712a91,0x0,0xbcb2e4357591e8af53a61d25ad36381e61e12681c2de0fed76731ddc6),
(0xf650a874f184f9b6c5eaf7117f918c7bfbabb79bd018701b237f64202467970fd51a36d54841,0x43677f6c05df474ae1732af26372ed33c1d09d4134c5003f2f64d22e723845a13e5b1636fce5,0x9af59c6a3f8e97d924dd508d853a0fb900526ce7cdc89c4384aaafbeebef50b4eaab3763562),
(0xcaedabdd9d4106d5644bd93d81ca93e3bceee02cc7b57241,0x0,0x0),
(0xf6534fdd3f73087573ff338efe9770d74b58ee1b018d4105c7e733d3438ff30a926e69eaa541,0x81ff4d4236d6204045a81f7ec0624f37bdb5c3d0c88f528e1631188b7824f4d18d6f88d7aaae,0x140a2883e31c9beb54c012d71a3051d6b5dc07b62f8ea76e44ffa510cb16f060f9bfd302bb04),
(0x2426d842cde4a39b11a00499482f722b009a54514abd3,0x0,0x0),
(0x6812eb71ce086527e29c9a924ed9e873cc33f9444f2498e512d,0x0,0x5a21dbb735c6e708f74c52f5bae11f9d848a8cdbb7f3725aae3),
(0x52f4080545a9afa2196ae50132ac688ecd234b3e9eeffacd91c063b5,0x0,0x1afe807c2b2992fadd407799be43b39638e48780e186fe34e855aa49),
(0xf5de8f347fc428a6d5f537b57176b428bb1701400dd4d5ed3f056625f8e44e361bb,0xa23cc7aee079b5a62954212b89f4746d490872a16e4705411959bc71d0f21e5caa8,0x6a3a490894bf0c1487c2244671d57ca3d5ed916dec4eb70c243ca6abd77366a6dd1),
(0xf65995078c8b15d34caf708f2a955f64771d0ba4cafb0a5b581dd03a0a1ff9c17105b5ae22c1,0xe4b34dda0dfb766bc632fe800054ea94e84267c32ca3a983ca37d36308d597d127c5a4723127,0x69c0620bd38a1f4a2f5ff8f02a2e17bcb74905cd6b27160491686191efbfe1c9494d3bf3c9e3),
(0x9ef7d2e8d39ac618e2c8e871351270a2552cb3aaf53d7e33,0x0,0x0),
(0xa71b4c4471a59e02ce24253dcca3a05c369467a5404a7578a2457e337b473e78ba8dc1,0x354f5cd4db169cae7bc05555c9f6bc031adb19b6ee54b5a757d596a2c8feab854f2710,0x8b135532f4b0e61ed21a8b198df9fd00355a7e8f1c4637451a98ae5b4bffdafb9caf8f),
(0xf660a56c3ca1e8c0a846dcf2f09a5c425367f9b1dbd29755f45f1188bafe667c5785f24816c1,0x88c747b31661bc57d99460f68b16e5d222a22acd11540e4a37849b9c91276c7cb955010500a,0xdee697fa131745beac5710bbbd24fe90dac8b064fd409deb5441ab87dcf297cafd93b625ac02),
(0x1d570918651b54cc49939bd1162cc8d611a6e96e9a60f5b8839,0x0,0x0),
(0x39ea8c2e2da4e17579c4e5f5ccf8754d4bb594a6716d82c394a8c13,0x2b19d70240d137b913e6c8452a2fefb17f606fede82622f45eca530,0xfc97c9ddebe98466246a4e165c6bdc6c0925c96e10a0117d79bea0),
(0x87bdb88c3afa706b55657af818662a1b9dd939cfffd4f2a3850269979,0x1f57d97bd16c33f6c25b414515ab9b29846f114b209c84dd814a36b19,0x49e09f6a58cee7a9f34a2429be22113475d6b4c0f0b54979d40c1b466),
(0xf673e8d9218d78a3bab518d4f55ae83b50bac00d0c300c8c66935ea49bfd554c2cf069415601,0x7467ed52fe46f85271fe419742a5de224b3820472000cb23c7f83feb1158fd8190cad05cb343,0xaa0823ef0f1e2a0921cfc95bd4fa762da176c3b08370269c4a13642513abf9255a1a6e2db041),
(0x136721d97e29025d52d45465777f3766d5ee3437a56ab,0x0,0x0),
(0x32462dc406766870733b57e84cfde1566c143fd3287842b50415e2ef,0x0,0x18cd35b0bfde30f1f27413ca022bf43f40ea05e6778ea4443d6991a3),
(0xe374922a7afb62079fbe583121f7ea30e37bef70f1c1041b298fe41cfc7bf26f0e5a12f,0x0,0x387fc754a75e423d05f6ccaaf8c137bb4014969a9383dd6cf04f47718bdc352f77f2c78),
(0xf66a441fc819d5716e0ed12971ea954900d9407dc0a0fd6438be498d49ac624cd3725b82d841,0xa1deae339ee1b16476bf79afa2e8af69ccadfa9d23898fbcc2e351f27290190b029320d2a498,0xc91defe9b190b18793e5f04f010a6a65b3bd8439b9f1d0793102f7d8b75992bb79877a8cc256),
(0x21c0d7252f2037de8a0730c134a40797156840b06142d758d,0x0,0x0),
(0x1b108270f504693a8d7ad4e08cd8587d539725244c1e6350877507d3ebf9,0x0,0xad24beb7e513d3460a15f156dfd74ce645b79f32f7db133db6a59b3fa81),
(0x6c787c49a2bd3628aea6a4617e7337ec81f642b7b75c1803a84a1f5e8f1820ba6d33,0x16e0a5c27c8b14d6a6e1d253c85e0b5801eefe1a07d947f0b0c86a54246541a2d408,0x4e9c3410671ea5136ab7db9054076ec3f31a5df968dbfbb6e3dbb9719714bdc4b28a),
(0xf66c1bad11319e6cd6f964079d8216e7afcf092be63ab4151e0c678ce4da807909e407dbdc81,0x0,0x1414dd71f992b15d9934d46b308b784ec5b4c70a78486a63d67ab467aa8aded5ee5cf88c633c),
(0x1b2af32bddde13ede1f6177cb5827a4414fd904b3c9e5010a0f,0x0,0x0),
(0xb72ca9451df6101d6ed8225e2fa2a39034068699c3012592f41c587396b9c0daa9,0x0,0x137ae8dd87ab8396783ac6bafb44ce0ac3312701a708549dfcf5862e5d5e52fbe1),
(0xf66fd2d6a1b2f37faf613b28c1f90b27af1ef5bc544589013b9fea71ce97c716202a4450c701,0x5961a36570837a0ac9b9dcb9da5f21f99fb89b684fc11793f073453e7fce98afc6ab7e3f7b71,0x8156f27ca29a667cacffee91eb73aa617ec38c6a6655e0bb4ae9086740e90627c31049434ad7),
(0x15fcced1303a8b308703c0981097b6e044e83c81aa0a79c1,0x0,0x0),
(0x3ca8e0bd4207d3383b9bf7c050b8f8aa54188db3bb6293fe8d69e4f,0x0,0x1bbe7b0e1307ecc40f5bcc73003fecab5f7273bcf7067a39cb24ef2),
(0xce21d0a4d8171ba18289a30cf14425ee911d840b30fab60c39a395f0e00f3,0x0,0x470ca98991341152514fe00c528e4371b478f5ac5046bf408bf1d799b34ac),
(0x6b179165a444015ae8d181b5b95867b8b498259395a5fbdf7eed5f71ac7806f,0x0,0x5b22b36ced68169e752c4e1ade66f04ba31a498eed2d5eb4a05653d6b4c9ddf),
(0xf67542b48007a7da57e3a10c6db4d14d135f687364c53d38427989256198ce286bd1a2c3a681,0x0,0xc8bb8820f77fcd0a85474fe542f803ac1b213b24f2ed1be663a37af1f47c1b1cb3b2c711281d),
(0x8f5b89f4da03f9ad2ca3d179898bd30888a0a8f295369d53,0x0,0x0),
(0x18a399c8bf8238d3818ba100226b070903bdfa9d4599de47f81262a857206b,0x0,0xf1ed7fc98091873aaa5be1a0ff3cc2932054eadb62aeb6f6ee872c9afb858),
(0x8877013e7291f2c7c54adfd47fce454d0af388d73b30c668f0951928ea79e3b4342e79,0x0,0x6cd460435cf562676194ad033a45ce719d0e7afc8a9406be14398ae1d3cacbcf8ef6a1),
(0xf678c76bc5783d2571c7abfc3a74ffd76b99afcafc7e7c3e60283668137e1362ffd130d75641,0x8fd58f6a1f48e58d96ba0e4655915118320c66ddf70d11c92b8b99d75f9d01aaa12d5a05721d,0x6ca558c8f05caecd3ed025ff2608721ef357b14da54509e43de22c5aacdf3c010f53b70c3a4e),
(0x3753ca0c83f373896c58e074e2231afe743918ab5e9389,0x0,0x0),
(0x5e4395ce8ecab9487c309b42aa34d6d20918195e424c6780a9bd926b9,0x5b594951a1cbfb57751edbb197df6be0d042f455f068142dd0041a29b,0x45b73ee56e26756ae79a8fcf09feaed50f0ce843c0c6fa0b4d0274d71),
(0xbc2055f48f0e78e809646a22aa7ebba0e0a509c9ea2b881c67a0da14842aa9601,0x0,0x61e1058691b2136e3b1daf94be8a4fc477580c6b73132c53ee2546dc343ae9e7f),
(0xf67bf198b14d78a7ff90f308b8aae5d9d2ecd1ea7f513763583f20a49fb605dc15b7cdfd5fc1,0x8e8e05544942376571979766d9363b8fc00ec2eef9cfcd55981bb7acbf3896342c0aa450dc61,0xee27238b5285811de9911999ccbfac55b746579850ad0045abe0fd10495e7e395c120d8006ee),
(0x5244b9423b98690c70e622046a23049fe086c5f39e59,0x0,0x0),
(0xdadb55f04129659bf3309b83fbd7e9b147ca4123e810f0ff6f9e9,0x9fee0a3f6b9145cfed05ec9d04047804cfd45a5f65fc749bef44,0x3a7e90f29f8e903a1133b03b8dfbee0c17b94d46ddb3ed0c3816b),
(0x508b079a4f80eafc8b16d873dfd8f22ba8c3a4921d0bd89d12814974b3b,0x1331e68588926263ef2c255c43b967d8beb44f84e3edb63e8dee306e91b,0x9b5092ded8fe3af3565197b6ef7cc2bb7801028fd8fcd3bd5990eb7c1e),
(0xf67fb0a242ebcd07ce7a6d09976c29b520cdb5edac53101a943a43b93bccfe81aab063685181,0x0,0x7e47a36bdf411c35d3ac0594f40c747c512c3d24ac46d8bcc74b9e31c74083316370b4a40430),
(0x38faa65149bb72b07fd19acf01cde0977ec72262b0bdc6a9aed,0x0,0x0),
(0x5396034cbc3020034bae7a468c5d94c27eea9f677ab042502f1c7da513,0x3187cfcb74dded47f34bed36b31a0bab0dd2d1d5bd139e24b52939c19c,0xb6e0525e4d3f454bdf80e54d44f8a3e63a01723bb3149932449d7a008),
(0x2e7bdc00a2b80d73322280e3421dcf72b610452234b6c6e9d9f9499e19c70fbc81f9,0x0,0x2302a7c1673224dac8765dc5f63d472b824cd9a32b624670aa814faca7c95a59716f),
(0xf693699860e6a90c1bbd77a128cb038813b91381d3c32bde29540ae33d36cb8d5d5237e0f981,0xb9bedfcad143687c9a25476eb817482cc4a62106fef2896d95c982d874dfd8e8443105642edd,0x69cb78cf93908f69909c19c387e2d037ed899c5aff55174a45a360619f3a51435cfb9a11706e),
(0x36a54a2afc62a1d50180e09ad2f477350b34d86dd85fb,0x0,0x0),
(0x13ef3384d370edaf9191926aabaeceb7f7460f164c873b8c5579e2fbf3fbdc5,0x0,0x40a831f437937622d0994172f3eb176b04728b725f85801987a9aa8e384ac6),
(0xf6944cba4815441565f32d372f8c819a2ed15d91d868db20df381bc3b2bd65919ad8e2635d81,0xd14015411cca0ef1af72d565f503141f14129f6aeb7329d62555afc1201dcc9ff5cb617aa72a,0xa7aa36661999fa985a7b29f614d56b71249e6daaba5e425358d5793068650ca35dca6ce2a173),
(0xc2150fd0a249e733bd0324c44e1a8b15cd5c9aae269a3d,0x0,0x0),
(0x92ddbed3f1073baa44937c44f3994080d0cd2588b87d77d7895b,0x0,0x8e35f5b998d73346431c300f3076332c2037de7c9b7977601d66),
(0x3bc82b76e801f1bd95c600b80ff3963c22aeffc2d233526c3fdfd1c249ed771,0x0,0x39da8c51eb5a3373d250ab99e0d8f76f0ea8c5c5f1dafd51fb0619a24035ca5),
(0xf68bd34af41b47011a0054d2fab295cfa70318be0b2cb813231738ef13daf6f2c752e382c081,0xa592956408d753ed6e937dd74ddf7b5c8c6750cf41ca40213decee5e2f33b6f3e3447ae6e2d4,0x9bf549fefc4f0651e45fc47d1c242fdac10bea4eb848005f44451566133454ed862a5da4cd2a),
(0x162e4c4d24dd73c57afebc4be8cbfd6a73c6c7baeb9ac619,0x0,0x0),
(0x15c422248255e5191403385962d9f50a1c84d635a9c91d8d43be234a1,0x4c7c5b889e7dfd546fdbe7d994df5ab05745e04be6623b96f185c3df,0x1548a71996779a4e7831947f0a4329efba46c6e4f8600e5ac9969ca57),
(0xadc3656d4157e3ed2444115aff302654518ad0c40e8dfaa300ad3fb8015124d51,0x84db07000f4b9f084c75b898f1e2a1458208b9601d64621b049ba87adcda729c2,0x9ddefdf3a16903ea4bdd45ebb2021cc8d4fac92765acd3be6c64417a42991db5d),
(0xf6930686ca1b71dd3235934ec30bd92babec35c8db7beb35c1b91d1eb65173571df6dd632981,0xdf29832a7502d9cc11e7d13252e6fa775f75ec3dd3e691bb8a1f7aa0c0d0aa912021ee94cc8f,0xb9179e82ee94eb78bf2434440f1d49d2c2c1778f0fe1b5ebae438f8de96c58b0e2542a49b120),
(0x1f3de15e1e5a77217fd27e998df9ba0ed2080dbec9c221adff,0x0,0x0),
(0x8c301259ed219d9a50694ed615a771bd3bc3dda2fe0a7e2a2ee961d,0x0,0x7513da90567954402e2e62bc3379d35c47fd925ddc838ba8eeb330f),
(0xf6a412e90915447d457197433208347b53cc318a227d4f1bf5266d9254dae950f056851bc6c1,0xaf6e1ce72e26807a8304decdbc6bac3733e172d0e92573af87f33feabebbb2fef0a5d44fd9d8,0x46d07c12850da3daf370802ed65967711b3a65f2a8a56519aa462aab86b20e4aeb31261d8f39),
(0x9a6d47b2a80ccb0ce857b11d52e4bb2810301996dd511d,0x0,0x0),
(0x11d4080512b3dbf3c5d72d490c413f2343b0694798db4977f11410e0e33,0x0,0xf58a08945492bbd3f51d2ebc3a7e585013203280493da8935d2593e345),
(0x151d3f85e677a1793c0b06b4be9246199f3237cd1a6222999131fc363016dfdb09f63d,0x0,0x1869a03dca86a15a404dd16df68686a9c49e79e43dc5ba402ab6abf2e376ce93ad5d),
(0xf697cb652fd85cd90f21af5513a900d2173b8317111dc02bd7d243c41becedc802e6d47c0301,0x657464745c7f7f79e7ed6a3d6d06da47996564b1059eb26ab756b446e4f6e2671cbb7201989e,0xce76cac894752e6656615caa2620bab0bb1d5c4a34a4f24deec9dbd45afc86c5c5f78822271d),
(0x77fd6e8c93e6dae2428f17224b2da4b62bb07f3d80c69f8b39,0x0,0x0),
(0x3e2bc0612bcba79c46bda741fbd4e95ad5d7618277eb9a0372da33a4b,0x13a5162d495e41cf4cf49bc66e8d558d3619ae1f381697e2b4d7e941b,0x24ca1ea2e6c2ed6717c67c3f29d335dae4f3467539ea3f4d284434478),
(0xcf30d3e1851134dddb33396772765263347eef1280490d6e0c13f3c276c725,0x0,0x94f0064b579e2bc23be5dc0d05061e1cc356ebca3917bc73afe40dc9091ee5),
(0xf69c22de34fa307020f5d85c6e99933879563a0bdca152cc500cf9b069dce09ffe0c1a325001,0x0,0xdf0d22cb1df5827d5373dc1135f8ee6ae56a8259e05850674c0f22338a2007a3571da6d53b97),
(0x585ec982f2d205e67597c552a871a3b9548ddb5957cd8d1f,0x0,0x0),
(0xcaa229664d43b79ed57d20a53fbcca848227e3d95779dac1b0fbeae5,0xc5682520570882b76e5b2d1791cf6ac87ef1029891550c6869ff027e,0x748d2bdc1faa77eb3ce48335c802882c0d92e2171c24c1c15998bc3f),
(0x6b536889960ff52ec06cdc5d3ba08bdfe54df0bd11acbcb94aedff4069f6db85,0x0,0xe23b885745a73125d91e9ba729f543c7897b095a9e7b16840545873870d3b38),
(0xf6a01d815d071e7286fe07d566edf8397de06ec2d43f60d509a5a166e150b1df01812b7b7bc1,0xd4f620688ed07e7b7f73c534b11c9beb96892e92c968437d4316c9e1c6425a28ad01c084a80a,0x5b8938f7c23eabeea1afbc6febf511932d806905654964e879d55c3f69a3b0012492dba69777),
(0x27616c4e012083ddb8f130a5b20bdc5520a40d436190abc4c57,0x0,0x0),
(0x2b340f2b9bf742a05c5774dd6914b4139999692a443f9edbb771f92115f,0x13aaf02fec9b0295ee66620725a21c7309e31024fbfe5b5f3acc83a9979,0xca5a7cec675973e570fc1e2590b527121d9c2163a716e2950c739f3d23),
(0x19775137397ffd68ae3bb79128cf8919d9f6e6a68f8232a98897f713c4f829e3ea67,0x0,0x122eaee3ea5499d61c79b81f4e42f3dae3a5dc36cd5569ac6752f52566a24ec94424),
(0xf6a6373f32ea1508e4735fc42f1e09d8c57be2c42a6f74d08d2b70d2e0552d3b78f5c502d841,0x0,0xf131bb0de87977be47579a58d72975081839303f8860a97d7ca9f5ea794419a06d6b44e80b79),
(0x2a8438d900ef8473169b83d3db3c8dad75aa65ff371768cca7,0x0,0x0),
(0x63373ade61f964c221204ca98f9ffbe10daa0517e05aa8b385758c9ed3,0x0,0x27a39bace50de94dabc702ca4925362681a0e08c240c970c44193ffba4),
(0x6b64adbbf1341cd21ab8864c1e752e0f0e8de67200fbe8653f82330576bf306f7e9d0dac9,0x0,0xdddcdd40b83827b85824731e55d79802f5b66bd5938835ba2b20f081226946fb97261ae),
(0xf6ab3f0bae03b232955fd476d5f525ca956dec356521bfba15bb97ed99822d9ba30144cc54c1,0x0,0xa2e9711283635230d85fdbb09556c3952310594a63c2263a0232c4a536701c50463e34920304),
(0x2e01809f3b19435ef2e6a48d572829cc46eb88d60665bf8b43,0x0,0x0),
(0x1e196b2b7736f1f94857b5ce1dbb586839c9ea4f00eea92dfa111d1f,0x0,0x196de9aa49baab7250d6f5f97f17f322df9d0ee81a60d3695aba5134),
(0x21fdc95db5f5855b39f0ca19911ea52f932f4b6351e8dcbb14ea906fc1853c8678879,0x0,0x2187b5d7639df28476fe00b81b9201ec394e505a54230d59c9dbe98f1941b8bba2729),
(0xf6af2e4fa4b676e416e8966f78702a8d10ff5103f06fef2e8a83652f9a19ef9c7a8b7ff0c381,0x85ec508e4993935784489b7a96a8cc52e7fd6ac17eeca36a089d94c9653a07bafe838a71a62a,0x41b62067d9ebf0e27ab404e8b997ad57b14f7b38eaf0257e170522e2d0e90a3fbb7bdf6c5189),
(0x122db923103f4d1c223e8d268b7c23a3f6d00a501e9f,0x0,0x0),
(0x1c8153f058db1aadab5bc6ad00ed4f22c7649dec8c774adad97241,0xa221fed009fc94eeeee609a20855d5f8caab88afceeb5f9c7cde5,0xee90b4e37a7d25f1e1e1754234dbbf4560258ac663585136b6b8c),
(0x8d4c4d84271be3854e092a6ddc066db0d22e96f4623830d0ca1025cf28840e002c5e6d,0x136a07623bb756f409b11496151f0f71114aea9c5ea6ee6deae432106e2a1723814d1e,0x2f23a8bbf8303cc5926a067c6e6eb532ea12e3d72fe49a9e0dc4818df1eaba3362942f),
(0xf6ecf6d5a61d72b43a5fd28d82d31885eabea8c0da1777cd2b0a3bfaf026d1628953acdbd7c1,0x58ce5f93018fc1aeeed6538da60d34bd5f996c109038075f8ce6922c48bf4d7bcba7f024f5f7,0xd78c1235b8c27276de202768fa57c5eab8d65c3eb4463532edbd1f3df178993ca4309ab7456f),
(0x1aa9769dbcacc1d78cdc8058c515436f41b4fcf1f6a1051,0x0,0x0),
(0x44a297035ebf4068faad65e3fe17ad67ee409a1053500df513332d9be723d3,0x33fba1104eebe4b8078869acd2e783db46e59e6cb0b07e53ce306bed496f91,0x4bb18f602d6840bd386a74771c36770388486bbab575807a992ba2cabb93c),
(0xf6c2369a0e2a408e5d9dbc5e5b5582490f2211431bf372634ab10f8b435268f8c861a655f541,0x0,0xd3de44c31854c89288bf74df87594ad02846b3a07ebd86a5611d0bb23705e42412b8b5f8fc2c),
(0x57ff6c0ea60974a9abbf7aab99cc4402d980eb4bf8c5,0x0,0x0),
(0x37d92dc62bd2d5e461d238d4b925b0978c3ef6b76cf1a5e86027e87,0x0,0x148233e4d102e5dbd2db7b393849881e3dc5ced6b81d713afc46bc9),
(0x307c4bfd4b8bca3185ecc1d6adbcf6a0c175453589079c6fefa23e4ff5,0x0,0x16f7c58efc2ee9dd14a077805c4db82f0ce121f27121e102d2ef189b2),
(0x125be7f5f4afc954cc784569a67f1c9f07a79bf83f5c808dc99ee8fbb4ae8311f,0xe0208e54083bdd45bba8a2a2c81f6aaaa7af05f0f314f4c907985fe207d6dd5e,0x1057cd93d1d8877f7701e95086008093fd2418cc4c2e29feaf0e6f6ef60ca996b),
(0xf6c613d5c3fe9207833d2408338fecd3e26ea6fb68a93ef820cda5ecd44992d5e26686d02881,0x97a9dc9604cc15d60a30a01390d3b20e85e45724ead24883f69b6b4f966899850df8d3c5e9d8,0x92a4bf9e2c68486cddc64ce6d78a4534914c5bacff69bc97cd671d3812c92ddf23746f4af298),
(0xd73c384ccc6dee7229ac28ac1c50fdbe946990ba748be5edf,0x0,0x0),
(0x175ffdc7aac501f32058852a0da9f56cf4b36e421f0fed170146504292406d92e1,0x0,0x3e72054ddd7040528efef3f9492cb065ed2f6e6674b1cce5f71f2353957575e58),
(0xf6cf62a1b4c3785194b20b0209c508713d13f5cbcbbd423454979e59b23f0d43f0a557891241,0x0,0x365420ec9082aae585b64f2a87df283300af50a21dcbcbbc40d48a3656c3be03ec0c50cba1b1),
(0x14c0567f4381b6b3c5f8462eee42f20ebec14b8c99,0x0,0x0),
(0x11a6951d6fc838e292e7e724ed6a8e33023f6e1b4d3ac7fa59323,0x1071c3bf36af988ff2c7d1fa54ed84e4c4374d62752f3a248a7be,0xfd3b41bb56445f06001098fdd95f3562bb1dca88e97eeaa48ec5),
(0x6b7612c58fb71db485445552f12e0767f6d5a66d9b014c7753b6d259cb7,0x10d70d36d3ec22c971b07aee95b25fe0c7428ba7e798e86be653e8acdd6,0x44ab2efcbc95c4d6d4874cefbbe1279832a1dfb27faeb7cddb4455eeffc),
(0xf6d18f788ce6feec94d445809ee6f8771f66da1883cacaff0159c6275d29fc20105221c8a141,0xc3c8901d1621e87a8b22459ed0597ec5b968dc6870ef0f9f7796ad7739f75e3e20e4e7d15ec7,0x1133ccfe362076966a62fead219b75fcf83ea9066e6de8685601017a584701381f7223dd83de),
(0x1d4cf8d1952a09dff87802b122940c4a82e8fae1957b,0x0,0x0),
(0x53706c1af273c6988d75962ca59494672b089ffefcd48a36db6025a7bcd,0x20dd401fe0fd4ee5d1802bd22a1f2301a1905dc7e7e324669f3e67b7214,0xb920c041eeeb8f05c35f9e0a91472818000f5196992e5fb48a99eef411),
(0x113894abe8fa6c963045195e3de1ec2c91287d57ca2aa98035e0fbeb7fa8d885459243a53,0x0,0x5c294328109e68b56519941edfb513ab4e44fe2bb8121276dbc2adcf1330e2d0b91a8349),
(0xf6dcd53352fbd215f2728866b395574bddd628e052ea8c8a5eb0c25d30047445eceaa66d0a01,0x194925c5c229e7235085b3ea2186acb4be1c5bf232bd9c91d9116b72073f0198e0adcb5169b6,0x3bcdf77d7e3e36c8b12f43da192eafd5a92ff84b4fd53aa849234734e8526e35b524e71c5946),
(0xdd4e95fe358a35403e41145b18b24c5cceb79b8ab4f037c1,0x0,0x0),
(0x37765e2e164f077ee9745c7f70de85f0bb0e65a79645eb395c6941a5,0x0,0x1b484c0370000f61421788601bf24380204a208467592200de658e2b),
(0x1df5769403e3a230fd01720ca19f39f1f91ca105e7f449e43eddb9b37ee39d649,0xe324dfadce40ac3635db241f713795e230706675bb7217e60d4b1d43a4e7c9d5,0x1cadfacc06148421bf1ba6e0651d9eedf8f2716cabbfb57941347e457300ba3d4),
(0xf6da465675f0fafaa4327bf9b2937380b2700d1b352d4886e68b4c0dc6032a69903773021981,0x1fc27cdb7e79ab6b92f067a30159e5566d5835fa3e0eeb3acd45f2413d8f4cc8ff3f2dde50ca,0x649b925e7238aca058ab1cadfc409b50bcffc3198f1f8990d680b0f8453323aebf8e89afb7ef),
(0x68223518eab1867ebaeb4caa572bdc9f45cd6551eff79836bb,0x0,0x0),
(0xcff3779a8f049cfde9534c6c15f35cb41873226850a67c876ed34d1,0x0,0x375d599d1cccbeb76ceb002ef2e4701956b1c384ebc2bd379b35e22),
(0xa8fae7f12995192ff31a59cc6b443a70a5822ba1e66b1c75ee90e6a347598959a345,0x6bff9ef4082f508ae2ee44602e7477e676abeb5d03532010de9e61940c93a8f1a46a,0xcae646660b7d5524b7bdb81f972cfa3df9b4899e90f184eee7dcb90a74a72cbb5f4),
(0xf6dd9f0c6160013d4a2e073e1b8e2896faad163b72fcfe86260f2d3d9fcf2236f3bbd5043a41,0x30b27ecf9449404cc2fc01bf5cedf68c9a7c35a192af5ad522e6f77db8968db60d2870e6f3d4,0xecc0489c5b7c510a590526e90450779a9669a2700d08571a851ce5a48132e7ac251f9039ab8f),
(0x14e040d1e53252f14bd4060ac57c6232448c08e0c4c48abf,0x0,0x0),
(0x59959428b71ac40d96f6092d96d8971a8d913909b385bd0bb31,0x0,0x235b3ecf0a3de763da6929c47856c78cece2dda0785d5ac6c3e),
(0x23f6cc49798a9deba8e0be59d25eabb5e2476e6d26dc1cbfe1376528bb2243c581dfc0cf5,0x0,0x214e964689cb196617e4bdead57414852782cecfff7ae4eaa81bca974e19b477d4a44553e),
(0xf6e4940da7518a7f7d285cc1c01fc9ea71973e3cbb1b427b189e7a4a1b237cbe733490e32981,0x0,0x1ea7f291533d6d78eb4f14213680cbadd18cc55324d3cab1b8a9fa0f0fb8e5adb1057aca75c0),
(0x4b3d91106c110c52d599d05161608f3ef5bd7f4b6a72a81,0x0,0x0),
(0x138e5f916a44f6f01a924833b2eb893619b4fe026d33093801d89f39e6405989,0x4c9cb32c4d95a3ce97b8d6fbb4f3475521e78bc934539073b86103bd7ca15a9,0xdacc06cad58e714e5f9bd505d5e026145d7cc0081b42ec4f04069c49a75105c),
(0x2be247af4916529aa9b84a9a571a6fae50f9e031954575656e882b65c663f6b2f0435,0x2a0a96ac21454f1bfb59f1a9cae9581c0201cd3f8c75d9eb6cb42ed01f417e2b9500c,0x2dd775112f9322f5f8f6b235c25d6c9b9bfa969393a988c99a2813dd8f295acf47d9),
(0xf6f3eb405ecad18e7a765baa76bcea58923a1e66510714148192d5f405009574b3ffbef59701,0xad677dfd14d30fe72f271e1f300e24e113564e303173a3c6c7d8de60e36215bbb5b55a3f8723,0xb18a9bea124bc90f02700a2344f4d7a8078666c825b76ca5e774a26a551f5b94389673b2f0bc),
(0x867c5a3afd39072c3199eaf0dfe0de3e5cbfbb8e24046c59,0x0,0x0),
(0x19da07e5d68e138bb86e0d4f674bc1c45a1df184b5bb3b47924f9d82ca9,0xdaff43e9f78ae584ab258b7e9e14cab80c6a14e0dfa0b65cb68de11c80,0x1c1a03ee706a421d01d5b00a128c1173679931273b4646e5e017324291),
(0xf6ef8c7997546af838065cb800c277f3f2fa7514b3fe00d9ff95ac4cd667fb0975574e64f9c1,0x60a7b38319814c9f7a4c6bb57274bceb6ce88cc65cd3d04e5d93d57e9638acb778ec72a9895b,0x8206f749c54b6946b35783b1b7772a1cb7d5be69881be5ef5fcb59e05a4f37e973ae40b2d0e8),
(0x495387c55f0ef95b5a5ac619019fe89d6ab32a7b0a2b8d3f,0x0,0x0),
(0x2604c8b0fec93da425d0fb197794c743fba965f80a34bf811cceb5,0x0,0x7533b22c605f7df355a65be52637c2ee77ea92ad9a78f9f4cee7),
(0x979f4c307fdca968c720b3a8ccbad0858b0fb2a84777e441a58ec8f63f,0x0,0x3c0ab25cf3ebce077989b65ea851b9df25ec7a0cfa75cf75d3252d67a7),
(0x42c77166e7371cc327ca1252dbb8f843278cb96bf660aa9401428543c91171bf693ba5,0x0,0x3a17f8223e7f7c8a2c1bc8e3c1ead38f8a423e8c71d314f33400ad28b98f97cfcc0157),
(0xf6efd279bbb9a7028d3669ea21ac41a8ef0d114553ff140ad420c93e7936a0094f6d674f3ac1,0x0,0x30efb1885418f7e60677368152e494bcd4e069405f0e6260a8fce68fc13d30755a06bb5627bd),
(0x13363888291a87cb2159b4601ab89e153d817e2a8e0e82d,0x0,0x0),
(0x11221ddde03a0523fc36ac27100ab799e0f653f0172ce833e76db3e1,0x5d79e1f2f41de33c9466ef6fa2f939579d8db86ff1a80564cd8d3ed,0x550899f09e17cdd31afc948e4d1980c40e4f38080fdcefaddec0358),
(0x8b796abfe1a5e0eba347b3d21707ee2c786b9ecd838e50d6f766d6e77b2052a2f37d,0x35e9a22bae8714be3ae8facad09035190e767ff5df6a7a29e0c681b088c70bc1d3c2,0x681e5591fc14248ebb752876d89736dd16d7f8a5a115d69aeceb4299f690573b5f9e),
(0xf6f14a1506b35efcee39b3d190b805cae3e9030a7ee15ec5fdcaa07a90e1c8743837db0a8b81,0x0,0xa384ad8184526d93869edabecc34f7970d062545397c5f0d7e09fd8d388aecfc44358f051caf),
(0x7148638e3c39add3340410c8bc6ef4bac215ffc634883f,0x0,0x0),
(0xd5d18e73dbeee0b4d34c7a2898c69bdae95282aa078f4234c9862f3b9051d,0xcdbb1d554173ca08396e5312ab0c794f93d9a9cb75176325724b5f3a5f730,0x114029ccdf023c9f7d49fd579d06de00e4411ce533f9c53c16525d6349e35),
(0x11a1939b15b6a68f691c6262b0f90081e021f319809ddf7fb706f2a2c6ea36fdb,0x29cb0bef2a3d21ebad9cee62a6823543d23c895a55c8ec87591e6d0cfd4ef0c6,0x4e5dd5b797e7a2712e74b627ec9043f723f0f5862356f554ceba5a71dfef90e5),
(0xf7004665c87ae11af21a19f6d43ea7453097541cf86d8bf0fc9be2f50ff040119bd696f0a881,0x72c37c0b31929eb37b51062fc2fe670dfaa33ebf5e2470935be500edff5ae5c0a4e8ce8557b0,0x32a6c4ac77f585bee7953cd99d2ff7ffe3b3563a4c8ae4aa0e8c55783e866aedace8fbc6c346),
(0xa1cfc42fccce4b93e08b0be28ac9f657bcd7a5da96abe4c045,0x0,0x0),
(0x93fb7d0fc4a10f76ae163e8fb5f6b6eae25c686386b36767b7dc1afd,0x0,0x4117e69733a1057d62f425483d0c687a63e6f8d3e7025faceccc0b91),
(0x214408d67868033295a6f2b7b9511493aafe208733aec6b51a94e7b4b108c88a2db9,0x1f9cf48fb3e59dc1ead67b738ea3af9bed931c6266253716c745aab7a8dddfda46cc,0x1204ac255ffc722acdc2f7d57ad2005d2cea4e34c179dc601de06c2c893b0b95aea6),
(0xf6fe5140935aa6f17f147f56cdd0bab42f089264cec012eddfc84bb95d4357263e86b215a4c1,0xa9d8aed22e16b9ad8cf457ee6a7ec715c7c5919495862c5cf6af7d36de223b8b3a5e68aab67d,0x3b4468a1665150ce7ef172165543154d7d9b63a5fbed2cc9fc3575eb24658415e56b8a0c5164),
(0x3c43597c08ef0134bef503bdb2fd2f8cd2f14c048a50ddb,0x0,0x0),
(0x95abd817417a1dc773bfbc97faaf898490acc1cf2d57e4c2980401419,0x0,0x598eb933711c44c50074aa674b640f1fcf0420f1d4b1dcbfe3adf8986),
(0xd6d5c8cb9af70a6367f17b8552d9312b8aebd42a661fdd248ce6743ed45c16f3bd,0x0,0x66a7242f20f2d859bedb7e5790a99ad24ce8aa692232e82dbb2ddb8a2877b9c107),
(0xf6ff4c035f3b5fedf0e7616dfe13f683e641a3058046e5da616b59368f7d9504d2165f8c1901,0x292cdf7653ccfc4a6de15b406163a6f2a6c3234d02b997b8328f02ffd267a0dae6cf8e8d70c6,0x24fcdc55a09f1091bf0001c83654667340a4aaea731cb24babf7edbcb56d1dcc84170e8671d7),
(0x355851d54287871a9b096947c9359139b3a5c820decd,0x0,0x0),
(0x545f86b31314fd39b8ca6d35a529989673eb6e3f9fd071756cadf10996f26de9,0x0,0x136c75c1aa38b6b0eacc4d970d852858c589dfd97d0c528818da059bfba38d9f),
(0xf701744c952ce57d2f2015664b4b5b80182bcbdc13bdcf980388be782d052dd2aadc288fd781,0x939931bc9a316896fe07af088892c3238acf7d2c385bb8f404919460296e61c0fd843c423761,0xcd3a4590019c381052c35329e0f88989f614b81b71085a6a21e693f653ed3fb1e60a08a52f85),
(0xc25f4a47bc6f236356d8a02558436dc19a87a3cf09a3,0x0,0x0),
(0xe403e202d1a708d85f448bd483a5863f09c6fc1fc52b990f5d6d,0x1da8d0d80c702d73a4122b576d3469164fa97bfa56c8c649c0e2,0x73cab7093539cd1b1982fedf4d272a848a5772aff114634af839),
(0x5d951b42c9a49c592623e0b9198d868b42f149ce0998a8081d16c2b25f,0x0,0x4e3cc48659e17aff0f10099c401b40ef2aafddee2573c2abb24dcf7e5e),
(0xf704f08138595d396f39ff59a4b64d91bba86c58f9bfeecd67a31bb18e7a50287a1c560d25c1,0x0,0x3d0350e022c8c8c60ea189c9b35e9b93fdc649c2802450d8074816a2d1476d66949c997d376e),
(0x353351998fd144e68f39bed18e68da905119aa3f481f4804b2b,0x0,0x0),
(0x4747c254bfb16350e9e65eaac58c161b4726cd6c75292379c525b,0x0,0x6a8d7603d3e4b0f40a645839cb41a5dea0e47601b1fb6423d85b),
(0x3575d1bf8fc50a7caf6cc700142bbdb8fbb343ce91f1d57984cb07,0x0,0x66c0e3ddf407b7a60c999be83473470b19ab547fb60a6e8278982),
(0x1887917d07dc7274af04fa7941d140c65106036de0937b805c629b8c22d220d3b,0xa9accb80adca3922ecbf434df175ef7c06edb4b63751a51f1214cc37a49c7197,0x33a30f65a9a006d0b56c97548d5d169822fa02940a3503f75fdc72c3173bd14),
(0xf711667cdaf5630ed5d399decd0452716d2af29e12725a5572738a3eabd9762283a0f3798981,0x88904a01da126e4f5f1f574175c1e9953ea790a53c3f6e3b1e0bf153b15c568841723fb20d4,0xaf1a67c322a62400eb02b59882d36cb4ede35239c857ce44e8826c2c2ff242fde3c309e44744),
(0x2f7d4d32a8811ad0cb4b54168884e30c9bf81c3938dc96fac9,0x0,0x0),
(0x1b0e36251c7411d43691aff68f9ca683a37b42a385c53464806a239b445c7d,0x182dd918a24977d2e745b2cdaf13567bc179a8efe9c75cea4e832eab16380d,0x10a1aba750c01496d68541a612d8711513ba0fcbfcd4e6ca2c2176aed2d13a),
(0xf716a44520546f6f869102abe05529ff71f005936622867062d6e72e84dd1037c9c046d3c481,0xee038d0eb85501ec8964b45e3c57b0d7f4d39570b41ba3803edb2f5b3c9b7cf91e420102dcdf,0x1de8cfbde4188a71b5c38a61a1e7e3dcabd4dd165cb735a67a633ed60f14c91a572516432010),
(0x62eb0e1f894f8931974c4d2ef2590aac105a2239bde5f24ad,0x0,0x0),
(0x2f61a49bcd39fcc4f7b385e09c45401abe498613d0b9fdbd0e84eee06d7,0x0,0x1ffd86fc33b3094d1fe581d349513c8fbc45911e81dc0236d44eab0ebc9),
(0xdc395110efaa6117511cd909072b6a5a5d50ae75c2a5f5e3beb153ed2663b9a27bc629,0x0,0xcb4835b4200ae4e3caf2727c962ff55dce22487e9d1ae4b4607a6179fa9bc3fbed03d6),
(0xf710f333c453e638e01eb95fdab2b4b6dffc2cde31f1301fd2383e315b2802af43f21b987fc1,0x0,0xf5da772910ec05ff993062a7f34cd9ffb863ef18da60d0e2f6bd6570c4d185d422999c71ff03),
(0x4b3efc2bb769707854cf528104a9f5b0c16b66ba5978f82b99,0x0,0x0),
(0x20ea97dc40b835ca14b21952bb0cd6dd1d82757d58e3eec0a239ac5c2e327e031,0x6c400377c0417150cb1ccb9a2f855ce2a917a9935bf41f20177f5e0a91160e44,0x1f9b5da383ee00822ad19cf7c9f74a6224aa971f07d4e8b03d036239151375924),
(0xf7156fb1e9f0d3c9ef614d02845fcdb6ab861a48dc32acd2315bb243b79a42ba3af9dcc4fd01,0x0,0x253e9db8dce1c6d1e715ff29a113ad04894f36882ee2bc13f6fab7c07c464a546c3fcc552a6d),
(0xabf9357e9f581a02c4507b1548442e0d7bf45067e204095879,0x0,0x0),
(0x96610573b5a15a36770b86e95bada94188e87b64edd30cef4db7d2d4aafc1,0x10baffb9e8df9df67d935e48673567cd170a996a90393e54220d17e66685f,0xf4bfc166551af31f81c02807c278ef2507e0e726cd21c8832280c3fd07bf),
(0x328497d4df04344e4bfddf5264cc56df578d55a3c6c380aaf4ee921b94fe90d,0x290ee9f8a135a397e491957bfe07975aea40eefc533017a63fea8082d41ceb8,0xf15fc940b9b0370c885474d78253e0614d6c6742017bbe5168294fd148cc50),
(0xf71d9d27fbff7c1b0b7331cb3826472b69e1dd0c14f143d925064d8f5010718b8b98df0b7a01,0x2a6449be9a85e5c56f3c0a500431271aef55e8a2663ccdd225676757c2d1ab80866e0cfd16a8,0x35239a5fa4e71216d2b9fc9b558103d106108e7bbc7624c6b44f855ca833e02d7e6aecb88b11),
(0x2c8cac07015e94cb66d56d921bb518ac48d06b0fb7a47,0x0,0x0),
(0x2e866d0b77234a603a8911b7d647b3b4949c2545f3cfa25263c9,0x0,0x1bdfe56a409877428f1cdd69c7376454470505bf562ebcfd32a6),
(0x1417411468e0a31e39e8929080e329b152ffea3ff88c36c11a07d89ecbb,0x0,0x66ba03b95ad0b4a6a42f64c76ce745fd55202fe148a2ca2bad6989d077),
(0x11a2cf017ec191478b24e8d1ef5327f37298bf3331813a09025f9a40b5b8690d3b98bd,0x0,0x5cfbaa502bebe5e5424b17a5eff52c11cb9f50d1c60b2d2fa75907a226e72b27ff2d8),
(0xf723b0fab3a02dde4080576fe1500264428277242e48691d854bb83c860c8fc4659175a04d01,0xde18623da58672b68db4ea9d8946679e2313f8514c766ddf863974f3701d490eda8da4b5c0a5,0xe9807b22f5e3d3aef526a7b66506d8001a2bd8ab80c1442d7483c8602f7a9eb4269da65270e1),
(0xb86dfa0a28192bb16fd2771ba1152057c9cda97ea622332d17,0x0,0x0),
(0x88103c3394200f2e5b94f25128816fb1a8540e1b3ec2b77591878e8a69,0x0,0x106acdca8f1b063585efba11e45fa025ed2c9a703a492feec0920bf87f),
(0x3b0414d21960cd976e1596cf96e3bfbe0ad406faf09014afc85f113daeef791f943d0704b55,0x0,0x9e97edba10f583a21010764024e1bbc31a0039b8250b89450905e401a4e8718703fd0be56c),
(0xf721172fca455cea1cfa678547d9b2ebcd57db472b184fa8aa02efe961e902af43f21b987fc1,0x0,0xf1d3402ad2c9d852e3ccafd3bbf9b8e50f47ad704cccbbaf2d2f8b44624338251e67b3530bbc),
(0xd601dee11d11b52fd6354385b215f8854b2fe9bf35,0x0,0x0),
(0x286ca80163c7f217d838be5fee9862fab86875ce6cf6b896875f,0x11a982d3efa47106472796f237f604927a1dd560212b892ecbc,0x147b7f29055ac8fad56302765bb894857917c6270a6e2933b9b1),
(0x5f4ffacd9f1f4adfd0ec4a41999634589e316f6be2dbff2f4282efe39a29,0x44dfa78f78f03e8d5c168c7335df6eeb476e3b47cac6a9f1f453ef36c954,0x94937967a2b2ee660bf409c218f0d99c76c656e80b6dfc9ea4d46cd3735),
(0xf72b22c2ca17ce4b032976b82d6785080cab968fcccf2d7dc122fc315b949ac48fa87836d141,0x98b41f62c1a21b5273cbdf149f0cf5369447970493b41422f95b1913b2030984ce0f7ede3a8a,0x9e07d77629ba38ba242b3c1126d97531271f4ac6c60241ebf693328b9b41cb79774aeaa0db39),
(0x5af2f977080abc76477357a58b76730b800f16c4b6d,0x0,0x0),
(0x4489c2ede759101462c040dd17c33b25265259f15ba97fc0f908245,0x0,0x155f83c850189f706ac01e4f536c19ea1479643027665579700d1da),
(0x159f8fa84d52d97131ead2a125e689ee310f356ed76118572940d2c23a4ed186d7,0x0,0x9f7465970951eb4341b29b22241fbd9ec5f3116632f454bfcb348d3509e72a53f),
(0xf72e11bcd94b0a36f518f43e133c56969c83d37d0e0cc63de0b0f81d0524ec164a44a8dd1c41,0x0,0xa5503d59f0b8161e09dc11320dfa7b4c747cf67957f91889351c58f28ff1ffb14ab173449eac),
(0xc9483e42163d44c5a99f25cd2061733e924e91a522efc5,0x0,0x0),
(0x3206e4c843be105f2a4c9b265e975220c0178fe4e12fdc53cef997,0x0,0x1e06723be0d072ca69fb575c94fdad3535f396596bcd47a801511a),
(0x8f4194cd54face5ada6ee051afc25f786ca494dda4122b8a1acb845a82ee6c7ad,0x0,0x440b722772c630873187135e1c18d39701ee17790c7ddf8e339270986f0456414),
(0xf72d631c52d61f947cfad969d08c729d5346ae2893482976dd07612735641b64ecc3e76c0a81,0x0,0x8e7196696c4087036dadbc4f1ec508749d88ff7a491d22a953e9838733e9f42c877c4b20fa36),
(0x7f3a72680db441246f69ab16de203d4f6a1ced28df8367,0x0,0x0),
(0x520958568a92e1645c63ebc13698bc926871cf29fc4e778639a06f,0x7d2c0439f27652084e846c358f735b65215d9c6b43ba485ec08a8,0x4090e7eb598c74816ab1cf6deac55144c406c50dc6407d8a50bc7a),
(0x3dd9aea3e1117a8463aa927b200cbd73311b56ae4f1e4963cdadab12438031b,0x4c9d1a598123b80fa5ca78cb81a17e32c78e56dd90882929294ec1b9ff93f,0x38c475db6897856cd184ea072518edde3ba7e2ffad8658013a793342c8bf80a),
(0xf73baeba0c290961878f7fc48b32332e4539ac57667a630f4542e2bec311441e42f94158c501,0xe5ee0769fc79b4018d0a9ac529f0a8c207b902f1271a3a78029040df57363a975d7f6f826e55,0xc6511d72f4deac5312d97557cdd3305959be0cbce78e975b8f303935473686fd2d35d60ce2d0),
(0x1fe5cf397864eb71c86e7bbc617c4f71f08214a1fe3f7f3,0x0,0x0),
(0x614408c5ce89797a0173a0e8db27b31859b67038359a1fcfbdf4f12095f,0x0,0x2c5d13f32f52df3411fad0ec6827fafc199d01fe4a777ddb9e67a14c750),
(0x4c094f5ba21538168062842a085268e580087916d254ce95ea4d478da7937b,0x1581d66b7facbb82704538a139426a59ac6e6c95d9530b663912b1cc5b2684,0x42a01a81d3cbb80da3902a158e9c990067e9103790814801dfd15deada1d25),
(0xf736181c264f4af9a6fa64a4f0e62d38e9732fec2db26ac41d438ab32ccd12e1fdf10d69eb41,0x474094fd2660023285eafdac255b638bc0736d3cb12bfc5bf1526f486f7533d9d70b7d8f6ee3,0xe107c37e635d7c521668c2dd854c9afe12309cf7bb2cd7b1cf7bfcac076c60af6f1eecaa37ff),
(0x894e3ef4a12aca0a5e5fa362bb84fdc5431adb,0x0,0x0),
(0x790f15e85f3b4839dff4ff8cac9d0063379a18167c66ccb12af030f,0x0,0x70a75afe16538b880bd7435ea4fcaa00a8c7b7f04ce631f847a6ae3),
(0x17461eefaa85bb7387de87fe7a795b77a9fcfc9d9fc0a4dd15c82e40ba59666d,0x0,0x9d6889bb20571e5dd14efc5dfaa089921404d70a8dcfa1486dcd38985f53188),
(0xf7448d72bcd58f71b826ab1e38f8c6e10730cd662d3995a3ddf123eb3c4f9e03cdae13b6a501,0xc04def69775cef2b6c0cb87503f0ff52013ea98607208f5a8cdb3959a8091f5770b9dc4f4f2d,0x26184e362c883ffb04d5d36b6672ded61c35283046fe169d9f156e9d524fdde5e64a4a297b2b),
(0x305a30cc0004b84272ae054b2681020cb285ad5e4d4f027,0x0,0x0),
(0x4182988d546ad102c9e4eb82447db17827825f1d3e225a8d9b239,0x0,0x11c1eec3032dd19483590b7738763c38535a2c69e23fc31308529),
(0x31fe21685bdb2d2e58e0f85666aab4112835fa8d538cd808383ad8937b915c9,0x0,0x1c7cc3e7a826f1c7aef41fe3e25730c276650c04068585f500e78ed54c32c95),
(0xf74e6400f4f2ea3751b6d2d5c7f8b1936607d700eb035bace2b68ebc65283d3a73e2ad5e5441,0x71115089b32f1114571a2e91517c183afbe7d05c81c24434afd1ae7dabe51b2e9a0ab9869799,0x751be70be5ed296fec667708fc3db3bfea2a348ab2e68f8a4daa665593127e5571de26eaab1d),
(0xc7b6a894acff3a37c162bd9bfa3ffe3bc08506f2897e6c517b,0x0,0x0),
(0x1ee63c455973c954a82513e7bf524d5b41e0ade6e786049a7bb7b8a42028ab,0x0,0xd07386653804eb02d1d016f1117531024cbc48f0475d9d8b52d8513ddd599),
(0x393cc1ad3200bf44f0d06fdbe9cc1ce8b4d8ec5fe639777ec6be0508b32c4b5e4bb1,0x13605f9fb8863b05cc27fce4fbb8ef5acc7609137d2a547dfe6ebcb45269a3fd315c,0x22a5e51c3e6e8bb8bb25a5f0928232a0adec8a6a3926b5db3a3919edb63192196c73),
(0xf74c6a9b9dc639b0c5adb613b3b7489f21e212af59b0513bfda7c7aca18ae7560487522d6b81,0x772e4d1bfa95d74f7dc954d124342987383c41c365d219f93ef2a4859e419d02508c601888a5,0xbf088ccf20b6b1e908bcdc3761eec5d29f3867e4bf8b3437141feed19b8d7ab8f5843f5096a8),
(0x38d68915e165420e5e1a00ea48f18adb1db49c5,0x0,0x0),
(0x3d8f52d79ecf489c6edb9f2d90aa5f27c89a490c158bdd393e06ee5,0x3c0eef0b6ff9b2a2997643ed37fb8677a062828a7841a6041629522,0x363c1e30dd6055db4918a35624e3ca1e54f8628351d281becb3ed4a),
(0xf9c1bc3d9486fc3d7da90aaea085389c02e129f4a0e2b13b470788382251a1,0xc9f6576ad7036b1554c35b09ab487c5ce1d54677d79448bfa6ca6c24c469cc,0x1f8a946ba5d0e09fbc329e81c004e7a3f314dc96e1e8d05a3f495dcc9058d),
(0xf7519ddb8ffe6dee6a7d8c535fc92993ad0714cbbe2897e8c754fbef2251af2a210979ff1b41,0x81bbbdb7de9695ac827084b336c4d39898942d7377c6fd8646aaca576e3bcd61d0a33088b115,0x982a7133240e70eda0861267cd0e7538d962093863348fc8364ba5eed55bab1e59be4fb16cc7),
(0x3aff056121aa3a67c9695d08e34cceef13a8d9d74f6e92b93,0x0,0x0),
(0x317d1da2ff5f3115ae024d6eeb228a85f6750fe194da6a480115443d,0x0,0x25b2fcf1e706587ce029f2bbbc48887564ef0cec24a27de696901d00),
(0x131637bad37b2f743584d2d0f1fde42535131f14ac37c21fdbcd5391e21102d,0x1278cd0717aa5d24aad7675f57e9386dd3370a07b62335f2ad6c817e6b1cc09,0x7261ca8e6ecfceeffe6be4e679364bb5562c21f8232bf37325ff55bf1f199f),
(0xf763299a71f8967a9eea4907d0375a8497b60478633c8a5c9f4cdf9fa8823d470b17c9f0a881,0xacf3c5c76f3ff6bb5629894c884adeeaa01f4972f1e5ae1400f0abae8ea020af14b7ef44e29e,0x486767b7758000e2a9a6ccd353bc581348e94e8cd5e894697fd268b74117993a0d752409c8ae),
(0x34841f0bc7d3f203738fb6cd97f959be836ad4ff11,0x0,0x0),
(0x15fd26c4912a9da727a0e58ea950dbf049c6a605d09df8a489f41,0x0,0xf012c9cca643eaab3cf4f4763c2963716bc61e3e726634c81a0b),
(0x3f167bc65f6e80a9a096841e3a8fa6d01fbd28d5f5d76afd827fd2307,0x0,0xd6d1dfe9be334a6796eead59c60636d0f4e7d39a894b26fd0fbc0977),
(0x17d7da95daae0746023c12f1e30286c86e703884a2be4ef794997e3925c45d9b9acd9,0x0,0x11c76328816a44867abad15a6cf3ed7425f49fe335f54ed94265bc65da2b0d222c42b),
(0xf7699df35a9b7e2a6e28ffcef9abc2a26b7f4576d3756dd7152261a541f3cbccc38a77521041,0x0,0x1ec5db25aedbe9b0652167c9e289f52e3370c5f17c4940b1a14c1bb2f2ead607e25c714fbd6e),
(0x10db00404b88cc32e402b6d8c41b92487fb142886f65,0x0,0x0),
(0x96a4200e841d6ffb917926c6f876caf6aaca340d22b930736149d1db,0x0,0x3c351de1cdb2ddfa6eb6cb2a5924ffbc3347ffc67eda93b71c2558d5),
(0x1e54ff57062cdc3de2e5eda6236ab57b2ff79138cbb6750202a5678b7b7c2e7b,0xfe3f39b5312382a8ddab343781602305e7b93da4fca7d1dc82ead048c168008,0x13a836e816d9733f8f6ac1a09df0bd90282009bcf102683b654097b212b9fd42),
(0xf75edff6faedd2a3a9a8e4e45e71a281105ebfb982dbb261df14b08a015c67703c7937c62401,0xedf2a00349b30ce3da56a66fbd14eb2b73ad67d9dfc8e7ed0e3f36d108a3336dbcb6ee747a07,0x56a973329bc506fb28d012ec4415b6efc680d3816179f95404469c7fb499de7724c03697ca92),
(0x3b19b155845de5d431ab4bb411e04102788a3476252ac598b,0x0,0x0),
(0x715f2f00fd3954994f20a9aa6710822c0c957cbc0e45a5e54fb3b7,0x45509f5e8ff5bb2e980dd1cb3ae0a4945fe6bddfbbab16c3bcba8e,0x4b6e3a6ddceb29bb9d77fb2fd8907048ccb8f122a6f4107bde03f6),
(0xb382c1ac89d6b1c835e1a42744d6971cbd83ab89bf05c11c17ae8abbdadab,0x51e439928efcf62e17f9c9db1d9b16144f9affa77bf0de31b48de0deb105a,0x2c0072d65f5485dc9bcf901c2507736ac11b3a4ce8590cd6c4d4aea3565cb),
(0xf76fca3b53af936bf0ea9450c5ce3f9d2a29a518a633af49d5e3563aa0824430d177d06edd01,0x4415fb3d4a4d3c84ab2981e0f557d36d14d2d871b89fde276e7888bc58f8762e07fbf00a08ca,0xd2820fbdb4256192f8a46c166a2c3c8b16ec350061dbca4a1a69cd4f2a37a249d8d91182d00b),
(0x8d0e86b6942235e3923fc6f2015fd6f1d85cec0b8f22dfb7,0x0,0x0),
(0x167b2ea944d3b43e09e04cbb247fe71884429fbce19451e35fcc0b,0x0,0x376b1fc0b1d9513ccf76fbc7687a57be2312b5fa499f6898196dd),
(0x5f40e867c0085725419f69a7cb110cfde33d7b94be1233db43d15c131934d14772e5,0x686480529baa25bd21452489ca0f72f09bd1dfae0d6ccae88a55821d1b48e6d7505,0x5d505d43ad2de4573c5451e167f4de8635b18cae42546501bc1fafa81a747045aaf9),
(0xf7751ea6f45676db524ef57e2b84baac13bb6d653fb37c680fcc8716e4dec992865b1c76fc81,0x5884c3452c28cc6c4d9605c9f1e89514e3789eea8f3614a666c8fdd360a968c19f2e518989a1,0x1ff9d281579fe3b144de6f569ff9ec873e39cfdd95af4bfe191892536e39114f529114090971),
(0x10cb05f2f899cd9ab6079ea7865c386c91c65f00df74e5,0x0,0x0),
(0x8052ab32f29ac98fd3f2915e7e32384330d2f455460cf2e0081cd39,0x0,0x6bcb34c8dd928529509313874a64dd2a9f7173798315da4c3c5e784),
(0x55ed15e53b397585b980fd71d82765d5ada3ee87f510f5927779cb90df11f03ae67,0x133a80b1598c9d3a775d31b7c699c3c9d19f257d2f6f9dd36575982e3832d107d2f,0x3f8fbdea7e7f797911b914c05a86a17286157e936e613ebbdc00ae1699ad3c683f7),
(0xf7765348b5372dd40b17afe706f01d335531374f6df12d51d5cf2fa53bd6ec704d7aea7d6c41,0x0,0x9384b9c78c8be1515c1f342a29ba096461d048ddf447f88bd8d24512f1c17f090ed09d4ed19f),
(0x5581929eb3d21fd6600702f3cf1c3396e0611f59,0x0,0x0),
(0x16f9d86a3c3075e922fc2e319e7dbec42ba540e3204598d10b847b1,0x1b26f1896d25023374eb90fc9ca3cd80f50b4dc25f4bea6f5b41f0,0xdbd05c1ad24eca7f44814edb9d449af97c8547c317117e0755643a),
(0x20095f807e2e11cc191b86e4374102524152eab13841ab6ad856f40bbebb1fefdb4ad11,0x11d49402bbde716e3eaf2f603e1643ab9a115b9aef3cfeb65bad92b3782704adae4cedb,0x6806d7d0dffcb3cb21c3492ca4d0a0ae03656b3f71caedf9819e917bdebb7868689379),
(0xf7906e3eaf0f81076d04f7210bfa1c30214aff80da951277c13982714c9d819c0f365635b941,0x860833061784eda783efcb17a16935027bd77fdfc7934373ae3f5c71b08c2ff87ebb59e25b5a,0x607fcfcf48070193f4bdfc42f64f323b5acd65a67656f2607a8b36ac108d6a29790e3ac83205)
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
private def e0 : PLift (validTo 17) := more beginTable 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e1 : PLift (validTo 33) := more e0 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e2 : PLift (validTo 51) := more e1 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e3 : PLift (validTo 68) := more e2 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e4 : PLift (validTo 86) := more e3 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e5 : PLift (validTo 103) := more e4 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e6 : PLift (validTo 121) := more e5 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e7 : PLift (validTo 138) := more e6 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e8 : PLift (validTo 156) := more e7 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e9 : PLift (validTo 173) := more e8 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e10 : PLift (validTo 190) := more e9 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e11 : PLift (validTo 208) := more e10 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e12 : PLift (validTo 224) := more e11 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e13 : PLift (validTo 242) := more e12 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e14 : PLift (validTo 260) := more e13 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e15 : PLift (validTo 276) := more e14 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e16 : PLift (validTo 294) := more e15 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e17 : PLift (validTo 311) := more e16 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e18 : PLift (validTo 328) := more e17 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e19 : PLift (validTo 345) := more e18 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e20 : PLift (validTo 362) := more e19 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e21 : PLift (validTo 379) := more e20 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e22 : PLift (validTo 396) := more e21 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e23 : PLift (validTo 413) := more e22 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e24 : PLift (validTo 430) := more e23 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e25 : PLift (validTo 446) := more e24 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e26 : PLift (validTo 464) := more e25 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e27 : PLift (validTo 482) := more e26 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e28 : PLift (validTo 499) := more e27 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e29 : PLift (validTo 516) := more e28 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e30 : PLift (validTo 533) := more e29 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e31 : PLift (validTo 550) := more e30 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e32 : PLift (validTo 567) := more e31 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e33 : PLift (validTo 584) := more e32 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e34 : PLift (validTo 601) := more e33 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e35 : PLift (validTo 618) := more e34 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e36 : PLift (validTo 635) := more e35 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e37 : PLift (validTo 652) := more e36 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e38 : PLift (validTo 670) := more e37 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e39 : PLift (validTo 686) := more e38 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e40 : PLift (validTo 704) := more e39 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e41 : PLift (validTo 721) := more e40 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e42 : PLift (validTo 740) := more e41 19 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e43 : PLift (validTo 758) := more e42 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e44 : PLift (validTo 775) := more e43 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e45 : PLift (validTo 792) := more e44 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e46 : PLift (validTo 809) := more e45 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e47 : PLift (validTo 826) := more e46 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e48 : PLift (validTo 844) := more e47 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e49 : PLift (validTo 861) := more e48 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e50 : PLift (validTo 877) := more e49 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e51 : PLift (validTo 895) := more e50 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e52 : PLift (validTo 912) := more e51 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e53 : PLift (validTo 929) := more e52 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e54 : PLift (validTo 946) := more e53 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e55 : PLift (validTo 963) := more e54 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e56 : PLift (validTo 980) := more e55 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e57 : PLift (validTo 997) := more e56 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e58 : PLift (validTo 1014) := more e57 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e59 : PLift (validTo 1032) := more e58 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e60 : PLift (validTo 1049) := more e59 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e61 : PLift (validTo 1066) := more e60 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e62 : PLift (validTo 1082) := more e61 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e63 : PLift (validTo 1098) := more e62 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e64 : PLift (validTo 1115) := more e63 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e65 : PLift (validTo 1131) := more e64 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e66 : PLift (validTo 1148) := more e65 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e67 : PLift (validTo 1165) := more e66 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e68 : PLift (validTo 1183) := more e67 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e69 : PLift (validTo 1200) := more e68 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e70 : PLift (validTo 1218) := more e69 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e71 : PLift (validTo 1235) := more e70 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e72 : PLift (validTo 1252) := more e71 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e73 : PLift (validTo 1269) := more e72 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e74 : PLift (validTo 1286) := more e73 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e75 : PLift (validTo 1303) := more e74 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e76 : PLift (validTo 1320) := more e75 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e77 : PLift (validTo 1336) := more e76 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e78 : PLift (validTo 1353) := more e77 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e79 : PLift (validTo 1369) := more e78 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e80 : PLift (validTo 1385) := more e79 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e81 : PLift (validTo 1402) := more e80 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e82 : PLift (validTo 1419) := more e81 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e83 : PLift (validTo 1437) := more e82 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e84 : PLift (validTo 1454) := more e83 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e85 : PLift (validTo 1472) := more e84 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e86 : PLift (validTo 1489) := more e85 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e87 : PLift (validTo 1507) := more e86 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e88 : PLift (validTo 1524) := more e87 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e89 : PLift (validTo 1542) := more e88 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e90 : PLift (validTo 1559) := more e89 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e91 : PLift (validTo 1577) := more e90 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e92 : PLift (validTo 1594) := more e91 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e93 : PLift (validTo 1611) := more e92 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e94 : PLift (validTo 1629) := more e93 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e95 : PLift (validTo 1646) := more e94 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e96 : PLift (validTo 1657) := more e95 11 ⟨by decide +kernel⟩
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
      let j := w'%4096
      let l := (w' >>> 12)%256
      let (q,s) ← parse k (w' >>> 20)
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

      · cases hq : parse k ((w >>> 2) >>> 20) with
        | none => simp [hq] at h
        | some z =>
          obtain ⟨q,s⟩ := z
          simp [hq] at h
          obtain ⟨eq,hb⟩ := result_sound h
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          exact eq ▸ chain_sound checked hb.1 (hb.2.symm ▸ ih hq)
private def relevant (n : Nat) : Prop := Even n ∧ ¬ (2*n+1).Prime

private def skip (n _t : Nat) : Bool :=
  n%2 != 0 || smallOK (2*n+1)

private lemma skip_sound {n t : Nat} (h : skip n t = true) : ¬ relevant n := by
  rintro ⟨ho,hp⟩
  have he : n%2 = 0 := Nat.even_iff.mp ho
  simp [skip,he] at h
  exact hp (smallOK_sound h)

private def value (n x : Nat) : Nat := x^16+(2*n+1-x)^16

private def Good (n : Nat) : Prop :=
  relevant n → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1-x) ∧ (value n x).Prime

private def scan : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,n,bits =>
    if bits%2 = 1 then
      skip n ((bits%65536)/2) && scan k (n+1) (bits >>> 16)
    else
      match parse 40 (bits >>> 16) with
      | none => false
      | some (p,rest) =>
        let x := n - (bits%65536)/2
        decide (1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1-x) ∧ p = value n x) &&
          scan k (n+1) rest

private theorem scan_sound (checked : validTo table.size) {k lo bits n : Nat}
    (h : scan k lo bits = true) (hl : lo ≤ n) (hh : n < lo+k) : Good n := by
  induction k generalizing lo bits with
  | zero => omega
  | succ k ih =>
    rw [scan] at h
    split at h
    · obtain ⟨neg,next⟩ := Bool.and_eq_true_iff.mp h
      by_cases e : n=lo
      · subst n
        intro hn
        exact False.elim (skip_sound neg hn)
      · exact ih next (by omega) (by omega)
    · cases hc : parse 40 (bits >>> 16) with
      | none => simp [hc] at h
      | some z =>
        obtain ⟨p,rest⟩ := z
        rw [hc] at h
        obtain ⟨row,next⟩ := Bool.and_eq_true_iff.mp h
        by_cases e : n=lo
        · subst n
          intro _
          obtain ⟨hx,hn,hcpr,hp⟩ := of_decide_eq_true row
          exact ⟨lo - (bits%65536)/2,hx,hn,hcpr,hp ▸ parse_sound checked hc⟩
        · exact ih next (by omega) (by omega)

private def Valid (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi → Good n

private theorem join {lo mid hi : Nat} (u : Valid lo mid) (v : Valid mid hi) : Valid lo hi := by
  intro n hl hh
  by_cases h : n < mid
  · exact u n hl h
  · exact v n (by omega) hh

private theorem exclude {p q : Nat} (hp : p.Prime) (hq : q.Prime)
    (hs : q^2 ≤ p) : ¬ q ∣ p := by
  intro h
  rcases (Nat.dvd_prime hp).mp h with h | h
  · exact hq.ne_one h
  · subst p
    have := hq.two_le
    nlinarith

set_option maxRecDepth 46000 in
private def extend {lo j : Nat} (u : PLift (Valid lo j)) (k bits : Nat)
    (v : PLift (scan k j bits = true)) : PLift (Valid lo (j+k)) :=
  ⟨join u.down (fun _ hl hh => scan_sound e96.down v.down hl hh)⟩

private def init500000 : PLift (Valid 500000 500000) := ⟨fun _ h h' => by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w0 : PLift (Valid 500000 500024) := extend init500000 24
  0x1182820494d678b39222481f14610821916082574ec91ef0080bcc095e124f6531a8c208641375e0d411674d3120943441840b04328a922f1870c50c6102c11082013c0728000210204081b249cea8881278ac618420854582094190308160845e91a011747eff03b03b44c1192445902e28b1050c17084116a8673874c91f145c5184208740c08e04c20001000100010001000108582069303431ba21b82bae38628617042acd3678a4605e18a182c10cb1481840f0422142bb7eda636296338e3081608559b59c208355a97d3103acf1840b04320603f009600008434137719e39acc1754b104227d0a67754461670c210422a45ef5604ab6b551ac71e8c0b4307c21182250aeb432a5706e650ac61842085584208440c06e01e800011c1074d75a02ce89e34a4888a2c405c20b821d1608242b6f2eab686d8ea020835365e73c5c43099840cbe271a4a6218e3441431840f04520602f00180000840cd036786825913ff3417084108ab181f0816084563d3443a505c108930415809b4fb43b9284106aef285880f84208553a40a18c2078215466f7f717c4c5184208640c04e005200011810206b97786b2227963860f0422e23898a3081608548a195d9adc1c31431840b042ab211792fc228a96386208648bdacc607be36ca6889206882862086584208440c03e01960001085027e6865e6c02cbee8884a58e99239248b8a286308160895d289c203cc148c13840f0432c73a5507cad5115dcb1b72445900b043a0801501f7000084148b7657605c11393442f982862085413d335541c640bc61c30582157fa13a821cca541428280e8a3084110a4dbe9ec8b8a3441c307c205821d0300680090000420609e2d5709bc21fc0dd681f084108acedbd41d1450c160854124d3d2a88c26521b1660c205821557e8d11d53345883081608741000604f0 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w1 : PLift (Valid 500000 500046) := extend w0 22
  0x17410250c5b221f102e883081608450244f1f3cb1840b042a0d70b8ea0946940402982d99622c816203c10eba98d69686172d11431840f043a0409d002d000086141024af837817c7d005e5b82c4104224d7e1b52c0fb2068820845d64cf5f74531c6102c10ca10a68c207821122c9ca4d61f5d944688208445c21042206095020600008000800086141295e55581934b18a40863888a0b04320d4237447facd1a4260a182e1082195355b4c675b3c5d4a70caa582f0c4110b9728610821103046810c00004204081055384cb08c03863081608451c71c3104221552c88ac2e3338523082117a336902c108ac4184208441036744b4c735e702d0c1708410aa0f4ea63084108ac5281608440c10a007000010828250516d4eb10e719c16054ca708211040d3b91d7ee0a034e1ac718420855d6e60c205821149e40ed6c27081608558b39c3ec818470582150303e80da0000431409d4c350374695b7a80b041a955119c5e16f246f9022282f0c170816088412283b4879c93c5b4270e182c10ab26fd015a40c21043206075056a0000860818206e76a4f5704f1c6881304228228516057e7a0308160855a9a6a8b423600d4165260e18c21043aa4c5404a30b10410aa692816518588308410c8101bc03700002105060818269012bb039a48c205821144e4d18d246882860b0432a85304d250821151d9e6b026c152a881e58f8a3860b84208852a40820d04ee5f8b10c22860b041a2c10681819c039000021850a8489a2b2963d1817081e0855281e3ac2638d010d24610821914e2dd21d3806fe6335c5c50598a0b431840b043af152550671c7a30a183e1082210203080058000460a95ac5621c2249c04368625a70d10410a83487dde15d1448680c2384c108ac157effbe351816c4143184208840c0b20084 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w2 : PLift (Valid 500000 500070) := extend w1 24
  0x862812d4730dee88273077c91d3246ec9058219048c0125b5e1274b1c314305821553f98268cc118cb13a40c2104428ebf521529434405c210432060e100410000800080008a1428206c85d8b0ef8fe38c2104222ddcd9c3a128471c50c610821962f2c6d1c174405e18c2058221466254c4c510422e158c5613d6da42e2882154c72c491c70c17081608640c1b2047e000114b030693b64561069344260835e414b2c04c106827bd33c4f2a70824a0582114c7db9cb8218e0b840f043298b85b5a1ff39446103c10a81034c143c000200020002000200021850408283060d2e26083205e3098a2228b10610822150c2e083582405c106bd962108b8844d9834a48c2078219673cd1b72456903a28c205821d532de6591c3184208550d241e083584208340c19605200001181034fbb3b666107820962af7436c588208447afcd8b6c8e713017441620c21043209d1452a09992218e0b0422e189405e753c59f2c50c1e08840c18600fa00010c1820488bf82b896daa227d4c10422f8a0f840b0422e238f8a0b84208541020ee343a22e7c9e3c4810640b106106c10ea228820d170816083557cc1ab422c8184208641017204d400010888504ba229504b902628c2058215567982ba4888a20855b72417083608442b6122dec8e710521841704221df639531a8c291870c1686208653bb344a6980f431840b0442040b302cf0000861453bedfc0b63972844903a28d106104c10ea4026a63e2898a3860b84208743834055b551fee9c344184208558a408638e1882154514fa83c4810c71c305c210442060ab014a0000861c2914e953c4ae6709fd3050c410ab12ed7a8601c31840b042aac6143104221c1bc68ed2c8ca38a18c21042ac21041a095c13477c918471a20c20582191e08440c1460222 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w3 : PLift (Valid 500000 500090) := extend w2 20
  0x420c1813347387e12c4465082114949158c2e282f0c50c17084110a84cc1199428617042a2d381346df2c431c70c6105c10caee4bb3dc10ba6091658c205821d03098809a8000420abd5707f705ade290cb2ce1840f042a0dd15637b4302a288f94a1d8c2860b0432096095aa08293406a12c16860b042ac74a1042a0812700e700009a343020ebdd645b8c20b431840f0422b64875604106a918170816084433c0fea63d1874517144451c307c210442aae31506d0f3c531c44505b106103c112ac41840b04220412101010000840828b41f7c548c02f1850c4108a1b1501041a157e1345390218e0bc305c20782195db12aed0cd4a0561e44aa43249628630816089556c4d5450c6102c10a81846402e00002182040c10375ca709e9229185c505c210432bd2c456176cb0fc205821576ff42b0fde4e0782117a82ed513d2459900b042a98a308160845484cf17144451842086408226016c00010810b5d3d3c50650e182e105c10aa71a1d0f785ca15551f1450c410c826985ba82ccf9e2573387c51d14410cb441c3184208640c216005400010c10206a920ccb23e28e184c108b63a14eb62ae962572861082194451a20a182c10a82683f5312f0dcb535041902c8e308160865c2b3456309461d141e08740c20602400001d4b0354c194edd167e60f8a2c414305c21043a0d6672531310e80e520471c61082190aad6d5218e40c23898a34407c205821d49650d1050c1f081e08859c71a20e18a18c207821d0307d814080004204e2f0c42de215555a42ba48b106108219042c125b7d0f687c5143058211745162082117c1e70a18821106a112f50611c688386308410cb44184208640c1e6024600011418204c15b4068c91332450c1f08410c827e21a1f1b1082094c9fd1ef7c1f0816085543f7cc35f1ac714318420865498d3ac2fc818420854101d2014e ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w4 : PLift (Valid 500000 500114) := extend w3 24
  0x9c0813397f541d0aba40b041ab238d1070c1608541a7e9f0db62ea489e38e182c10a82611cacf9c0386308160845936cf1910cf13a40d461f145883083608b408302059c00011c18204c765d7b22b1870c50c1608558968d31a2660d10410abdb53d20f088e07b6b8ddb3070c1e0865d5acf105c9c248e2860b840b043a06179012600008a18522496304812e40f461c314309c210442f74dbb6046593551a202d0c6102c10e827c0fef837c4c44ea83fb281708160855b2a8d3142cb1840b043206171008d000080008000862810b0a09f4e60c1a58904a18420855fa260820d711fa90a18821151f73c7450582110a1937fe52c0b238e18a18c20582196102c1068b84170422099e44f1b14b158c0b6202c10ab964c13a40c2104320616902c70000860c2aa2ef947be3a1286103c108a558d772e899be2760531c5c51c307821d0c5906d0cab744190386308410aac7963860b4309821562b2c71e50c21043206161007e00008c08185069ace3aa2cc034870c1e0845c31041aa080de5a1a20a18c210432947195ed89d9995069491d1416086410575345a8264e6897207451042ae18820d16863081608540c2b200c800011418b0a86f3582ef8896006da1c305c20b82155c00aab02dc51a20b1050c410e8b84208341bacba88ae34e16206c108b47f905b601f1417441840f043a0814f02f60000800080008a081826dc8d4c6599826288211653b2ad91f141708410aa8528d41604b148c3a282e102c10ea01556b2e8a0f526b707c1d45ed0c2098219020a480c700004a1c1d357dd317fa9c2863086e08547b4e9620c81d8c2e28b1070c6104c110a4e4077378416fb95c4a2f7a82be99e28620885152444505c2098215030a080ef8000510a0c120c15734d8850c160834b82097538bd5c170836084410549413ab08d972aa20b286102c10a8b0412e100695ba3862863083608740c272028c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w5 : PLift (Valid 500000 500140) := extend w4 26
  0x10810206b404636d898a22284c108b6855005820d04f4fce1f640b238b8a2228d1061082214d8f6d51a640e1882195c34172d0a829a23a4c19c705c205821d030e5807f8000400040004206081024b761e5911401444106b1d285c5104220d86c3ca77453903084108bee483e102c10ab86308410883576393cb825c809820d6e7bfdb00bd1450c6102c10e810714044000021037436f16af0b56588638e186e10821972503c39e117701460b845c260286f0ade61507a302e108221020df80df00004a04150cc4f06f008e38335706102c108b2d647ae22829e238e2085522e520db1403b1ac35cb4a627aa682e103c10e8186dc008c00025826c07466d0a482beb8c5e58b1017081608642b5aa7420be3083608341027a2214c50e50bc60582114104b5b6d486349171450c6103c1128186bc04280002000200020002000210204091683d31e0b346f14d1c30582154425b4c671c431c4c51840b043a8ab7a23b185c505821514d9121aa217fd0122cb1252478902863081608859c71a8c0b042a061a700770000941c2ac47ee45c11ca18ac38c811146104c10cad7286ec91840f042a198bbaed717e7e6d7110cb13144451431842088582402e106c10a81068404e00002183048a9173607ca50c205821160da67d97c73aad551db73461082190614128590d0b1886880b041ac7204106b104c1d54b0782115186e90a18c21043206199015f0000840852ba5a405c10b629d71521bd3111450c1708160875a8cb1372441900b042a141b8e3384d9cd1e8c0f0422d1017084108a24963a6488215030c88190800043160813016aea8e48ce1e8c222882154821a034c81842085413fecfcae2f185880f840b042ac238a18821504e1d879f5e1f8943a282d880b042ac4dae98b8a0b84208641030e00fc ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w6 : PLift (Valid 500000 500164) := extend w5 24
  0xbe081203513ae3a6a68904a111416860b0432094e9de364587ed11c4705a1882155c510422182a96caeec8eb19a3a9668b8ca1c310432e183c106a78e3081e08540843203f0000108183643aa15c6be50ac607821167f2c699035184608546826d58cd3b833da689d20160845052603e107c108bb187451620a182e1082210310880490000430c0c5ac8a509918858828620845a6403c1068245741d5c7f1c5c51314610821950c1708410a82585350217c7f491c30582115e90d4c7e898134309c21043a06209029f000080008000840c336ede2ac8aa258c292248e2860f0432ca9c55866217c03ebfb84542e9dd2f0dc36d504451620e18c210452a182e102c108818804047c0002303040c1024f1ed016c0351850c160845a20c20582110af75fc9fba3a28820d4abcd1fc70b821504a3658a4ca11b245f902860b0432a72061082156f902860f0422db7305152c4c5143184208740c3f203ee00011818304aa05521a789c3441c314307c21043a874a119241e08458a0bebd74582c4cd6c6c52c6108219040d31ec4964174407820d4104a8617840b042a061f100f200008a08102688fddb020c81d8c0b0422d82940471c6108215069fbadf605d491c30d8211709670946143104320c3b4fad018e943b186103c10aa18e74850c610821552a502e103c10a8187a402dc0002685068a7282dba21493816e28e18c210432b1bcbe76f8926582d88208541296b5786d8850c6102c108b43cc1fb4b05b8a3863082e08840c3c2043e0001000100013010204b120c937041127081c9a3441c310432b1e2c426f82c106a082410306c91c52125f345c5184208557e02d7db10e942c41430782196102c106bb8a683d0c6108219020ed807300004206396d335d71852b9ac2c2d9e286308260864137063f581be40f8a2860b042aa7d94e170696982c0cc118219723151138b3417081608540c3a60594 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w7 : PLift (Valid 500000 500188) := extend w6 24
  0x2286042d0b4a808e4a12471f144c51c31431840f044a83f480b706102c108ab65288d638b106102c10cb83096ab62593572b6260f06a8a461c31043a0626701960000864c5aa3a9f5198846c9124705d1050c410cbc9c7ddae88579a35b2862650b1050c4110bee8a888e9301708410a8209740270000238d0c92a975611db72ac3244c18d2440491de40d1050c6102c114ace48a461431042adbed97605081f55c510270fb923081608740c4aa005200011c1854733690aee58e18c2098215475bf551d8c0ba20e183c10c9378d2c4632c68c91947148c0b840f043a0942bca8ae02f0c50c16084504bf446b7a70f8a2860b04420624d00d8000080008000840c7034d6c151a61131416861f0422c0d94052650e8a2860b840f043ae184c1068a60d944ad0aa258a18c20582157e5534c798194c4649178c3a28b8a386208a40c48a015c00010c2867b468a82b94c12e40e1882150e8fa9a3e52874505a18c20782196497d1119245c51620e1882210c0d451d33d5f13c71c30782117bc7eeb6c4451430b821561082110211f80f20000530a0dcc5b457114e9c2e2898a344184208757699c3a12817081e08542830efb92308e2b185c50bc20582194a30c210422c209820d543ac0eb82364898a2860b84208841046a03180001082a2ea28a2e010ca4a4f745882084413c84674abe308e291870c50c610821d048f71c5b20b114160835beaed319c2a80e8a2228b1041128188b40f6c00021025c98ace5d17c6e3544a30f8a208541b2440e6b63d1850c1f08410aa629293b38872963551f65b447d74d11840b044206225018f0000800080008408183784c91fb7c531c1e083478209588983e28b8a2228821904ee746f92f8fbc790d5e1a208211041d4ac8ea0bfb3070c4108b2647484106a57281608540843e0694 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w8 : PLift (Valid 500000 500218) := extend w7 30
  0x1082827904038e310c0c19bbba351962628a18c205821d689b2d457c5939d551840b042ab15e8a5a1b9942748184208640c572009000010001000108782042dd1eff8cd845f9028620845093345c51c30582155cf2702c4505821116282b0d693b11886390208354307c20582114049111458820855a81b441e86308410cba648b10170816085408566002e0001141a94ee79f591b3bb4ac25f29e3862863081e0875cd24610821104d3935211324f10b4b058211069b3bf12d8ce38b1061082155565088a0f842087410552025600010868b64386eb09a1e789159a3d648ef92238e0b840f0442a6db40b225f1a4d815d24410a83488cd1eb94298e0f8420855532608638c210432062a100d900008e0c1830689c21a318050c1e08359db856c088674050c1e0855430d820d1681f4e1a7b344cc91ac71840f04323c106a69b8c581154b13146103c10c818a64012c00020002000210575883df6c46d9820c962c409c209821904081a77668c238a638b1050c1708410eb68e0b041aade7401608342b62167d81242a80820d40e4d191cb111470c6102c112820a3c006800021050e0d1fe1cac3b185882860b042ad34ce05c205821104dcbd4aa224811c71a20e18821904e1b6daa399268e18a18821574e13c16c405c207821d480fe908e4a184208541050a009c000100010001000100012c1054be727437c6104c106ae9ffd75c145ead2c0c238821504988849604c9670c205821157b4e90a694d21392450c1f081e08840c4fa02c400010828506dea9131ba20bb9e13041a8d79cab82e102c108ae101a62aa4c07c20782150a854ef505230d102708410aac41431840b043206275005b0000800080008408105797b55b03b8bb2a8a54a119245883082608745e182c106bce7aacbf885312a02a248e182c10c8216a7021eb8b53d698c21042286382c1068b8420844084de03de ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w9 : PLift (Valid 500000 500242) := extend w8 24
  0x21020cd64cb504e12c7630d1061082194d74f4c67eed11c31840b0432182854bc594c6792c7c505c21042ab8a3860b84208550b2608d92222882155882863081608641061e02d00001082856cc44ab6c496f6e2d0b9258c21042ac69a698b9258b238b106103c10e8304081a1b17d41085342e0835fc7194711146102c10ca86208354309820d6102c108820c14023800026030e0989971ec0887252113cb1042292f852196660a638ac61620821d6304d126a60f94a11141e086588a6b2c0f821404b898251850c61082210317e80ee80004304181aa1c3bddc1145ca43084108a947386b1c50c6102c10caf186880f4305c205821904a39304590368e278e0b840b0432d25c5cf78050c1708410c820bcc00f000021830c09c2f8aae1844ef14cb6c1608354094286308410aa218f484451c30782150af5467e5de18471840f04220d399cf102b341686170422b0920f042a082e9020c00008a09384a25d4c42bb61ab6851cb3c588308410c8348db65f6c67c6726d0e3ca0b821167f5feb02e102c10a818b841670000200020002000200021030a08102650b2fb022481c3104228cf678ea4a1c471840b0432d10588308410abb181f081e08452ba9fec0874a17141e08554db54448073c70e98238e3b186102c110818b6404d000022836557e551dba34444c5d118c2602e10821904a20b0a75e1939cd318e4088a0b842086561aa690700943307c518413043a042d300af00008c0993be35460b2708d8ce182942628c205821d044410b650076fb82863081e084558c0b041ac20b820d1608259206c85746883081608641059203fe00010c68a048081e98a46128c2228c210432923894607c20982156c7d3c7f1c6d1c6b1c4a3098a0bc305c20982295de2dad5d1ef81a4b40f84208540c5820358 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w10 : PLift (Valid 500000 500262) := extend w9 20
  0x2613040d240fceb747e7a703c106a0824126f53484590218e0b840b042af7c268da13b4d2ab42c41840f043a0da4c86f8df1a20e182d0c26085548c2860b84208640c6c2040e00010c6827439b8bfc03e28d104108a7272a60b01e60a188215042c1074343d159128c2863081e0855b62e80bc616203e102c10ca628b1070c410ab0816083578c25186108219031ac811380004704085b2dd1485a903e28c2078215471c6102c108b4e09e22c805b106102c10c830ecfa6521e069c2ae96328e38620864b82097be227d6c51e9e90a184c10c818d44060800021030c931598aba386286308160855e8ac1ae700d95278824a17142e08641a730625338850c1e0835f15327db141fa8088a0f84208740c69200ba0001086824b6a57eef091970ce5e117e60c238ac607c21043ada38a18c20982150a0c6a6709e395cc17146105c10a8bc3184208457f660c20782114eb2c43f2c60a50c205821d031a080be00004d044c32579b4853902628d106102c10cb4382ed814310422194f3786c0c2922b648d10610821953d27097a58d89220c81247178c0bc310452e8a2c41c305c21382190319c80038000470cf3383e95e1519c41cbc22c8111470c50c610822104b79feab23393a158415f4a80b0422f0907504eaea90b7923e28c2098221041978117000047061d1949c371cc18f4b128c2c41840b043afce8db73c22c24c1ec8b1e589720610821d0a85755bb22d26c45817146102c10abd648a183e104c10c810ca4060c00023060409fbb344c34d18a403e102c10ab5cabfae28bd2aa82e102c10aba25b2d687a30e182e102c10c833aced9a3948128c2860b840f043295206880f0422c2104220632102c2000086081aefc3e6b78174414305c21042ab442fc82f8fe760ab8d570950766ea02b553868838620895e36d1544da08d5143184208640c632058e ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w11 : PLift (Valid 500000 500284) := extend w10 22
  0x19428704c569a36248ec61c305c2058219628ad11a20821150ba690b61b406102c10a820ac29f6745e1be40820d5230b8a0b840b042a9bc3b8e980494905c20b8219031d3802a80004504181850ea42f6982ca302cc51840b042ac207820d2608252da3a428630816085550940b041a3c2855b1210b023a268ac610422b898a220835594b143184208555fb6fa6d847630c2078219021d0801880004b04081820acc7dc42d8a59229184108b084106bccf366cbe358e308410aae28820d6664d1ac716202f0c170816087418272f2d5515af14441068f0412829307d903862863084110818e64009800023050ab8057e6ba2ae9622d2817081e08553e482a0c20b82110abc21de6de14ea755454aa0a8208454b2344a300c4658e18a18c2058221031c880fa8000430a1c3bad0df6df884dadd4c4a30b1050c6104c10e850a09812103db17141686208453294308160845de40820d5112c17081e0855f294358e2c4184170432f1a584c106818e2401f000023820ec00e66b8d3a58d1050c410a820c093c3e2379c40b0412c21041a2c10482596f29cdc03081608350cb8e1647d9025185c5143184208a5b0acf11240ac614305c21043a0638100dd000080008000800080008a0c103040d561f2b6466a5095201e08456e9420835a203c106ad1aed5874510422a3e94ed5e180942c4078215044511587ac2f185c5131450c17081608753d245230a1882156103c108818de40e34000231742c9f042b10a6f96ab2288b9e3a28e182e103c10e830a151754d3b5c42082560b9c3441620c205821926082537add545b502902f0c6102c10e818dc40068000210304a46fc8a9807e28f2fb82952852302c10a836e43e55c5d52c61082117389822c818420864132c1df58611c7630a460582154f1c74513141608640c6d20136 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w12 : PLift (Valid 500000 500312) := extend w11 28
  0x400040004316082b6e7ab0d784d52c6102c108acb26bae3084108825bb5d113c71247171458820865454b1d9942228e18a18c205822564fbdd510477d313d7e804e108219021fb80f7000043040818306f25a0eb8d460d820d610820d2608250412f12a78a54a11141f08410c8b5c4a255af0b2a235614305c207821565e1a03bc811142e08640c7de00aa0001000100010c98204dbbc156109a3f546e4982860b042a8c0278da38e182c10aa4a1a3b2e82e104c108be9504cdc103c3354588308410c818f9c07d400021870a8a4c2aa2a887a628493817082608556c33450c410882752e035c4dcf3c626cd168e602f0c6102c10eb80d70b7b0888ca1e8c308410e820f7400180002182049596b1b23daebfae3048178c0b042a0d1e2a80c989a36e4894618420865426accedf18781d31f14410caf2938742502d0c1608540c7aa039e0001181021a9afd0f6062b1d11959428620855b46c557180e60d638b10168620875f84a9544c507a18821514a5d81505597690e18c20582156102c108820f2c08d000020002000210b0c8432c39707272c44509c20582150e09a2f345ba508e3888a0b042ab1050c4108a39fd01a640b8a2c414310442dd92248e0bc305c210432063c300a400008e38136be4dae3c0d4b587c32c67f2c4a900b840b043a0c12a710efe60128c2628b10410ab04807820d671c7c507a18c20b821d65a17fb02051384451042a043bd01da000080008000860858555e9058d7c4a30b8a3081e0855840f041ab2940e6d89238ac611141708410e85603c420ff108aee78b106103c10ab27f0ea8c394e1c1241f08410e810edc030c00027860e95749504bf4d150942f18410ab78189ae238517ae2133315843c917144451840b044aa4b313c5806b92c7f650b8a3082e08740c75e0522 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w13 : PLift (Valid 500000 500332) := extend w12 20
  0x11c3030429916c664b847b32c2b0d10610821540f48ab0e182c108abe34bec83c106b4b3148651c50c1e08557de6d314cb346852c174405c207821d0321e809080004504181b75df484973a00f041abd920b84208452b8292b433fd3817862860b04322c1b5146fd8166405c106a8cc5aa889a61505882085520f4f1f1470c1608640c86a022c00010c30206cdf2af605949838b2850c1e08551393444516202c10aa93495415fcb4473c91840b04320d39fcc9646172c491c56305e1082197c32c491c1786308410e8110bc0a0400021020490aea224fb38442cd1ca4082154d9705b02d261aa8bb730610821970a62f206111079c316cc118660b238e18c20582250321380a78000430609e583f544ebd511e2f680d192232482c10ca50fd007820d06fa314d604d69825c814c71842086533ee9545880f042a04421006c0000a6142a38cf9f6861096551c65ca42628c21043299a16bfaf8f9e588eca15a4082190e9c911b606649111441088b4305c20782150320c80f10000430409a3e2bb645cd8195917e40d10410aa08bb99c98870491842085413963c6581163344cf2c688308160865186608e38f8a308410e81104c042400021030409dab38d646b3444d905820d70c33c50c1608452ba26a0f9923441620c21043a1de1de531924b1e2403e106c10aa924ca62ea48a18c205821d02206805f800046040ded540d71614c2a09314e1bce603c10ab2d562f6858d6d11994b1042a0c38750ac8d5128c34416203d0c17081e08758413041ae18c2104229e38d461840b04320640501190000a40838d60eb80ad0e184e10821146133c6232c5630a183c10cbc7002ccb08d1016084488204a29278b23894617144c505821950c160835c31840f0422eff0a22e282f0c17081608740c7fa0358 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w14 : PLift (Valid 500000 500354) := extend w13 22
  0x10c1b4d657b68618c4d512e57d3059461620a18c210442081a4dee2a8fb922c407821142d2c50c16084571c9c343cc167943860b84208841090a0304000114732e554872b6a030a48ad922964899923a28b1050c6104c1168b4b625d5c46650b1070c2686208655aeeea0947b405a5cd184208740c8fa00960001000100013c2854cf7ceb0ac6131458817841f043298e2a23be4c1b7a60821307a30c2078221169d3698fba3c59638620845654b1c31840f04320647501260000840c10d7b6979d91f5c022c0820d5223b01661111461082154c31290d64a11141e08559fbbdd1746eba70f2ca1bb241608640c8da02ca0001142b3c24002be279d3869098218e2628e18821d0e0d844b14640d461620e183e10821d431c17e2888a3081e0865b75652c09cf01561c9246103c10e81919402480002326040c28f1697cc7d61b12450c6103c10ab4418420845840f041a97204c516205c10ab3c09e2083428a229e4a7880920bc318417042add354050c4108b081608352a40f46111427081e08758ba8a43b1870c50c2e08640c8ba027e0001081021484ff300ba238e2c405c21042ab104106b1dd288b1016860b042a081a864985812c4b143184208558e409238f4605821506f90c6c570445143184208550b23cac2860b04320645501d30000840818206097f717ac2b04c184208445c21041a3e102c106ae110b58782270b8a286130432ee72a5da1f14445143104329c199c7de1ebc7cac0f5923a28c205821d032268028000040004000420e183827d19837fcc1de40c205821517081e083519aad31459344451620c21043a0810754322f5c474983081608452be6098a2860b042a2e102c1068b4305c207821567d8ba83d9cc1d145c5184208740c88a015a ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w15 : PLift (Valid 500000 500378) := extend w14 24
  0x861418a558de9ad0ac61a2082111e0825a94731b745284d1fb4b1042a154e015364773e70c2078211048ce8e98a36589292308160855c318420864109b6024000010c103511e96eef09c3eab607846e2b0e184c10ab5872a12e8820d06cfa0e3ad8f46184208454217565744a1b4a8386308410e81934c08fc00021031609e1e86cfbc35039e386308410a8374748d22f0bc60598a0f0422e238a188215426a3d5c50650d1061082194d69aa5914a17446102c10a81133407180002102040997aca43adcc14e40a1882151f4416202c108bbd6022c88e45a982c108837d4b913b82118d2581e8c22283c10aa98f3847f270c20582190226380b58000420409c63baa0b3d8698a182e102c10aa4cc77fdc13924591c4c50582190c9111298ce8a788a923518410a8569f2b92b8241286106c108a8d960b84208640c97e04260001281855d8ccd5132d34170841088b0c713144451a20a18c210442181a8ba421684144d1430982114209828613042215a99d3adbc37896368e308410aae282e883085e087408972039a00010812021a45816ef53d7128c34405a182c10c82618ce0d917beeaec04e10821150ae54c762270db4a1c31043a064b101a50000841412295fad2e8ded364b2388e20844635a57a6297a68d10610821549ba702e108c10a825f68a480c029ecc1a8c3860b042aaf1307451c3184208740c9520652000100010001181b54a81d8185244a90286308410c824e910f0b310d10160835ff08f04d844750c95c42f983899629528711c6102c114819284049c0002102724302a6f0beaa521fd245e30c205821916f66bf505390328e0b8417042aa6e6f525e1d47e6ac27779d41c7d4f05821d0424b8183000042041812fda606c8e238a63882114c3db4c4928690d114e1840b0432c205820d0a0c1b54264ec88f39a3861704223c104b862083551e529bb00b1027081608640c91e00d0 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w16 : PLift (Valid 500000 500402) := extend w15 24
  0x211d43b462b03c00501d9f344c505a18c20b821d040914e4be4f008bea78e182c108a0824128a9630481a8c0b620a18c205821d599028613840b043a0452d003200008a0c2821a95259aa3c0268e8a20845444b19471620a182c10ca7dcc1c305c205821541650d101708410a837a71c6ad0d3051fda18f9d1564610821550ac51184208540ca4a0204000100010001081830e09931280a720491c5630e8a0b840b043acbb306a308211614e367161111461082150480e58a1ca1852470c50c1f08410ea61422a86c108a32e8a620a150104220651d008700008e28105587a85ab8306a68af330556509238f8a20875587bd5714dbb25718420855840b041ab8ca11b244a9020c8158c2628e18a18c21045a0451700330000860828260ec5f49e1113660820d68d13c61dcd162082156102c1068204081a8c6f4856c91620a185c10aa08259c71041aeebe51b22e28c21042af075b50611c70c610821d03287804f800040004000450409bb3c0dae093b71dda1be40e8a3081608652771fa5b1cc1280ce38e18a184e10822104f5639aa25229e2a7a68c238bc610432c21042206507008a0000860810b42d51fede111846a1db11640a1882157cf2c6dc91fc7128c34405a18c205822517441c3184208555cf79544435d11be66088a0b4305c210442084fd01aa000094081820e0812235fb584236e908e38c21042ac238b104108a08256202c1068a54645551c9cb05a182c108bd4cc111461082194e5ac26d0f6e4f5605821148b2c7630e182e102c10c8193d408c4000212504ea5355c5e1b7247a30c20582155f49825c81431042a14102493d3c5f54d1620a182c10aa4359e0b041ac21041a191f7cbcb42e28d1050c1e0855e315cac13c30582190327680e700004d0ef4c685b23602ca6278e2b185c51840f043aec6ccfda10f37bd71b40a80ab5278a46143184208940c9ca0000 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w17 : PLift (Valid 500000 500426) := extend w16 24
  0x200020002513060d7cb0379bc396a68b1050c6108219794eaded0a706788c922628b1070c4608852b54f12989c2860b840f04329296d21620a18c2058219032bb803180004a22081034f7a09b02c3d9e232483c108ad653850c4108824b7d0d51c4cb15a402d882085531461082150c08136da1a05c131470c4108a51850c6102c10ab084106a6648a1882156105c1068195bc022c0002787069bace98f94a16207c108acb33868c905c20d82150ad13fdad70624270a2e5882110485960db2248e286308160855d84b1f1458830826088408ad203a000010c1111ea28d4f6d8b8a262888a20854137de94845f983e28e182c10ab574dad2601d14410aaa7cc1a20a182c10ab766d01eb99c2db5386880f84208740cac200100001000100010c2874daa70a2e58a34a18413042adb7652158c208441a4318541b3aba42628c21042a097ab62481c40f840b041a8be1405c65080921384208840cab202a8000114107043d3619c2092859c91c314305821917084106a5068193988170826084458209060d829a8411c425e960f041a9999a20f041a81555218524609035186102c110819544013400025051c0c2a1786fec898a23041a3c104ba359e3084108bba8d0141c4f1840b042a1c1a7150989be278e3084108a86208342ad429e3ff4c1620c20982156eb6cd511c71c3184208840ca92026600010c1820ac552e98ec36a220ccc11b24651c410ca7b3385409828620855c9be87c3009bbf046ba278e0f042ad725899922d48128c22283c10e81150c02b80002102042d1595a43812688bd305230a188219456e70977305272c56900b04329764e1c30582110eb525d826f8c1a582e103c108a1a48df2061082190329d80eb80004504143037cf387a9e1078209508dd118524471c1f081608645a9835d08be38c81041ad292788211592e2909e10a230816085584208340ca66031c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w18 : PLift (Valid 500000 500450) := extend w17 24
  0x228b0a09c30d5bebc34fea2d17858a5b2b027e960b042a9461841704220d4e34c5644fbba00f84208454310422a320431c76302e105c10c81170c092400021870eb33736526217742cbb42c41c305a188219652454c5c505c213821504e93d2aa3a2e9e0b041a0939b01d647790286308410aaaf4c1a203c10c8196ec06d800020002000218204a8974043ea70a93306532c6f90286208754bff447451431042a091963962e0c1d278a719a2863081608650b169f644df25114305c21043a065b301840000862c3222aca337841c1b685d131461082157b90fb5c4e7cd19d942f648e18a18c21044acc1b298dd5304c51a205e10821d022d681678000461609770161646406da80b041a191804f1454b13494286308160865e2a63ac24d738588308410e830409ed56aa0e12582ca30a182c10ab863084108930412e3b3050c6102c10c81169c053c000210304895740482982628c20582154b99a03862860b84208641ac669a629c810c71a8c2860b84208757b585878c4284b5541620e18a182c11081967c02a0000218306ed213497805c5143184208541a95cc35879650e18c21042a8ad8b02980666be6b04e10821916cba4e12a402cc505a18c210432941e782e108215032cb802080004306141bd1bf35869d2c3608358ff6b6c0820d1e08241ae0ef3ae391d38610821106e47c745a13c707c2104229787e77de129e153178c308411081963c02a00002000200021820414320abaa62f435007a1882114104b68fd012de9c2248111416c405821d6d8da114c0225cd5411a1680b7b30626508c920b0442c21041a06587017d000084181af7857fb6338e0f041aac605c210422193cb7d318e94308e2c4143104320922114443355105820d6e4063f7710972050c1608740cafe0074 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w19 : PLift (Valid 500000 500472) := extend w18 22
  0x9a0c2ab04f4848a1690a54a1c31042a0812ca4c145cb1372450c16085504121dace1dac2b1850c6103c10ab8613042ae14ce1d866088a0b4305c20d821d03305802680004e060c103472fd19b834d04a1b62918260845b471041ac59ce1842084412164919b78471c5880b840b042aae81a8cb8061082157cc91a3245880b431840f043a0460500c20000840812e2d387d900b58c3e28d1017081608743a1d82888cca18471a20821552433c1e862085582dee28df1d5e8f546f9034407a182e102c1108197f4055800026870409335cfac39719e0f430582114b250d29220844322b268b3922c8e262888a0b431043aa2369160610821562baf2d91d35346108215032fa8007800045041412279ed617884452c610821164491a640d10610821904b0aad2125e60acca1b4718420865d1416860b840b043209e854f1e8c0bd145883860b84208751b8b3ac3863081e08640cbda007a000100010001182831c150250d5b43860f84130422f1658a6382e108215588286308410ab5128d5862b2c5230e18c21043a082b8d1afec89d2017082e0844582090484030aa28c817141708410a8b840b042a065e5003900008a1830b651f7196c41aea00b4307c21042ac357a9df8043f52909c92344184208756b942c52852c91d144c505b1070c16860b84208b58d9680b106108215032ee80628000421a142b22088e66012b9430a4882115121249f6113724688308410cab482307784da4d16a40f461d144c5104429ea6521fa6602e102c10a81175c027c000210c0a9e4a97b23084e08359e943d181e86308410c875edc21d6c02c09385ae50d10410a8661b7f1a6b10c21041afc5b521df2446c9158c3081608940cb9e0538000144105502bbcb97c17081e083412d2e68f46158c291844510432ab5092a2f89d9bed8ef8b1070c1608752016e9e700ef2050c17081e086408b920462 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w20 : PLift (Valid 500000 500496) := extend w19 24
  0x108182639dda5b8278e20835e29a3571357dd314307821504081292ba88ae9220c81c31431043294c90ab8a182c108a08241b548288c692251850c260855840b042a0665302ca00008a0c1837216255c647fd116eda8094605c2104329e38c210422e3839db239e48e18a18c21043a0d1ae6257191247450b821141765117ea60e183e102c10e81992c00b40002000200021055577d876c63975a825c818417042a0960a9d51bc2bd28671c6a302c10a87620b34c162282e88308460855eef9a43012850e5088a286208940cc8602d400010001000100010001081820a15a7a35ac2ff9384e90208458d244106b084106874638b6b0291870c50c410ab4bbbd4128cb1d14610821d040dc14f6ac0a54a18420845954cf1664b1042288a0f840b042a0663b03c30000ae141837a39835f2843a50d4611142608641b57d77bee8e183c106a05668d1070c610821d73491840f0422097626700bc3be488638f8a3a28c21043aa07da22d481431840f043a0463501870000961410316c6a3698c89229181686208550f29c30841088b43184208453876acf7446fef0ad02e105c10a85525b116dd1834b111468820855f5b42a0f8a3081e08640cc5a03f80001141870ae49e39604190386308160855c314305c21042ae075eddba353b3816e2898a308410e856dd1b010c024bddaa8abace1e8c222882195c507c209821504311801f00004304081ace40ed81301f95444514318420865d8e8a4386208455c8af1ae0b0923d1870c16086418277939e591cb50db645172c6102c10aa8617041ab101e08440cc36033c000128127dbe93d6013de22ec0f13ce1087345ec9104320810266643c8b83324888a2860b042ac205820d7ef9015c44510422922f4052302d883083608740cc260164 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w21 : PLift (Valid 500000 500518) := extend w20 22
  0x218b049cf7698cb93075a50c5202f08410cb8613840b04220d4a4b6adb187734170841088b58f046a9611c305c20982115afc235c531c4f1c491c5883084114819a84024c0002103041953c7aac38b2846c914318420865840b041ac810a98ac6128c2860b84208741025082a022f4c158c3e282e10821951666a83fecc10640c20582196de983860b84208640cd320216000108138e1b158671c5630e8a0bc31431043a1c883637e7a52310c21041aca38820d4104a70c0d2d786ae00a82b648a18c205822102349804900004518081bf9326a8b3bf5aa2614c0982116e70b5bb829c805c21042ac5eb5db23bf0fea8bbd6782f0c610821d671c17081e08440cd16011400010001000108585040810252efb4c763d3c7d8a7095ca1042ae6d5404e3d3c160845f7518bae0a182e10821570c1608347c21041aa93305882084504450ac394805821103341800000004c140d649d53b423f96202483c108a6da68e18c20582150e15029d5d1300c539a3e28b10410aaf1850c610821506c0383505a902f1850c1e0855c724f131450c61082210333d805b00004a0a08283492015766117d869ac2e592d414305821564ff545910e3cdac098a0b840b0432c205820d6492c5e30821170491a203e102c10a8219c4030c00021820e9667c055e1819131b4286308260855038e80c2104220c122229e2462682d0c17081608550db13545d4913a405c10aae286c1088199a40bc4000218d061da099c23648f8a2e28a1882197190308410882692394c5c92c16860b04228b6143b227689e2c41840f043a0c1ae3c2f6bbe2b7f9e3084108bd18588308410ab084108819984050c0002102041432666d01385cf15a40c205821557917b96c4cb2f4c7cc91f14410c855e6076b0a3205c510422e182c108a51284451840b042ac1fb8d616471842085408cb60000 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w22 : PLift (Valid 500000 500542) := extend w21 24
  0x20002000210d4bc57f5dd1f34c25714d465319dc9a40f84208641b5ebd486e398286130422b0a0b6b8ef92248e0b4305c2058221033738013800042061c3030acd74c75a1f99ba43305688fef306103c10caf181e083579cb1af943081608554c2b435b05c20b821164c8127d7c7a30b8a3860b0432c205820d0237080040000400040004a06159b44ea0f8d7407c51a20c210432980180b22bce5a62d02d00b82150615cc86a435e668dfd306472c4451840f043ac21041a9ef9a368e2860b840b043a046db02a70000a2281024f13a037d962628e182c10ab72a50143104229d7de7d706882863081608642a61335b684ee50c20b821106f9c9a3b4e68c692308410aa9796238e2863081e08840cda6043e00010810304096514f1b7cb1de40a1882154ee23e9b8208352939c3860f0422fa6583f0c6102c10a8a6dc9f6b0ccddb5060ce70ec61a20c21043a92920b4305c205821903365803e8000430414183583c511849346b1c70c160855597347049178c308410cb6248b8a0b840b042a9fb678c238a18c210432d39125611902d545e303c10a819b0c02340002182063c12f1f0bec8b392298e386208551555b2ee0cd303505630e1882192e08245834543fc6d0ef2050c1e08453c709a18821154a50e8a3860b0432aad5e98a18c21042a066bb017300008608120fe6c32be2bfd386a30f8a308410c8b840b041a081a436e87dc17773474518420855840b041a1d6e356b7700a18820d737ce4b5c0264e68c21043a086b101e3000080008000840c1874e5eea8207b688cc9230846085564660e18c21042a445237fd7ec892f9a2860b84208554d5345d4910422c21042215a369c26ce68d5a58821161bfba83081608540cd5200d8 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w23 : PLift (Valid 500000 500566) := extend w22 24
  0x4b0ad9182a83c23e05384451042209ceb09d719124763088a0b042ae2b18602f890b60a5ba3b3fe6a88b2056303d0c6103c114819cec01040002307060830350e9f877310d461620a182e10821954795105a18c205821544505c210422d1f306108211565d3c59c91ac70598a2863081e088566215ac38c1e88b8a0b842086410e62003c000108382730b3489f10a5870a9706102c108836e362f65d14305c210422e18a182e10821916a51761e4621d0e253123734651c50c6102c10eb08e308410a819ca40c9c00021110a8b73e09705f90238e3d1844505e18821d793f3c5ab983be48b1017860b84170442081a48c85417e40e186c108bac4c158c2c41042afd6c698a18c20582190339080cd0000460e153f6ebec0b320588208441ba449e308e2628b102e08558442809ffa78e229a2e28c207822106e59afcfba30e5501424b07821141250ce38c20582190338c8089000047040c10259e046a4710a182c106a860b041a15b803c51bc38630816084529a9682df1e2e60ac60782190484da49cba3bc268820d697154d910422c207820d0438780c7000046040c1a428c8ac8e8a2e2888a308410ca29cfdae371cc1714610821906ba55750694a709dca0782115358617dd1431042aa0bd2eda184208440ce0e016a0001141834138aeb5c0306962a52870c61082197684cf5c494911b24719038613043a8eece2b8fbe9d504b3e70b14a137242f081e08840cdfe01d20001082835d6ffa8284fe88b7920f0422cee7a057041e4d1f14410a85733324e2f0c209820d6cc5d3b01384208540cdee04d80001000100010001000118182068c6c95041a8a02c8e0b430782157c51430bc21042af7c7fd619c70782110684527504f1c745111450c160865bb91d546951290bd0952184208740cdde0280 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w24 : PLift (Valid 500000 500592) := extend w23 26
  0x218204083a82eb6b5c14114f1c471a8c386208642b06ce7e4308b104106a862084412f7e6895a9a208cc1ca40df2058820875c9247451840b0432c29220835d69413041a0478b01610000800080008000800084081b1d0169b784dc6a032b28360845ddaa80b101f08410a83160d0be60c14a1cf24688308410cb53cc1ac71840f042aca3886383c108aba48ac61620a18c2104420678300da000084542a8797afd78431c5c511141708410c82049fb5896ba32b281608350412bfb304fe982c41c3143104420d263d28ee098a386170422abce7898a308410c819dec04640002582060d33c33d71bce60bb930610821558830841088254c3803dd16b94208358bcb1444b120942c248e18822106d30d4b2af8bc607820d4e902628a182e104c10e821dc404100002102700dab56c5929690c2104228010559d8050ff67ed0c40127606defd75c4f2414c4d198209cc1c3143184208c40ced2006a0001000100010818b269692eab23d184c510422ed721561a20e18a182e102c10eb4092fedc129bc49b4331a17d812e40bc605c210442c76d3aa0b6208211023b18005800045060da3d18ac26866897202e08451e29c3a648fb20651c6882c40782210ae48a6561ea2e80db730659982ab96248e2e2882216b1c4451a20c205821d043ac808200004504143b57c4715c1461ba420835a7131204c434a48d4605b10410c82042c1bf378a6352d385881b04222e104c106aca9630816084582943862860b042a2c106ba283e103c108811d4c034400021060ae489823ef8fc4a1b47158c2628b1061082210a8d715feba368e248e2e28c210432a18821104dafe78a4fce128c3a282e108219615d690f1e9a2c4104320674b001e0000841410a795a0d5107245880bc31840f0432bf205880b8420855f8ca80bb34e115241708410cae90eb63f8859145eed0ed9952135a60d1017081608840ce8600a6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w25 : PLift (Valid 500000 500614) := extend w24 22
  0x42042dab13dfb438613841304229b39a384963c481f1416c405a182e1082250c09abfdb5455acd1a8c0b0422b9d77ed704a30c20582156e6fa02f186108219033ec805c0000470a1d0f235d71136cf148c3e2882157049690b3d9a22084410d597f9365d178c20835a4f2d3160b4f05821155e270f44a07c20b8219033e880f400004a04083219e535814a9438628613042aa56917ff8046ea71591b32ff54410aa99e417ebe260eeba5c1c305c210432f8a2860f840b042a087c700ec0000860c703040d10d2554443754c599670b1050c1e08650412e94b404e90130422097d288ac0bf2070c160845a7a5b0d5f1d14588308410ea628a183c108a5229e295286108215033df80a70000432e0c3b75d751ee01431041a9dbf23b23084108820eb3dc176070bfa028c81f1470c410cb081608346aa1668ec617143f08160855d14410ab58e278e130422067b7004d00008e0c10347617db0388e3518588286308410eb3f049587da2ca821f962c405e182c10ea98e0b28c308410a820486afb36051a50ef92208450c705a1882117804d1431840f0432067af010e0000842c10343572b4b82dc1295818420845c03cf1a8c2860b042ad1050c6103c10a82421eefed0cc92308e26288215767f56c7e117fba80bd923b18410e811ea405780002000200021060a94051ecba2480d013bf9c38620855af24711c611c70c1708410ea4c20aae264c501444b10b4b1d8c25186102c112819e84098c00022820409a4fd4cdb1f1417084108a6a62105c15eda22c09238ac605c205821d6f44d1041a081bd2ff457b08e182d0c1608450412c720431c7c516202e102c110819e6405340002185628ed5ad0fea3298ce38c20f82150eabff298a753049491b4718420865a291fa1984751be656c73a8690883301e08740cf220028 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w26 : PLift (Valid 500000 500636) := extend w25 22
  0x258206bc75e4e5e128943084108acfa9e2fd962c41c310432081056ee8fc417c6d1c6106c1088b0412bd4a1a8c26282c10aaba25e237844505e18a18c20582210341380600000450a08882519fd4c651c611c17862085539c680b14a128c3863081e0875541515479650e52070c6102c10eb28e386208458b35447b2270c20582150340f80ac0000460a081acacb55877033c1e0835d6b6aa0820d6104c1068f04ccd1698b5730531c170816085528c22282d0c610821904cca6459704e903860b0422ff39a0b43184208740d02e013400011c1b9c74cc1be39d77a62854aa62bfd38584913a4088a0ba20c2104523012014c1594b18e94248e208545a182e1082117a30a182e10821903407809080004706343b05dca62dfd50131441088375220ab0b9ca07820d50c4108854ca670ca389e38e8a3081608656917a42248148c1f04320d8dd680cc7305e302e1082156103c10881202400f8000228c06181a42d0a627dcc07c210422f89b6960491982fd963b181f081608752af61d71f267441e0845ac222a0b101708410aa4b2817082608440d002047400010810267e27091658a892286308410cb62d06d68478ef6b03b9f38410a8261293bf8e11898dd05b1b6942228d106102c10ea860f840b042a067f900470000840c2be8031586a07a03d185c51c310432081229214852b9821e482d0c1608550412b1d08aa26648e184c10c8504d3a6d21d8c0ba202f0c6102c10cb4405c210422af4a184208540cfe202500001000100016830b04b19f65618f64f18519c29184c510432f8a3084108b863081608446834309efd8c01b0412d638a188211049cbd71d7806880b041ab91c8aa2572816e28c2078221033f480648000470c0dd889c2d5962b32861082154c6d1eb035b2870c50c170816087412e3dd01ac93455acd1a3942f18410cbab582debe351816863082608740cfc200a8 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w27 : PLift (Valid 500000 500654) := extend w26 18
  0x8c0c2974c3851c3c02863084108ad200d417145883081608656203e1082110edece855de1df260c0730711c4c51114688286208957a7cf19fd34588208640d0da00bc0001086820a2d142daa0d179a2863081e08541a60e7bd809a182e1082116883081e0855230a80c205821171a4d1164705a1882154557a15c6472c4451a20c205821d03432805d00004304081024f25d11d094238e2b181786308410e8252e77d51db4b1c9245c51042ad7920b0422a182e102c108834fffa3d9175bc35707820d6389b4c50c160855a20a18c21042a0685d00ca00008428107585721f26110d2450c17083e08555d2450c4108b3fba0ac8e7d03d619dea80aae588e38d1017863081608a5b9a37d71840b042208853008e0000860c13e3dac5813c71c310422d5b46faac2329281708410a834af31d5c40073a827be68e8a0f042a09cf8ad316da9c25481c31042ad8922518610821d0342580be800043060dbd9e7db422b73874c91d141e0854105492416b0c238ac616208215588286208441bf3d12a8da389238b1050c610821d7586b4c70c26086585c9c35186881384208640d086031200010838316d1db3d8d6218de81ec0b004a22c4143184208759319f975f13fe975453903f8e2228a18c21044aa182e105c108bf5285630e1882150241e805c000051061c38e060d0a1ba42f9962228c21042af1202608354394291844518413043289e0af604106a0825aed7b0db1900bd05b078211513cd5b03862860b840f04320483702c900009e2c1b6ad2888dd304451430782157aa5d11b34b1c305c209821906ce0ff8f5e114acf05a187c1088348f2708789a3c4812e40e8a2c407821d5883863082608740d05e030c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w28 : PLift (Valid 500000 500678) := extend w27 24
  0x2000200022830ca7f47b6ba324f54844518420854102503260dce1184208358420835a208c108824042d4c56da7088a0b8420855f08226ebc3758c3586103c10c81a2cc09780002282040d370ea5ebc38630841088b04120dfa6cf120a60ac6184208557146883081608641036b75aab0e259a17041aec605820d6839d105c21042a068ab02240000860c9b8fbbedb78611c52302d882863081e08741020cafc0521f1417862860b8420865c5940b041aa182c10697041a15d519ca5bc3e28c20582116e81815c68afe90ec607c21043a048a5003f000084086a95d66a8d3a58e18a182e106c10c8341bb3a83ee48e52061082154fbc6a52c020baf28b6254b14843f4d07c210442eb4a1e8c3e28a182c10c81227c04800002282060c5a8ccc8ae36c7dd405a188211565f3c47d4d19924711c70c61082210a8070a227acc1d8c3441042ac210422fe389461431042a8daa78c238c20b82150244c807a800042140d1c3b72b5f128c34416202f0c1f08410eb77dbc4ee8d578a2386286308410e856260baef7c52302f0c4108ab181f081608540912602e4000114182461b8d36c6b1c4a30d101708160865ff0c8f17009460782117d6fadfaf0bb8ad21aeae80bf2017081608740d11601020001000100011811106ba277a6d888ca1c318420855babe8084f7404c51431840f043a09985f44444b3c5152c45491c314305821d752502f0c410a865a5a14c78b983861704222e10821102442801100005706a5a73786c22908f2ae23fc9a627f1d484cf2c50c2608743a48b948560982863081e08558386a42d49384a900b431841304420687d033c00009c0838a14d5be521334b1c31840b042afef304a30c209821504e2f7e6b8867ed214310422d101708410a8a0ef58530d7074900b431840f042aab2d6eb8c215821158820845c3143184208540d0ea029a ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w29 : PLift (Valid 500000 500704) := extend w28 26
  0x450c0818576065c16c4280d75c7636a90d106103c10ca7859d4158c3441c309821941048758ae7089201e228c209821570c61082155673a75c41da70b106104c10c8123e4010000020002000330504bf7284b7050933c4106a16f4aa79886104c108850ea709d21ed59c286308410abe28c210422ab60dcad8ad2070c50c6105c1108123cc03440002182044412f13af5868c91f144c51840b0432d105882084524714305821114bce99960431c174405c21042ab81ce1a113450250e18c205822174d8da83cd59e3b6cc0b821502476809f8000400040004504083824ce01c746117a940ba203e102c10aafd6c38db88786e4a8308e208542b3833872e50f461620e182e102c10ea918688286308410e8b840b041a2e10820d0447181a400004000400045040d85e7f2c0809ce1664b1354b05c210432965341ecc23f22da63a282c10a821ad8fc5215a409e38a18c210432d8a582d0c6108215452983a481840f0432068db00ba000084081abf2d34c308e4923d1844514305c21043a19675d44547cd1d141f86308410caba48a18821504de4495f7c22e28a1882110ac7fafd612c94251841088bc3184208640d1a60006000100010001141060435b4079d711489c2c41840b042a94d7f1ebc2251e68ec614307c205821d5b6cd14309c21042ac8d540591c61082155e03f835d1840f0422068cb001a0000843052c82e8893e9a38248c21042aba1a6835c22fdbd376870c61082191a0d4d89bda300b192a2344184208553eb345c92c5ae50c20782195883081608540d186017400011418206090a5cf155cb16a40a460582151f863084108ba1286883862085418506a822d2116f34445490782116105c106b084106b86308410a824f8903591522a0ac20295007c205821517081e08440d176049c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w30 : PLift (Valid 500000 500724) := extend w29 20
  0x9a3c38358602a6d0c2a9a0f041a0934904ac26cb38610821167650e8a2c41c307c210442bf2070c50c1708410cad8bd011d94388e351870c26863081e08940d28a01ec0001081065b4fa03fe668e182e102c10ab2a2948410685785c94c605e14c4a30b8a20854135fe1705c1d8c2c405c21042ab91166b886dcd506102c10e81a4f405b800026820428120ff69de388610820d5ce50d461f1417083608651399c3f8e208452afa2eb4358e218e38630816087509244ac34ec501c31840f043204937007b0000a40c68566af155c7b3fa0277285a9034409821904d9a5888a0b6202f0c50c2708410eae64c1ad94308410caf9252e5be2a52af584c514318420875bb943863081608540d25e03a600010c135c7e1d5c10d0d196e0e082750160844128c042c5c1bb7e8095214059902860b0432d953aa17621c3184208640925201d60001081020c09b2d76d711c716202c108a86661d5c10cd0a4286308410c82069187698e69235181e0845fa94239285883860b04329e3882114a30c210422a193a229186882860b842087409246038c00010838206150deded6451e0d110f2451903082608657609c344078211410483068829a32a963b181f08410aaf37e882d0c160845840f0422e320531c4a30b8a30816087411232042c00010810b1cd7d67ab89e5aa222282e10821547250a18c20782155630d105882860b04320c1b5e4415860900f84208455f3e80d1050c1e08555e942860b840b04320890f01e800008c0d07f2d54462014c591c5230b8a2304320d68530f6456c9184208449aad4c11c71a8c2f186105c10ca22b4b9686a873c41900b84208840d20e03b200012c12fe72cc77842b6d5d9132734745143058219060dce13463d2c4492c7f1c70c50c61082215272c1e0834aaf22e085c16203e103c108b1be9e3082e08640d1fe0420 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w31 : PLift (Valid 500000 500744) := extend w30 20
  0x10830369f5de0fe11dda60952070c6108219068634878ba3245ca613041afcff298c99d401708410ca02bf4d3e0167cb131450c6102c10e812654055400022830e8f0a845ba204b7541332450c17083e08645c21041a09206f4bcfc421e48ec61c31042ae96d70638068973d35d1f146102c10e81a6340b28000228b160832e349db2e8ac79a39f4c16208215459029186102c10a82500dc02d0ddd4521041ae43c521a202d88208650412df709aa3d1870c6108219034c2801a80004706081bb537c28be251286d1c50c26085548c26282c1088b420a7eb0ac605b8a2c4143104321955c3444a250d1050c2708410cb08410a824a0908d6c6a30a182e102c10aaf186104c10a81a5f40c64000250706b5725561da57a4396b9e0f04220989aed5ee082ace1041a94658e1882150609b7d02a0916582e102c108a548184208454b53a4278e351870c6105c11081a5d401ec00022825215d66609644a19827a48ce382fc5131444510442eb094045902c405c20982196bc91430582110ab5fd40447270904a1c31042a98a3861b841304320696d014600009629c542c5db1f142708160845e23d56ee0a08b2d97058437ab0c5ae298f369a2524c15b2416228c21045a06965002400008408107048457a23d12816e28d1061082196103c106a6796a63081608451925a4395150158c0b042a090b260f592388e338e0b042aa710baa2860b042a0895b030e00008a1c131a9d12b62a4cc178c20844121a2925ae8d1070c16084584711142686208641834498aa1ec0328e2861b0422a59225181e0845588dcec02e103c10a8125540814000210b2294be512f8042c982ba48e238821559d3b5cd7c70c17081e08543065d1d19ad0f47192b882ca1c31431840b043a92d9521c31430782151f863081608540d29a01c6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w32 : PLift (Valid 500000 500764) := extend w31 20
  0x218d041583d4f18a40e8a22282e102c10ca3928168620845df53441068206e354e10b4b106404c108bd185630a182c10a825a0a0d51bbecf134943441042a809239481f141708411081a754036000021820eae7a9e35e16d70c65b1c305a18c210432f624baa251841088350ddf75c53d982c24895204a305c10ca17350150e9c358e308410e81a73400a400021a50eea144fe3e2131458828620855341e80fd658cf4a1114174407e18a182e104c1148b04ac988705e1d1417081608450640820d7b508d5105940f042a049c70189000084145aafa608b628cacaae207b4ea8b3204b903860b431840f044ab091ca370603b3ead0e85b816055e983b99630841108b0412069bf01910000ca1828d7a24d1e8e60f8a3863081608653fa60a5923441840f04322c2a926022c8c52056900f8420855c305a184c1088d4b253c51a50b8a2860f841704328b20591c50c1708160885c31840f0422049b900d10000b4181114b30eb32b10fcce78a182e104c10aa1a27541e8940b04222e102c10697528aebd91d81095470c50c17081e08646a14f688ce84e15a40821170c6103c10c8126cc030c00020002000210314099f7f447ac91a8c308160855247ca764745104221dbdfbcae5f12b0a6571841b042293a20095e12413461082197d95524ef02c10681a6ac01880002385041828568da70adb4e1a033463491042a820970c4106a0c814310422f840ceb8bd92208441037b28b0daf08c923a2888a17042abd4a1430582116c1e85d911146103c10c81a68c005c00021030e1450240e3a036d286b6502e108215523088a0b4307c20582195e4da909364e1049422282e103c10ea2283d882863081e0865574b1f324745111470c610822143ca70f94a184208540d336036e ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w33 : PLift (Valid 500000 500788) := extend w32 24
  0x5f141410352d43c02f0d2646983c106b7c81f144108bc0e10c298849963d5c4108a264eaa88439a338e3082608653265447ac91431840f043208a23010d0000800080008a18383609d514f7c7234d143184208551640a18c20782157c4d875f7c7562896d0a199a37c8143184208852b03908784724a708638c20782190350d813f8000430408124845814be23d7f27dc05820d7af32a6d09f0278e0922f648ac61620822106b8cee9e5e1d1450c1e084558260a182c10ab6a2a88c21042204a15004e00008a5c1870cac8b406814d11240b2389238a18c2058221700ea031481620a18821943c2a034a48df201708410cbb181f081e0845c99cf1637cf19c660b8a0b840b043a06a0d007200008608132a99e3e52855650e183d0c1f08410ebbdb3d41d8660a8922e28821904181a09211e2e8fe383c106b8248a18c21042aaee582c106a228a188c10a82280c0ba8000200020002183040c185041d00e22d7194705a188211749034405821150230fd91041ab96ce1ac705c21042a8eca13145882860b04320db959beb43c48143078211419022282c10a97041297201708410881a7ec077800023066618d673f10d102976049e90d5c5fa494c61082190684cc743ba33dcc07820d52e8c6b0dc4a1012417860b43078221034f981110000520e0d98fdbb9df1620c210422f2839d6ba337334845a33c5ea509238e18c21044a8d858bb22c3ae88f8a2863081608740d3d603ba00011c18604f92b7aa22a48d1050c1608552a40a638bc61840b0432b7a60ada1baa6808fbce12e403c10c857a593c5d4670e092388e2085555942c2482e104c10c81a78c00ac00023030a1c2b89274843a93c1786308410aa86208358420835b89424128531c5630a187c10e826a64a6cb82752da63441c314305821914e8eb9aa358e3a28b8a26282e103c10e8f4318420864093ba0432 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w34 : PLift (Valid 500000 500812) := extend w33 24
  0x2000200021910a090096809b0278e8a0b840b042a9969a27dcc1d8c3e288219585beebb835293484419820248e18a18c20782257f66d3b030fa68c2382d880b043204a75008300008a081afef71768655b415c70c50c160855190d5f4bc2a2eb2ae3a1284a30c205821d7e2dcdeb8216962cc8184705d106102c11081a9b4026400022830ee87ce118cb1d240ce3888a3862860b8420895287ba434418420854136bad8f7b08e0120eb8e8a2c41042a84246ab8c3e582f0c610821d0353280f9800045220c1877c7e14c559c14c6105c108aa24899920b8420855be994450c61082154c51c31431840f04321517a3d96448a094c7037690f461042a8b79a218e3083608640d4ba027600010c18606283bf6392a8b8a3083e084531417081e0844982097949828196291850c1e08656640ad203e084411753b16a83fa48e182e103c10aa494c1a202c108a36cc1a14b16640c21043a06a55024e00008c0810a51a06a6d0e18a18c20582155e72b5505820d46c5a90e8a3081608541024cb61551e24094610422e18820d72e095d911c5cf1e8c25185c51840b044a06a4d01c600008000800086081024dffb421310e18a182c108a30268d4610422a57187b22863081608543834e5c8551af942ce48e182e1082197dc91841704221c5bdd61bb68736aa0208350412c21042a06a4500ae00008a0828206c0eee5610e174461082116eb4a0262888a308160864eb6d00be86014307c210422cef57db22609036c8d4610432c205820d7e19d11c7cb18413042a06a3d02880000861d2ed7f1b43e68a4ae31af05587c514307c205821d04d0b9eea58056c905e8a344184208656fcb184208540d46a00a600011c1020a14530cd5a622481d145880bc307c21043ada02d50610821104b1d43e1705d133c5883081608556208211471c7c50582115652c2708160845438f7f3bc262888a3083e08640d45a066a ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w35 : PLift (Valid 500000 500836) := extend w34 24
  0x1000100010c106549d7512f081bf8ab88ff38561f119c22c805e183d0c1f0841128fa202c106ba505486e4dd105c21042a06abf009f00008a081034fe64acb827ddd01c318420855430bc2058211060910869d71e8c0b714160845ae19c22283c108ba282c10883541c5a9dd1a8c34405a183c10ab8fdd486102c10a81aadc042c00023021415904b10d24471c563098a20865105fdcd300ce4615041250c20582195c91511a20c2058215426e25b03a6d3878902860b84208740d55e00fa0001083854102a55c489ed1158c0ba202e105c10cbcdf3874510422085bb8db46b62548178c2084511417081608442836c747e41e11a8c0f041ae18820d50e6155c1608540d54e04280001181830414120bf84d6e898a222882114104a1e1501f141708160855a349c2228c21042a953cd6ad8046d58b56c7a053c1708410cb6fa7a628496308410a81aa7c0f540002103061c139c69e2ec1385882860f840b0432ce8f404825098a386286208756204c1068316a7951507a3983081e08454e75446d1c5c51c30b8219688308410aaa9928b3b08b8a3081608540d52e025e00011458c04f8a65f6043ef52b098a2c41430582195230e18c21042a094ce60a04a1a640e8a2628e18821d7c51c314318413043a1594e9446879825c814c71042aa4605c21042a04a9101620000841c28252c5947dd1c7cb16b4b104942860b0432b8a308160845124b1a32450c6103c10c870a1512dbb27f00e8a0b7144108b081e0835431840f0422bc605c20582150254582860000422680b27935e14672bf77417863081e085452912ab2c891658ca4a11145880b431840b044209204a80d3d3044d983f8e2860b04328843a20f84208640d506028a0001000100010c1ad713aae2476d009820d51ea8e2b83c9eb7584d6f3a834f19e2f9268a34a1e8c2860f84208b40d4f60016 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w36 : PLift (Valid 500000 500858) := extend w35 22
  0x80008000840868652457ed9107244c51c31042ab38ce05c20782114a6fdb5c50b2c523098a0b04320d8155fcf74688386308410ab2c9288ce38b238e18c21044208b0b01140000860c19f06090856476453e670820d1e082500e9c3dacc1431042aa0fcaaad8f6cad6b8fba9a2860f0432e933404c51430782157b20215c3608340560e005c00012c1850a8b0b1ab8a165888a208450412094309b4b744c505820d623f0a80b6203c10aa911855685c15f4c6becd124709c21043a04b0100da00008c081050e8e77a435621840f041a9e38e8a208455052808cfe78821106b62211b22d3960f041a95ca148c22282d0c410ea18e3860b84208540d5f2029e000108182160de61baa09e38b8a130422e93678820d41a8e902f0c6102c10aa753c1c8f08d29228613042adeb693f7c23833384be50ca38b8a308160884115de02d600010c1071ad581e4b23ab976a8b3258f46148c2e28b106103c112a95b5014f660cdca1c31431043aa81021da1041a8445c560622d94c16860b84208640d5ce02740001081930e09706f522e08cca178c0b0422ab5d05605c5104228209431c1f0841088304be46deb5e15ca602cc505c2058215178613041a850c51604b680d51840b043206adf0105000086081835945611c611b25cf16204c108a5185880fc30d82150a1da29696c089b3070c4108b68454ae308260845a20e18a182c10cb5181e86308410a81ab5c03c800021033a1828547f5150dc029fbd6a8dbd307c505c20582197f72c4106b86208350412443b7f16889461620a183e103c10ca081688c12050c410aac8e0f0422a3ea256124711146102c10c81ab3c025c000210204d11226da111450c160845ba5ae0f18458b8c4ef7c671c7a302c10c82636feff5b10b8a3084108b4e29e3a480598a0b43184208840d58e0616 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w37 : PLift (Valid 500000 500878) := extend w36 20
  0x114102040c18248927a8216962e28a182c10aba28e18a183c10abbf398aabe323ea96c8e39278c14a1f145c507a184e108229431c50c4108a2282c106a70ad0184718420855620c2058211035ad8169800045160810314a4a5d2181d9c0bc318413042af8a30841088f84208352f8f447372c58820854321a1b5edc05b8a2628a18c2104329022f504108a825f486103c10881ad4c00f000021820e093f81d7ae0946171470c50c410ca84ea888638b1050c2708410ea98e2083418242480681c028d286a302c108a1f9635b28688308410cb9a489d2050c1e08640d69600e400010c30506192c14a422a488b2017081608555c56a417041aa5922083412bab9496854f98386208459ae90e5746c7d3c4a498227963863084112a7a48c21042206b4300cc00009608122a75485272c5fc912a408e38b8a0b043a0d0f4cf546c4916204c108a18e0b04220c2afea5e2dc1fd6680e1882112e08255ce60a461d146883863083608941167201e40001182820a0d36734599022c819471f141e0865cb260bf922c405e18c21043a874a78e182c108834d77824b83860b8420845481e808e4a12471840f043ab223dd34c2344184208540966600dc000144b8a0ab4837aeb804e902f1870c1608553d4953131470c50c6102c10ea9c8d01d6260b7b3048250c5205c51431044a8eca55040613c6dc91a20c205821d03595804b00004306a77a3a458041c15f56c4e903b184c5184208750a19debf847aa5385910cc5d5441650e52050c610822503591809a00004d2c0810272491dccc035c49e34e963860b042aa4605820d4e12c688208450fcb14309c20982150a09b09d1caf009e38d1070c160855bdc5fbfb844106b4648c20782150358d8172000042060d0182fbb42cc81c3098211775f325b825bd688a184c10a8378007925d1314260835e2a4f544893a036248a5922c41c3143184208b40962a01a0 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w38 : PLift (Valid 500000 500900) := extend w37 22
  0x400040004d040c1025424de5dd1fc716202e102c10a8b0412d101686308410a8206e743955a1314688130422a182c106a37d57e5be286208555441307ac424026a6218e1384208640d74e028e00010c107060da264f12df346b92c7c5098215745184208441a6a68dae2374654143098211779031481c31043298a208357c33badb11944754573980bc305a18c21044206b9f014c00008a0868e526674c69c53c50c6104c10ab880eb5841068345875a83da9613041af31f0d605821151c42d22f08a6a2aa2ef6688b8a2628d10411081ae5c045800021830e0930692911845f900b041a92389461a20e1882194834d1620a185c10a8266614d0b7c6bc91a6402c108a3c55f0d708c65329898a308410e81ae3c017c0002186041c2bcb2270ae8c3e582e108211563088a38620855d3c4ea0db922e28a18821940e57a825c8178c3441431043a0c526dcecd810fa9c2c248ac607c210432c21041af8a0f042206b87006800008c381050e87c278e529a2228e18821544f2c5990208454da1fac222882114451620a182e1082191af15777ed88fffa22cea68b1017081e08657a44f546102c10a81adfc006800021857731a375b1095278d618e943441042a085af5e1484f1b690c20782114b253c1608341a0f71ea5c11129c2e282d0c1e08551c260b1050c6108221025bc816f800043041daf1bf545bc911240b1050c6105c10e827f9a70a509a27a48821104eb1dc32de16202c106bfe7500582150e9b7a466ba2860b8420845b471247078215035b880a5800046040c12045961ee8ba167894fa788211599030841088504311b3ef7d300a184e1082117be5088ca0582116104c1068b12402e102c10ab2d962f92870c50c6102c10e81ada40118000210306158c0ca9830088a3084108b3b8edd81c309821106929188ed8069b64a83084108bb187c51d1450c16087511c4531b3acf18420854096c6050e ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w39 : PLift (Valid 500000 500926) := extend w38 26
  0x10c1834e6d8136c6f4efa837c8112403c10a9704120c3ae1476a8f8a3085e084596cb158c1b0422cb6d6aa33acc10be60ca387c10e81afd40b2c000218a06397d68a42d9e682e103c108b94370ae349a68acf305c509821967650b104108820eb45d75619149c0b84208454303a8b43084108b1fa68c21042a06bed017300008434183674ca02529501a8c28617042ad5a5c72ae212471a20a188c10cbfb939cdc136557571a98f44465270a182e105c110afc8184208440d7ca0196000114282550240acc0250cc19471e8c308410cb4208ed4be242e14841088606f489cc75e12471f146880f042aa94a18420845f06cf1c31841b043206bdd00fd00008414b875dd2872fc039389e222882115f32c51902228c2104329a79a3d3cc10422081225082d81e03b444106a1d2870c4108a48e2f187c51043206bd502130000ba0c28662742dd915279c2228d10410a8359563d45d17141f084108b754c18413042ad539a22496209287630c21043ad8d3027081e08440d79a019e00010c102585e7083258bd9229c8184208641aa41d0142fa80e183c108b1534b768437954c611c410c82518413acc03441c31840b042add9224a48e8a308410e812f1c050c0002000200021030409fdd6554431c7630ac618420865b4705c20582116af9a4db61128d4b57131426085412f3a9e29c81a8c2c41840b0432d5d6d21431840b043208bbd00fc00009614139e09e3bc8131444514305c205821d04db33521625cf1c310422ea3e78d638c209821904870c1505f1cb4c43a509238f8a3a282c10ea67962863082608640976e020e00010001000118105069c4ded6124cb09820d4f3f3c7d24d1cdcb18420865edee7ec0dbc6a98c205821506ea4d4045e982b296308410aa861384208540d75e0a5600010001 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w40 : PLift (Valid 500000 500944) := extend w39 18
  0x218204081024eafeac5d05e18820d75250d46171470c2f08410e830609bebcf16b9429328563082151e0825c31430582114accd1840b042aa18820d48ca320bc0338e308410ab6016d41c31842085411876042a000108105409b4dd91490cf1d14610821504a1c6265b805a902860b0422bc61d14410a8765bf2a82b079e28613840f042aced75aa3e28e1882190361980270000470a19085b1d710629c2e328471c50c17081608754775daee0bb61e98ef207c51c31043ace81fd615939c2e28b1016860b840b044204c2d009c0000840810704159353bb5b11b2416628c207821571f30f0cc02860b04229c3fd505630c21042abc61041a194f5b9c9bc35f4ca60b840b04229520610821550c61082110361280930000420e1c1373ec5411a4b131450c170816086532f71cf700da38ec61314410c83049660e85b806be50e092208454309c210422d9dfd21431042ae84a10c71c305a18c205821d0360e80d8800047061569b316c096b304f1c4451620e18c20d822114a34a1d32444516204e104c10cae28c21042ae828298a6f7a2328a68e3204f1c5c51314688386286208c40d82a04da00010828606815304eb2c591c531c2608554318420845f642a37bc43c237608b8876650e0922ce48c210442ebb62aed8e713070c1608540d81a013600010c1230e0962943d185630b8a2228e18c20582217c51840f04229ef9396055f4d131417082e086549942c41840b042a153c83fcae091e7f2b22a42dd410422b1050c61082190460180a500004304081820ca3fc1fda1a8c34405c20582154f491041ae3e58a8923d184c505a182c10ea0825634b0c6e0bab9a20b431840b0432b2f9407e250b74a16124431c1e0874097fa03c6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w41 : PLift (Valid 500000 500964) := extend w40 20
  0x11450b677e5116393470c50c6102c10c83429e70b99307c50b82114e3b7d5c6dc914318420874123262d5845c6290b96ce164f9c3518410cb08410881b22c093000021030a0922edc89df126e9c308e308410aa1276ea888a3081e085458345e112b6c5b6cd18420845d1b34611c491c7c514305c2058221445078211591c7630c205821503641802b00004604141bf8b9aa898a3861b0422a379a232cc05c20582150cf31f1e87e213dc9445990308410aa0b8d3d813146882c41043a8e38a18c20582150363d80ca00004204e638ab6d895530745058211040931cb17f2477902f181608554305820d6d781be7611e2952c75f1c0e4f1a202c10e81b1cc06fc00021870e08123019e26e48e23888a2085548c0b041ad4c0f50711c688208546a9dfa541268b444cc91840f042a09edb8cd71824098a2860b840b0432ee4a05c205821950e5098a0b43184208640d8d600540001181854c85595c7c51c305c207821570a3d1158c0f0422082a2cc7b7684d593c4106ac414310422d5a5d745e14138043bc254818420874118c203ac0001741050685c5e98c74a1714360845e70355b43d186104c10ab01e233c9887f92cf0b824a48a18c205821d41c98c85d11729c2863081e08640d8b2031000012c105048fed298e6e58b8a20845f292419984734a819f6111ac9c32d4c17e40c20782214be50b104108b8c1ba628b9638c805e18c207821d0262980418000460639c6eba42513386882863082608654fc8c614c4309a69585c92c1e08541ae7c673b632248a182e1082154a5c6f5c6e2509238c205821d0362580190000430e1589853ac0a4605c205821150e73ab021918a62b6ee88a1882190409e8188095f1d146102c108a98e2e282c10883597f7356310b1070c50c610821950c1e08540988a0472 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w42 : PLift (Valid 500000 500996) := extend w41 32
  0x40004000430c7c1a2605bee30882ca11c70782115451ad51e8c208454fae8088a3860b840b04320d3a96d31f2943d185e302e10821957c79fd91bc53450c610821d0366e80f4800040004000400040004504141204d5d5862f7a0221b3851903860b0432a2258a892308410aa73c5005a18c21042aa8c8e78de1850636c0bc69a287668e8a386308411281b3540aa400027030af1e9a2f92689599a3e28e8a2628821d41390177f1098a2c414318420874135523883786765094614305821568453c4451431840b043a06ccd00c600009a0c1a4942158154022d712f8835710e6475470c1708410ea946a883c1068245d256fef0a18c205821116c414305c209821904661816b0000510c441b42a594dc1ab0f7ac0f041aa18c20782110cc504e6b8e1bce1754b1114168620865e0e8c40dc4368e308410cb2192bf97850c61082150365d814e8000420a0c121900f65b8816082522a9aa0f592338e2f1850c17084110ad72851a50a592208556a4cd76465b2c6883860b043206cb3002f000080008000841c102528632a2f088a3860b840b042ae8a2c405821150c6105c1088206cdca133245c51a202f0c1e0865b1a60820d06dc2bec5a1e240f8a3860f042a9d0f67b227fe9e2c4143184208940d956027000011c18b73373ebb7c59c670b8a22288215408a1eb0ec617144451620e182e10822504e9503995e1fc71c310422e28b46e9c2351850c1708410e81b28c08800002000200021020cdd4c156100a60d461620a184c10c86436670bbca05e8a2228a188219478ea03441c305c205821d7c2aaa826b2870c1708410c81b26c07a00002000200021020a141a91a9258164660b1b301e08455c0fa43aacd0128c3441840f043aee4a1114588386208656f2417084108aaa35b5842dee90e9b4e184208640d926014e ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w43 : PLift (Valid 500000 501000) := extend w42 4
  0x22820697aff03704bc16ab02232844507821506dccb69d3806882c41430582155b271a83862860b0432cb874017081e08440d9da06b80001082851a09c85342670094617144108a5da9e2e373817860b840b043299e5888a208457df87ac3eecc10422081025fb670b238d1016860f842086584208345820970c50c17081608640d9ca00dc ⟨by decide +kernel⟩

end SixteenthPowerCheck

theorem OMA.solution : OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn hu he hp
  obtain ⟨x,hx,hb,hc,hs⟩ :=
    SixteenthPowerCheck.w43.down n (by omega) (by omega) ⟨he,hp⟩
  refine ⟨x,hx,hb,hc,?_⟩
  intro q hq _ heq
  exact SixteenthPowerCheck.exclude hs hq heq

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
