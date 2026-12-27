import OMAReductions.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H2_R1
-- Credit: @ddanila
-- Adapted from @Kay0k1, proofs/OeisA231577.conjecture.R1.H1.R1.H2.lean (35495da33836).
-- Uses the interval split by @walterreade. Original license and credits below.
-- Replaced the data, certificate format and range proof on Dec 27 2026.
-- Each qualifying odd n has a coprime decomposition of 2*n+1 whose sixteenth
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
(0x2e5f3a6a7b85d3e521935548ca23585dee1386e11f5f26d5,0x0,0x0),
(0x5748fccbeb290971bc9d107ed7a29a567a8cd181fed3c8e22b9d37ad781fe7,0x0,0x299e7a51f466c31a78cb579fd967c1865a37e2e9a6db97cddb7e618bfb359),
(0xefbab91214715aef8b37e08c7c9eb6defe5df6e12a3be248bdc8963df5fa743f907bb47a90c1,0x0,0x60d6add414ba0442ee9436896a0160f54a666ef80eef19ad46a5eadab598c03aaa29438c26b1),
(0x35276c6378c381731d097629a62baaa73d485565b64e5709,0x0,0x0),
(0x1be148d2d68778b47d32f2524cc01c04b3585f61d39ba98828edf8de7776eb,0x6464ec1873194d6386a750f55eb6ec019150302fd1fb6b6361d2def2db81d,0x16ca5d15c2aa91a4133f0e3ec8927efabe17ecc371af5d5d6ddcb2a2e57fc4),
(0x5e913142ebace9909dbe4c492b5abe964a8944345b3663c51daaad3d106221686ddc7,0x5e1f83a49b43362c989e1d5e07516702e8459633d121955988b39e2ac9f7b2fadaee4,0x4cbf860b165b59a2cf958c392db24f5019d18716a72c2228945eb9ab61b92012620ba),
(0xefbec149d0c2a749073d8d4e692dabbf7c66648d75c5379c9435cb93f0eeaee17ad0a8935b41,0x5bb0b1de4424c93bef031210ce4cedac9cb35805fca0666ed0d1ece9e4b4bb9ead85a88b6e60,0x87d758af6db2a783f93ee4e041bbd51c3b58d0e6d1810142a5f67618ee9786f6bdc65e451d4d),
(0x879a7a72112cc9bc8f83c6ac1aa8e3a47db50e6df5ea81,0x0,0x0),
(0x411d5ca633470161d8adb1324ccdc8b0226c0c1ece93a25a8023ab,0x0,0x335f0059902b3453880bdc1888d10bb2bcbbdc68b4cefc4b1ebf63),
(0x264a4f35c8aaec412f58aa0e392ba8d115e8fa19e2dc471b94d49927ee62ab80e8bc50f0bf,0x6eb5509f600030088c0bb05200a03cc6502180c3831aaed6af3864cd96c3f8a36157459d7,0xf92fce79f78ce80f0b0d97429b0975f727b7eeae0cf65d78c9e85067cfbdf635cf37e9ee5),
(0xefc34dfdc786455c2b7830d70ffc62153c31d53189f7e3d030727c3c7c913aac2e7c46067081,0x14f64ce2c5b163adcb16c89cf37d61c53f1e0f7529a7b7bac5004edd7a26b6694f0c0b306713,0x71b10242bc2960b653d089c48e125371285487302a47bc51482ad27d8c4313a8b9623c8ea2d5),
(0x15b4ca9ebc93c265b855b24227395a79a3a2416a46bfdd,0x0,0x0),
(0x41a99112e9857000e5441626ae3e0b650b73a769d58fb7b3b1245,0x0,0x18952b919b50d7da2e919546bbe1a3d6a974f791f9eaf31ed6ed2),
(0x3382cd1bb03d0a29bd4d5f8284f884cd63e2ee3fcffbb8e460694f52bcacf9,0x2adb7491b947e436e466c3ed98f5526092879c88e62ef55507a5c72961dcd4,0x259d65b054e07c4a2a7a2475fd48697f57b79364323f9c8f9039b4ac0a8928),
(0xefc893f841faa2643b606a5ae07621c3302cff48bca4ca08de8883a2c5a218f755e983ef34c1,0x602390a91e07a3c0c9a0abbcad0b20c7489d8dd033acde05c610d3d667ce784e79c37c5fee9b,0x74489f8b78e40b6353ed5014b741f100468fe33c66528d7206a85425f5fa56e1ba4ade74bb25),
(0x9930bc856708a4ba80e4f1ac2dae9dd2ad069f8c339,0x0,0x0),
(0x4143db3f406b5fc77aaa1ca48b11895897927a6a8bb02bf69b59af16e240b1,0x11b7af36acc124bdc510452db05c267cbd1b79d6c130fc5787e7eb00d3715c,0x29fe14f9344994ce790c1654fcd6e3d186f663ffe1c86e502feaa74970308),
(0x179829de12361258e4dc195032d3cd808529b29638494c103d05ad7663ef185aa6a649d,0x10521160a43cf841d813ee73309d6fefb12f8a03815d9f6aecdf5b2e6de417e94c9773c,0xf3f186bcda5106b4325c3d3c4630e424bbe9acf4e9b2a205f211aa0e625f22891c364c),
(0xefcb7041fc859aa782b309239b11a867555cae205a2f4f4b070bb3a7ceee3516ec9aa3ef3941,0x4db8cfe6dfe64a8f0dd52eb162d268c81b49c7eac59c1fd7df15ed2baf33b4c955743559be40,0x143abe7d5ebb1e4e06628f71fa141171e01fef3e6668654758b8fe9b60265065442d37889d57),
(0x8425ea8388cdcfb486603325d311babe21a35a013d9c5b656d,0x0,0x0),
(0x719c74f11b6228fcccb2be9919d4cd4b8a8d8b8fbea501cd97f7b1,0x0,0x291d42a27a3f2bd7687cf0d56763b247c1dcbd9717ffa4258172af),
(0x793f8045634ade4498f507d47d9254bcc6ad9650d83b0f438c408981d145,0x0,0x6453fc9fe76122ff685f84b2570b3ce40f63fa44fc436884d610e4d87bee),
(0x64e46b2c36cfd36b316ef8320501e4c9aeb2302295ae4f6d6b4f8ea020be54cd979,0x0,0x643d4cb8585b34d3fe05b16cef45ac9ea9ff53df9eae85f6e547e1224328c0518d7),
(0xefd4a67e820964d56fd3c51b9eeda14d402bd84643dddadd65200d6e53161141ca2b3e578381,0xdcedd73230fd3c5c8fab9a940778027a8968d9ed23330c80d364c66aeee0c621502c2e5a6483,0x860b3bc7a8cda73c0029a355a6d36712d41dbfd8afe085028f8ee73758da57f4e6a684697a80),
(0x13afcb60d011b1a78e0d8bf4f5cd85a73e3930ef259f86b,0x0,0x0),
(0x33a38baa5834ffc524098708656f5147d1d089514e70d0ea25ecb439d,0x0,0xc0f1cfa3a8c89edc9683eff1eb57a89a3cf6c546d819134c1d98f94f),
(0xf3408de5e882b1555ed67e3de91d016a89ac3b91147823560117b05789d28de9,0x860f9958c61d452630e5424c756a6cb7ead9a9de358f2381de235cab2bbbeb86,0xbeff82c69905f1b24010302fd1f0cfa7c808da511ccf67ecd3212addded5b503),
(0xefd23b0823542ac18a3a5fbead40c2edc54ac6cc4515e42e1135d75f547aa552755a7544e101,0xd9db7c9d419946197afed6313871d054f614858449649941a34c435464afc3353f96a615addc,0x927802d801677af966225d54b41ce3b30b410473faeaca3da643bdcaab69053b5a8e571f3045),
(0x791d9f7e10cd389d1581da5a125c680e274cef2b40e90c8c7f,0x0,0x0),
(0x11ba870d9b039a2e765aeeef393b7c5a344001a6c70a0af3276f34f,0x117ccb90d195e593f391a95fb2e859cc5cc84808c8651b64aaea25b,0xa61d44656d23601f360b5a5c83b7b5470997c6786550e76896f723),
(0x1d3eee7efd7cec7ef762a01b836ee8eaa831d57967032ad19fd3e4f468aad7,0xfcaec2d09e915ff9bf69072086f4e0267520ad9af56c0b11e118ec7107c8c,0x18551070dc04b6ae4cfca35218376efef6ba40650953f787cdcb6256552b7b),
(0xefe58d70bd46e666e86689dfa77592efc1bd0a7a48bd8f713c770f5ae5f4f39bf24f27c93d81,0xec05c93004685aa9b42b35024211b8728cbb2cf6d9255e69ee271c6d6247d7de8abfe80428a6,0x73d936b834e4e58d7f52164b3b805a6ef5b1efeb10d05e60b77dc0ceae1e4025825f4a22e18e),
(0x3c81c5b6900f3889ffb73d97471f913f79ddc87fafe8c49,0x0,0x0),
(0xfe39cf09967e60885bd3ef847f9d0bd4ae7413ee2d75c0e9514e96e57235,0x82c57a2f8f7c48699f662d6563f405f6fc41b3f172004c282563a6ece968,0xce16c10fbfc9ee8130ee55c14c572af824fcadcb413532d5a451fc70db7b),
(0x4a03df8a1e24c8fbb30bbab705ca9c4b4ae4438eb8bf5c2eb612ae00a2095d9a465fd,0x0,0x12cfbab07ed0c725f4c0356c44f007aa78fedf05aa1471c0d874c0efd8af66cabdf04),
(0xefe0a2014bd6053c1723e752ca1dc77e17799f1ca26c2c1f34819911f8c7b16469f4b4656fc1,0xdefcdf60314f0932e4deba4bca128a003147e20b62e59b5809bbc22b0ebca64b511a5d85ab70,0xc6ffdc9379fb298519d6693d5109742621e7d1f02d9e5a59df887916c7dd34747131b9dc990),
(0x3c40d33ded9e72cd5577420252b726a0ffc17fb855,0x0,0x0),
(0x9d15b1d137438cca6b1132357a330726a7d2e9633c9383d6fecaf0aed,0x6202b4994d8ce23d0cfdeda2e369c0719570184a1c4f13f2ed0c15f3c,0x395ca5fa40de1398703447df9a67c1f6d9d4e632178408f6f11da620a),
(0x2839a6a317dc13148ba9eaf5b2799305f03def44d0c2f66298934dc61fc1de7,0x77f98daee78acc4546f22a950b0c631f721b63ecfde945498eadddd320cd4a,0x149383fe57c111fdb88d43566fd75a4b6e7e47d8a33ca856a630979f55e1380),
(0x2aed63492a85c38272d44b8eff6700b4312484ed74911a4ff00f3c7e2bd2e09b6b330e65,0x0,0xec5bd5a03b227679351fac252654db603d04d6edc0da6a324ea7437eaabd3cc73f1897d),
(0xefe8378482f9182825269b55e734f25b09348ad2cce825ce7ec9ebbd764a6599f9d3f1e3ee81,0x9fcc231491a6e48edbb6525a4d5c187b7c10d863b123aa41e3266b9e49a2b6e515fc5b0f6184,0xf8a0218a72d40707d99258b2ff18e153fb46e70d281ebd425da8f6a5c476e64f50d9dbf0e17),
(0x615db53ed6d4aaadbff105387ddfc6eacc2dab426556f3,0x0,0x0),
(0xde821d57333567ab33755c721bc4fe5e9c92d0c26761e7f7169da0b03cb151,0x0,0x6bf800df20c983e7bf9941655a1a640bf628f3330a42e17540b931f3c12180),
(0x63370d45e189f70d5ea8b459e6ca7999f39ab1ad7719bf508e7a7323f6a88cad97f390cf51,0x0,0xe1a638ca9bf12d189464bb611122a89285334167327c2ce967018ec4dd259ae45cf40b6a2),
(0xefe61d17f858985d53e1ec15610b940740070b686e389358172e351a242146fd14f0a3b3f381,0x2ecc599d84261c30d7059d06f32dba2967b8d77cf35a201984bb3496e4aac1461bcbb1147e4e,0xe3be538c1ccd7379f0700c3d9a9f27cde51d8b1b3bf75c12a8ead909fcca2b58e1f68e52a744),
(0x3ec336de726c7a64bea65befe10795e2e80c62039,0x0,0x0),
(0x12c8c3c6313b8be742a0ec22544ee14532ec90b5ac1284e1a56a7c140a5,0x5bbacf3cbd3200ef93a7fa4da43d8d776416630abbc633f8d389ef83f1,0x3a36620d06b1a3d26911b36f08a3f4f880745f5eac634fb94476c7bab3),
(0xefeba90df3df2f85bd3d170624546302dd991c133ce2a96ac3c40a05d2ed62fae64d55df2181,0x8637cbbe0b2a9d4650f0a871500c01b682db34ade74c39fb00cbc142f65e92fb558e5bdb92a4,0x3d82adeb78b9911df70416a9e6dea6189617b17c0112f000bff3be110a138c0672526f9da3c9),
(0xdf217a4f1bd0d7e9218492e3c6fc00de2e0c603162587,0x0,0x0),
(0x5fede7da27294f631d70384ebeec4915515eca577a37f15cb5ba7bcfc64d1,0x0,0x415e2537a4bc95fd3d53def7dd72a496853591438ae7a28ba8b5bbbf5d0db),
(0x51a0abb18b20eeb1ab3ea03c24becb506b129d669dff6bbe8c72c7d1a337fbd36ddf3,0x50eb3b71af28b9bf121dd363c8777e18b308ad0bb9101bcf7f24266371c1bfafaa3c,0x36a0bc39e371b65d2e3adce0e0a0553721bc1b7d3385fc82e01a25a92cdcedaab7966),
(0xefeda236b92671ce2198bce04d689e97dc83f1ceb4ae71e14119b08a658c2be1ed8e1a102081,0x4de0a7957f2c0369af75927ae851968d77a171aa55ab53507fb87456418a2bb7b8ab695b4401,0xbc33b2d6265b59c6122effe0f80dc0aeef1aab83d9233cba7b2be88775e5e25142bd768e97c6),
(0x3c5f396075c9c7c4af5ad6e8ecab0254573a8cf9f8fc0da439,0x0,0x0),
(0x16c08ad7d98e32d99b2cbe2830731744ecdd39314f4faaf2f4d35c09abb2e3,0x0,0x12819fba2f9fa70efffc6d6d8c2994924fe4ef86d8543ef58dba3d33c0013b),
(0x1e2f1a3ed609034dbd6d470de5cde8ffc5f92f9ba967e3da0b23581805095e76dd01,0x0,0xa8ac04e9b1627d3e5a2f602265f81c03fc1d3011d66e1aa1592248041b7aa5c6215),
(0xeff321cee042871a89b91ef6f2c44b7b9c916c1a853c8c4356c26921926092dac837b366ab81,0x0,0xaf2490661273bb1b7c340be83469633283b15fc4a8973531328e6dc0cde72d1d539f9f10d118),
(0x93e46436acca3d0411b60295e1eb9b22b5efff328f2ffb,0x0,0x0),
(0x24942249173bdc0052640d39c18b8ccd993b1131ada2b415aae9c4f9,0x0,0x1086e719560d3890849e8880bdb2ad59b18a64702a0850633bdd1819),
(0xed683840ab8ca612cd9feaba794cd0323aff2d7f8dc6f654493b8c2e62106411,0x0,0x3d340100000b3aeb63fe442a4ff53f687f61458cd41efbf3db4758241def2e46),
(0xeff5816a6ee191980f7250e9a898181b439858903a3acf475f6c0aa952f927ca718364028541,0x0,0xc572cc6c3fb492b758d79800ebe91dbbb571015105e378e67b7973a5fd589fdc5ebed23deee6),
(0xdfcc150bcaa59c021600a33df4a888d7d51786a468b34445,0x0,0x0),
(0xccd559bfd5d2d7ac7ccf6f3350012481f56d03224457ec5baef86219,0x0,0x85975e3dfa7119be535068ace22fafc3475691dd876be13dda2b9368),
(0x961f0e5faf53f0431065a435dfbbed92b08a681e13291dbbb77d6ea81cf51bc15d,0x60c2df8069963f5248d7388adf2c4e3ef26cd84ef3816ac8e9544a33cef5fb3f92,0x7cf55bc1d6c8d6d7f9a371d8615795ba9d29b4c085bc5b8e8b24ae76eed83b82fd),
(0xeff984da4e18e2ffd757874e37ddd52ff2bd9ff88b6a229c4c2dd3a6355eea3f6d0b7793e801,0x56b6dfb0650221b2c10b970b77b4285e7a211150abb300ec8c8aea4c9cd760f4cc1c682ef59a,0xdb7733e84b3b8fe95c688b645e5d6a9665374e826b330c49b6126d843ca3a20dfd1122f4c7e5),
(0x5a5383f70cfff364618365503a9acbee20c6b1e23e0d07,0x0,0x0),
(0x69d56cbf69c8ae75411a6a49bc163840a57f89eb5344ee331959,0x0,0x138a643c5187bdbdae4941a4f9bf36f183cb4cb796d4c1de5c45),
(0x231c5d0eb2f96a21ce10c27a2015be662cf68f3e39a240060e6bfa0075c673dca1821,0x1df47c12c397b6b244d697514ec2a5196f7aed77b9ba8f0782f20cd605624b4dd62f6,0x17ed75fff3092c1fa79d7a62d37b487aa101d086ab71299a374f8fd8ca2fc2c781442),
(0xeffe733da33d791ab75ebaa7b62801f3dc97c590f593ad71f680408a3d4d6770b8301fa25d81,0x51828ee2b9131d54a504a3a3ff0fd1e9e0570383bbbf3aa28ac85a538f7ea8c2ec4a1192fcdd,0x59631390be851ccfb16c76944ff7803de7917a70d235ce4dd370876ef9171e4a6602758f3fa7),
(0x12bea89dba037eef3dc0854fc2dc208390a6741b2d1d1a1,0x0,0x0),
(0x2000c958030ec29135bd5949e638abe855925d8413c4ab013d2a2d,0x0,0xfadbf54115f4895cb31a8f856e8669b93459f810f923ce67cae1d),
(0x9ba1f92560771af19052ef37aa0afab5c949895e96122b9b6038ea63681,0x0,0x3dca36e60d58a722e77082bb46c669ff444f64f55b63a292db8aacee9cd),
(0x229893920287d96a76545a4144fefcacb1ffe5602cf4553bfcdb63dcc1acd3a952cf0924a5d,0x0,0x1421ab3e5df6aa2a8de3313b6aaae6e2f4b33d33dc89685d57da8f1970404fc2fc0b4e3dfca),
(0xf0027fc4f18e745294e93224cea8f8ee12df48a3db422503f125cccb544319d42bc066b25a41,0x0,0x738e93aae0176db2804b7c4571ada1ba53d20e618ef627baf706948277d22b428edd7e711c0d),
(0x1428924f22a2310784c32892316dd09eb296bfe9,0x0,0x0),
(0xa0db2a57f43d35730ec633d4c60e14c3d56db005c1d540e67972fd7952451,0x942a2bf7236c389e6f38f6a9e82de9bdc475e63bb0dccaf08ae09516e9fe8,0x6643dac5799cab576e69ac0fd613f36e707c627f970c9853c7315df9a993a),
(0x633f5943d037d4e68411d3d2a481615ccdcd5258ba5decca3f3d50a0d84160d76f87e9,0x0,0x30b9606f551271199aa65c9c1b410ec3edf8e2d751ed167c4b15e8344226e98ae7626),
(0xf006a8248060456ee5bca33449788ab8d63d4e9b9ea9ff695c6f14a5c130d8397df8b366ab81,0xa8e07f4bb9964409a9cf70d823cfd8e43595cace8ee54524a4271b5d99f5b8426c4503ad7e54,0x65eee894e186e2b67a4cb03bc9b19caef7ae9dd5b9cc0336bc608745fff843c26152c3a513f0),
(0xb2e24516e619cc6afb5251be1f9a12f6df3db71823a0f13423,0x0,0x0),
(0x4de3ce895f1c3aa098bbcdb64c81d40ac52aafd211d23d7149990ce6345,0x0,0x2beaf3db7c71ed801808d2520a4aa9647968319cf2ba8d161b86b6b434f),
(0xf00a30aea8b66b6f0c12a629253fbe867b29592b119d10a91bbac5b10c6e44de6f797afcef01,0x0,0x41b7f05aabc1daa3b8f3b2e4c77a9e17c4815a310c2acf7e8f2eabb25575976b11e2be19df97),
(0x1401fd152479c54ef236f0f922269ce254daf8d45772ab6fb7,0x0,0x0),
(0x8f172cd4a9aa63aa97600f272d37818e344596b8bf1577934b38df,0x0,0x5df1291afe17b3335f61a2b83289a8715e8c23dd1e705213bc1b74),
(0x7f73a32798f2afcfd1207f0ee8e4ed4d822db1198f4bb2e8e14affae23e64f,0x0,0x3d38bb8581d8f3b8f3b8246bda2203aa0cf50b1ead9bab8e17175b4f6e6ec4),
(0xf0104bd88f2d73d83deadfb9cdfd54288ecafcf23eb910bac60991df276a8cdccda1698ed741,0x0,0xbb2a429d747da7f24a36845c8da15a01530ce6677b135d34e862ccf605cac9e613d99a5e3313),
(0xa4c5f1bb0c2fcfa31363922a023b8ad577e551e3e366b,0x0,0x0),
(0x3f0012bbce5b4bbc330765254ae8ead7018f9272ad8a69b090601,0x0,0x142cb31ab5a157d6be3c405a0828b807d75ef1f9ccdbb936fdaba),
(0x44754b42f01d242af4631bc096b654a25d98dcae599e27bb95316feeb8e6dd93d,0x0,0xbe058f7e218e5a2c21cf3e349a1e9fb7322bf575be259a9a94953b1f3ccac852),
(0x111d52d0bc07490abd18c6f025ad952890d6a115f17da2fe896cdc1c03092caad9,0x0,0x8d710dec1213e414348b892fd813384603f906656066471b3d430e5a1e95f182d),
(0xf0111a0af7d0bcc353b423758de941afb0dbba5d04da181387115afe1148b6c42ec86e111c81,0xc7ed12ee70a6977f1e2acf185d49551188fbf6c76d75d5e8cac82f8475cc5c27e9b13e799a20,0x967ca7445aad5cbb2f24abbb7e610d48b33a0ac3ef424a5af96b2a1903aac3fd0fe563dac786),
(0x13c2974195071f6a2ee41824384079339973af1bf9f50b289b,0x0,0x0),
(0x1fa9d3ac717c88f822d645db975f97e521968856330572808fcf1bb711c83145,0x0,0xc75ef763eb3cee8fe406b6e4f4d1d1e89f2fcb6898cee63923e79c0d9abad7a),
(0x1dcee04556d63cf198cbb7c3b980fdfeafa44603154d9edad97f5b220f7aa5085b,0x0,0x36f0ba3e5925950e82f32a6f7a1cfe5c000dbe8ffc053fd1dd6566c9806022c4),
(0xf01976e2cebf68da108a96868fc034c0994562c8811c2b596fcea0e93f61aca4928d77c8fe01,0x0,0xc38672f8e84fc26e5f501aefdc6418368259a1e74d3d43e892346a9d54a9541aefa0bcfb471b),
(0x86c6840b1728b71d8b48776e035b92a9b6e91f2b63ca729f,0x0,0x0),
(0x1032caaf6c76e20d8d7aeb3729925d27a243a443099eb5b30e9b62c3,0x0,0x9c6ef70d28aee0af8d23971235641ed42aec020771b8e8f612284a6),
(0x2315a13f4287d441728e1ac877482a43bc5b5d11ee756ae9d3cbd5322a3f85,0x0,0xca81d0db47e73a2fdffecf3758ea04e70b487e1de69c47426581ce630a4f7),
(0xeead0344238f9bb983582cbfc34614558f5cea8f8e257144017067eb0087ea0d39,0x55fb82296f90feb1cf86c1f54352c64a6ec14c5c67ae475e88c17f5de01a6f79f0,0x4d03763ada1522e4ceb0bb4534da92f5914d67a241e652e56045826831d1b68e88),
(0xf0259e1983cd635957b7159adaaec3e03351d2df6168fc4ba1aec356842095632b06d987e041,0x544725002932d8f133ee4e1e786cba4e5c9301ff76690e4df105284bb16317d6ab0b516d6e89,0x2fb18d1258ac328d3a0600425104356f042946b540a2fcc5826f2206071b6e61fec908e70af8),
(0x34847620a06b65882a3ec0e2a84ef964f99c714dcafc0b4fd,0x0,0x0),
(0xb732100fcf96a12bfb5ce6d6a460db62d38b7b0c7f9e0ebf611,0xac221c81cbd91e64f994e71c37f23f8ee40c81b2d2aebe114a1,0x10e5830c4ebdc4eb81f2feb1fa000d264d2cfc35ed10fcf3659),
(0x22596302f6ec3e383f216b483ef48d67fbc1d22d193444865a245,0x0,0x149070e3a84b229648a669dfc8efaa9b345073c4b8fdb4a7c90fd),
(0x671bd17d15a62ee0a843150226e80eb033eb2e29f65eab868ba12c7fee4d,0x5e8b9f0d4c8e6a86634670a8aca45c172ba983a935150d776c913bca7e98,0x43d3a96e395cc3389e975f957c2d63887f3cba128452a54bb94a49898241),
(0xf020cf739c3842c84b209f0e63fba9fa1fa76840763cea6858af92c08ed8a9666501f1fd3b81,0xb0e50b64ed29ec39e9c0b7bafec7d536f9aa684e2461cf89cdeed87b0dbc063a4d7e5bfeb9cf,0x102ce10e095be18ecc50f83b560fdd21ba618fd988036bee758dc84d5d8123f8003dccc5d1a1),
(0xb3d7f8e1993aa9dbac3fd0903b4da5aa4ab5a5a3e89d29c8b,0x0,0x0),
(0x7d32e2e91c5bb9562a8ce9242a36a03d823ad98ea6d4dd8e98116b4327c9d,0x0,0x5e43d33c3dc7b0e5cce08dc7c7a5ad6c3d2cc5bd7f754a5d01b5691fe83ec),
(0x7b4dd2c934592c3d2a8515a5120ab1ea646c02f5e81c5195e57556b364f90ceae985,0x0,0x6890c1ce71008b0b1f00be5657d488211723285b96e0564e9d01047609b88bd32c8e),
(0xf024c86b4a893e66a5b0866ef297c6cc86e2f2663bc1604d830ebe0287ad62fd2413d8a93141,0xe4e4e29888b87a26d219d8971f3aca8de7226743c591ca1a11ff7b7d3b55d406de0df7de531b,0x46ff7f56ee678fd5bb29fbc00275b2a2bd443829976570094126783787838fe63f5e5f7d9880),
(0x4d251abaf0c9bd364a9f2c50186b29c2d2b2ace7eb10ee891,0x0,0x0),
(0x1af9ada66051fd43d7c7f891d2d04c3e9ef97a862ac9488636b6b4fdbd1e1a1,0x0,0x10f5c4838ed148008e3deceaf2f0db806651745425be8b0d9fa4d7e4a82845b),
(0x43081d442e1ad4d0a8f01b9b3a63976a5fb081e3c8c809be943089868f2b447fdf6f,0x40ba8b564ccc6300febbb6eff8719f51cbc33946a662942241f1fc20cdbbe3c5de64,0x313481ba892c9a2bf0eba8c04d4a1f0b4bda06853b0fd2bfaa1c3f68541be7edfc21),
(0xf02944bbc9f3fe96cb73066579e18349d56c1de0d96e5eb545dc847a10bb2efcc24ff8369701,0x382ab3f1c8026d0b447dcb8b751cee48be4896c076ba782dce971fbefddefd92d178e32b395f,0x8b42ce1fb3c1df430290b77e63e8d30ac434719d6f3b9cdf672c0e8069ed31c9e6fd002e0c63),
(0x2b897327f8e02fa2cb14b121353180845c245e6b33808694bf,0x0,0x0),
(0x9dde7c91372f61af7696ef69187c2173b1d45411f35676df519ff74ddf,0x0,0x412592ae632b81ed527fe10b60fc161aa2916d0c8cf55286e13d9b6f1f),
(0xf9cad8f985616880b19432303a4de8c2f4d232b65d9052f73e7f137e569f95,0x0,0x807639fb174af4cfcb4a1c56b544a3576167a4fad9fb83165b32f9236cd0a4),
(0xf02e12111c170a7f32f807a36c7ec9aa39337ec0090cf8883488bb699cf450875750ca5aa401,0xbd1f58037011ec4591ca7a702276b576be30a7bdc07c3ae704f902732701d7bae31cc7318941,0x9b1834ea29db7dd0ca0ea0d2af8415f7a60647b9b3fa9647af83cb4670befa64e34e1290822f),
(0x7454646f09fcd3e3e2d176b13830368ab43fed5653327460ed,0x0,0x0),
(0xb605000e9c27cabd5789526e3594fb17e2af21b45ad9aa62c99e662b,0x99332159bdfd5d1f42355728a747432248869c64327677860ec96f68,0x3a8e657d9826287de8b74650e7f6bc8f7525a0aab578ba5150f50c5a),
(0x2245dd61fe270bc7c48a607bb808f48440ab19f68a682b6e0bdb598346e0c3dd677,0x3943c65e9d7bbdaf2b40f1ff7197b03bf5e976ede2114b78772c864f4c762ff937,0xa95c9b37b5cdd3f2f57a6477e2258472ac3b05394ce3296e056bbe92317845b92b),
(0x781f5e2bb4065a09e999fea99ec5630087a71b5f5bf8229406d094e2ce116abb6904699,0x0,0x1febe72e0a168bf0550eb66539b48e7c8d92bad383f66f79f7cd379316b53b8fa6b2fbd),
(0xf030c6b236788856dc8d17ade5549290cdfe73146a48c1d12cd16387fb494b994886105f9fc1,0x52a0ab7ed570f543bdc23fdef1264ea7353c55538ec16a5fc2d66c709546a24b9634a6a8ef8e,0xefc229dd62fe46cb01e84743a3d0db423e6fbbd0ffbab858399c47c44312802d5ecaa1ddbedb),
(0x4c649098139b819c93e590241e61b1cf967e8754aa9ae8a621,0x0,0x0),
(0x19f61fc3a2b7769d6d9b6492a35c840318570c75440c4acf7ad9ea0b47a4f9,0x157617ee893c5d1d7e61c30032f0631dc26824822b490ed0b8ef23065f9a17,0xccf4b3571171ba4fb50637827d78bdba9fd3861171e9e56744842a4e9223),
(0xf03a379a3abc44d4831a5b10e4815fd30eee9c0dcaff5913d77acfa44e2c15d3c96f8677d141,0xaac08a767ac87b14483a8b54cc0eba4da29dff442d9984c732fcc62aeb51605afd78364a3e54,0xbcaabfe1b0cdb933748200e8ea7a04734d1ba728c3fd552e58d78907b3830106f3915cbc98cc),
(0xeeb3716543f9fae417a353669c89384f588a80c957dedf6f4d,0x0,0x0),
(0x1b84358f866f74846c4b8e9b05d2ac153f6c69f5ee2f630bb8b3baca47c12d,0x0,0x377769e270a6dee5d47e43bf1b703924105b6d2043d23b454619afc49d1d5),
(0x1d6ce16e599579fda5851ced6f37bc5d83804d7c2b3187399b57bf790c833019f5b91,0x0,0x1c1bcf4edb087dfc14645c79333a8a4fb3fb83a28c941e74553e92f80c977c456ebaf),
(0x10e585725d70d50ca60b6f9c56dd0129b282a520150d93a4cfa401ebd98e5a1a7ccaba2d,0x0,0xce1edc10ae2604226ab0fe9ea973fa50b0ea6c580471ffc7c8b07688cc1de8adc9ecd43),
(0xf038609dd45ce9b1f79c8e23dd21c34c649a4c0c053888385deaa237271d0af8c38da0e6df41,0xef5bcfc35877a4f6e8173c7cf713c3164f7a7284955c6260bb50f42f02631be3667403a1dd25,0xa771cae9e0ef0e6db401647af40e167645a5b1f2f71786c07b70b68f1d01c5526643b03943c),
(0x1d9bf375b6092304196e568d99f3080a90c1b8275374c05ac53,0x0,0x0),
(0xedc4a1426cd33d1efc82f2679c84fc61b5bde2ff576a1391020fc72bf3af587f39,0x0,0xb004d6f255dc717b58229eda4b95c524709768aa7460a51e4e4a574abd61c29340),
(0xf03cab9e9b1394033e71dadc686f3a4f100e1a3bc95e066820a7344f9ac736303589e817d441,0xa30f8bcbec21653253c0167c6a78a020a8fd0d3263c444db4bc99370c5fc07d6aab479da16c0,0xd03b54b70653552390843e00d4ee6a979387a385f218d04001f5d0c6c0183d4e6698e13230ce),
(0x3f174de938e6df62591bdfe87b26c964640e143c4af36b56c15,0x0,0x0),
(0x6f225b72f0b466f0ed5f7e1c543fca6545151470ed331716a0531d39357,0x0,0x48a59ce4da0ac98d241bd0301054b5af78b741d333707f0987392a062d5),
(0x3f0541324424e1caea43930a1a7ce02363a3058b5414648f8b68dc3aef9c3f272c35e8fff7,0x11ba0ea0fa112bff057bd82fb592d940e2ca438f4a8a6cfb058d9561b9c4c3b78b9a696782,0x30ab536565d4f1d8636b35ac98ec0fc1c0d13b65498a402d744119e9cf4caa99ab44413978),
(0xf044088fa3cc9cd59d21a09684fc1686ebdd8630ba2b213661d60d77d7a131d8975ec5780b01,0xb23acd12eab9db0188b198b8f6f46fddf56e7a2b0387eff80d7e7c2a061f986563276ae86e1,0x30d34258b4ed256994b64f4078a3b7a7a1d27711eb5d07e3c47390b1e01648c4be401ea006c4),
(0x9bd90dd3387c9b48a3a633b4fcc1087c47a8a1fbc65d380fd,0x0,0x0),
(0x10e4079b6069adb014199450c3723f7f8b4758f68a678039641c0f07a9,0xd9d23fb4d84840a139f7411f4892b257620195717868bd1ac7ad593ea,0x101cd317fb679ffcee003a19cc5ed8e24f97dd5ed8699554eb487d6c28),
(0xf044b2619c812889fa0a089122f895f42974c8e9ebc9069bd1d29c1fdc7399edfd24bdf69701,0xad91496bab0a4318db2b067e3196a8c75ec0e7a10e5a848000a1704ce4b22110a730dcaecea8,0x6ec3f5b97c78b61884b2524c803e1112622d166ecab9dbf5763aea641f3f570dcf37a9dc3562),
(0x56f382f08a17b9f73521be91e3fc606aa2e83037dd,0x0,0x0),
(0x879dc9420e1deac66f577c02aa96572a4512e694e1e9bc25654430f45,0x0,0x39071c4b5fa47769172fd728afa96594eedeafede85ab84e59eed8441),
(0x22f006bc751f273d71427dad0195462326a0380eefa891994277c1741081cf1,0x0,0x22c5b92e633b84335f0574f79df8b8ba4aa2bff72e01de5b4f0a8e3008144f7),
(0xf050bd0c10cacca39efe488c14fd27b1b3001173492876ff53621b56bb66541740395f97c741,0x2f9e1f6ed45641d46163ffef69ebf6629e6c0354dbd8318f5893d1ba554531fb179e6d610c83,0x7731715a51ce1c738d9da471b41f9f52fb22e21780c3c7f8ad57e6f235d12ac38fd0e42d1649),
(0xd4519a37601a56d6dcc6c2f3a6331c6b1ec44de06db73,0x0,0x0),
(0xbc67f1b42a5c38cca8a777d78f93f1df5527201f9f5dfc06e553,0x0,0xab22bf476755e63a37d976952ecb78bd3e326068e8c21d436e2a),
(0x93ed9cc675426898b06b7d183fa79a39946dc4e7f46fbd5eea59e3,0x0,0x62d02cec5cda8dcacfd90ee653b97049879ae8496449762811a712),
(0xf419d05524b675c466f3b789ef7a3eaa7c00591318530ea892d439e65ac24489,0x60d21db0495f6d25a3893e9d287cfa54813df18c28cb264cae80681bf534a104,0x843e022eba627904a67bac86cdefc7031163205f5885c894f932148424c27b73),
(0xf0552f16c48b975cc3b97249bcabdb3ec75db3626ff41e3ddf2e62539b9e8683342e10e1ea01,0x1f6a38fe6440c78521fb16c017910401bd963ec54c0ffbd1be177850332f52b1d9ddd4c6e40f,0x92a9386f5d3178af35ee8d19206167c666b2b0a78457ae35602436e8a8d227767f447ef0863),
(0x1a1fcabcbc4311660a66232649c24f208e133402b2d2b598849,0x0,0x0),
(0x680bc436c4cb05ed741606209d108d5f945429612fb6ee09ed15ae71a39a9,0x1fff3a311e103e84cb5c233f84c21e345cdf31ba23d510a95d9a4da11d08e,0x23e050a49db7b47738d406ce992d979d062a213e8da5b8397f6fac9458a2e),
(0xa49412ed4783c13d4141536f25de4fe5d13e98e949eb1edcd98f55fbb513f4fef25,0x31b8358fde0095478eaf6707363b9ba955ec1c74be4a4869ddd6c67a273708c178f,0x2f39fc933ef9ba965e3b8f787c676734eb17a1bdfc834bc64d7ddbe96ed52f0cc4b),
(0xf05a617be4608c08cfc7654b5e278f05be3f3ed96599c5f026b0e6c105232fe7909e9f385781,0xe9e76f4656618d08509741dfccb83b038132551ac421d4cef6059cc9d61ece3e208967b65f9b,0x4b57a70f403188842ed773a45b24c032b92eb4f1af70e6b3a1d2594e1a1815c4a053fc427341),
(0x20b4db4dea59adb25aed417202e8e256aeec642290c07e1,0x0,0x0),
(0x34f284c117ff63d4f482c8e7469ba63d9bde8a7c33d05449fe747ca333,0x0,0xfab63c513906872d8a156ae6c23aafaede81dfc48cb188c0977f88505),
(0xb6cf43878f9c420f990d76f7bf355e7021bcccb842194a35a2ad8332c62b3e4bf,0x0,0x5668d05b486cdf77d9dd98b49d62cc628a33908edcd6415722df347341761a085),
(0x5305c2d8198d63d45b6f286e657b39c286b393e940a5a15cc51362f62d1f99ceb4ea1,0x0,0x270c39990b3c0c69313e79e265d23dcd4a867fd02a26a3bc969854652ee330823087b),
(0xf06466b86f2918efc3bca8561756cf1451ebaaab63a79d03ba5bd1aeb8062fe5e9b4153bac81,0x7693ef434b3c6d1587588b8b3b42966af6ee25de9c241f2f19b9a091f962a7b73b86406d8f8f,0x909c97f068e115a217a7b58f3b3cdd8b4627ffd62014a85acf1172f494c053c9177a6e215f60),
(0x15a6fe546d7ae12f55e8d95518410171dfad195999ee842c6b,0x0,0x0),
(0x69b81796485aa5702d3036f6e55a7a2635b2e885874ea164972baba5,0x0,0x1c146c3af4e54148e7d8abe3d30d917f285cfded2ede90c18ff31e0f),
(0xbc41774d752a2a2ef097ac9a73077a4270af93301b0a56be55eb5349cfc3fa07f5,0xa6b099fc246ab6d3cb85853bbde044ca7c2c51f00149ead069235ff8f829350273,0x16fbda186fe58e59dab5d5be57ecb73a7699261d83c994d0ffc09b1a1418598993),
(0xf063eccb1fd8c61599868a5d8e493d2202cbbd9ccd39dd07b6c979abd7a80ea5ccbb7fea7f81,0x2ded7dadfe61535f11ec4309e1ea49d2d9139017a9220b8a67ae7639bbc86e7929ed6416864b,0x8a801c4daa6fd73549309e66d6333c475c97de78d70fb2b1b2ef118bddb2c591cbd66367ade1),
(0x8a01976a8efbe5c40ec9b9a8772c1577a529f3da79e62e6f65,0x0,0x0),
(0x2970af425a5d8265a59dc1d83819a1ecf05633d3717afedab6852c3e76ed5,0x0,0xf292a4509de44b93e68b54a0c834ae3e5e9e0bf68c2a52f401dfa011f87c),
(0xf06fdd8a7d5f773b927b3229a12b83ce1e735d51953a2595ad1536f16a790b9babadcbaf4ac1,0xed5d442d0e2abc67102e2c5314f1ea6aec0d9f78f0867e85e683041a2811e1e8dee9cb376d5a,0xadba042b77dc4e07ceb79b34b96550f2a4f81671b67be08bd5b641089508ef201cc9ff53ae1f),
(0x1a397f01de01fda822df5609c84d13aac726eb2aedceac0d9,0x0,0x0),
(0x7442fc0b7426324b279637f824605c09819b5d65ca257fb142dc791f8619dc5,0x0,0x559acce6051423ffcf707da4de4e6a8ab0bb47c6acb65c10af39cf04cf063f7),
(0x437f7fab757d593dc1d9d2ff89da36c860cac4babb2d8063708702d8b63d3609e252f63b22b,0x0,0x12af30c47b5b8acaf3af4a66139fab161d611b16d8ac4bffd7a7d260efc580d42268befd006),
(0xf07636d2d28e8dec0297ffae5b196329d8d25d16ead2450298ceae2464e257b15732d410b841,0x0,0x1f5a885d558cfa2236391705d3c50b0fa8075fd729e8b470cd7641e254358e06755079ccd53a),
(0x8851e29560f639bbb826914317d56bff0e03db11dff42123,0x0,0x0),
(0x57179e9c52f33718fdf1c5d8a74b91d8eaa7b00e109f3ccf70c43,0x0,0x25d4b8db2e48e8cbd3638a161808dc7c811fd7731de9b4c43d095),
(0x1574d912bb37bf12cde4653f98037580325e5a4e2fe60b46168ebcfd3307a9,0x0,0x2eba7c11c55ece9247c5803b1b6156bc18709e6595cbed95cf67e703d34c3),
(0xf07c6903c4aac78ea56f552fcf447cddd4aac64be26435fcd637784bea2024f4ed54077e9,0x0,0x3d20f9184ea61b053781745de7cdb7b46249f05c84365a04843f6095ac9a99cd8e2891485),
(0xf07c6903c4aac78ea56f552fcf447cddd4aac7abe08de8d983dce19e34836ec6e137c04ac281,0x536d45eead38b94779fe00f0d1e420ea6d1dfc3b6d6225c5065cf880539fc822db0caea7b3f7,0x53fbc60dc9b4f9b91ac1f51ce7ab2f944c946bee7f061e14c2743ff78d2ac0fc54dfbaee66f6),
(0x206a79fe90b8384422d972345b18c1eea27252d561cf69,0x0,0x0),
(0x35e9a436769d9ef088492237859541f59dd55d582547666dfdf36aef3,0x0,0x273beea757bd9d7b6779601ce7c0b653e50b6ce2c88c331a100f92208),
(0xb29d8bd6cc7f9d06b44d54c4e73750f370d038a2eaaa710ebeaf144f4607a603e821,0x0,0x922a23bb89d15d2248e5f2755d18e1e2d22b5a4c7b06146fb0d36f039e5d68a8f9a9),
(0xf080240f1cd87ebbefc050421e9079748968ff17f3be359061169336c2693276de8c98a80081,0x0,0x967bef7c51287449f8d982791464d48b59ab6ff339be56c6b2d0adbb3a7969b2a3845a6cd1fd),
(0x3f42035573101c0eb05271562a77e157c1057c3319af0f1,0x0,0x0),
(0x3bd1460d6f35b084a51709d270d0e5739474b65c50854211b9842cc57ec9,0x838e46034f46e90849c01d4799f87805a62cce3f7309a51907fb7df9a98,0x351ecb9dc3ea766f30b0cbc273914c85e04ed2aa962592c032406aeae23d),
(0xf08e2dd658c0d113c54bb6c5f63146df90e62d897f4ef09dcf441fb0d7312e5012cd683272c1,0xa4d57c9b748a769a236375c34a21ced6cf4a45822c62dd801e26143b625a4b06af7034525bd8,0xcaa3ccc1a5e694f8011d5b4534a9c799a1c057e04ca7a3cc44919b065d81f5f6f567b994d570),
(0x150786fb7b85f1a2587a377355ccbfffc84910e53c17c4e2d,0x0,0x0),
(0x1079c58b12b9b83ebb9ca4c56fb79f142fe2d3afd606d1320013297,0x0,0x5f43ea1ef16c52af1012bd38197789f471f5ea4e467815af3f45ab),
(0x371e9fe38fb7e9acca5a8f9b1e509c37879a614fffd4586416320ec610cd1ef745,0x0,0x2834b09520d9880778dcc7ab68d3b0881a4241cbb7cb24c595950d34ade0b5516c),
(0xf08bcd1d2d219aeddb52717fba31d21dacc00f123dda560f93cfefd7ecff7cc107a178864a41,0x75053eb0f765794c789bb9289f1def7c542c1bb032a79402e1225095b3e5f68f4ac3df10a2ed,0x59ca9289f4b73d3afc46527375693c653e8c24b750bd14f3620b431f4217eabd6e18b901f947),
(0xdf0e49eeb54d43e8c75aa860c2bdf7792b2f92e363c4ba58d,0x0,0x0),
(0xddbf42bd15a881abb23d383805198e709d806def9f21e87eaf2d7cf1,0x0,0x70aa856fbefb78110b9b43c10ead741cb38df35909aef8a8aa32934a),
(0xe934cc877e836f5714f228518858ebef58d2227a5372384a5d9769cddca00e9,0x0,0x85f0b3ccc6981639ab40f94647db2ad4de852ab2d896e597af044847db2679),
(0x46b926a39eb6c79da67c1f20213c4876add50b2e2dc2ec3dfe7974b3adc70de387e72d9,0x2cd6158c63f534e5358f1b8c292e4eb9bdd2421e5100425d43dbf7cfcd57938f73d369,0x2ba35d2b6a4f194dabfad6e4affb59bf078b3362400de54b0707492d333786cc53f2182),
(0xf0914e21b12005520dccd633df6d3910c8dddd1036beabfb747e374866aa4cddd6577aec7681,0xddfb45f8c2e12e65382f1a86865834813126256965a95117a9e5a25c7ad1137514f656ac8b7e,0xdd642b0a830d888db6a8f090a64ce591a3113394cc22ca684fbea939cc042d9efee680c4529b),
(0x3c167602f9b0fcc72983eaf3a84cdbd86653d7310071,0x0,0x0),
(0x1d9be46013dd2613c1fc496c486b8f5774ea99298c06e157f4e3a64de0d,0x0,0x524ffe79297e9b09b0d578893cc70cac111720a006c75df571f9497545),
(0x2932a46c093b167b4444fedc9d75f95272e37336f0f355aee14ba9b7d1d4145a5,0x0,0x1d893a3bd65f422db56c2f5cc0cf170ddff148596b1f6a8b0b3aa6c7af376a912),
(0xf093df80c27deccaea0f420fd9581320ad815255b40f25e30f1a4d480e0fe8539125db28c3c1,0x7fc3232e1a67834e54d27ec3fe97c648142e8bffbf89439645cc23439a93424562dd4de86089,0x45099b914ac57b59f7aa8fbd2b7a0bcef808b5d97b87ba65ef774035e2291fc11290ced97b07),
(0x27096e7881a23c3d130a2dde9599a99225de73349faad5b2fed,0x0,0x0),
(0x361d215306a52a83a6790fb550d857b2f0110cd1911014060bc1ab6bf,0x0,0x1bdbf7c2109dd054bc20634de5f016e287cbb243d878b8de4e9faee08),
(0x129a03748a48c69d41399d6653ca5d62206122c1a6e1f3d0ffed6f6f9af,0x1140b574c883c8c50890f85ff9100637076f30315b4baf9df817b4e845c,0x12761d1b3ad96bb9c0423e5e79dfa85a0a6935365e91371d83af858a034),
(0xe3eb3b3e5385ab900add080146bf327651d84b884c162297f17fb3a66adac9219,0x243fd525b691c53d978642eb42b9c4c4b4f01caf445f5878116905fbd23e258b2,0xc54e82aa96753527a52e8a92941d0caed88e989cce39cbbf4a13fe082e01e36a6),
(0xf09b0b7b22dce65b9d9a0ed80c725dd30821a84722fb65724928cef57c791efea90474e8ebc1,0xaa1d3ebb25b662b06b888a5be18f019b40b0d1817ab0c939d5b69adeb9a3e9d586733cc5b49e,0x70668f21f81c537403805f34f30efcb96cfca892b9cd165f89990504c3c603b4875ddcdbb911),
(0x6cd31fa51954ae2d5f63b2de171ec7b997958bc2202b5,0x0,0x0),
(0xb502c3f6edd2d4dc69a1b6ac32329943ba92432545858a3d5d9,0x0,0x3ad9b879cf18a863ea809ea3736bd29b74cedd675fc86b335ad),
(0xa6965489cc8ffff93bbae64a3c226af7eb3e9515c978aa5e2cd10632151f8237,0x0,0x1bca53ae28462f7427984f707ab645da776117a7ee1c1e802fb1ab580f0ca52b),
(0xf0a445b2b718e1ad7ef7aca09e9995fd0a6acef481be9f8b0fa853409d1c5960ab04df22ef81,0x8a24f87cc22b75d1dc49a36a6ea9769818b533d75c6df40cf74572bd2132b6c60c89ed600929,0x17fb9df050a9d24b78f9ba83d75b085def4927a0a538f602f557d81aea1c9aed1176d55fabd2),
(0x140c3eddce86c75d0a121873a7e66c6cfc169a0f3,0x0,0x0),
(0x11855ba4c8aa2792cf68eb231920f236242870988f3d4af57a239f9,0x0,0x10bd545170ea7132b71adbda3f83b674bd1433ddcbfc823bc169031),
(0x55c5c481c0937a1f06e33b1f77f16d3f1f131ad2ddb356856e2111d48b11e5,0x0,0x2493fecd2add15f04d32208d0ee181de524f368a64ea684e3cb2a6d4a0a7b1),
(0x22bb65b983963a51ae135bb73115e548660df9b2a5509671371674a3c414d353c1360d21,0xd651eecad34419fc59159deb4b634424fd1a558a2e1ca7f17015b64b839573429788e0e,0x1ced86f6589cd64a0c2cba91f776ef5ecab3cb7c88727b1b2838a6f7c3cd582d4fe771f1),
(0xf0a312b2c7425740a72b592202526e96922af60fa579d55a7e01bd5992e2b1371442f1fd3b81,0x14588f3b4b3eb3e7471d5f003ae2bc088b0679c33d5b51a2f12f8f59952f241b3e5d41bea939,0xcfb1591b59ba2db8eedfa52e03a7c96cc5eaa2f7ff622f3608c347c541a2995efd9ad50b8207),
(0xcd03bd6d219816b260da2bbc1586dfa7ed542a5b36ae246b,0x0,0x0),
(0x5c74af9d3a189bc2084d40cc204246b362f37e9339807e31d11bfcb7835ab5,0x0,0xb5daa18c94ff2d19b3b556d7d223423ff3130de395789aa25dfccd3443ea),
(0x15f551439997cf51971e5f7e3edf17983957ec9beb51729cdaac5061f905d181233,0x0,0x904af5dfce63f3b7b916f59e0fdac3940a42d571ea2e0a8208691aa7cb9e90ef5b),
(0xf0ab2854e46366b880dae2b9602b74facbc303243b7d44e417eaa1290a1b577b90ca56f49d41,0x659221741e371b264e3137664578025f4ce028b423a21b9f81e219ad33eb4000369782e01de6,0x23a3df53119dd2b038c0399a1be6cccd061d60d8a49ed5be25e5d9c427c957cfcbf3a56e486e),
(0x1893b589de14b7abd612ab6ab52b5880f9c082c48cb10547e9,0x0,0x0),
(0x2a5673ba7f91b06703c6294ad2d331662f947d7801cd6bbc6831,0x0,0x211d78702759a6fc0f6703f792e5eecfa0fb11941652d52228ea),
(0x3f51df59b294dd2946578aff3c30203dc05bc79e6f7f79fd3eb82f1b91,0x27a6cb21eaa1a591723d66a33d192bd268853ae8f71e5d1773a19ed8c3,0x1ec142452eb804cb3140ced98e7d93217d385011e07ee482bc0dc203dd),
(0x131763d409d1044dc1237672882618625861da1321b4cb6ae6f784d3c59e8f1,0x28d4a910b54d7e41456ff116ceac880c4096e6edecfc0feb9a21d9a6a9ffa8,0xaef641fc0b35ca0218edbb5dd6712b33a1e8195605bec560693f70297e10e5),
(0xf0af7a471b3917807f0df7b8769f228f303c601b040ac8383e61eb28f3f70c048fd8bba37ec1,0xaf7153b331605cc7c6d50fb2c5e5113826e4876a7d1d07555065fe133a8e6cc41a1fc762c0d9,0x19295490efc00fc69899514514a14d4e29e0d42a2c3fde6f6bcf21fb0e1d628f9e461a36f8a7),
(0x4d42540d61860eb3a18b21951e00427820c17c1afceb55,0x0,0x0),
(0x3d899ed19035c8623770f781a40f02f8423df31bcae186c82d05265,0xbb90b8c5f74621c367acff82156d83ad3605d5918b57936eed66ae,0x2ed6292471b7c057bbe5b2ea480d0fd11fcd41e2b60d29ca6795934),
(0xf6267b4640d72188ddc3de06904211db4042706b97b6643eba68edf,0xe9b0481466c9797c86c3776495dc88170a3747229fee335d89ac0e7,0x7eaa575dadeb8cf7e2179a38f938e897816efefb6e1b867250ee04a),
(0xf0ae866f7160a644c9effb7c4aba3cd2f265d4708a6fb13625c91ce699aab7e64e8310dcc6c1,0x5ae40f4374f97b467e6020162ba7185d16928555be0f0f88a4a09eae8a090261971915c1bff7,0xd955ce1ebb8c56c7db121c82e43f557be68af5dff5089fc62339153fa598179c5d9b99b3d92d),
(0x5f46b51c672593a9286c180c2620de79f9a2bb7955,0x0,0x0),
(0xcdcf4bbb35131d4d12024f0e2c164b62c59dc74ae3678888731,0x9a33198dee4197be203f45d422bf08505f1226c84caf1b10e88,0x6acb6474e4bf0c30e7f386e9c1ceda015a6d50515d619ce3d0a),
(0x36f939c5729e4b2c6b3b24bff0080e02926c39c934a4af09cb6390e08ded1,0x14e7551a3c4e8b820376801cb081b9b10a2978bb55ad91fef53121d269956,0xe02b45988b16d31f75c31b91f22b9ce5754c509103bcbf528d4e795a12c3),
(0xf0b2b7c8cce6b2422440ff87d07e0f8f30a0c1d64dbcf123395625c69af8a34405afa05eb341,0x1b8806633e4267742770d59bf565e12c717e0c5ae100feb658a5e67b6ed84a9f25f185fc63f6,0xd72bcb18732229daca8448859a82aa4c755a390f5df5febecb4b87b09872f50c909dd5726830),
(0xf6ade6752325821336a3fed4839348893f7b0da776e5d87d,0x0,0x0),
(0x233f7da636c81686de2cbe295a1976032e295f95a85e3c342d4e4631,0x1b9b1d09d39476965d6b44d0bdce201cd5b4661c5ea506ce996c224f,0xdc9273102da763848d2e00e17bcd32fc89fdb649aaf970f190d3ef8),
(0x1c724a767a92b303a973c6f9e6b7f1fc282188c56df9bfa267d9a8a1fbd414791e25,0x0,0x11985a7e580099eceb6926e6eea8f6eb5e335a8a1b11f7f084c18c10e12ea915d275),
(0xf0b7ab62e18ae896ecd40e9fab0addb3d258561a5891da382a88fecf7be89fcfe9b73e3d5c41,0x9841e8404f7d395e1c106a22cfdcaff3a46f66195301548b9dc3d2c827774f4bbe276a85c975,0xc145931a1564fa9f756df9058c090fc7b5bdd81d399353c182a04bfca4d1d25618031d9ba61c),
(0xb44dc930092719c67642938914e11a0dbf29d,0x0,0x0),
(0x25bf4174173d5d10e663598042133e74b316241e49e4d052fb40b7,0x1df8972dc688dce301f497ac151737a2b9123ea41a9cee7e72b9d4,0x182da0ca869f8402cf8b58da37372f4339d74fc13a122eb65cef13),
(0x110471593304aed139f67ba25bd1e0a36443b900e80820287634a52d806bd9d3e1,0x0,0xfac34a54d85a2bb72776cbe520fec1aabf7708d2f081a56e1afa19d80ef9b4e98),
(0x2649ff08b2ca8956c26a962d4e98396fa16ddba07883811133f281b844d363e64e5,0x140e9b117eac7179d24cb6edeea25a83df6e332c32a965005a64c789fc9de7f697f,0x1cdb02a3aad6f846890a3ae4635b14bd3538a4b4f32219a6d4a96c13210170971f5),
(0xf0ba669543f89b6b1508301812ca0e5b1da8922678cf51363eb72bf358de8d3d2743dbba6e41,0x0,0x266ce44133ccce65697f532d210dd71ea3d2b1307fb4f6693fe3028fbe151e41f151ae05c91f),
(0x2472fc9f43fd8e293eec51dfaa836e1fb0f9c1290132601bf,0x0,0x0),
(0x66ac3a73b296e3cc4b0925f19ba240d5ad3eeb3a9e8c88b55001c14db,0x0,0x2076e287cfbbd447ffc34bff217c4f071a335b840234e1f6449a1f4cd),
(0x1d8677905221e91642cbcbb34df3e52a4e1d98ea49ad6613b55f815a57a99d362c6c8f1,0x0,0x1479921a9eb3e76cd90cd8523b1953dc29be4415d4226d4c2a69bbebc2ec467ebf4e543),
(0xf0c02aef7a9a7692ee8e337ed1de3f6d1ea008e6e96e50dad7a0503f250d9bb3daefd83dd8c1,0x0,0xc2bc349568095632e2f3af8ee0cafb1145a4e9c38b75cca8cdbdd73ccb889914c38ff3253df7),
(0x42e20c50b4e651d06a32852b6bdaf553f620856760170217,0x0,0x0),
(0x2a30f62c9fd0af6e2da7f9aa90c537b536809dcbcef4a16292fd2f,0x21bdf0adae14662c7602872175588c2a668ba6695f02dd402a99e3,0x1c2e6b7af9b87d16b50391b19e51bed11ae275f0beb63295cca59a),
(0x5dd7d175b2cfd81b6cda0a3344d6a1b21375352c36dd1175faf27fb66fe6e94a4d,0x0,0x2adda879aab16dab2d2d7f6a8eed560f6fb7df14aa2a8af257fb0a62435cf9a451),
(0xf0c6dfe3c5780cb1b61c388c19293efb322af20f50b7fe05beb54a213a9080acb28c28a9e141,0x4b7f66c3707380a9c1f7a93ada9f8591bde80420918747d828a843496a2934739f3c4a1b00e8,0x58f46bfa8e327d4873d4daadc9815f5d6879cd52b211b9afd7f2dcbf835222fd2f7d9d74012),
(0x10883add886886a4fdc721a6d7daae34072372c7f5aa2457,0x0,0x0),
(0xa08910144578bf7d0753f9eea3f8aec9c49ee8fc648839cfd643837c1f17,0x0,0x5f888d188258cbb55468c6e79f84d5e1dc2e79b03f6c9ebf3793ea1b106c),
(0x1f22f57d5e856e6bd8f6da9eb80f90aef32ed678ef0af60aac8ab9ee873f1dc5,0x0,0x96fbadc145cbf559b568f4b97d56367f5adbd4feacf3b5587b5552219f7f392),
(0xf0c6cbb138dafbd90247bcd8c234e7ae637c3de0b11583c50fc0a14fd61a9f07fc2b88a04b41,0x9173e47521d18dcae032ae1523ea7893e4d8b33665acf7d84415d8f0c2203cdefb701587ad79,0x6e22a326d19da66d8caa1f51f5d0cbddaef4a809ff2950bff63f7479265c6714198390489237),
(0x70d42ad909d383ae3015ba5d69c31a60f76907fa56c41b9d45,0x0,0x0),
(0x9950aae9c52f7821286a2b0af3308091f77bd710382b1f80d0630579cb09637,0x0,0x1267699151b1e84b1b95cc9bd22fa9fbfd40762f1e75fac67c1d3be1226260),
(0xf0ca8eaa8c53cd4f2e6925658672bafe5f11b0b3a92a5ad328a4d0769643c38f195122bf4041,0x0,0x905721a6c23e2ce1c75b14f92fea00c0be576f34ebf38f21d6b8040798101d7156339c098c7c),
(0x9aaeb7fc18d75236b393ea75fd622b4184bcb894a5,0x0,0x0),
(0xc024185dba8416fe809d069090bc96902f378a8c7547a4db144ef159,0x0,0x6f08dd51ae243328229da45d1ff322c1f5ff31f7ee7b89c125e709f8),
(0x9280157b4a60475a996d442f55fd45af50df0d4927559e5453f1627e3a0cf1442f8d,0x193ad4d6adf38ebf0df26df08508cc3e5f82a760e163cae2cec1ad42eef0064bfe5e,0x80368e5905781003d0464cf5e6f7918c29fae1a860cb4ad5ff94cbb851674735a48),
(0xf0ce1557785cb6583c116f5b51e1749aaca12fbf029b434aa67103b468fa34a1ad1f8e593041,0xa53b8f1f21cb05b7db3a3024aa5496bd9ab11b8574b9dd7a75aa4b99bd092bdb2b22117c0344,0x6535cedac282c72866dde7579f93ec28b1afd76d7b6196ad0fe021932de0677ff2db87ef04e9),
(0xaf327fc1658c60492d00e8b11e77eb7a4244af4b,0x0,0x0),
(0x153f71880323d6995a49fc44404633dac7dff247180d1c18d28b,0x12469425b0b469b5f2c9568f4b24026782e599398819276b37ed,0x1000629805bc4b753399a4d869d64f42e0aed9b4fb4b45e36e2e),
(0x6ea1fdc6cc4d157096353638ed843843fb16e9492384132be7325d69e6b,0x0,0x4774f8a9c041a1877c4567db1b10e7b9cc3498cee92ff505bfe933d431a),
(0xf0d5f2a1fabc6189b4cd165bf85fbdd6145a6d5ff2d82245a76beb34d28b285dc756e27f8641,0x0,0xefd5ae115954fdd656f7e34a30309eb0e673bebb752125fcf40a51a92618b37f22ac43b747a7),
(0x51665ce74b1b383f9b88da0951c258a309fc27a40de655,0x0,0x0),
(0x1efaa5b1b8aec98c28a2a3d1630aee03e67c57900bc9ad7923869,0x0,0x5c0b8d41e8bc7cc1cd4a486daaafe1805cf684fbb901edf8c54d),
(0x3316dbe3dd674b2cf1e4a745a0bd8e64372c9e1df89046ab0c0cbd8ff7f66b5,0x0,0x2c338e703b1032059a339af1cee9ffe9f59c33d52b039b7dfbd561e24407645),
(0x48b42827e46bdf663e587d980dd883755d4c92211e42d670175343f99af8365c0c65c99,0x4336835259b54542bf25a83f9164b41867e570d35b6a678034f8cad944c57356fd133fb,0x3f85d6f1c1a98ecac0d7a2d7d23b347db4503503d862443e371f9cd9dcc3283b3c1552e),
(0xf0d9f3dc017d5cb35b8f11d6a1f43024242b8ac29c3fa8173a8230a94975963bf81045b64141,0x3378ffeb1df44f9caf052c9cf37f33e3494a2e3f1fe9d2cf3ae642d5c228eecf641e46dd3d26,0xdc795a8177dddc2feea55dd496fa1dc01ce4493e13867df51653501177258cb53798a90e24bd),
(0x45619b5758ddeea5a567304d820e73dbdda53af4d52e1917,0x0,0x0),
(0xde2b4d2cf2d0a8eeec652cec2e66f6f07e3ef8ac3ce5b767ec7,0x0,0xb32cf9a0780677c1adb9fd5f387880986ac87daad4ec45565b2),
(0x149bfbc82e616bba62c9ec15aac8be5a3a42ca38d62dd84293c13192fa5083764f7a7,0x0,0xee11981a3878b2306b6aadb2fd065bda99bb3fa4a22086d13b1dcf47e596ffb2cd4e),
(0xf0e2fb94e5a836051b71eee90adee5de5fbb9ad60cad98469ed35117a40ba2205bbeeced8f41,0x0,0xe5922dd3d1c036eb109cb4239ff1db7c64a67cb4db769bf09bb011415289f0319f59fd50fd96),
(0x968b78c5367b9e364b4a6b18fa3f34276658579a822998791b,0x0,0x0),
(0xa605dbb5ed2f9fe07c5417cfd1a15d6527c9c2cbb1d87045ccfcab,0x9445f300ff54bc0a0d97d252235ae257da3765b93e07e5a272f45d,0x32ede4e39f23066dd35fdcfe5ac65151e2ba96bb93f4165dfd8826),
(0x33406a23d9b84e4aaad230e10f9f847d5899a82cdd86f4196d621e53f6b0687,0x0,0x1c20d354d0460dc700ef1dc733248fbb086fc3649ae8b5666f3579c1f1e6358),
(0xf0e603a2fa2bc4e02b67019c38e0a1e86058b8edbf55721c3c2d499b5fdd081da3998a44a381,0xd96fb9916986e694f3a27e7fef613b43c630fa0b0f8b4dec4e30f886aefdcf7a1ea73d2ea21f,0xfae11e45de3ce5ad8b34ccd749707b2ca3b178effa75892680020aaf44880f40f9361f20179),
(0x9655aa6ac03deef50ac232b8f77b9eb24a25827a639bc7ca3,0x0,0x0),
(0xa2d13b8c11e05b7fb4a83ab276198eb79c50e0a81294b65ae89a07df9,0x0,0x7b26ce31de22afda486240acb88341c090469dc5c421712dd51709b05),
(0xa09944e1954d4494a84439b49508097597a53931794dcd39e84654328c00e1f0905c8a37,0x5109fd5284f013c0da9791a633cc1b98e4d11d9de9b73f35e4b3fd4f29f5738a400ca1ad,0x5288bde24faaa327b0873435ebfe5ed11bd736b30e30f4e8925e1cecd8e4360ebace407c),
(0xf0eaec1c87009149210b98b0ad30b670af2494e4760d54c5c650ea0e38a5cd591e33e7b292c1,0xaad0c699087a3319430923087130fd92e736ae5cbe535cd6b5550fe379be1f935ecfcd22d142,0x1490c95f2f990323a453a3a91277d011f7374a89387c5a04b9770a9937517f8a01af40067a0f),
(0x7b2c704c8a374e255b3c492951f6fb817ac9e5e97ed0f3ef29,0x0,0x0),
(0xe50baf9271736630d016c6138974d597e62c98910f664167662802ad,0x6cf39a52c7ac7073db150b02049a99c35ad766df81dd3fa1654d99d9,0x474d247c2cdb25f72fd4790706260922d1a879336d8773dd80c171fa),
(0xf0ede385f354ef2020ca7f2da984f06c6563ff6be0c8af36e0edd3a293be8745fd162e8bbe01,0x43fe03dd9f846dd2cdd4a53e587d342798be8fe8c524174ba129c4baf65575df90d2d3886005,0x934ec0d023fa3c8663aac791f0533ec36babd2e3f7c553265a2e22ff8cf3f554376d0b9a136e),
(0x3fe797f000b5f55b404d1f589234a695c2e9297333df6e806ab,0x0,0x0),
(0x718863b77c53444138d1c3f36be7d670da6b7770441228a0c40b76d,0x0,0x6e0b3677136f61fdfd42c27ac0abf3a9f6412353fbf33c938419058),
(0xd849f550c41d6c62df440dba991ce7940208de1c4493d22425217b6e8546e66ccab65,0xb5f2f1dc4f0b20eb6798dd6936e2ce60a7e527fdf0e489357b5e271d99a3981a4fb12,0x7a91cb5a85fd3c347789a65e48540778db74fccc3f7f902b7975d4fcdaf353b85b0b2),
(0xf0f2e6b7d9d6cdabc4b8e160ec9e81accff4e097b084ff8b5c587059ced7494f38e2b2c64a41,0x4fdfeb72cdf132127717750b30bdbe79f714245872420dbed28f33eac1cc36e870e72d2e732c,0xb7d29800981cdffe39fcd49a939b0201f5e3723616e4f45ff3392325e0d778b510f7967c1845),
(0x85bb8b0099baec046ecc89d917f3afff9dfb3bad6b96567,0x0,0x0),
(0xd6d69283ccf6bb1bf706f20b140b1d6f62c87cd4ae65152b297f,0x94d78f6403beab2cacb46137e8e94e38de316de1f2f9cf94057e,0x7dd0afccb341c17d38d2d3bffd6b11e88ac459d31c90485437af),
(0x5d27098725defb21201c02f2cd9eac286bbd26b2537fa8ea7bc8cf,0x0,0xc1fa96b111bf8e7f9a44b215a639496b5b4a766ad54d20d10113b),
(0xaaa8847498618213afd35166d2b214392a097802a89cfe4761984d3f,0x0,0x46d7776358515cbc6adc2a8c171ce7b8f0ab3eb68f395b97449e4173),
(0x5e3dc12eefec34e862454ff1861f9e7472bfed0a0cbedbd33b8c6b9631ea6d401d,0x0,0x51cf165604cac94e700365198547faaa17ff801e727acd1ecce9ba6ede6a34110c),
(0xf0f798effdc93109f0e89773fe36fe9e848545ebacfceab01b0077c674cae6e0672e11158041,0x682ac06e4192c82b59ab7560d3c2eddd1f82cf2365c13aac2a1c17b7bb4005f20c06cd204ea7,0x6bd95d01dfd04a5c931113ac32a0b1f9fedf426e000b22447e3b6c3f3cf3206f05a494c0078c),
(0x8cc9805f23984f1764f72793a27a3e1402dbd78c49,0x0,0x0),
(0x1a33c71868aae862090f8b8520584f27b21836e1343234a733c5489,0x0,0x122979bec07dded1acb6cdd7b9b5ad984a76d00d2bfa186c8c26fa5),
(0xff78d52dfc8259bbd8579051fb5be043fceb29e20159bb2f92d510c5,0x0,0x44f8b2c5e2accfba2f36aff781c323635c21319a7591798fe10b487b),
(0x1c1cb66d09ece28d9a55905ba5d15bdff2f8505f149463d413114ed7c6a3318ba5a45,0x0,0xad18d5461651801c84c6f664176b9e4c3e730461975b31051d679ba256024c77dc44),
(0xf0f98e6032696a413d3ae4c08db9657b50316f5abaa2d648b0e871a14aec7d741d96ad65e001,0x0,0x5c7c40d6c2208f6bc3d7afb973c446c33112645f1e6ee0708b31ad4b7e9b4e7b0c9c6e778f53),
(0x36cd2b763f20d6dcaae58520e67baaa924dc7a17ad8763441,0x0,0x0),
(0x167cb871896f6daa9470265cbbedbda1cd12247d9ecd76498eb89,0x1537df30ab513639488e6ade3a09a7aa1fbb3786bb03e8aa173b,0xccb95704568638a0148cee3e186962ed3ae7616d57a44326e415),
(0xf1034e181c1f2344af074578cb05baefcc1871136a8a13b5dfecfecbf13e0a96c61f55893e81,0xc4e742ee04fcb401f74d8eb06baf1956016a2dd8ffea82bcb82a11534bbadb8a6ca405a6f736,0x65fb3459603a86f3f9fc8314a0a003ee7537d97da545c1b52ce8327c9b4b900c29bb27eef44d),
(0x281a4e45b76e00847de45d11d909cd2c03de2f5b75109,0x0,0x0),
(0x26228404544a56b1bba4265b6c6bbc58df94fa7455fd7962233fec5,0x1aa4675919258353171138730099a61c63dba75a80b54f3bbf94df4,0xe243b4cf519159201799962573093e39b1d2f7b723e2fa3cef35cf),
(0x60828176f80887a430d40b6d6f11cd790e778d8cf95abe3da9a1921edfd24a449,0x5110ff20a297c5f2f5d6de3a3d35fec3673da6c652356a60593af0b33a070a819,0x2fa9155804e8d48c903ad57c37aaff42c88e847aa988b443ee2be335c422fa80),
(0xb7f8c6cac8d04290fd1435c89bb9efaeca58c7d17abcbfaf198a420d89cffcbe73d,0x642347b82a133e8eeb58642f7d6244c5707c95a2f3ec8c1b694b50e9770651be817,0xb3c9a0a25ab58eda749073e961f397ab802456f12362e8055537294a8839f172173),
(0xf102dee6b2e7dbe30ee89f2fd44c3c6ed9f805deefd4ba0f393b1ed91cf7416973a551a05f81,0x89d874bbcc274387a8f32e18e83c79364637d862997be58b0786083cf9875c65c22a08c124d2,0x9b32d5f3c8eb77c950a7c09a9aa35e08df3234ae175318e5b79478ef4a18c8380abac5425617),
(0x3855b7d4b64f1db13aadaab65739a47ae3f3416b24d3f453,0x0,0x0),
(0x12fe042d3bbb225eac4038295d2cece10f71452bf6f94790b2b989,0x0,0x1614dfeef6dbf9eb70a6f5af7f434ac8a9d5465c731f4aab89217),
(0x12fe042d3bbb225eac4038295d2d09b9aa2c347730f68a09cbbb569,0x0,0x92a4a0579e1f7f9e27c74428e39481af4e1848eab2d92f0adb9002),
(0x97af702ba3c59d884f87068b9c82e8df95c97423d96f11cdfff99095f81,0x7af8c030a9bdbbe2f8f6e15ba53f8babd2d50dda9ff83ad5a61844ff26c,0x44e1e9e09c27b0c58d39b97334bffacf21ccd74f7aa8001a422342aadcf),
(0xf10619c9306908da2064a42a568a76de106918f88cc3e0ae7c3add52be152e656501f1fd3b81,0x9479a40a5f1b54750a8f37c09a928647807ab1a677718979be03c43ef9cabc6b839235112447,0xc530dd4dff385375faddcba300dfb75bd73f90eaa1275ce3746708549802a5a268fb5d555dd1),
(0x2ed76c41be8e323c4d726866db22c2c3b0a664b58454d,0x0,0x0),
(0xf978a0906a13f980fd8b6081398d4bf310c35b4ebd55daa6077b54b,0x0,0x9f6cb4b9538ebb412b236f8a0cc0558ba5f6771d3181b6c95065a83),
(0x9e96fd5ab6599da0d41b68e22e1664172197399c6a458a91818a38b62dee97076cb,0x0,0x24f6b70ff59eeb2c1103bce5c144db59a458c8c6018fa05b6cd4ad633aa80bec854),
(0x3e6c669168ae9e2f81fd19f4a72c083daad3d8621b2d1917aeb8cbacd7434649d5c887e1,0x2696e0b912efdd300a3c64ba62792d9a6c8d88233f41c9fdc400d09307b1b45b1979cc22,0x19eb630926932371953e129ef7ad22b71863ee95b3ca6aa5dd6f55077759068806fa599d),
(0xf10a0ee545d9132badccd2b3636ad42a2e9a580ce148ca5ea9598980040aa33d5af63e3d5c41,0x26e9ae8b33b4eb806043a0d95b7f7d99923e93d1876ec4ca189228da3ee63ab6ff4cfc8d9798,0x3598135b82eb6ec551c2ff93f705f636496ec1b916e035bb0d49f9eae6c7507222c0df02fc04),
(0x5b85652f9ce072439b971f3b97edaa6b459b96f298abf1a05d,0x0,0x0),
(0x7a9fba92cb30b91895777ad8d88e597445460c46ee9e13a8c30f,0x0,0x61895e2fb93bf8c4920f49cea941b0e2885f97b2f686993e18c4),
(0x12a4a71f4252a34b8fe3012e3ffeef3218259a8c393da0ec2d0b811634f6db,0x0,0x97926a244f2e02b32106116dfb2fdff4eaea4fbfecac73dc61125a90aa64a),
(0xf10d3c1c520b99545a790a7031549367b81e26d7615504fddb0c0e391f6f9707e629bcba08c1,0xc5e7c35025f083878ef085b5efcdfdc9c10fe53a426fb7f4e4571b15eb85599d84106b1d1266,0x75f1e1a310cb78f3ed81cebf80c2ebb3e56e6006249e896141dbb1212fab6b2e37b0d60730e0),
(0x4272be4db8c70864bf6a1537f14a9fff6b71ba998f84a045,0x0,0x0),
(0x594078d81408a6d66c13fcadf00ddacdd3295f81e24cb8a9651d11,0x0,0xaec598cbb0b152878f96c50d3095c8a12e5e71d1c59b16978d1d5),
(0x9c8e526ddaa68b17957c9acd71149bb950270826b764c1e6f71c165387dcd125,0x3c96bd9c0aaa9a2bdce6f83b80999f41b78fe4a2c41f8a02302e5138a1713dc3,0x1bd81d9f3d80de486694bae0a98d31dbbe0e7f41393ed0ac8e2fc31884ffe1b),
(0xf11133bd9effd81be2441cb4a6a607bb43fff21cc646befd52e024f6713301c3245aaabda1c1,0x741788016e886c76c4d24dd586a67778a659140c6579bd41be387e4983e281ddaa7010a950a6,0x5de6769ff4fb0b2a629a300029e7caf3833060d960337b0dde2fb17b2b1a0657465220227b76),
(0x10dac8f19fafa86b0440ccd19d7b6ab99daa96a6346d4b28d69,0x0,0x0),
(0x392c3c48c9004bbb60c38baa17549f5605193186f6c795fcf29938ca15c83,0x2ab412f3ff4d472fcddc8e82d217c602d2a357a48b646b2af4cac603151b9,0x2015500286efcab633b3a72941bb474fa45a38c318958c6fce5221c4a644c),
(0x1003953e0a0ed321cd3a9019c019fc56bb2a1b1cd7318d14c40bf9e92e8f3b8722d1d37,0x712945b8b4a919785b1d11797433d99315425c7d1b22c38b439ec65347dc2da5879ea6,0xabc423b8bfb40bacf05fe4d7d1b90ce18f0904e262c04db9124a669fbf64fb1ea1186),
(0xf115179b6351c61dd02d35f967a9f781475b9ba2f7bf7035cecdf2a2935c03ab2e7c46067081,0x9d91f0e59cc98ddc73eedb1d876a864e29e2e85fa83fc9798d58fa990d1de20a4e5f0965f78e,0x5d6ea69fe497d12c27cf1cf0d6d48e080ce2ae3175c1147f6aa0767dea03d81a73a81321a4),
(0x1f5f6d28b7e177425b19d171934cb0bb8bb639a0426f5,0x0,0x0),
(0x3228f129db65b53ca072d79b9cd61b92062f9a77954b2a6d8fa5964f2c3ab0197231,0x18eb607a859b62d41b40751a4f77c5899cfaf3f960f68e1d7f3780030085a3c1d793,0x179860c1e6348e6fc475bb8301ac9c0dcc4a860d7b9a0e91540358aa41328023f6fd),
(0xf11929e2502a498083bb9f52ab4b55d84deae67c533ae1d90d7a4ec477b49cf46f4ee1c4ecc1,0xe0ac099427c8fa0e88959c7575069ded172fcfcc03592fad6628e7f1b1b759514a17f10b2316,0x5981ffc0bb183fec26ede4005dd244a8802b816e40aa6a67b8f8496df8148fa017f31fae93f8),
(0xa920528984e89066f4d4641f1ad0f6da60652c4223c9b3,0x0,0x0),
(0x871dfd22d41925ad916f7f8de6682d7073e212f86cb5518c99aed0880ad,0x0,0x3ffccdc5aef9724be1afcc80f9d6e5a7215bfee9d7002131459a508da2c),
(0x24e9c157b3d19ebb1aeb65e8d42215de442383607eff4820634778b5c90115,0x0,0xb081be1209833722be1c7dede8ba26a1345ae3d69335d99caa28a0392e943),
(0x93aeef8dc7f8854a9883e9447668739807699b77cc16259e57b0175e3e1332ceebfb,0x0,0x6e437f44d4d6c19919a1e7017c5175aebe2e5a676ccde1ef70e2bf802eb7094fe2f),
(0xf127539ed32653f177f66221e4b512be5adb45ae9750807c6f4329a7923bc8b3f864ab093e81,0x5c7975712ab191bad1e5b04f491928e918dfbbec9b863872ec32e144cf019b645edf78bbfe60,0xb3d62236a9055bb041df99b443e5dac26ddbc66a511aa852ed506fd330c3f9e6aeedcde7f459),
(0x823f6f6618c9f449995c5cf21d39c3d48577881f5e361b,0x0,0x0),
(0x5bed809237d142b71e4d010cd84f0b93d45cfe4a3c4ae286361e0517f,0x0,0x1ae4da85ce699482cb1941231a7a9537d548867b3b731bf4ca668b473),
(0x4f22215358fa46b3fc3625212e2daeec6a7f169b2d74fbe33130b6be9102b51451bd,0x0,0x119cdf3a90c38215c19fd891bbdba8397705244722ea54806d89b6d809356b16fea2),
(0xf124fa96642626b9f45e9af7885c03c0b6edc2f7fc3ad5f5641298f7e4844e88c24066b25a41,0xa858b24d665f6f149949cedf3482732795bd0ff96b42dca3bdb77051f3ce2c14d74bc85e1bff,0xbea90ea2ca6236d8ee19a681e2b727106e54a84cf67b4d90fb182cebf764b80809d4e946a266),
(0x80da778fab32dc64c8904511a83a1a4cdd267e1ce73b23863,0x0,0x0),
(0xa2c3c85e921bfa65aef19b1cb22af6cd6b2655e18398efe21b7d9bc1abd54b,0x0,0x7053e19d91742748055de1bdcf970113aadcb01c94682f830c007902c0a29f),
(0xd5a0f6fc1fc4b8a5759d1b95a9d863f17dfbd52e7fd8a94ac35b81926bfdee9,0x0,0xa16a1590a4c7802aa4349a3dcf29f1957c52420d9da91658fc134b1cc316776),
(0x2ebb360726f3086431ba5e08bd2755dca67494a6be6424a77fc8c29d8a752e0fd,0x2ce4a5ca30e728a4d7246bcf9e280c21fe178ffd70b2848ba28582ae30fd76b7f,0x734975dd78bb48527d2093c91ae943caa5ca6c6d747ed8e42ef8bbbdafc3bfaf),
(0xf1295b681c31ae63acd63ec7445a5ed4b003715a556acf8e626eb657c2764e3934c96e44a381,0x0,0xaeb7a21b677ced1dcb45e87561d9e03338615d9e1eda17777e8a18cef266f73050fb4d8386d9),
(0x7b941928cb32ea3c2058167c0f2b6e3ef4c2a92ff65cb55,0x0,0x0),
(0x158d5826ddf147b57391ad93fe15c1b38d48fd847288bc367bbb00071,0x0,0x367b459cffe5fd250d60b122af5ed9cb5b018c8305a3f17cdf69525a),
(0x23f735ef900f8fb0bf5101284726cac875bc401b68a14fc6c2e847b0f0bc8565f7e403,0x0,0x191da465b13339b975a108a1168e5efcb41fde78f8b788e1fab6386c62635b8d708d21),
(0x6be5a1ceb02eaf123df30378d574605961445ec429fcdd98f61bd648a97707fb62915d,0x0,0x3c31214b36ee1c529c2c3da7d4a91cc58b1255b43f7c2a8f3c555c1d24bd0f47090c0c),
(0xf12d6c2b2c66bf0492196316126eb572fd1e1a99c28ca7b5332f8b0bbe8f02a3a848aaa50841,0xacbd14adbf71387386122358c9d833a4443b796f6398b654cb737608573741298606f3ce1740,0xd8de553b1e75f60d400f854e99d6ba75fcd6f6287ecf6e30a9196020c642750ba03dc1b1a671),
(0x108a527c0f3b0c0d9b8df46f1f077131f46ac777ba81e91ed,0x0,0x0),
(0x8ec7d6d640ec36d6855149dee84b15119cec5265357a74114d6a76d,0x0,0x47d22e5bb21a2a9e1bf5e27a05a02825188a59525b8befb5757c1c5),
(0x1d490679265e5a1a0eb544fb2717ba3d99259b15618781d60c8409a551c0c98264ea7d,0x0,0xdd8375af55f512eca80142b81fb1c00b59fcb5d3bdef95e9f8646eaa5bebe003b20b),
(0xf13168637414f50263be967a0057152eec5fd36380c6b4df69cff0d91bec754c92cd72de56c1,0x0,0x93cb05f56403eb5a92432c6fa8f2fe1ebed7cc464efaf443d069cd9d5fdbdb23bfc79aa364fd),
(0x6c91cce465018b49da350f0a31f0a88152f984359d4dd6dff,0x0,0x0),
(0x1d72815ef64895c6c85cfe3fd99f878f07c0d4ca31efa9e96a371d,0xb6395755ba70342773f250eb53021e946e0eaac963cd3b76469ae,0xe8dfe6718736f3e98f5300548070346b47a4c55b718bf271638c2),
(0x13624e81a435d8c2c8576651d5cf9e30df65f70165c2c103c48be95ce63b7,0x0,0x34a4bb018a5d2c2e6cac738ba3ae504a0ed0b9241d9459ba81453a4feb46),
(0xed588eca4cf329204858be06955efb195e6bf9a05f464279e1f11c4effd27037b1,0x0,0xd694e6fb1d3cb1ebe324ef09b83f09589828960dc4431f131a543fe97b4bb21f8a),
(0xf1382953b215ec51e851bb2b44792f8191a8e440371e7026e9d30cd1bebbf19615ac83b34c41,0x0,0x73fc4bb65d8df09947ae2308f037752bcd94c3782ada0904bb0e19e7bc284110307522cea386),
(0x201426a130367699345b0698e0bcd97b2c779c2d3a100781,0x0,0x0),
(0x2bf12a1352f5546d229139c89fb418ab99077d335035904a75c8170e2c6cd3bbb6dd,0x0,0x17f3833794943e18661765c57def5cda4f06f4009ea2995db4d380d60726eab2af44),
(0xf13d575655acccbc9390dcc510fa1cfc8fa3e38278454366cfdc061eb0d2af69bda8dcb2c881,0xbb9d80192ae12d562a7a97b2b289fb8cb70111f94bcb2b67493f36f8e3a3c127af42aecd8c1c,0xa48857985a7ef1f08f2dc998bbaf1ff119ac150083b1676005f8b373141f3ba5dd01b6995f9c),
(0x410c7cfe41d582411ea6937f9d2a83c647b3ad4448256655,0x0,0x0),
(0x319f588252a037a58cfc703573c86a7af327ae8886804a8ae9ce183f8cd9,0x0,0x102146eaf9a416b4120e773c8848098cf28b573d96d25b47f8ba0b20633c),
(0x10c936ccacf5cdd11c5764953a4e7288d6704295ea5c970a9aa7091460c02c1c2645,0x0,0x7f10398680637743271f0c6a0e1e8e709f508f6d889322082996e193d67479d2543),
(0xf13d309eb0f1e9af580e1c912f0d9a3d553c6e84183f08aa10adc67d4d9f13223c780f04a381,0xc5b45544cd1a4e2a2792f628933f19127f30663129d323f0f37482c4d120fa1f629fdfb43d50,0xf08e399bcec1ea31652eee38a9a6452e8d3692dbe48270d01c35930a6c14080806b40b792630),
(0x1e3d83d9062446fcfc2b2ba13cad48d433a57cda1af42f7837,0x0,0x0),
(0x4a6c231fceacd7e359d07df6d06d2eb75b769eb98cba6f416469c5d585f3,0x0,0x3a8d7a4dd26375988f6886507bcafa29a898f6ca0f2c0a804710a5bfb5e),
(0x16f75ed6d0c7569f28b756df2a51b170c23f8abd3e04aa64ea4e23576b5ead,0x0,0x70da504a20e0d062c03aa3c369a3fb66a3935e1b77fd352c2fcfb90b2f242),
(0x5ede676f853d5c6dc5958dc62af4a2e2d18a8ca8b7086a3b44c9239d9664211f5d,0x44d0aa38f3b998ae93164dcb0c555d731786406ef13eb2fce50a8cbeef0208fdec,0x8baccbafafbeb2f8dd771c263740c6dac8c0c5d013fc821a7035bbe669fac6081),
(0xf14b8f47deea5be3bedf8ddab97fd11c02ea49dcdc1a2c51348999988fa61c953862698ed741,0x851acdba9ca908043d5effa6b722219f68d5f2293ed7fa1ac4b4632d48f9ea013276679cee9c,0x70fb0dd14ac7c463fa717fe206f78448729d68b7f90b002cc9b7dc0b2aa9c0d2914853eabf0),
(0x7c3729f0295ebdb79b67cf97a223872c9fb1cd844db93cb8d,0x0,0x0),
(0x24d204758ba9a7d262fe307f7979b93ae217061c5abc15d5315e00fb1d22bba1,0x0,0x10df9fe24ebd2e7a553cbc5714475d0005e28abd5ff008e8b32bf4e517abb455),
(0x2da627eb42f08bc1c31ea75c6a383af6d3553b3d40751a9d6ef8164d8ee5292bcc89,0x29f4e74fdbc93f1ad11827568b8a9bafb9eda681627f203f2104c59ce08a5356f4b3,0x102048f95b72879e8868a26def71f296e6c1aa592b8c392781bd2b01c0f09eadc931),
(0xf14886dfeabfd02ba46e239a35eeeea1694980a80f4857faf7adb22821e79f54549bfd47ed41,0x2a735ab3242d2b7ec06ec76698ee6c9153a7856b65e03f4abaf22339aa3f2fc22a90cba77b7c,0xc0f61b0735268747330fdab837d45980afc482847a06875bc4dfa1dc65303a92e1be2ad0f67d),
(0x8a61556ada98cdb03a4d6acd0b738f166deb8082bdaf991,0x0,0x0),
(0xd30409206b82431a4dbf13b670936dd4f6e20560e2dec79d52b9bfaf70c44f97,0x0,0x8e5a64197e03cdee3b7f4095cf5adffeb45a4b13ef393684084ed160501491bc),
(0x535dd8c540859c3c116eef647ba2c59a4efb3ffc5461a7529a7f55a1def225f9e133004297,0x0,0x1aab028c31ac7afe3f551fb87267228ab3a62c9fb90466a90849bf903f6d2858b96e369cad),
(0xf14ea472f3c2bd39de761aedd9de25f7a69d3f32cf6382d7c6f7b5dd24aadd6d30816f7ae741,0x0,0x833c16c11f01d29b3569e182e3d86c569d1530a7973187cef4fc0c7c72a45986fd961470d8c6),
(0x56a6bb70601ddbc4ca8131acf6f60293eeb11851e08e5b85,0x0,0x0),
(0x3d59b4b6c83743734181b5f23addc4b8fdb3deadfe5503648715b71c1,0x21a9b047ff51ea36684d48e7b56df6c88923ad421f9723f4070959005,0x2a9856d438f100ee85ffdf025e70b8c73a5986d391260123f8d6ff066),
(0x16c81fab1fb9057bfc833aa042fbf950a3e8e61f018b79b13554b1528a63,0x0,0x5c1c5e29ca6747e5087cf2911d57aa01be2e46031ca1c8d384a791c42cb),
(0xf151c5ebaea6f8af7af335e47a6ad24d8e88df6b061210393c95f00ffb830f4d46b80e958041,0x736057bf37a116dbda55235fd3bf3edd6c149235e5ff296d2333ffe4ed1ca5dc9ea86651a53a,0xd9000eb5affd85a5274a6307eba7aa2dc244a8e29b7d6847dbfe6ea8f08e97215e46b639f487),
(0xa84cd2fbf4d3adccc2aabff7527ce6749b,0x0,0x0),
(0x432a2d32632089215deb82096ab7719639d01f08b145f3ac3051b,0x0,0x83bfe4dfdf1a496b64b83d4c4e2e69d7e7d6fc4b7832b6436355),
(0xa43853276f16029c3eb2f275550d33a740096b6b7d9229980a16582b81f215,0x0,0x602bf5b242e6cd7f3abdc966344667449d503983ca1066f7f1493bf64a36),
(0xf1608f9e04ca302423197f5dd711529cf737c6d4fe5d0c112444669b5babaf52392ca5e9c681,0xced33d6c241102184e1f3405169eeabe11b74c970d61130e81237dc160306382cc229fa08b4c,0x7daace58ab6fe21d074897fbf30c810b269a604290607d5f73d336cb60077d926c3fed87b186),
(0xcf9134753e28f37ced4c360b202823af25f106107e63302bc3,0x0,0x0),
(0x741c76b2b5800f5b16676580d10c6a1afe0a9508237b6509c8e73421cd2099,0x0,0x37b595188c886a401d7891a75698c8f30c4129a0482950b64aaffd0232eafc),
(0x26a68113a89a0760dcd4fad86273b350dda00b7ba1eddf99ca9b6581ec42b4af6117f8795,0x12f07459dfd4071c390880f086e68a5eafa622132292e5ea61a598b77f4c1700b00230f53,0x1b2928a2381a661b96738feb730fc84e0149a5707c6e8da259f7d38fd90a47ea2537cbb5),
(0xf1605699852fed942b1f158ed8d8101944134168c051662144f3d3f8e3eb8d5ce6e8bcba08c1,0x20269bcb91d80ac94f6f55a7278bbc8c0b3e5e0d9d8378c89bff5b642e290f19e047e54665c2,0xba7e04cde170ac04aa5b38a2ed4635728c779179a2d56aefadf6f8f800581428d1df93fc3565),
(0x44657d69ee16860b46abb1127c4c4072ea73477aa15,0x0,0x0),
(0x81b08e85c4cb8109cf6f14a4a326ae32163af5f9acc75a659c56eb763,0x0,0x11b8188c498bc2a8b6a3d565f5c804370338a58f03bd59b3fbbd79db7),
(0x2cfd07c8b3209df89acd85deb0ed4a99f148731b0995690f4076b7b162293bf05f364b,0x0,0x177454a7ef9ce721414b888023aef079b866aaea8bd126592d96c4fca6a4e786ebe1d6),
(0xf164882f68f543e6c13cc2ec501425f06b8716c538ed10379cc44af05ce74883c0f73e3d5c41,0x0,0xc4d76210f400c955e07accf4da29600d606e235fdcb3e7e45bfecef6a90546590d46b7dc2ab6),
(0x498172dfee183cf0de982c33911dc471a0011248f73d95d5,0x0,0x0),
(0xbc976f8b280f8fdabe1acce8104a5937c3e64e782e0db10aa6d,0x1e2291b560f887f7fff3d58b385aa6749fbdf87d0fa98c841c,0x58df03286b1c014d5cb27daeae50bdff7f91860b6f683dd020),
(0x24baf68f1e3baf6f4fbb25f2fc2697243467bac3a46b8f9327963a400469ce06dfeb1,0x51f2104f3b84d46d6db91d0d3f7fb40774fa59384fa139f8286378e8b5e774d975fe,0xa621237916f5e8abc94a53c6597cebe1b4688185df117dc3cbd4ff1728d147dd0538),
(0xf1688765e88c76dc36970d9e071431302de7404dc6354b1dd129b918b31937899fa14fe067c1,0xdc4586a1550eb1d973f1d85d59cfcde57edb2b5b6fce19928a5be7d510ed8d2ac130c41b72af,0x6ba4602a525b9ac16e01cd2e17de4bc34190ce0808a16624a4705091a5b2083478a9501a7895),
(0x2a5efffff83929f909224a0690ea6d0e4a951a5,0x0,0x0),
(0x13898e42960820f36a276df6a9cdc930a4f055210404395a49e53,0x0,0xbfe85d5709556001e957f78b6cb25746893ed43496420201dce9),
(0x2d401bc920551bb145e10aa3c8109b8bfc34c83ceb8d14fcc10c06a41,0x0,0x18cc04816d4eb437ff012c65b34f5bad1de9262c02562ad3ee87fc24f),
(0x6557468a5a2a3f4a0e277a9f3ccca6ede8f58a5c9b820b017636652b73b7b86797fc5,0x0,0x361697703a23930de66bf0bf1c0a35f40e85d7e748a469cea176244bedf0a9ddac816),
(0xf16c37a791c54063b066f6c4c5971ee1a1852594a37471273a207ee08d036000842c25bf8641,0x1f0f0e98b5c1e9a53814a06ff2c4112577e4d43f064650e67640e6aa9bd11ead7c7b559a5673,0xc150ecf6713f953f61d8bd924425d38279e078e28e42507501abd4d9c4b3cff6caadf6511dfc),
(0x1197a35890fc8c4d59942c5c8ce23aeb314cfd168f020f67577,0x0,0x0),
(0x424e7c18e185a92b6b1fad8ff2b6c17d521686b593724f69d7691b2b710e3,0x0,0x740990e60dce382494f9aeeb10c71a529a1c60cedabb89fc080911b64cbf),
(0xf1721b3b8983c7927a59faa52f9310afc2868c93ba9b19bb01273ce7e30ebd4476178257eac1,0x32a3ffdb3d845043e1100f7e1ad68c7590824350a7f731d0cb34d625f82a71c43242369788c3,0x1b288b568395daeef882252f1f5cede6d502ed22309f67747cfcb4d4327675484abc0e349b30),
(0x276a218ddb813cc9e0193395ab3f72b63c08c9d9d9db087d,0x0,0x0),
(0x9532b965a81054a8377fc589224a8f09c618571be465eb1fbebd,0x0,0x48b82b3fac5dff36fc6430f8e711c3e24ccea25190cfe87d4e07),
(0x32ead4855922a89e40831e27784075c9baa52e1035795f7f3290ab603fdd,0x7020bbe8bdedf6fe9075d84c28495197c5550728fb86bfae197e781ffd0,0x9ebe616635673e88568d642d224d2e0921bbbf09d999f075e57185be2ab),
(0xf184936e8f23baf64e5aeccfb30380c1c179f3f0e3cdb5f853d4e91620f1b866517a4711c701,0x3c01089c6f3bbf8414cf578403b476e22f75ff8adaf253ab0da0f4ccfe4322c60bc0c2621ede,0x5a54680d48922096cbbe1c45da1db19b4801dd5c523e0bdee9b9be0f7fef5477057218468b03),
(0x24784cc0730a7cfb2cbacdd68728dbf077fa8fac5c7f263f48f,0x0,0x0),
(0x102fbf009c746ba7796902dd200825ee6d8ec605f7b4732ad118add115,0x0,0xb462b647716d71809a100c74bed9efe5d27428fa33715af1e0c9b91d1),
(0x16511f914c19f71a5dd5fddc1f9c9b3fb7006e741221e5febc6be0289336a97fc7529f,0x0,0xf20ef759a01b53bfcb1666a763608d13fe1225fa73092d686ce217950dd1c040d7e65),
(0xf177e7526d1f391088cb0f89ce1a939251408ceb19123850483573506eb4f014549bfd47ed41,0x0,0x93158553a45e781b07491e041f10ad1d4c98dac392d03b85df0971fd8ade21664e99cf806635),
(0x401be2d05c3b82b4b3806df3fae9faada4c002546ae882537,0x0,0x0),
(0x1f06fe603b9a3aa4796c5866907b85b23669011d93d1d5ebca5d4a6cf52e1,0x8cba6ad849958e7dd28b3f4435e249c8b548445c67ad9795b87b074bdf4a,0x6b574a7df71d4302af726d14582d6d4e3cf1c189f5f4bc8ed0127a15ba0c),
(0x482d8aa85828eba3dbce06bde288a1f60c56919af95088013cc473017af267fb75ab,0x3bd484db29f0dbd03f20e1fa1bbf42b1400a6adb71b5685392713157474d72a860cf,0x32bc32e46b965ec6ec84aa3a6d1a7b1eb862294c2bb1e30acd615cc6863708147f7c),
(0xf17c176c5123b10e1a88bb970210cb624cdf6583719e1744cee8225c31fe8af879e5eb683dc1,0x0,0x7aa2ad4ec589abb2d8bd0445c9f472113e43387b476038f3408b4f7ead54a1e0ca37960959d0),
(0x1b38d94f9b99850885a6410edb5ebb6a57139f9de5bad9e61bb,0x0,0x0),
(0xff23e5ad5f465c1990ae95c62d5892568b3f00dd0ddd5362a9f7a9e30b2f44bceec29,0x91fffb4990586895de31c478c868d51f7b19042d7668a992b0105d1f72700d6cd6b7e,0xd519e0432147a65ae3194692ec051cdcc405f070dcbc8ee2e9b7b5a606c2f67532b55),
(0xf18bdfcd67ca182adafb6c7ecf8791808b513da1165d1817b2d16336b0dd140a75b840a802c1,0x992b5c0605ed499b673fc8ddc08f7164d20fe46258e44029b67fa67c62d84c55a2a59b883a14,0xa671787caa92079585a77f233ea91ab40b8773d27ec8be9947bdfde16592bd5663744ad8c0d4),
(0x46c8206e47112deb45919f1dcd9cb5a8307e62d4fec8bb843b,0x0,0x0),
(0x2c359d2980c93de333aaad16d8557ff4d75e2ddf49e3b908750a4d,0x0,0x2c10b88109676cb5e41fd133cbdc2e2ff8e2a0201adb00b839af8b),
(0x49240d1ef71bd6c9aa15f515823cb41255e06432d83f58934adadf9cda7a8b77,0x0,0x26317d0dd478be16a841e6f8ba48e45a71339cb8f86a914f6483ad4ae457ce55),
(0xf184376e97de8c93a3a3ced5749538781112939673f3c0b2b1f0f52a920b0f1a751456e39c41,0x0,0x2cc16c908c640999006966cb2d790df58d17fd74b11f7830f8d8a9007c756233e8a4ecf4f22a),
(0x71f5eb42bcc4b949e5755381b0c1e8eea6b50ed9ecd8f71dd1,0x0,0x0),
(0x1c114427fb5fba928eee9919c4422a32b36b75842f1136a03f1195983e0d,0x2cf5aa8785b270298ae2ae64b4b14b4fabfff2916d5659563d03a92dce6,0x3ee8977cd4ab39ba32fba36fbc38cda4474483b317217c186c93a7ec312),
(0x535daa92067a0105211914cb00862a85ac0199e3b794237d4263c83b1af9e4d27a25,0x205ba74aadc8397943eb3f5d50a0744e8afa7c365b9d7a981c4a018edc4e3746b974,0x4081ee29f92fe8727726a8ecee403e25f5aab9db08b310b772a87b9648039f08db61),
(0xf188c317ecbf1b3e187d45682ce093754c30066130295e89b84748b79c52b214f27fbe8b9ec1,0xcba3d3b6a0e7ada69334a24d17a6e99d4eada856a34f1eaa6c987242f806efabf392a069e644,0x8103a4f52a0af959d95b8ea7b089cfd0eb107fa26b4dbc45b51d07f1f950e5b7417bcc1609ea),
(0x21e74ca77efe060e669b4da7ffed346f15fa7a42c7bf7febf,0x0,0x0),
(0x1a2b903025804b63dd33c7d54e8ad1ef0a406e89612111d5d3d4c3ca59,0x0,0x15c198f4edddd96845e68606b0093e401b00387076ac31505015cea2c2),
(0x3727a4540088325f965adcaec3d13e368db65741b9b54df0878f5216eaa82f91952ead,0x0,0x2561a95be2f2b2c39a5345b3df4f6a2998d39b99c0c01f9c9efb7c64cdd7a8d0842415),
(0xf18bc1fc03bbc248d5aec4c2ed32f7b4efd4d8bb1caf3b39db88f56c8d68b159839c45e086c1,0xc0774ffec7b1064ad672e0779c86638cd0cedd3b8bd212e1338ab1cfc1362247074cb08c9a4c,0xcf3615c791b1da4d3ef6d5c56f1ac06620eace3861c8cbd8ded5f032fc2538d2186a0df0f0a9),
(0x90102a8ca37721c82f7c61451ac4b9a2c0020f718a1fcd5db,0x0,0x0),
(0x4b0d6ff5f86cc2fd18254bab8d38dccc701d40c46202f2b97e2fbc485,0x0,0x24d08eeb934b40a3a91af690ecf5a1fd2c16844862e5ff4510eea9ddb),
(0xf192b1573e6098bd4f3a4e495db46d2177439530f29b4960e99293eb9b7ab78faf56ce322b01,0x41c46f80adddf420a9e23f0638abab676e496a0bd7b4fbc0822eeb719ae55fe1a1892f00decb,0x1e16ea35c87c32e90d337f1420562116bc8c39ed27a726908f8b3aaaece72be19e3b79d0070e),
(0x82180d1ac9bae453de991e6bb9ac3f42c9b566fd3,0x0,0x0),
(0x424a3e9f695d31f5708583d50827e65dbd8c1b1a9aa50753fb3,0x0,0x8a78d91924425d605381e697c96b4770a52de5275dbe470d77),
(0x26e3db1a274cf96ed4ca018462a5ef09b6486e8ee06c3e5a363aaadb22d0745,0x14741cabd4b7a1d9b027c72f81c6695b16ab6fee45b378ea86bf142e25eeb56,0x2604a43a8ce6c97994ca9cb09260f139da1de7eb6a238942e476a4c329da587),
(0xf1967128d7253672fb7c54e3e39990387707a1dbb7da6a3f18c23b1f39690a8dbd395152b6c1,0xf0af6c6259c3c01b720b986fa56111a7da18cfa1c0568b54251d50a27172debb473d9d3f8b69,0x2a8a8e67c1b886e61e3d6babd089ae5fc8b490e8e7b88f6a2a039a7e95573cf42835691dcfb8),
(0x18ebd0f8c82f94b9dbc242d3902a1023fb86c68e0563f945d,0x0,0x0),
(0x1586e1cae550158965b4c34d143e3927202e429a7b322872ad00affbb1,0x0,0x11e849de3b543d0e904ef3eeaa384b34e8afab66386559bdc80e433405),
(0x78efbcf371cb148b875b8bf7a9b62a1ca00a5229961012ee266851356c32540aca54993,0x3feea8ebccf2aada5d57f22492359a0a307ad33d4728ea5d3d727bc15c52830aa616f50,0x7377f5aef7f2c5363454aaff9752bf1a802be8e07b76c6a522ca302eeebe69a3d51b52),
(0xf19adbe0ee75d89da68c8b3e2927499ddb56d67447e014dc616a0ba0d46114e294f023c30dc1,0x52f8643d00af4987d71fbdf8490dd57134ca5e4a0531e0245cb794ae1e1632567cd57d9c5a1b,0x8f42a211d2543c4e883b65254fc72441a81269751870e039dfff9861fe336434ad3c9e425adf),
(0x15e50a2b829de64fa2445c47e31a2d0f3c02c84e683c780a3,0x0,0x0),
(0xc0b0ba80ec87a3ead713a024a732c834a27b913ef21b7b44453,0x0,0x3746f2b1c779f309ca4ad4dafc4480416d03f57580de1bb1062),
(0x15cc722e461a117cb8f224eeab807fab6e51ec636dc8c2d706a57d25,0x0,0x546db0799001a123e939c39d137b219d69eb6d3182bdb34a657ed92),
(0x68acb35e6054763ddd2bd5acee7a0cb6d5bffe7732bdb9fcf5336da1f9ee1,0x0,0x1b75c27168180c759e9ed878e7569dc549344290da86bcc633743d9e76ea9),
(0xf19bcb73f7b874d831b115e1f4aea520870726d3f7f3928b9c42ed9fb752826916c7d373d801,0x199a7c2105bf990b3ea5e8a4653ae5a3ccf9c4d827a5c74237e54f9659287446ab75a70b323f,0xc1172c5456b53c87f61eafe195716900d609b6331f303dd753311c385fdfdf5f85758d4cc9e1),
(0x13c2b5da839e8d58282dab3ff1082558a2ffd7b14e8505,0x0,0x0),
(0xec832a7d3ead9a91fa4389987873c47112d89886bd917d2f26aa01cc7,0x0,0x24b3786711b080bc4d1ec1ef62f0875468f7fc0cd7ca0f54fe911a5cd),
(0x1162a96c98a0af7f534f240cc2c9ab603b62f571ef3024260ad652a6cf522f87489,0x0,0x45fcb9d8ad94b453285b854c60e555b15524085a881d4c80a6b63ccf67e99f6ac1),
(0xf1a1313dbb2f421596659d122ad6b2ac63e3371137a5b225bcc566367a0d0fd28d7855de1441,0x0,0x77ec3e92f5fb3cf603401debc719efd385a93d5f1dd5539e7767c3ed19d248f62d6f488845b8),
(0x1047bf3017f65169d2adac2b9039c76dabe0f4db3295e21,0x0,0x0),
(0x1317ce4c89d72f5cbb1776ea9a007894fd9d50ad794ccc0208cd89141,0x10eda1baf3d45b6a06953d33d088dc5b0c0bda42780fb2d5c47451935,0x1be2f1afc4311623480aee729efde7702917f8944a0ff64a496bedba),
(0x4b00a302445574057153383f0b1d37d8ef0f4026b26f1db0ee9028038f960f,0xea3c53bdfa7550fb4d72a387a525ff7b90a32bfc3e31be7c8acdae5f3669a,0x288a09abf94f4b9c15ec54075cd2e5ca30a3437769d9ec26a9d0fc97a6f41a),
(0xf1a39198268bd72673af60bcfde970c626c8a70beec0fb175f08675c8b24a4ca9a6a45ab9481,0xea5390d496410de69c98706a87f8d1d1c0a905e00e853e7e01e49043721cc257be72986b141a,0x878b43e8bcad3a269030fbceeda4d9d4b644f44abdd47cf934679bb21bd56a5d08fa873840da),
(0x105865f87fac6db1ee3bf70baac138b4d3df,0x0,0x0),
(0x5d34c395d55848da1eb0bcfa60d62806022972c3b8e45f3b1bcd3fd4f9,0x0,0xd7d08e990c7bd25713ae025b92a7d26cad711d194d78d5f9edca26ff4),
(0x655c48cbd08cde8181594b12cca323d88401764e8aa756a72db2464443be46244d75,0x0,0x42ef0f1fbcb619bd5fd195f13a86ab301427108e61840ef62655da14cb2fd69a17f2),
(0xf1ab51499c542fd97a0a41254eac918eedfa7a7007ac6264947b57da4e78b3baa6bacf957ac1,0x0,0xaede3685a861809fe763b20552d3672e093455e752409d4abc42632d9edbee6de6b32423b110),
(0x151ae7c29685e753ea6d3b4582993362511ae0acbba4ca68719,0x0,0x0),
(0xdbd33b35f242302716a4ce4863b41f0e0db9f5a42759ba7472d6d8ad,0x3d66f1790ed23112d4925f71d81b053b547ef93c53b2655229d3436c,0x84457965c33f4ee4875f529d1249103055378317b17f6a00b89ce6aa),
(0xf1b25e1298eb0e22ad156ea764a0930ef06a46ef7dc830b3057de5557783ac8f5980db830dc1,0x2032c74f8e17b9e6cccae6eebce37d2d48fe79b9da81af964bc6152d25d6fa5c73d52cb88039,0xa98f018426e96de5081107185461086035d78212dfba70130438431c3c7643dcee4703d5140d),
(0x146890f8e34689f375c0ab46b738033337aac947240f2f1,0x0,0x0),
(0xbffa03d2ab663f10c5f001faff02dc5bb28618c06ab652d815a135b,0x0,0xba3f928a63e31b719315fd827939492e109eb1597502abe3babd674),
(0x82f14128c4d7eb12108b22904f5702c909952e6b7221183ce40d92b77bc62bde1,0x0,0x70945cb52ba280bf99ce077cedf6efb9a74294e88980c6373624b7f0bddd486a8),
(0xf1b505f62da5d57e3e9ebd7ec1696a5a697c093b33f073f6e85c3a1d5bb7b2f4b5b7d8e25e41,0x6dccf99d7495d6f6ab0f4c0896272f02b1e48deaeab801c67651fb133c4b3fa8f28ed27c763b,0x2325749cd914e2b6e0fd028eeec94ebdf07e5ebadc20c6a4ee78cf8c6fb09b446c26a983aef),
(0x82676a9976de04f925ba80cd5cd4f3d4475d64d1827f7e7dc1,0x0,0x0),
(0x9362e886626863e8e903385ed5909d03113c08bbbc702a0ca9911f8071,0x0,0x5ddbc70aaab6ff5a31e99cf819c9289fd5d04cb476e124080f4864ccb5),
(0xa69b078fad5f78cc25286741bfcca608283a3db0189655695e0eb1545c22ec51a9,0x6e07d2fa190007d891b439988786f1d2f304f5b5c1dd379e8f72329ad1fcba8cee,0x9e5888d7743ce1d4c26f1b081717d37dca2ea7b05f369c6f93b50d5ee1124b0792),
(0xf1b7914ceec1ad2cda6bd0f673a5b6f09c97c91e17f06d52b67eb0d84c867eac0a6d27331841,0x1dcf606ec714825f1f46668b95b94a3088c009e944c940a00534a1852a58278dfe12da61ca2,0x877b021b25f5a45a31461759ffa535778afcb9740cd4efeb2c6bf032a5c81e8a8e0f8414692a),
(0x374097744b5e502eba7f36fab59f89c5588fb8af63b5591,0x0,0x0),
(0x4eb6f3c6cc150e65b454dd606192747399c38fa306136e934a5deef5f7b7821,0x0,0x3fa59f3c2bd4c2448f629ec88ed8e3600567ffe89b7f4fe5923107bd0fa6bf1),
(0xf1bba8685fd0e08f766fc20c9ccb25a61622d98171870167bac96a9dfb8bdb9e784c1f7b9541,0xa6da0aee27ea4dba5a954f39778b4c106209b0f8e6fad61e041d2073781676dd41b85836505,0x9545e415c9767d99702947475ea4685eacc171f564300f7bc9319756babe311aea4a8f0dd4e9),
(0x2c20b2e6ba37642c8607c0384ed4b13dd080aa2a1777abdfdd,0x0,0x0),
(0xfe0917688600bfa2335436700394b65e5998c641ed8d47c9e899e4263d6140e453,0x0,0xe768e71fcac274e62691a1944619a60e1fd0684b81dcaf2b8cbc5110c201398990),
(0x1d50f6968ceed81d6ce268e43f39ca67b55b93a71a26415d11619324e7bf6980f9a695,0x0,0xb7b6fb6fb38f2ce72b848515e374f39d58367c7c2e9b850d5799e39b0365853cddb02),
(0xf1c509b999854dbeb92d6f5e7a60adbac1b0f4b49aef8499620a6120a1febe569c4ddc71ec81,0xe4ec5aabf3f69c6a2997489dda827be7a3424fc617ee50842d6bd1858384845d2aff5bf8232,0xe1ddba29ea25ccff28a158529e572761885b65ac9bba726409d6f010d97337ca5cfc890a2603),
(0x27b0c6775c15c758cb9b129f523823ebc4a77eca11c987e9,0x0,0x0),
(0x4a8a060f5fc58be81e957e07b1ec6a6ffdd6f9d50c776510d05c7651,0x2e455b997ef878baf3e5992b5bfd672a497b5692ecbfd570a84e6478,0x365e0cf056a833ff63bb00fe89a7b61167a00c80038cb3d0f74da3d5),
(0x9871e804d14e73f1e90c9c909cd20d5832b0c2d9d9ebce44d4b54a998f9,0x0,0x5a368f081a5c0a93183f8e7debff50e65197552e67d4fabafe4a2237b2f),
(0xf1c6eeb1828f66a08dc554dcd09431cc8a86d22478e6900c4b81c3aaef03c422118f4b548cc1,0x3a4cfebed5a223cd60172cf11836bbc3ddfb2be6f76002e6cb4b6e9899b891f0b1bb98ce59dd,0x193eda3b041ecb18e3411e86e67de51c9d2ea6276218ea9bff60a588a9d2973c167d7bfc46e3),
(0x819176969880d62218a3f0b2fecfc864995171bd41,0x0,0x0),
(0x11360a5b6429654d5a4057fb180d7186135c14a3ade2f920dd922c19,0x0,0xfd4249234f8c7216721b54b97f621e52d5e0d18d231a1dca58b5257),
(0x16d606c633f121bdfaaa2af89fdb3d16ddf81a7a3b7d428ce2b814346862743209,0x0,0x1547ffdb1fa730dcd543176f2933ae2a69446a6f1102ee65c904fe283b9eece084),
(0xf1c9db2a6cb5a9a05eaec8dbbe2e1fd7f339e79305d7fb77a60aa5ff1fbbc3003ca4f7b94941,0x2188f19f8935ef79175dc9d18b061c4d7533533274866ea5351006329440c9e2c6a6958b1b6e,0x866fa7a3d45bcb0025a105ab1ec05318f44ac1a228247282b5e2331d4ff2ca101947f01be276),
(0x290f8609bda2365d4f870ceb233e75d9b6d62e03f2cb556091b,0x0,0x0),
(0xaa845cf1b146b462e0fa233be08be5e58781b9f4b0c313763db54309359f6eb5,0x499c02def54d2aba859f4b4f8ab34a014c0474ea5ace3fb16877c366f3c3ad6b,0x133a365394c25f73ac73304145c18be53a261526c693f6811cc4f05b271e699b),
(0xf6734e55523830b6e92986ec8a8a3245c63022949a64c53d24d7ddd5f4d2b5751d,0xdbb16dd265657486b19645f190ea86525efccc7cee0421b2e5e045f645f6f545cd,0xa8171790c48facf711333a49e0d7e829169cf18653768457c8aee05e8a85e42c22),
(0xf1cc36b77f16d14c64c1c309b9cbf674fcbc87c29ee4b02192bb078cfa0b143b4be46517e941,0x2e8dbc086d923d580d9526ab0565a411a18038002835eaf3afc95383a1de3fc5906d3ec27680,0x800eecbcef821830e5a1c5d96e7946fb15c81d848c9f63617514861cd2c352f4222e1cb38c93),
(0x5f36e056101c2e647b2d58f382747e58fae575b64b19af1915,0x0,0x0),
(0x3eb402a762081778e4aba8df0c514be50e6a3163b5cf9f390821b2d47,0x1020449125703797918cd7faaf1e3d7efaba83e28292f041c73d8af87,0x36f473c7212b12a08b03b4ef0cadef698d304909eaf30ac6a54919fcd),
(0x233c919101448473a29ff61c5eeb43815d8151f445de6a5c4f7c4d4d5ee83a45,0x0,0xf601a079cd01b1580c8ff06233653be0c1fc9d66392c96cd15d0290b2776cc8),
(0xf1d2eae8cc0ef4d07b380ecbb2afc19c35608ad64c36696976734487feca443e408f1b2fdd01,0xb1795aa3e9df0bb1e0d12e970dc667984c00c38034aa9f3b190fa2c20a4303b169630bd53972,0x2f46d1b36c906c0325b243b1c4b2ce42ac569f25b501e31739364d39a3656071ad5ba52e4439),
(0x26eb9266c046b4b77d0b1d533a340eeaf02b2b28847063,0x0,0x0),
(0x66918e59bb37ded3c79da06d99e88067d569d030e35de19dc597,0x0,0x35e3a401f042049859ad6cbcdd7d17aa1eb60a98a769931644ad),
(0x72a19a8935230f82f44393421fff66df88414cf462cbe35ccd85f373feeb2443,0x0,0x4afa36b6069572c83f70f3846947403a19b8bf50541d749eb0868f112f0eb689),
(0x587e738dc62e65fc87539ed17f35a9c9b6e42d5e0bc4b1d2533553c1edd7d7ff104f,0x0,0x28b848670543be3eccddbb6260c4b0dd17644ffe49045f9484fdc538b7ad138437e5),
(0xf1dffa9ccf78bd74d7af1a59ca44761936b9f38e714386f43c45126a7a021df79d4208391ac1,0x0,0x164045744affbc04ace8edea817504c7f540e89881fe2c2f51dc3b79f6011b9d31cee726f252),
(0x174ab48a318e4632b033b8272873043853fcea55ea890b9c41,0x0,0x0),
(0x562fd1c2489200c85072f115c6c083575f986a22723dd5b7dfef3647,0x2270e592167962d20dfad3ff82b410e3aa0e6cc938591731afcad33e,0x1501073be17d3317ebf81c1c29ac88c87aa8a56414d3888c3d145a0c),
(0x145e4d126a26812f570329f9a57880d011574e80b5950bfec57c419839b,0x66c213cdb17fb6947811139fee4fa461ef43a65ffb41083161031dce47,0xe4193a620d9a341358beca40d6c88ac9a46007e190f83c53ed4e2de7bf),
(0x77aa6b3b2e5b82ac238019c1a58c60df85199a21c6e50040b6d9ed3d10ae330d2f,0x5398d4a3d8a9af6de7d7496405b9a79f9ef8ef3d0691e8195dcb9be20f36138133,0x1e4d8522af9e4501b6fe7253ec03448f7318935dd74a06102fcf9099e3fb07296f),
(0xf1dcdf866f44d825ac363dcb078d5944cb44f6c7ed0b230f8e73f2c48921271b59e244394c01,0x61defb2a3c95a0e701b683cc1cbf08780af047b8945d64016728cfb84e2aa7ee479c7b3704c2,0x24358cec21d0603a331d3af1c1f8dbf55454d8b2b14eb7f0bc1c27550de5902f17d1028b2252),
(0xc5cc2a52fe26eb7a829e5905f86fddf23f67f2322f37d5af,0x0,0x0),
(0x12748f1f745b5875c2e1ba20ed3da52beb08a740c687cbd3447903f7,0x1e3f07805afe27338af28b58a079e30f8dad586d9b9e847a296036,0x5bb73d02e428d12851be900297a8cd78223014fd7c921a4f0f932b),
(0x3de801bc631522d105a1267f10ae9eafeb068810682508d2b5b14c6c356e7fd71,0x0,0x18dd91d8833b87f64806d6dfea4fc76203e04518f12dfc8891370ca48c1ddeb32),
(0xf1e044c937532c7da5db295c1b369cf0fe9390cc0c8658d7c455d3ded86a5a94c427bf84a381,0x722627f014220ec4436dbbe64edbfc68d997b3cf1cacee8b5b5c662ebc7d88c0aa3453bfecc1,0x85c49bc2ccbaa4af4a3bdc04b34639c30142cda70bddc2cfbfb4e45fcb7879f60fb06a5daf82),
(0x354a6e774d79254d4836c4af15cbb440f541cd1446fe4251ad,0x0,0x0),
(0x31a53bc6143309cf01228e9cfb770a4a4df0ee806f0dcc985d25d602415,0x0,0xd7c6057ead76c23d68c1ca7329a071305c31145675fc10f6052aa67d2b),
(0x634a778c2866139e02451d39f6ee15ad778e30f45a1db32f9c5a1f214a83,0x62850e69d820acb61e13530abac414950454175c2dab028c9aa0cd40177d,0x5dc1c459864f48cd1d676a98777657e30b6cc569c93d71f20c8ae09bd57b),
(0xf1e2ecee7847c53f6192f629e1af034980051b38455315cf08685f487186794c0290a58a94c1,0xd9d7f3f98e3c7d71f6d856ae6297bdbbad3093bb107171fc822f99c8fddc47c3ea5bb7a66e77,0x774e7f118e933689eb707d923314136eee26dbf0b3dad64897befc9029eb50d8e0e3accf654f),
(0x3a1fcb1f34cfb8ff7b8ad2f1ef6cd94226a84d93136493b9,0x0,0x0),
(0x18c6ca175889e1f130f77b141f40086544b712006f8b53b61614e3d1957d,0x0,0xd580f69870639bb7d4b432b7dd354cc9f1f40f922e29b549371f572f57f),
(0xf1eb569e10ce02124ce325a6a85a8d6eb941f729396e886ac466bea6ff3c0b1e4f7f4d541a81,0x0,0x81138f2d93442f87941893dcde6a06340362f04678c355b8ac36c3f23f267c3d97ba1dcff997),
(0x19e61ab09810b74e26ee1ce36142fc38f2e51fc9de9a68053,0x0,0x0),
(0x5f52eae4a97766db0a874825a2cac883750a7e4764b0172d7096a22a843,0x0,0x18e69432882d73975820fcac254589709e9df13111846668a0ea92f52aa),
(0x190b73575655fc896416cd6484616d35cfb54e89c63296830a3cf72946397b8dc07c743,0x167fbecd540e527880d761df93fbfa894106addc5a5583cb40b7a278459099a026dee7e,0x1a61ba3eb61db5a828f89545cb7b8bb28c814649612a4dd41fac86d8a18a781183bf43),
(0xf1eeb58cc61cc5efd7e9684d16ef5f77a14cb43e94da8e328cf58ff117f8f605546225fff301,0xb2c58b8bdadf46281f27bfda1184dda52af94c65e73bedb5f1ad5a66dffda42d416ea7df5351,0x25484502260da87aaecf54c41d3e8fc70e33f27a2ffead86618e7baf1a323652aef3fcd61c52),
(0x130975c2fa17d86a799ab9586cefa6e67f842330fa8f2bc899,0x0,0x0),
(0xd7a69b3dc5dfcbe3526e2b9543ec4db9c8a8904ee6e0ac36c12f9ad,0x659ec97e174c7cf1772481ea3bf9fa273b841f81528ba24333ba6be,0xcdcaad9c179d047f4d0bcd3ef50cf2f61c813f2a87b0a8544bedd86),
(0xe18acdde0cae82caa68ec493fc5e07445b4c6dc66eff37139c8ed2539e67a4dd3db1,0x2b4bcbc0b52e6e35847491ec5f77c6d0019a10173aa8378bc3e6beb11d3f998ab8a5,0xac89c33499324e7c0336bef718861398349766b10621619160219c108158eedc7791),
(0xf1f4ea2ce2c5b1f5c2460229348579739cd1b14bee9586c8de9b3626e3fd9bbe4b9a00edf0c1,0x4d7e1549fa86d345dad46bad5a93aad09ba5e08e38afc0f1226675136abf3a233bb66378ed03,0xbea68a82560d0a050e829294496fdca9baf6e185f9f7f47c27323f9aa0317f27a6f4a8b711a7),
(0x28f079fc037ef3a66330df44dc176d50118e506eac62f8c2dd,0x0,0x0),
(0x3df9100f402362f6cb46c51f420f54e19b28dd3a7fa5557a12c70240cb59,0x3df3d463f80629396e57c0d6cfb2d7373e765ae1c65fe62c728f67d54624,0x564bce832342c7d69b48d295635a6f1c00c54a04b960cd126720aaf9b57),
(0xf03112a55b0f7e00d395597dd3f46b948008a9d919cdec1fec08c31b0954993fb987,0x0,0x1aa92f0bca4942b541306544f3f8d5603c51e33e6b361afa263b9ccd607212dbd838),
(0xf20992317bddc9f0667e7a050cff877cea5b3baf6b1189af62f3f04a3be2e597f5db621699c1,0xb7b64091fba5f454ef3132c0d80374c38e747d06b5e35413973898eb6d2632b6292d70bc391e,0xe492414df7dc8754fc28a54f7986b3b6f080e57785cb05c5b8ed9659461b4d02ed958f050a3f),
(0x5318e1996b8186d0be8df7ef272bac3698778a40af2b89f,0x0,0x0),
(0x88dfe23db59117f0628c6bb1cc87fe84c1c28d232652661654aa1ef731c9e8d9,0x0,0x2f068eaef2b1e5fcf7afe48a9a77ab4dc1525f0e326644f0729c4131814cc9b5),
(0xf1fab452f64e0f0c0cbd0d8180ecd44ad138326705e651d44635e6f8442d0be657582e81bac1,0xaccfbe027589d813984c74337eee8736759a2a9e12b2a21acb2a3a23ffc3798cb4140467ff30,0x2d465400dd0462499a7638e93535b5d89e38bf95be3bb5f5bef9a75e079d820c68ca3ffc3d1b),
(0x8e6d6970bcb540ebe80b99b56b01d5085a4d2e96b39,0x0,0x0),
(0x81155579942fc79bd0f55c4a74fd39073939ce93988caf8bdf3,0x0,0x45e1aff1191f2118d23c95473e4e025d0dbcf89fa30ae1b8274),
(0x4e71bd7c4c1e33b3a36aeea7a2216bbf0fdc42ce1320a5eb8f6a16d33d,0x0,0x490eb413da154535bd5642656ae2bdee1a77f90d4af76e1a4ec27eb7be),
(0xf201ab7244e62bffb795de17b7ffe125b3051f19d8ce31b318b17c50f922c9fa7d6f31731001,0x8fc33e255e9777c566e5d53a72a249f31fdeb37b4600d42d0bea87ce52174ee5b639ad2495d7,0x7a1aa8dff42e94aaa7e873f7360de0142da12c34b144c576b24e1821571cb8c24afd71d9fb88),
(0x579d4029b55f3110f0051d90da66a6d4f85bbae102ce425a3,0x0,0x0),
(0x572d8b981ac683591d32a5102af6223814fe541dbe2533a414c6dcdbf1,0x288d873ae293eb2deb4c9b9bfa69cdd0e64f8f0da9a640c1cac01fe227,0xde195845d46391604e54bc7fff035b6f5ea4da3feb9b7a6a1587ab381),
(0xaa8ec80321bf063ac9c4ff07b6607054809d707f2f2319a6c35f110b928d8b25d11,0x0,0x9eeeb8764aba0463ab9157a5f3e0ae80b6e968ca7206529105033a102bd4393f613),
(0xf2028dfbf8ee27ac668bee099175c878c3494e630fd8368ba0e7a83125723cd162174703ec41,0x1682d2a6b3694e80ea3ebd6881930461999891f9b3e3918f6c071db871de5c7af8c8d37ebac8,0xb1d3fab25be97510a6d0efcc1b0c13d8ac09e9b01099a7371a76a6b03a37940d59307e9fda69)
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
private def e0 : PLift (validTo 18) := more beginTable 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e1 : PLift (validTo 35) := more e0 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e2 : PLift (validTo 51) := more e1 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e3 : PLift (validTo 69) := more e2 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e4 : PLift (validTo 86) := more e3 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e5 : PLift (validTo 102) := more e4 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e6 : PLift (validTo 118) := more e5 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e7 : PLift (validTo 134) := more e6 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e8 : PLift (validTo 152) := more e7 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e9 : PLift (validTo 169) := more e8 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e10 : PLift (validTo 186) := more e9 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e11 : PLift (validTo 203) := more e10 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e12 : PLift (validTo 220) := more e11 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e13 : PLift (validTo 237) := more e12 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e14 : PLift (validTo 254) := more e13 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e15 : PLift (validTo 271) := more e14 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e16 : PLift (validTo 288) := more e15 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e17 : PLift (validTo 305) := more e16 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e18 : PLift (validTo 322) := more e17 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e19 : PLift (validTo 339) := more e18 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e20 : PLift (validTo 356) := more e19 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e21 : PLift (validTo 372) := more e20 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e22 : PLift (validTo 389) := more e21 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e23 : PLift (validTo 406) := more e22 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e24 : PLift (validTo 423) := more e23 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e25 : PLift (validTo 440) := more e24 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e26 : PLift (validTo 458) := more e25 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e27 : PLift (validTo 475) := more e26 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e28 : PLift (validTo 492) := more e27 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e29 : PLift (validTo 510) := more e28 18 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e30 : PLift (validTo 527) := more e29 17 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e31 : PLift (validTo 532) := more e30 5 ⟨by decide +kernel⟩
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
private def relevant (n : Nat) : Prop := Odd n ∧ ¬ (2*n+1).Prime

private def skip (n _t : Nat) : Bool :=
  n%2 != 1 || smallOK (2*n+1)

private lemma skip_sound {n t : Nat} (h : skip n t = true) : ¬ relevant n := by
  rintro ⟨ho,hp⟩
  have he : n%2 = 1 := Nat.odd_iff.mp ho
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
  ⟨join u.down (fun _ hl hh => scan_sound e31.down v.down hl hh)⟩

private def init500000 : PLift (Valid 500000 500000) := ⟨fun _ h h' => by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w0 : PLift (Valid 500000 500025) := extend init500000 25
  0x8c09364d8eae0fb4464b22e2888a3862086410265ddf85b80ba20a182c108a08255bc5bd7f00bc4c5505883863081608841009603a200010c10249321cd911240d1061082156fa36d4fb10a283762ba26c69e38620864b825a0fb55c4251feb0a183e102c10aae282d0c4108a860f04220604301300000800080008a141024536ebcd7c73a982863081608551b2461082115667e435d17d260c20582150ce4c9a218e3d185e303e102c10ca0c1188f5886aa50fb207290208740c07605aa00010810214cd36962d8050c4106a6c6c5bb63970954122b346532c7a30a182c110be1261ec892ca101247a30b1050c6102c112a0d9630841088180cc00fc0002102049a360ab8d7923a28c21042a2c104b22e17a23885c6f5f1dd1e9b2245b11a0224db17b1e80838f4046650c20582290401480ea00004304096a6ddf6451da70a4c9a2a52856c9104328e389461431042a0902fcad71bd7344452c4108a5571ed81ab4b05a183c10c81808403200002103060d2b103ac2e3281f084108b6613df68656502e10821562705112579c20a4c178c0f0432ca45afe1e21d6d4f1c31840b043206019011400008e0810306e8ddc561d46ba40f041a3c104b1c816640a638d1050c160874125f98ea8944ce12471a2082155ec0abd9131461082196232c44902c41431841f043a0601100af0000860c303755cf2b0d6d94040490b8211610820d16b7088ab895205e303d0c410aaf184c514307821922d002060ba3e28a18821106a25f72da1e240c210422a183c10a818024018800021030608283560304fb8306f45407820d6722690a3be78e1882156b3d5f7b8335668df20410a8504d3e2f5069fe70820d6104c1068f041a5c104b8630816084408006009c000100010001 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w1 : PLift (Valid 500000 500045) := extend w0 20
  0x10810206e8d23fbae219c7111450c1608543308f91eb6241dfa60b84208452a93be3984508e22b0a182c10ca4a4892382c108b5fe68da38946184208640813a017800012c1820683ece100a60ac607c21042ab8a2228e182c10abe8cc1eb244f1c6a305c10c820a09ec9ad5441c91620a182c10ab38e208354305820d431f3c50c6103c10c8182540374000228366802625c0229b47d81dcad657184208541a248d01a6408638ec60b821504c68472b2388e2860b0422818ab5070c6105c10e82022c032c000218304b67d1aa27f9501d8c308160854129a98f584049158c0fc30582150494f4f5605c92c7c505c205821547250f9923a6483e1082216cbcd184208440c106018200010818246e5a03ce962ba48fb204b903a28e182c110a228c21042215f4e608f9307451a20b1070c260875b3f3ec7bc29a07484aada909238f461a20c20582290303d801d800043040c28704dacd3aa26f6682e102c108a7248b104108a5184106a6283c106b1b4c144260c20582150ec2b56aa3c0a8a637648a182e108219518874c7451a206e10821d03039800d80004a0a081037b76a56d09dfee6b8ac61a203c10a8b1144106b74cc1c318420855769dd5717ea60bc6162082190a317df2809c923a28a184c10aa6284e103c108b28e3441620c207821d03035807380004704146ab9742e0e01c2774470c50c6103c10caf648e8a3441840f043281f9a0b840b042215098d6e09c43081608351a68a43824c18994386286308411281818c0050000218b06aa0ba9892ca1124088a17042ad59deaa2144c1a20a18c20b821d0609fc72bc3bc2cd95d41041a7c104a0c81620e183c10c810174040800021821e0dd4c6022df196cb27b43972850c61082195f900b840f042208127d9b7584bada02083584208352f689d710422e5ae78e238d1016860b84208740c0aa00da ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w2 : PLift (Valid 500000 500067) := extend w1 22
  0x86099a47d20b00d9efe2b8e219a23bdc9e3b1874517146108225060d16bba420ab382e0835f146108211592f25514c713c7128c0b1142e0884081e6037600010830353daa9085145217b2450c3e08542ba83354149943d184108a2566d5854dc5551d994308410eb37a5595c134961ac2b18160854101d200c800013c1030608f8244cdda6d0cc99a0b8420845d8c0bc31431840f043209115cf0ff00b320160835041aa213066a50bc618420865d5cb1b4707a18c210432815305cf2c4451042ad1016860b84208540c1c201c600011c10504834ed561a928b547c510422c4267fda1b067531ac705b23882196102c1068351305115b24611c4a30e18a182e108221601a70f3922860b8413043a060d90095000086088870c09fcaf4443573c5414d1d14410aa3e4c1431840b042a820fd21a0cb1b471841b0432d69dc78ef8820d671c5c5184208555f9d531a0660f461c3184208740c1a2007800010850265450a82e071a620248d461620e182c10eac405c209821104c175e9e162159e6098a30816085413619aa63023385880b84208557195445c6980b0432080c700300000861c111571d6925d104f680aae58c5206104c10c8246faa602f0ade85eb8bf2050c410ab4c8104229894a2248e2863081e0865c767d5461082110405e811100004206394e7cf17524611c4a30a183e107c10ea32bd4861ff3c50c610821916c66791b2388082a8ec2588e3888a0f431840f044298f70aa26e482e1082190305a80468000400040004304ac5f7504b250ce38d105883081608741355314862650b8a2628c210432cd32ed5a12f3e6a0b05678ab39a3d1cc158c38630841168202ac00e000023020a09a7869ac34fcc15e94386308410ca0c818420845210a80c205821116d6d4a13ba278f6889d7aa22de482d0c410cac67ddc27884349184208640c1460294 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w3 : PLift (Valid 500000 500097) := extend w2 30
  0x10828769934f6d0dab3070c50c61082195d80121ef09a8d5aa3d43cd412f4b119942c8e20884328683541b2c544471c70c50c260865431840b042a0414300740000800080008000800086088830e95b6e4d704f1c6882084548c0b8420845404280abece1620a183e103c10eb4872e25c13c33469491ca4094611146102c112ba27095866a50e18c2104320613b006000008e0813d9a0c61f08ec61041a8b5dcbb222643484c51431043209bd721b05c4250cc1a202c108abb54287be286178417043208131018e000080008000961410f5d0255518d247c5111470c260865c12602c106ac8e2f186105c10a820aa79367eba30836083528c3860b04223562d67d71b4734471c4108bf240a63fa48a18c20782210309480928000420408124e1f9ec8a1ac5218240b101708160865a524711c4451a202c10ca1015a62228e183d0c410c8772d6c6b0f8a0fc3104228b6f12b8e18c2104320811f00d00000800080008a1c10206e597298c52044507e18a18c21043a9dd64632f82c106b860f840b04222d0c6103c1088361ff33ca7108c104b5f7e88ac611146102c10e81845c063c0002000200023020409030a2d6472e50c21042299e2f817051198ab08a686aa3081608641216b106bf08fe382f0c50c1608553c71d14160855954b07a183e102c10a810444021c000228304a8b054ed894acfb60168620845853452c0aadce2b8a182e108219168a24d614c225a19e0b840f04228017bfc6c22e282e102c10c818424059c00021860e0dffc82a09b78698a6383c108a6fe948531c50c410aa7ff9e35184451431840b043a181232cfdf6853903081608453951447179825187451c305a1882217451a20a18c21043a041030072000084085824df5fb86f0ca182aa3ba538610821541b2c588208441a585d541344d531df247630c2104329c3e4eb8b0920b042aecd278ebe9a308160854101f2003e ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w4 : PLift (Valid 500000 500121) := extend w3 24
  0x10858314bf40911ba30b8d525c1c305c20982150a91ba97605512c7a30d461c3184208745c2104220d9a7ea4316a9e13041ae18c20782155a72c6102c10881863406c00002102041906cb4d71314688286308410cae28a182c108837fd658b6f0a18c210422b9258bf20410a950483f2f9604a32c4190308160855247d98db1a203e103c10ab7033816863081608641030600b40001000100012c28704199e1668c2c429843a6386286308410cb68e0b041a928d298b74a1ca40c1205880b4310442d1041068a639ecf5c6883860b8413042ad1070c6104c10c8185ec02cc00021030a0c18a4658a033009e2ca4c1314610821906916e20da1c809c3084108b860b8420855e8c13041ab399b49704451a20b106102c10ea279295841c9178c308410cb860f840b04220817101180000841c1820c0813779f4858fc511c30582114104b08160835363c6a08b204108a5e960b8420845431041a081adca68c8e58964a171461082195172c6880b04220951d175715124671c70c410a8f840b042a0616900a000008e1c32bd669d0601431041a9194b88ba35184c51c310432081bc9a74878073c70e270c21042a2c104a7145d41f724634918e409e382e104c11281058c07a400020002000238204973eaab2364e28898a308410aace48820d42f59e70c03798cb0dbe2cd403ac8f42ca561ac711146103c11281856c02c00002183068964368ba38248b238a18c2104321da3feb45b158c3081e08454ba9c308410a836a55d11654b10e942b1850c160865f91daa0824a18a40e8a3084110820544030c0002000200027020ac2c6ca5a10d2416628d106103c10ca85e63584facd1c9241608541830486dbcd61806e80e18c21042ac751ad6131450c260855842083585cb1a8c3081e08640c2920268 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w5 : PLift (Valid 500000 500141) := extend w4 20
  0x861c7a643864ee82d883862860f042aa7cce171470c410a870c8f54e196a60e238f8a38628620875d3cb1c305c21042a143a3add6a883658e18a184e1082196154d1840f0422c21042a061e300910000962c1b4319e398b38611c168617042afb69db42f8d19228620854382631260f57c66491c471840b042aedbe78c207821175e670badce05a188219030ed80c60000460a0da0639b5b1bc20f546b1751158c308410c8206098fe8aab43b1fd486102c108a38e0b842084516402f0c160845c70b446d1c5883863084110b28e2861384208540c3a601f80001081306b46ae3d123484ae508e382c10abb5fea63fc39e2c0e689ab9a30b963ec812a402e102c11482072400b400021020a15160b85edf193a6092923441c305c21043a86123aa2fb3384108b0841068c65b23359151acf143184208550fcba2b42dcef4850c17081608740c382019e00010c127d4b0d816de60bce58bf92358e35187c51c305c20582290687efd21265cf12471d141e0854120407556874511146102c10aa860b042a061b9005e000084082a7a230a5c1771d4ac0ecc7e982ca30c20982196201ca829184108850c194679a571dfccf15da60e18a1882197a30b1050c410aa08245820d030d8800a800045040c1abf3c09e188610820d4442a03d34c1a4260a3d305d52c50c1e08843b5b28b06e8c8aa1aa3d184a30c20782194106b490d48491c6103c10a82069c065c000210b04081a154b7fee8e3e58c2104228dd9a989ca678a182c10ab477818ff08cd4a1e240c210432f29304a198386208556e8cf1247111416860b84208740c33e030e0001085820ec7b9eeb8c6922c41430782155a900b84208443aeb92f58530865511144108a78e208459bb89ff3846cfd3c4c5184208641032a00e4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w6 : PLift (Valid 500000 500165) := extend w5 24
  0x8a182826308e90a2b6d21a20b1050c610821d467ead519c710422de278879805a5fa03081608543a4c1c3586852c5883082e08550640b238e8a20864144620212000108107040c3adb3724ee888305214305821144509820d520eeeb095da788d59a3b1850c160875332478900b8413042aefd278ca38b10160855333da4391250184208540c45201a800011c10342519c8cc0329da541dc4280d4607821579263b5c59903f8e308410c825e846bfb83cb28651c70c160855112db3a5f1840f042a04223005f000084082ac6156d813da5d316cf344564d1d141708160875979b376470c410885605df83dd1574e8ddb14c71114410ab3248c238e183e10821d0310d80668000422ea2cf99b705dbcd11d2be80e404e178c2c4143104420dcce22d6f0091425eb234405b101608542a9ca501374e80c205821116860f84208640c42600c400010c1820e09d8192cdb10239c28620845285b87ee0e1882114221bfb02614c1f1461082196ec9175245c516205c10cb7e53a76852c907a18c2104320620b00c900008000800084181860a0d94f5531cdcb05e8a2c40782156883081e0845431041a155578974f8458820835de40b8a3862861f043a894b401705630c20582155868c551620c205821504100801680004206088bc48b487e9983f128491c6102c10ca1f69a6d7850c160845f041c5714c709c21042afe33ddda17a940b84208540c3f2000c000100010001085855291dc9b8373f387c51a20b10610821d543194c4c64a03ed4c1d1444505b104110b4fac37b63edb3816863081608640c3e2003a0001081870490eed141c23f19a62dc1041ac207820d04154f97baae0eda58b104108b0841068b84208441baedb0ac8ef86a98c210422a20ca5617f24688308160874083d600f4 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w7 : PLift (Valid 500000 500185) := extend w6 20
  0x20002000210304155d84f1cb9431c814e40821504b1fa698e23888a0bc31842086547a602e10821553903084108825fa5690e3207a30d1050c1608652ee4a430a48a6382c10c810a0c010000022820409e348f52e0e8a2860b842085558ecd544c51114688286208751240e238a18c21043228103068e19a39e4886387c108a40561166012e40b8a308410c8b04128638c210422a57306103c10a8189ec000c000210b0409f836976474507c20582114451041a92bd0eb8917a1504fe4d1fa9423648821d16807ec4f0621881c15476308211752502e102c10a8189cc00b000021031a4538fa8ac379574870c6103c10aaa24888a308160854136959e2d6962692862902860b0432ca38c21042a0c285452b3c5a3983148059e38f8a20865a20820d5e30a460b82114c51840b042a0626b0024000084386b9da205819ecfeac2c410422081a2e0e7e978588286170422820964c4d1431840f04320810249e7dd5133e8a40b041ad104106b084106b1481d144c51840b043a0826100a50000842c1060aedf3f31d8078900fc3104228293b561c3184208554bcc2d974407daeb028db381608551c19c3081e0845ea5aa6c03e1082110412b80520000460615b6fee6c08a92358e3082608556f08a43b09622a485c10a831609f8942332843c9178c2c410432820974902b1826084512a9445572c4c514307821d041268071000047040d125ee05b109d3446e98214cc1d8c0f04329996ccbbe21840b04220812281f8ac8e2658bc610422c8e58bd4a0582115480d11841b042a0424701be0000c6081361ba2ac8c44319b22860b04220d923f043df05c21041ae7920b840b042add8e079705c4983b928471c16863081e08841047a0072 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w8 : PLift (Valid 500000 500207) := extend w7 22
  0x841c10506bd046796f88504e1d9942228c210432940678f992208441b8c41486274d09820d552dda83094c148c3a28b8a0bc30582255e6cd14305821150c6102c108818b6400d4000230b06d5dcafbde1953ed319c70782115dfa095c55e0290d7ca1c31840f043a192531531dde609e38c21042a8bdc5046f83f0c1708410c820b3c07a000020002000228b061828204c7410ab888a9a28620845ff8bea0d106102c10aaaacbfb684106a8613041a8638c210422aafc95068d270e8a28620865986cd0fd846a30c205821503163804700004b0a829c4d6189cb4454efa02a528491c17081608746a8210f10be38c538431c16c407c20982196dd47cd91bc4b1c31431841f0442042c1018e00008a141834fcf1d51b4acf09820d610820d0691d8a97d621c318420845bec0a4248e262882190a09b3a4e5715b244e9034416202d0c410ea321554194705c20982154106820adc0558000210304081034bb15117024f128c286308410cb860b041a82097958a031a489460582150481726a37055650820d04a6509760671c70c61082154f1c260855c279de5b1840b0422062af009600008a0c1b1ef78ac88d61521359426648c21043299d01455805e9fda82228c21043219a311ab5b13cbb447a30a183e102c10cbd186102c10a820a940248000210b4ab20f16c45720b5c5bdcd1672463902628c20782210615921f8b6e0fe38b1070c410aac418420844132bbee581d146880b04228799a304809c21043a0829b0084000084146b4e12342be37e4c6a88408a222282d0c410ca082428304a993054b982e2888a28630816087578c2860b0422b106105c108b38177b3f8849798308410c818a4c00dc0002105040d332ba435185c505e18a182c10caa1284106a8d39e2fe488211060d1f4db16e097207451a204c10ab4405c2104220d6e4a1ac2e149e3f8e2c41c31431842088584208541051203a0 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w9 : PLift (Valid 500000 500231) := extend w8 24
  0x1143070e9af4a232b287dc916724410ab4405a188211040d2373444f59835e485c108ba282e10821104b858f852f8d6a9a20835bc419dfbc286308410eaba48d10588308410c818ca400740002d0b160d978ca6e5f1cf49786e0de46521c3184208659bc9c39a48da38821526c71940711c5230e18a18c207821d6b337a82863081e08656e943081608440c64205da00011810a480f2a82d696308260845719438c810422081b595b9ec8b1070c1e0845c31840b0422b378b35b8047bc02e6f0b67a78c98ce18e40a184e1082290218d808600004a0a4d2329e8d5f1a20c207821176fcda826a4c18423042a091c857544190388e238e2628c205821d557cd14e40e18c205821d041888029000042045d82260aca58ef207f1c610821954bca011c0349a68ec605b101608641b9d3375686529f4c531c5c51114610821d67bca02a8963081608640c61200fa00010818204c99b83605c333c4106a5e963081608441a1150fae3a28b8a26288c10a835ede70a461714688178420864782114c2983da960f4305c205821903180803b8000420414102069c32a222328591c1e860f042ae2f307630a188215610820d611c6103c108b38e2e282d0c1f081608641a61624ef308a0c4d3bba2c407821168b4b6ad0e18a18c21043a062f9004e000086302b17d9e30399e3ca4c1ac71620821945c270874a1c305a187e10821d5a75c15912524688286308410e818bc405fc000200020002000200023030eba60b5067650b101786208551b3cf1bef3441c9078215048109a3f4cc1c4705d1058828620874124410d418471f144451840b0432aa65d21e8c3863081608840c5d201b60001341032e3c1a0990a58156e9c23248d46078215610820d4a0a2d02f0a188211708f4d5142395318420855a202c106bc1d017686c3fca83082608540c5c20226 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w10 : PLift (Valid 500000 500249) := extend w9 18
  0x420e08128478a63699634648c6922862086550c8a42e288211410486440e14c43b7d4c5afb3c7a30e18c21043a0d5ce5446bb2c491c17861b042ac1201708410c820db4019c000228504452190b5712a40ac605a1882154451a20c20582156b4983081e08449b13bfe7ae8c5e5a22859613842085410573517aa5d140943081e0845714688308410ab860b840b043206365014f00008409fb6e4ddb18f9c405b115468082110acc046411621c307820d26e500d21ae82a420835912470c1f08410e818d7404dc000270d0e081a44d385fb2c77900b43184208658420835620e1882116b736136c636572ed0c1739504b25082190431e3942f1816b18588286308410ea6005486102c108ae282e108215021ab80a100004306142a1644506e892b3070c4108bf74b983be26648c238c210432c0db5937050c6108215512e35519a83d318212809d6582e10821d031a7801d800045060c3a494027686525088a3441620e18821d7092c50c610821576c8a825611906c35450c610821904295bf5bac39248ac61c31840f043295bd404106a38e3441841304320634700bd000084081b832aa62c0cc14307c21042aa9085c1ba274c1f2c882110419552d8a5df16202f0c3e08455b968098a208458e2c1ac33e69e308410c818cfc01f8000210504e2c7a06b80573982860b0422a2b244b220325019c71840f043208528b316ab63d18688386286308410ea2c813146102c10ab5e2f54120a60da389461043a04339027e00009a081b923f9d813684d31842084541dcf14305c21042a0828a5e23809b82628a182c108ab184106a676ca6386208441a325016c883206d1c74514305c21043aad92386286208740c66200ba ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w11 : PLift (Valid 500000 500271) := extend w10 22
  0x8a4c2ab6b8b103884b1e85baf0f5ca148c2e28e18821d4cf2cd5c5c9b4a8354d501582602e10821d6106c106818eec04d40002182048998011fc224b284106be62b2a8ceba3aa2c6345415860a4343738471c70c1f081608a52c01406fc43860f0422063b3016900008415ad7232c0b6f9d213f1e802e102c10a8506cc17d216f9344a30e183c10aa1f96208341b1cb9a6358e308e2c40982154d81fa831a48e52016863081608940c756037e0001142860409a8d6f5446c914305c21042a99fe0d61041abb19a0fc309821179da58d905c2104223972bad3646990386208456599c36996308e0b8413043a043a5008400008e081020aca72789f76788b4a10422e18820d49650a18821163b90b5a61159b89547a30b8a2c405821d0ed1405c6d88320170816084576c4ea0bd923083608640c73a00e40001281020c9b2ce1442608eca05e182e102c10ca0c81840b042283923b1870c160854121ff5c86e88088e98820d7dee37817c7c5ba025f2817082608740c72a01ec00013099104441857fd270ec611143f08410a8b4305c210422fd3a78a7207451620a18c20b822140cc94c50c41088570af657b82a926883e102c108abc4c1c31840f0432c207820d5e30a461620e183c10c810e3c050c00021830a9cb15215e660e2658db92208543af9b688a4c278c20b82114b9e15b00f8420855094cf128c286308410c818e1c00500002000200023821e9ca37a77056eaa022282f0c6103c10cbfb36b55c11144108910e29bfb9c2db268d1ca17145880b842087520942862084550943a28a1882155a900b8417042a0637f004d000096081071a1c8a27215d812a4b19471a20c2104329689a3081608451b2417082608441076a4cd1252472903860b8420865cdcb1114160844bc20782115880f842084580df4ac286308410ab081608340c6ee01e6 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w12 : PLift (Valid 500000 500293) := extend w11 22
  0x433a088827ba2dab0a89234405821150c17082e0845aec642c0a2474056c914b2476302c10e8254465114ffcf1d8c208451144108a5899e2232846c914c714307821d03202808c00004000400042040838606099287b75bc2628820d1e08245c205820d651c6103c1088b6202e102c108a49b06a8ab59a25481e8c2f1850c1608841b5eaa06b60bc305820d4604d18994218e3b186108221031fe80b880004b0a82de9eb22104c17b2417a285e10821906d2960aa310df487c51842085570d257b7477f414c7839827248ef2017081e0894087ee031600010838204c2c136b7042053c16228c21042aabbb6d33807092c5c51c31431043a1d6530a9644d63a02228a18821561082110ac1247505c6502e104c108b863081608540c7de00a000011c10204b5658cf4a19471d146882860b043ae3206d1c671c70c50c6102c110a806a8883d9a0b042215b129adeac43860b840f0422b0b097b704b898368e286208740c7ce01c000010c285040c123e5ccae2d9e68b104108b860f041af8a2860b04228365404a32c449020855cc50067b0083a0e972f88824e1042ac486a20f6206c108820f74041c0002102040c10304e34d4054250904a17145880b0432b8a2c405e18a18c21043ad10160834b820949ba70c52074505821504e94119b235184c51840b042ab5fa78c2382f4510432e8a286308410a820f4c08a800021077c6cc0e3c0325d385630e188215049a086bb22cbd9e2e28b10160855070ae3f6c43e57967a708a9a05cda1840b043a063cb001d0000800080008c0c12806efb6308a1b2677ef8a34a16202c10a8f04121540ff75715b247a3082114ad7e00ee11159e8dfbc2c99635181686208840c7860198 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w13 : PLift (Valid 500000 500301) := extend w12 8
  0x21060a093262f4ee0f3923d1850c410aa48e2c41840b042ad101686308410a8704a7273eb8dddba20b041ad461a202d0c1f0816086412ac520eff08d461431840b042adf20711c1708410e81908c0104000228216b45342b88333044900ba20a1882195f0270d989a34405821504095e76a42f9962c8e25181608546b1df0936850c2f081e0845041a2e103c10881906c0520000230a0c0810555a64cad0f1a678820d5e4a511af260c205821547c98248e3862860b0432082adf93b5685e72c4106b58e2228e182d0c610821d6fb2c688308410cb863081608445a18c21042204415005200008408139081d35f08df0678b1016860b840b0432143a3f0c4f2e83f0c50c4108a08245212668ad93062f2c6103c10aa78e218e3860f430582217b2b4eb0d105883081608640c81a0640 ⟨by decide +kernel⟩

end SixteenthPowerCheck

theorem OMA.solution : OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu he hp
  obtain ⟨x,hx,hb,hc,hs⟩ :=
    SixteenthPowerCheck.w13.down n (by omega) (by omega) ⟨he,hp⟩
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
