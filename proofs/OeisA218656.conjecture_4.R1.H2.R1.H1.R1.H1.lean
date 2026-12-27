import OMAReductions.R_OeisA218656_conjecture_4_R1_H2_R1_H1_R1
-- Credit: @ddanila
-- Adapted from @Kay0k1, proofs/OeisA231577.conjecture.R1.H1.R1.H2.lean (35495da33836).
-- Uses the interval split by @walterreade. Original license and credits below.
-- Replaced the data, certificate format and range proof on Dec 27 2026.
-- Every qualifying n has a coprime decomposition of 2*n+1 whose sixteenth
-- powers add to a prime. This excludes every prime divisor up to its square
-- root, irrespective of the residue condition in the target.
-- Low 16 bits encode twice x or an odd tag for a certified skip. A positive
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
(0xa24ad685b1acfd5977aadc94f1fc7117489672e9707a6c1,0x0,0x0),
(0x4438cf8f714144fbc4e2cdfb8876a772cf116c5e0cdeade8647,0x0,0x6c5d003851d242e16c2c0689e6c5a050b09dfc94fb31f13e1a),
(0x172283e2d497f234a0b42979dc3237446f4ea41c1d0df825382785,0x0,0x64a9c73f01b74abac63aed4fc2c8607f797b7647d824ce7cfa17),
(0x4c84147d6b5bd49e5e03a5ce6d4da8ac12fd4889ffe4fd688183fa52ac247,0x14f9fc2256e581be0a651860c3d18f38fe529a29fecb85e6dc898b96bfd0f,0xfe80ae06682a3050bb28b6670874f709bcc1a81d3ad52b60f6c2d21a88e2),
(0x9393fb663cdde7b0128f4a786a4d36a99a4c4216abe3839753c30c3bc31e7bf9620f,0x16053a51651027ffd9d11b4e87e1e5179a63abb1c6e6c76aaf574b818c8643925b80,0x22d713b7e37545937256d358756eb4a46d51878fd7b3ecdf5b17bb2f39fba5f26e5c),
(0x2cb4cb1f379e44e8918f52523c4bc5f81ed222d48146492fe434387338f27dbc058ff96d,0x19e4ef71db6db99e38e2fc08075cc56c7a8b7de9c6c898d1da723a7a525e131dec05e55e,0x143a910df13a535d5af2c70ac5e3ff69d6bdbf15f56ed55a6cecf593db78e6a5750cc30e),
(0x8f331a9ffe26f4b8f23f13af6922b61ec2b9262b102dfbc718c2b85e2b084ebdb10dcfc5d1,0x7ef3928c1f8d71666c253a6c2118df0117023fcedff2e85f325d45a0d22014d7feba6a1ddc,0x4d8afec49bee61fff742c03145edd13a4e3199bcc83a3e9039c1c58cb4c0a5630c8cee5b51),
(0x1960013ecbcc2d2b69c5175ffc344b9f9167490265ce0daf38c406633c7d3c8d74e70500b30e65,0x0,0x1269328d6d60b2709b2e7d8b4901dc0418774ff17e5e4c1091f0e12c9dff3a15b5ad61c80b1c3c),
(0x77d665e1907741520683cb644e12f92495b0c7cd8c9fa0edc16d90f5fd61c8e3d2865610fa3a4181,0x0,0x2e1a3217ad9bd4c60a0ac5278b9c92f1191e72bc203aa6bc3377db3707f4c90badbd5b3c2994e93e),
(0x1fb900d8ef964a984339ac782917f2a9e5ab16b09cca655f79,0x0,0x0),
(0x476041e81b1227d69741c40e60ae47cc1efdb6d2f99f4bd4e37,0x1bcd03d3a7438472d44d31b456d3e0e80f563038ca85a03fe23,0x1fc05522395561f1685e12c18349721b26b6ae07fada2beecc2),
(0x178dab9f023aca9902032613d95af79b6cefdfb460d94ada60c97ce15,0xf9c8635fd36b16b726d83b604eaca4836fb67b27f06f4ac744511854,0x7e791b6fd6010e915806fa246442879ddc31c4c857a48150e382b068),
(0x24e9428d13759358523f31d2961bf63d35fbd31cd6b9983f3e3b512b9ec83f38cdd,0x220faf8aee4adf6e0e942a8a38dadb70d3cc7bbfa28b66fe1503e950758e0341234,0x1252c509f17e8ec6b759b937829429d32587ef524c931e9e5ce2c6150f620e9b511),
(0x88d4b3b4f922db3668e443b1a675a7d0e93bf6bf2b596c6c4f169b83bc32a321d6bf1,0x0,0x778aec6ab99b9bc535e13cf638636f991169abcbafd3bbeefad502f549ef098748797),
(0x3e9e0e89166ee27f433a4db68124219f0b6c0f6588170c863909cc5a386dec498fcdc7d85,0x0,0x2a8e942cfa803fec6a0a759d8c4591ac02bc490bf8d023398d58070b57620d4fbd9b11b9c),
(0xd0a4a66ec7bf78b20b0144f11c4d6406f10f0c0833f56edaf111a6da89659b3269503ae891b,0xc521366942092ac50ce31c52bd5111febfd3e07a5b8af3082a9e6386bf63fb2b30bc66933f,0x389a15675f43bc798aa9ee921d8d7899e5fd48276a77142d5864b7531f25a93b08c960462f4),
(0x77ce8b919cb2f24e3c51ba967340706ffc6ba3ea1418889a150b48ab56301e26fd1d9c970aeab081,0x4d04fea2df5fe470318aa2e1189b567b69eb485e767ea5dcfcc52cfc06d730689ec6b4f9db43697b,0x72e9fad4f0e5725a2a3078ce5e36cce1c818568883f5b1ec956bbd381a467b1f264af716f168f71a),
(0x114588999c8d8b6d4eb6ddbde8de879fdcc2669e35d14131,0x0,0x0),
(0x3002390df6fd277a0275a4fd4d3478a4d8662f8c1c0d5eb119615d8d,0x0,0x102768db88af28149d21bf2a5e6b3e6e322cffd74ad294ca01bb3201),
(0x5103c04790cb329de426866b7248d3662d17c4d665418dbe6f20d3731,0x0,0x361a3d652bc0bafb11dcb2dff445359aa8d3e5b5e8183a28ecd665c69),
(0x14d3c6de65e93cf33737276e7f51587b703385c2aba7ded7332a8e463ad9,0x0,0x157653b7bc1cc553759e6f3bd5ba541ed8250d7fa488b06bba8efc49108),
(0xb7dd97a35baf0e132372e81b7bfa213c51dff24e9cc56e6a2b739f8097fc2d,0xb02719bee9f5a5b9a8671021fb6c0f273d6ade6b3fd5b58ca2209a33b1dba7,0x962f2b6af78fd555e1f89baf860c9ab5656bd5c252ca50f757e9e092c55e3f),
(0x3bde1c46cb18c42e5f6c44b9d23a216ce08e8331e94da51ccdcafe1d10ed45eca6bb1,0x2326f8869e2a94d80564f63dec4d02d9f28dc03ca892e5e951597f4639fa932e8468c,0x2b87a1caa7d2d9a65570c896bea9e4d0c06b1f1da35cde4e41d770903493ea93301eb),
(0xfba18ed98da41892e91310dd079c547d9fdee07ac5c0dc32e7b850111cb4cb0d00ce9bb,0x9d0eb5845587690bf54f2cbaf3ae02ad18192b7c3b2d526326be0fce75c7c6e4cf9975d,0x5634c7f0ce642fd9fdaf4a7d2f1d34a1e0ebb7406de9e92ecc8a85ef294d9d2e2ff851a),
(0x3ee863b663690624ba44c43741e7151f67f8a54735e7d6d039a89f073f73a2edd11311cf,0x0,0x1839cac52b76000a78d028db0f5bde825fca25a6220df689d3b1090cf84a7c014744999f),
(0xc1646a89b39bdde2e8a16735df9965ef8ca1788cf48ec5691f1b773749ebec1b78f0b7796d,0x0,0x5e49816c828468b744736f26162b164bffabca86194333f0637a30c401718ceb96f59297c4),
(0x77d4ece92a26fa4e29cbf11cc78f1b5ebc43d12602ca94860f3ae4d05bb8a4f8ae2ef5d786f03501,0x77b0de9db4b446daadc3de668055e858dbfccf566d3481dba432e35a6cb237d6c53d17fc2e27ddb9,0x566c3c6a322b809ed640bbfcfbf5677caf96ac7cf457a3c98093621461d18f49aa5baa470e256f96),
(0x238fc3eccaa92641a3ddf59d3b2dab5e45f10e65e1a59991eb,0x0,0x0),
(0x13e01ee4fa20d6a142f50e66b0e5c34715ca4756563d9412306dfd2eb5,0x19f676a2cc5e93dd45199b3fb578f8fab8d7ec7830a0dacd0e9177588,0xda76d3b29bc36665e6ebfbb3c1f1740f32e6040befffa728533879862),
(0x66c5fb083ee01b0a7b0fd29020d10679f3efc5791a068b37cd66a7af703720d,0x0,0x2671c83b1cd2a2ad2f05ed004018e346d12028fc50e1b5cb8ea88aeb0f12245),
(0x14e036fdacc5857e20ff36c546aa7550e9de2221771d3e10a9d24dce473e912ff,0x0,0xc6ff8cded136f775550d98d00ed4d7d91f70947fbfff54b8013982994db0f4a4),
(0x12a98e16fc5292a9e0a1692b811f98b913dce7d5612c44cd573eb23811257a60d31a3b,0x0,0xfe886ef0095e54db399e58f2adb135ccee4ec2f7491bba1357817b96cacd682f728a8),
(0x77ec7e78ccf0a34a36e64328151e0377bf5f776bc2aaedd1663828b486415fce195122bf40410001,0x238c7cdfb01453ab65a658dc3ea78a277ec508cbc6c3d9c3181a09f14164866754e180abe7271ceb,0x54258d9c21cb68f8388c642a1080ee529507064930b2ba674e923b8cc37246d3ac57448bf5666999),
(0x40f08bad9ee7567ce588b5318aafc48f2dcd618de40c7c827,0x0,0x0),
(0x43fbd239c25a2e8ac04b1dafe019264ba6dc0914c3b91dba0ff,0x0,0x282856521f63f2e4a89719d684f196ad9ec237e8b65a309fe5),
(0x17f2847beff5e7656ffe169a567423b8af29f2f0150fc3bf2e52606a3a5,0x0,0x4c67219d9922af99c13eb8e6bf1c888fb17303b17320ce530348d346b0),
(0x3482b72cecdb1799ad9a01df6392753812b1bfd5daefe89e37e1a1727d22feba9,0x0,0x1649190c00f0f3bd7892af658f7703aaced0a7b3c3e09bf83d330a37343bf1161),
(0x4c8274e4751b3962e9f164ba7c1464cab5c502668a8e2f24d879ad825ff167ee065,0x0,0x4419ea0c6c1af2a862cadf41bdd117932888747e35baf7420abc42eeb20a8ab280c),
(0x4abc015020ce1e303021044907cb510473f7da58b156585e80de48ff8602ad9cea30915c4bf,0x0,0x107106a786ac39e149759fc251c4b4bc7315ab419fa8356e209ec276d5ce9f964a4eaf9378f),
(0x7e1d4237375bd2f15137b73b3d2718b783b241693f643420c5e8b9b7d4a8051861dd74c16a23,0x0,0x293cebb8e09bc8bb3ba7ef911eac8a7f62b48955fc30642b51b014459ef7ca6b18a5e64a58dc),
(0x77fabdda9fbe6f726c104d656f718dd7b65e39914eb61ba1253c7e32e073d51b0d840cf4786c8f41,0x5b34ea9fb4af954e0762c76b765300a0229b9e1efc1f1c313711ede84cbbf7e145392b7ec3d43149,0x63998cf4618878a33c6814059bc8b30fb1162b08004f208bdcb6dd83cc2562c49d956d2945d61ffb),
(0x15165878c6c39560963c4f2913b4fe2c85c935295ec414d15d5,0x0,0x0),
(0xc06be74e15b8b3115ae65256d57a27865cf667b0cc15d4c59d1d,0x8f56c09209d7ace282c5d5187a418616980148862b011fa24fdf,0x2a344bb436dbe7ca3d1bbb3251a3f908a2e91341d49be1007152),
(0x1698abd99b6d008739bcac0b52727e84638e53bbdb7c5f65ec4cd0b,0x0,0x135f2084c1ec9b7f2643731fbd71c61c354b659bb9fc67b32675d5e),
(0x12fd05c311c592366242dda3d8a5a1735952f0bc5820baee8808ad0ff027,0x0,0x1a0bcb3675105323d49f4b9f64bc5b8007ad8ce529970340bbb73d923b5),
(0x2b38a7fe8d52bb1803d77d293360ba278cd48952094ffe0fc47793b84b0304e71,0x0,0xd2cf95388fe482f53642f529969437d6eab7f0f0ceac74bb4138b8b00869247b),
(0x705f29255c459bd58bdcfcb46247f77c5baa1770434d85ebc5338e9b3eac335e96515,0x34fef20e0626d7d709aa7490bfcb4275c39cb1d62b76c7e36244408d2be50786b1ed3,0x4572ee3608668ad43307234ec7b503bce5b956260d81680ad8f352d93197284c6a5de),
(0x86a6baea71560cad272f73d32e2aae8f6f939c8b2aaea2176c04dd4844b2fcefff3ea3f04fa9b,0x0,0x1daff0a02339dca24f109414704f98900d7d55cd041e9c0ed23d719a143dba7eac97cfe7d6f65),
(0x77ec7e78ccf0a34a36e64328151e0377bf5f776bc2aaedd1663828b4fd01a9b2317d647b1ad3ab41,0x0,0x764417f7b325d1699d8c4db39f531d206fca7da3bef478add821da5d33e92629383407baf555d881),
(0x328e86c1ed4cdacf57340425fcd8a51523aa632e2843a62a2f1,0x0,0x0),
(0x53bc0f3131074a67686e26deeb0ffeaf0679f551c01078f4ab735,0x26478ac6b3d303d210b48ff287a907811688ca7079cccfb3d4771,0x13c91ec88203c848b4cc368e09058a68d4620061bce47d34c7ef4),
(0x49a73082b048b24110d05644b7a5c05e57dce9e616afe21bd7813c197f,0x0,0x454bb7f56cfb6f0031b9a6a4152f296dac387a8bbae661d4b6f1af0298),
(0xcb128b4538eb5c389b2c2175d4659c5ea1c5356a1573466de77fcd521d2abf7,0x0,0x213f170d8f261403b04469c7410e558479818ed72aec7f0418938049b67ee75),
(0x156e0cf612234f9f1614efcc45a1afb8b8742ed5a9c3e0511d5246e141cea6db2d268d5,0x0,0xac808a67b653f25e4fe495c4c2e933a1cb585305b38fdfef491062e68491d1f8f87ea6),
(0xacc7487ff23cb1f2a208cd5ef16798c14f2870b7ead6e732ae04ccdce68e66f74472812b9,0x0,0x9ecc083d4f9d0efb3f496b96e6d30d9516965452921d35d62da93176138c2879f6d69db2e),
(0x78125663333b0e9fb1dbbf56a339fdfed04d7c5878419881af2cbed9ef6583f2f9c9720bd0cdc841,0x21d1b7f4f31e63e7f2fd4e79ceeb330a52dacd70bbf7daadf29b6fbf271050c20ec25641d1595158,0x3e94a459ee2bc416aa760a32706bc4d6d5e448add672f6f1411e84a5de9c156d4583adc239ae9efc),
(0x7a5c9871d3f618fd1ac358bfbbe471c9731e3df06bdbcd,0x0,0x0),
(0xfac0b169a1c72e10ec408a26b3898832df84354107b63f4d3d5,0x227f71b5f528284dd207c32153a348847bc0f7f102224855ffe,0x9d702b4c6f9b716c4e3964d33b6d0a1e1072f911de6328b097),
(0x1d82e7a13f933212ebde04825809e8158b209af260de4bcd54838cb,0x717a07bcad48033cf9d232ec96869e232a0ce626c6dd402ebea421,0x5569a981fd02cdd0d955ed2de627a2a1970ca7c7ffd05f6a602187),
(0xb6ecf9612ee193d1e8a51c532f54d96bdf2d65253b08c48bd2dd3a54a9,0x0,0x68f673867355fa7e874927c0ad5c68f7c4d30d5b950668fae2d9041da3),
(0x1061f84e841124861e0d0541c8740f318962bf9bd4544d214a3f28c9aaab9455d094e149,0x0,0xfc203c69a40f23a4f487ebbbd31a54bc4b2e45c11557854fe56943b3dfa61d66f8a62e9),
(0x101ea5b6216a6e1406e987c02e20524319d22d8dab76a44cfcc2092f7f1f42bdf6128f783f09,0xe36406c87e8417cd867c933294e8402dc1320f1d1d869d83bc4c5486693afefd89bdde9ba86,0xaf1a318dda9fe7ad651cdebbdd2dca560c961d217329b0721357743f32191bc14b7b6537d04),
(0x780f63153d6da391a56383153b0cb6f0c8e6cb4c731a8bc36f64674e037d22a6ba2b49153a2ed641,0x7149cf5173c18727f7a277f68bf658fbd6c731a38c14050281d13f3826f72c414ec9f4b472a49a32,0x3659d5bd3a41b79bc84cbbab9ca4e616756f3beaa939d5091656ee68cdd83a8e781d8fa0123a5b53),
(0x2faf92374449135b8a26907b3f915ec4eee2aa093564cbbb,0x0,0x0),
(0x1675fbd82b5845ffc5c7285d6768ee7d120dd11e8a2c715a1c0f9,0x12991a8ede14cb9ee1cf12b0d2dc4d58f69af2725e2961caeeab5,0x1063878d16f33d6fdc2e131f9006b6d5d60899577b7895efcd4bd),
(0x41ba0096f1d6afd615a069fe533a05c8c8a18049e60c17d093c9d3c9,0x3d1fc135b9802db0fa096668d9eca42f581b80ded742dc9bd99c6c0f,0x23c9ba4ea281baf9c44e015b24891cd6c4c40f83c995206118d5b1cc),
(0x558a337dd43400b7ec504d36dc5698da5c8ce9bffa80d93f0a66ff98faabd1721,0x2adbb4ed139d97e72df6c82e119a657190dea55b2d5bd75ccaa26c799f6b66ab3,0x3b62e1689a5104d268f47f123c82d15eb9a491e4da61e579102677b20d454faeb),
(0x1ebe3581cbef29169a17bbc234a844fb31a80620836f70aa061df61f8d876a94e421489,0xe352f14a6a1df37ee1398f7ce2a161e6cac52f4a5e23d631cebee01664166658ed33a9,0x12d44894ab6f8f908893b4954459f609775c2f0602197b47f410aeca578b0e15373030b),
(0x780880f8541d6f439d569bfb59ddf80a198ec08340eb4bac5c5e9deda01e3db258757e14e88fb601,0x4c4a7087e033fda28eddbba3ddba6a5905f77c4745759474b7b91f3e839201a3ef8f6158dc2577b8,0x4f0c55f6349ea62216ac95859759c8bcbf1067e74fafa1513c6a0d73a5c2e290770ada88fbc32827),
(0x2e0cd7b6d74da60f9545aa10b5acbc83665a680ae5,0x0,0x0),
(0xa6de1385b4205c592e42412dc815dc0908dd83e38a2746734521,0x9418bb58b1601538f376efeac75b16fb1db0d9349dc975654ed3,0x6dcf872ef8dab6bec1de0d830e1b12b49b05130cf63055fb7cef),
(0xa6de1385b4205c592e42412dc84b84f0ce489ffb9fb612fbb1039,0x26e43b5046f995cfe67bb379b5153347f985c14428e52109452ec,0x5a882587198776011aae7dd4d0550ae9e1e47683daca8c74a0e5d),
(0x5705760c4cf49448ddf8bb3fa12150958789009f4d3346e1906a12e15,0xb8819ad1c149a5f929957c9ca3df793d60f2e6989801f6f91c2673e6,0x458565bf041c53704dfc4a17b5debf8bcdb85b17d861ed38739dfc464),
(0xd17056517961ab872a3e91c1b337f519e33d6a22d66b213a60274491cf37bc5,0x0,0x3e48223128af50f639eb3331b6fcb53bd0d25cb19babec9996f7e9006c4a4dc),
(0x31e7c49169ec45df3510e8bb27b45567321dc65b83521dc8283ce9b3047fce321,0x0,0x28d7af5b4a609b2ba64e10ff975b0caf3612c62b291623899c343c46e43884132),
(0x5ca12a60c03b4fbd03ab4c7be4ffffd893a0f27b9467e124a7ac2abf3b4c2a4a27720855b,0x0,0x6add0a0f66e944a00562a486dede22bc492d6e28aa373abf8e7722c0974fe3c3bbf76e5c),
(0x115e37f2240b1ef370b01e573aeffff89bae2525bbc1cae90237d5a8cf097c40c8d5016d7b,0x0,0x75b44929adb6cec9742efc5efef6dcff000742bc650d889fa48c8dc5328722a249858d390),
(0x78201c0a7377da3144ea249b1440e3dbefd6c8681d2ef3e86f413af669ccba1c9cf60e1345de0b01,0x0,0x2c0ce4aa1b934eeb26e035b352e56eb7d894d98f8abeec1a53e338a8183bdb78bc9f93ee61518cdb),
(0x1626f7aaaf7eb2f71d3863119c05dc3ddf9255bcf4de8ff81,0x0,0x0),
(0x12cd42e556c3c155cd4503d5ca51b979efd48745cb2b34ce58745,0x32e9f0d15e3e54d285776f71cf17d39edd7e60ddff196cb77c6c,0xeb4430044d3d828c9df2010b32d2dcbe5e57328cb57b250dff2a),
(0x4042396de13c1c6c0da20e166de94297559889a8e6cb3edb809194ed365958719,0x1e9757809c0cc4c8e55cb7895fce1dbeec5265d83a786cd4716c2676b00106dc7,0x2558e1a5ebe1e864559fd07baa48f09d5b0aa2209fdf78249a62eace01908bd76),
(0x344ae4641f0ebed11e88249ed8a996a4cefdd7df35fdce8c243f16b89cd2ae9cae4fb,0x0,0xef2334f98b90fcce753c56eb61b122e20846804c0835b21633a56d554161b6fc32a8),
(0x32dd75060f61b4c5a325c736ee997d8311434e0a51cc28d1421ae0827455816145aa60271,0x0,0x13916a1f5cb5e070a96f311c68520995de82c51a2ec7fbdc9b04d8aff32dbbf5f934465b),
(0x78201c0a7377da3144ea249b1440e3dbefd6c8681d2ef3e86f413af669ccba1d9cf50e1345de0b01,0x0,0x51c886fa9e6af79e6a67d4698258497f88a28dba52056eb965edb231dda40a9a514f5dd85f98cfd7),
(0x1b0bf9ad43c986d9fcca5a6f72302bac42e96f205fda2fad11,0x0,0x0),
(0x11b2687519817a562d9c43f70962e282af566af9f3469d7ebcb4f871,0x0,0xcc1ceb9f1ee4c6b3067c1f4dea80dc8dd1d8350e1d899760d1ba21b),
(0x5af4b45fd9d738846cebe650ee7df717cb1793342ebb2db977c6db7fb05,0x498b036f691861e6e5d73e635a91a52f0c2b5c44ae9149f988b354f3674,0x460239d42f499d93482acd62ee77e848e9f7f36df4e278aeb176cb5a9a1),
(0x276350c7bebc8853efd345edf0700c4029281254af0b773de42a894319d37cfee2b,0x1400cb285957835c9a19d5a0b9fc655ef7a1eecdfa1f095990e42ca09bdb84dd0ec,0xfa7d4aea05fa1b21844f43cdc14982b5f0f559eb63cf27fa15a60b076541781c74),
(0x25168a2b136c598ef760ae02f8199cd88972acf991a106542fed8c37eb7119988e739383f,0x59de1ba0167eab67cf8946bd9b82bbce24de503452d6ece9a21e103a6588d6afb21102a0,0x63b5a183f6d3334c8a439a7166098240199de5be42f70c01caf104e4fbcd7944fbc51785),
(0x1338f79f6de7ca2f036323493270a4d078513f10e2f38259b867c49bd1c20b8859377c82af6b841,0x884c0ae0a409239185a437b75cdb70283c6fb349e5747a6789b777018c905f8ecf6e134fc2544d,0x6685cde40111bdb1462445eaca8017d4e8801c4fbb03ce11cd864b880a1f45cae85ccc25f05ac9),
(0x78240ba46ee8afa5d52b9c897b400616effbca29f76aaacf1fe555ebbcfac4de870cb6f26e6ae081,0x525806a3fd7af949ccb6eea6a5e050b8ac1557cec51418473db33a93eb3ed0c627aa7fdc5fbed78f,0x26268c4dc18dc2d986fbf9b2d715c2362aecdbf4b56acac624e5ccbeadc976d6251dbd97a1d5ef34),
(0xc62c0d99ec75c5795a28ad33c66a82bebb78c96975014b71d,0x0,0x0),
(0x5b49c72e1aad695403986e86c98eb0ad3c7ec85ede30b3d288cdb3a05b161,0x2d8254f8a7dfc130720ebd386c34113b8aa8ef8e604209c4e86fc0818b4eb,0x5ad1da90bce767e3a017a6d2e61289c0561acb3a6fe383b8559e71a49b1b5),
(0x1b81729d301d2664cc8d24b7150bc5f20e545a0788ca13ac7fe3eaa32895dd1ec421f,0x377ebf70a2dd7bbeb13a7cf4451fba0b4f6c08fddaab6eb7dea053330f35ff21d65c,0x167711f450f9bee19386b88654ead7d1315622d13964e13fbe322f42a1ca4ca5814ff),
(0xd14d04241a1dd027048203612425963de50a8a591a6f7ba8ff40ace80aa58ae1a79be4b,0x8f5ec1a963b3ac97771a5af6eb6814045cbf5075fa55e49f45cc5fc8364921be660db31,0xb7a402f3773a32f38d50b92adf7a4608077088fc09435188307d944379bf4c4a86f8f64),
(0xf88b74eadf03672e555a64035aeca2697ffccc0ceaa001ed9c727d3573b7aa6be5016dc49,0x9688452629dfedf8514b71e7d9cf8f3c1076d76fd4b8119de38da74b597e482d86d5ba7a2,0x9e105e22a6f8d9814456e8d59a319b8d130ed95bdac81c9e11bf2596a388b3078c5f3a209),
(0x1179ce3883ae3d4142005b083c64a36b6affc8621e12c26e1a67000358057484bef4b65693d,0x69fd9172ea183c3d87f9dd7b603a4cf8278d7df8c18cc677a4312cf21db21be019da8c0547,0x547158dd73403f72d7d4de7b9dff30b2215c5046644d6ca4ec4db63125ee1d7921026ea869),
(0x350ab2e987abd7eb1153144bff4d740107c25740675313b937f2b0eea1047f6762acde24d43b1,0x0,0x16a65106a83a70939ecf4d15351235e594e6510c61bf7727dcb5145ec593d61f1f3eb3baf8e74),
(0x780e6754740504871f067b40c3abdf4114fff05b79435bc6c44b0f808473b3f933f8bc86719438c1,0x0,0x73d9407692d8662be24fb399d0c1e8661fdcd9e9d8d4c3236b35fe343193e51f35f70767c76b9a25),
(0x4d44e052a3c74985b7adec9b3ae2c4ff4e24b69abe8945,0x0,0x0),
(0x99db32fd46def7e92879591fe6e0c624706f6a891228fb73a9b1,0x3e808a9afc5b3ba297b52f51c4e2d820f105032c6ed0c405a6d,0x21c72ecde8c050d04b48c5d470c995f7ff31a7e8c965788eb742),
(0x6028ffde4c4b5af1b94bd7b3f001cb9278e88ea8607f290d28af1,0x3cdc994dc013ce1dc9bcb4b331e3ff9c6ec367f4b857a55815054,0x2b8537c04222d0920fafae9d64a291004bbf604861a20079e46d6),
(0x37290c7ea4e3b155263b6907ddb7fb6650a77e8524ce8f0bda4f7e56bbd,0x1193e5aef4876c2f187825b5e970b395ea61310320d832dd27bcae4cc2d,0x8bdab345e2a47fb41c2699a99ddd7c62e5ab5753235040e104381ba9fc),
(0x23448995cfcb9f1bb067e420553586955265d6762937047677ebcedd1ebe2aaad,0x19bbdc2a732d03392e60dd91e6bcac55ab18494b3ea9868caf2312b1b6fc56d76,0x11b7afd652dcad1eedbdf6eaceeaa08c5038a7c71ae3e2a2c9711047203c6ba2),
(0x82afa1b2cd4b5f91c20deded9c1f36be1841dbe13a5603e96c55b822e635899de9546f326b,0x0,0x19d7dce8f027df959e8f5f540a553562f9aac9c2516168894080ddc359ab13743dc69e4776),
(0x78277d648e895aad1cebc0a619adec17ac01524be044132fc39660077d79da5058d092e74c27e141,0x629a9870bdd1e9dec32c10c6bee143540f17f76e0c1f102c474f6e795afb2d40425e1570dcf85291,0x386c1e73d394c9b2a83ff1867cc3b9b69a35f48cd22b9c9f45c6069989e5f577e9f6adf6e3e1db12),
(0x15676873eea68eed110d10aedc3c07f6d371194e97920f5,0x0,0x0),
(0x257f3e793871b4f5bb0af1ac68a88f123a1fae8853b5cc849c7935,0xb5d50dbf4291afb8ab48897fe2907cb8033aaa3c1c67f0f2e90c9,0x12b5e3acb6e22967d1cb79e09655029b7d1995f659bab7279320d5),
(0x3c7e09905933e8f63ea6a2710bae054c1c8e1319c652abeb2effec2bad01b,0x0,0x1c286f380926e73f0cf23dfaa7ac0d2c57610a80e803ce5059d564a4ebf23),
(0x5277d309c99bc497b3692b741cec3d399135a19258c57e898e51463ac5345be5,0x0,0xb1eeb3025a9a0b45cf767d6e4f9bc4e94df3960fbf51682708074a6c2f509f9),
(0x100d4c0e748be7f58b620f0f6880ce0f29023300776fed8924c814384084027844f73e2bb113,0x0,0xdf85a8746652fe0c5930aa10d39e9c02368b7c5d8f04279b53f999f828e2ef0ce8c871b538c),
(0x78287956a8bd133e53f7ebf9f7e545f90d9a1d65084f1d4d298732fa0c82a2dacae9b37492d9e201,0x0,0x39a164e759b71f413318b802c97cfe12b1796e5fcdba14f2c165d42ca76abf8deef3c7493922b72c),
(0x411b67672e0a56b141c581bffc2b8eaf9cbbc29e27faa3271,0x0,0x0),
(0x257847a292aa51d7fbc13d39179c30cc54913141a62ed461d3ab8e6ef,0x0,0x1e2f207d8e4c618c43763889b976f3b2f2c5325a88599808bc56b8ed),
(0x4d5171d13723f361ed3d7e950ef80bb823f19cf01c1bc694a6dd6ead2b67,0x2391830f6b8b2b62fe289d590160ff36aba5385d2ead1600e58811afa182,0x13ecfa20250a312b1226cd9bf7380c99761bad1a33899cdf9735e6daa069),
(0xe7f45573a56bda25c7b87bbf2ce824e8fc90624f439919d6a459721f2185,0x0,0x9630c9834df68e445f234010024fa77940ea9b8dda406818ca6aaa2c8baa),
(0x3f5710759c63fb89e111b88aac5b44542f4df25b035adec6759a29fe33764daf,0x1632950abb1dde0e80b3b95361aec4589dbc2e865a9e841383e2e51e5f6a773b,0x18cc46f95c5ff1e3f76bc678bae1a915fd59b471df1653a0becebbd03998ab46),
(0x8e5bc01a715697980e44f9bccde99ce55c718835818d57cf317a33f2a6af57fd34453,0x7d71a43252e794707e0e3236684bcbee4baba76529fead93c5005b00b1979c9b51483,0x4024dbefdb611dca915a9b1df28ee12122bf3231b3d0c2d2e7f62773cc2bd30266120),
(0x783935927259e57b1c4dbaa00ccf144ea234dc7bfb21c07f4a5f3c4716d667c846073cab9ef36fc1,0x0,0x730ba4e2f0616409ef52da257c53a48f038645098236553f57f6b6e630a5b42bab81ec36988e0838),
(0x905138f309c7be2672fe6d8c59d9dd266acab14f60439,0x0,0x0),
(0x3616b2bd0fb954acd596221e4669e91c4f3784dae0de71608ce9,0x0,0xcf788ef6325dbe17d9a5b19599b9c90117718dabb0f0571ed28),
(0xf6ebf3c0f04d1f6b937bf5ffa35b312bf9f531c30585e56fb08a86dabafd,0x6b977af371f9d6caff344c24299bafe164dd939da9faf7d4ab426ea1a0c2,0x1fcdc0487a8053ceb118a11f54cc2ab5d85c466f9cccee53aba6028a5cc6),
(0xbbdb6ea33ec0cdb1cfec7177f17e9bccbf411715d6599acfead2df178426c3e61694b3,0x94982c6228d4aaa87d79dca6b257d46b1ce41e73085a031cb6f159efc4e182c2ea9fe3,0x596954dea22633942c2eb50e61bfdbf82ec8dc5ab1cb70ee0dd535df03936b0982f035),
(0x78334d3d7c11e6939bdfa429382b741d23b4630f7627bb8b3750b21ef473c99c6cb0d33ba2e7e141,0x0,0x7c3deb0c23fb3b646dc2031756d2028c6c0f75d93dbc537bd55497d8feceb0375ee637d80882620),
(0x2209c19b476c8c6bc3a0cb3cd1d4e5009e76a8428520c5,0x0,0x0),
(0x56c61f25d7e898f3e7abe870c9f4c7267152893e5ba9c4345bf4f,0x32fe988a7a00d6cc7196544a4b533f57db5654293248d2e2854ce,0x9d1997072a9be7210514640794ba22e7aba112c1ded3cf8ab7df),
(0x276ec8d6522523d628e858b3132d56da8eadf10fa8dd47a4ed90e5709f839,0x0,0x1e849141833e76ac4d63ba4125c4455c40f40b0611a981849d0f8e92123a0),
(0x37f0401747f77f9e4577da13c82c493db5e49e6c7cac41f764dc8421198e5b291,0x651019f674c5306dd21152fc72d8694e644a98a6ec7b490454d123d01a054827,0x19c2128836309a6ac1a785fab06db0d3ccaa463e409b2dc69c84c404efe6b8fda),
(0x2d733412ea7917b09871613012a3fb822c7c2dfb92b14cd10422b70d3923abd8c9,0x0,0x24562ab4cac23cf6262782d0987db995a455adf821029f320d9d1dc26f9578b221),
(0x345ce9ce8b02e2bb04a11fe85279cc934921424f3f424d6f13b668ce2ad5215168d325,0x0,0xb772063d3b49d2c6cba9f5efab4868065d68d82d03d154e04295d1a03dc585eaaa353),
(0x5bd7063e96aeac0cf63bd2e36daef00e19942c606b80b190fa648f76b2acb96bc1b1e7a16672bf,0x0,0x211f76f114f43961abcda04ab639e221522d7004efba9f1d8f9523f3d6ff85ad875342af782df1),
(0x180946a2616fb7076471a83185b4c8d3b0b1c79c9fde7aedce886beb4161927ff72c6add12935631,0x0,0x2869b30526996d021ad079440e6ed50bc961a30f36766c87bf20619c119d88e06c6e29fed3c3ddf),
(0x782e612be72e9324f63848f79c87ec227378e61029f3cc3f7fafb66dd805b4559ab3e10ba6239081,0x63b7bf68873286acb828f68eb0e97256f63ebf67709c0e42c993937b7bf8ea2ef736a1b4bea7ca1d,0x3e672ab02c0aa573c7a6c007bb548d69b645b5eb0bbfd7ec4b3117f536ba622ece303bd6f0dbc5d9),
(0xbbfe0f2d1faea31224017fb198e1525820411406313d64249,0x0,0x0),
(0x1bf9986c439426c1a373f133a8c4a00c5d9eb60c6dde1bce32007c7e39,0x77bddf75c5ad4c3de868536db6d46b1d8dcef41c2071a4d4c47cde1af,0x18e52e08a1bfea698501769b9a5eb87ed9474d3d14fb4a7506305504ee),
(0x3ef196f3980d5733afc4deb43bba647fa4d475e943f74d3dbe9f6667acb,0x11a3c0a18ddd97f96a4e38184b717b846df54055ef6abb3d1be1756d1e6,0x2844f6e0dfe2cdb8b2a21388e7d0cc339f56bdc2f283e37242954a33d7e),
(0x43875df4c4e18f1881b7be05a3759fffdef4ba9a055bae42c3f55b1660dc0c369db,0xa2517212119d0c197e01e238541cc2d38780a18245abd8aea3336e4f8cb11a857,0x112cff3931783ee41411671f2e91f79e4a7701aa3e1dffffe9ac7900840577b29db),
(0x6ba6e000edef20cc5df54a7575b15430cdf488c52b620b20e36aac3bee29ed789fe1a1b287,0x2423ebcefccd60f5221fbf5415ec06a02ed227c73eb8268d0e098cea05a8e33f8e1fc8a674,0x571a0002ed54decda5ba9c6eb4e979fac531229e49dfda7dc79d767645b8707ffb596fe1b8),
(0x78354552104fa4ee8f9071eb4c2f9824adf3bff3b1286b21bbddd4b4c5a6fe59255c4ead011a0e41,0x0,0x2a7a57992fbee1cd04d68cbc58121813a8969682a539a7ee7ffb8a8495dd8dbd3071cbf4974fe962),
(0x1265690b3abbca60285ce930b68bdc4d711433a187d45ca59,0x0,0x0),
(0x7f3285ce6febc12cdc3563301c7b1c1d5822801045d1b1149e537,0x0,0x4d01f0817cafad3fda2d5559f5734bbbe496a4b823634b25e115a),
(0x6d806d39f2eeccd0a035857a0509bd2160ebc584a2bdacd9347c43a9b0af,0x0,0x3b9a546df1bcceeda3c78796155fb79b66b0105d2ed0d9ad02a26fa277e0),
(0xad982d64188c1f8954a7555095944a039dc82df7825458e6d5b7162753afee1dc78bb706e73,0x0,0x675ae47e6171ae92b381e13bd1be10050ae9c1ab10af3c38ce3df2325346944e4e916075147),
(0x7850d99f38d1af8c4282a72dd560d63d92456da963e5b909cb98c56e3ae1d4adba6664966c867d81,0x0,0x73396eac665234ef3531f8bb399232e3da1f6d6c6723321d274d2edcad6194ede2205ef057c7598a),
(0xb0f5d0b2cca3b6f118c8254faa65d9f12901883c302c8b1cf3,0x0,0x0),
(0x1234ce3d47f275dc62db2de42c8db885ec5b480ead00bd4fee5925224b37e50f7,0x0,0x46b82457036c216b6d88499347bff5ca11e98c426534fc86dd8a04f6609cff4),
(0x135204c218cef8d3ae38b3570edb33864d3020c6f3500076ec689024721112d572ab409b3,0x0,0x9dcb2899b9db1f0fcb1e491664f7221812469ed54dfa45ca7428b95be361d837e9859e3c),
(0x8f7338d421b2b9fdafcf7d90a38e06cf699b182c13e4ba25b1afd03c9a16d3ab889f20217bf1,0x1725a91116dca5a8856a0932e00d9a714ed4523f82449992d276825c6a87603a50f9fdf98374,0x255e4a44117e2d8adc3520f93154d75dfcf0c185fcaabc4a261d2e476652a0542846ec29bd63),
(0x784488f8119498e109830474e0af9603aab910bdaf7e930af296af66a19fa4cf8257ebeb10e89f81,0x111071fedc8f211b76dc2eda6f5c808221ebcab4d05774bbddfc1402d7141fb5c50995c02a4d5aac,0x261ade31e3eb5a14f4a18fe16960e0cac307d8091b0c5c42d330e25fa4677a3f3a8d1a28b62ed01f),
(0x14bd6e0aec85ecee7a41ddb4917a5b7c740bb40b26d0310b,0x0,0x0),
(0x2631c5e30aa9155ac951a8eff10f39853b69b6be7d9f0b0772974db9,0x0,0x1141d76a010ddcb8907dcbfe4d611fd1fc7cdd1cff160a3115b76988),
(0x14cc26680392274d2022cf708de7599ed1035be6876ba290b3eae64ac11fd1,0x862c45015e11d91731e56ea2ff1e4922a15f1139f49330e8ae0302e5d9441,0x1de85a708cafbcf1801a679a9df65fba211b79dc441230e1d8b13e10a2b8a),
(0xa326d37a0fa35717648d9459f2f458697d8a53fd791b9448c935cba59fa654693b,0x1f7519553b81236d0284131e2e9edd4a1aa86de33802745dfc5a7b9f364bb2165b,0x2ace914e0f1c3b91ec266e8e1a7a20bc3fa51b4140ff74d63ffe0d7589eddd54f1),
(0x36bbac5d16132fb812ee3558aea3c1f1c88f6b17da61b728c634b4d5b1ec919ac366e059b,0x29191d4f54d7db09ecc71678b77c7c9462cfadfa5d24c6a5ea6a787c6c2c44016d3e61fab,0x2563daf50e450108b78d615255359943ebd794cffe6b8241dadb0d86b560648138b667865),
(0x1234a6d22a82bbc46353fa00927efa57d36d2c4c68797b011e7829849c32089fe803d9aae70c1,0x0,0xf344088ad5432e758479a6b7be41c3a498777da163895970a404f3aeb342511333a3332bb4e5),
(0x78564529eb3d615d790b72db08518e7bc45ffe6e8c0ff82ac586016da8ee3741f5767314d8ae9b41,0xff3d444ebee7fd969a19e24e5ef911d17653fd12a024de85321f86d36469292306c9b41d2777157,0x57b247c6a5bc85595a1d584fec4c217001adc71e53de8b368e2b7cff3ef6d8ec9b48f2c42f2101cd),
(0x826f28931d1d211054f89688e5d60d79682f064df0a158b,0x0,0x0),
(0x392af791ddf0af48c228e9ccc8be2c820625b7485fdf3bc10b99,0x0,0x27a9149e5c1a582b0d56817cdafb6f9732f8d380e8e9d495c99c),
(0xce2f0e3ca42e11e3e119b8b96feab06d9f136f65165a2ab11dee9330d,0x0,0xc44dffd1cdd262f0dc6d7d6bddd3f90842bc3eb86e7f0d40e91639f3b),
(0x1a23c314800243768175655d59ec5b5bd8104164f37597b513b0fbe2c1b947,0x0,0xe0d6c6422e0928709761bfa139700f6bf89904777da3dac3c574a64ceb2e4),
(0x1db2c75af27176ab25d6ae27b0834fcd3d62835b8369d4fd2fabd7cd0bdaa5a15a2914693,0x0,0x1404ddf3351448ea4ce590583dae63d082d35c1ae94d3a519a7383272b8837d13a336819a),
(0x78609ebe298656858d2886cd7f8033977403e66cb2d3c5b2fa729c6b07a980880dddc223267a7701,0x0,0x4f0dce4a1049ff8decef384efd917ffc062576fdfb784d475abe5f5fb65c19656ea780a4d2c4342a),
(0x4760d9b5429011a666a834385c4804d102af38aedbc5e0d69,0x0,0x0),
(0x247ccd29fd479f55bcc809b9b3759930445cdeef1239f3b401797,0x0,0x20141fa5db376e655f646e82a29b76d4ee5a65d83ec9caca0bcf8),
(0x779b382b6cececd2af4282d0625b4b07e6349aa75eebebbe8f8def0ab95,0x0,0x48a723fb3ac1e7e2412c022f70c835a1bb2f82748ef9da9af0932c2ccf4),
(0x5b92d7013f6565514e2eec278b4de570b6eb9e3ac56d49f9b7a983d2e32fb,0x0,0x2997a502daa01aa146570c7ec656116d16d7622b8beb4c6861a3a117aa00),
(0x82c13f02effd122caf8d1c3ed0862c7a080d406eb1ea70724382e93929aeb049007,0x4e5b100448bf94acd06aebc2e4d1124a4bb381c532ef9de5e4bac4befa84879a97c,0x6b4dad583f8889d4322bc2222047d59eca1361fce914431e756b2bbf2389bbb46d8),
(0x114c9aedf25656b144c8f8e95b481487126890b5eae45893325d1001765f4db9c8632c4d263,0x7af3c3524d7547714baee983cd48d04050f0b37358f4f19eae702460659c221c527116d22e,0x7f0a29a4217582608632b9695faa3c1aa50a42d1190137b3fffefd6776eee7a10f6cc6f3eb),
(0x45326bb7c9595ac51323e3a56d20521c49a23ee8dc569c98deedd073f6a9483e4c4b0e38e25,0x17b0d92d6f3e29ba27fe5b779484e6d6b335b78544c0b6510be3b1f0a6924d9e02965b9d97f,0x10b7843fe962cc63aab5ebb0e10ce5798407e17473804d4afb061b9415668a54023f37cb2fe),
(0x7071ef0aa73133803f1a51ecd154856df7a7a7509b93a9f291d2ec8cf69ce77167c884e51091,0x3f5054528f120eea8d4824de55b951da3fba7d069dc1c4d083be172edd3aa1ce6a5eb33fcb08,0x17241115d49791219fbe8a92fb2b94bbd409c762336f41a9c33b58f55558f969635a87f40fd9),
(0x7857bf9fbbbd65294208f02bde6c602917eb9accca7fd98d2fcd3441000431d05bd0cf87f4808d41,0x47f7fc5293cf4f63972d1395c6b0b64bb0f24e160c622cf470ea7af2d8738698caecbacc7f037d76,0x4e8fa7a02e6aa32bab03b0706d228227556939454d60567a85f62a8846b3c1af0b92328515d324cf),
(0x580926a51f0047f525e92ddbe21e8abbb0d2ec5699f9,0x0,0x0),
(0x4c52f0803e2fcfc1c173debcb82e95e5e4b03365e2ff4394661,0x2d8c87a65dce45cd941033442658f3ccbea67de166281856b00,0x31d8a89fdbdd1b5d3796856774289e296505f34db9cfc744b30),
(0x5a2a143f1d86ab0831ec85d314bd6bdf0ae4a5671bad1da7c6539649,0x57506bb60787411f89a34eae1f4d832bd47c275cecc4da3616fc70cd,0x59bad40b4d1753496631c56dcc0e0c4109362c57ea6d8f224da40937),
(0x12508c1cd1ff5abdaa240b2ee03681ab403e1792b8801578f6a982262d,0xa576b3aa936464f3807189933f8188d389ff596416bd2592baef6cf1f,0x980416865d8f66dbe295361ab8047b395d7fd4a570a6dadb397d33efa),
(0x2e5b464465c0f2260e599e53f473c1d4cce93e5e7b0d9ad4175438a39563e5f42f3f41,0x261ea6b86c97a43671fd250747151f2c603c359ae085b3d7c8eb2165bcf97e35db4a7e,0x10221c63b73204974281933b51a60b7a2b948a16ab301b5e9d8ce276033d4abf552c16),
(0xddd2c33d4ae846b81aaad69fbcbdea83488715837886622cd04a7f7bd08b4e24ef7d4f61,0x0,0xa36197ed21e6e476df253d7f940870f664916dc25b3a3305b3730082cc76f067e9684e78),
(0x532f0936fc171a850a00107be6c737f13b32ae391da19a8a6626375408ba2e99b841467ad5,0x272771c6f74582c7ef19a6003ced41f738657ac26ca7db3192cce255b95ff7194088195751,0x2a05815937cc2e7548421f1e05d2df453d620b5f83da5dc76f30348a184da1e0aca3027f56),
(0x32b0a99d819e142912180a0b80a166170012e14722a56066abe3395048219367b037fb5b38e7,0x0,0x27a2506f67053cd37a303d3468ec48f7ad0f1d1c9ec0cd36ec659470ae57055702d690a5bc67),
(0x784e62ff2f0242cf1dce87cf1eb08f00f48fcf243405705a7705928099c56bf9dd0a3861ab60fe41,0x0,0xbebf35a67c4ae412153e247753ff14b5cefe230701eee9f8a7bfd1d0ce5fadd823a9c0fcf2b86b8),
(0x1fa9618442ba6b924a9718194e15cde0e125e4f61f0fcf5299b,0x0,0x0),
(0x205bb2b43604d19dae1e7b874b0cdb57d6f668b1bbfa67f67589efd1c95e38ba3,0x159142391910a107dc7caf69ea8e479c9c974892d6e102144411a2bbc253c3016,0x204454587a6404ee2d2e983da6559869dd0f7b1c801a7c08fda5a377e2d1c21f1),
(0x785bb0ef3733d6594711dcc3bf8088ec663fbf824646db70071e1ed78c87921824bd33586e913b01,0x4bc814040d27474e9bba0d742b2a233cb88f901b6973a2739baa933d0afe7457d643fb42f6488cf5,0x511d529824fbcd1476e771560ea7c587ff13933d349ec228f67b101c058933e4cee79941d5bcc2ed),
(0xe7eb83d78084131a7495e9d62f6572539bcc8229a5,0x0,0x0),
(0x350999e3d0f089fca3d28866810280c291f0991f39e272bd5a5b,0x0,0x40d343ecfd7d827bf7fff20371dc7ce5263e43ea99fa25dd53f),
(0x1e9258c4611fa689b02e0abf95bf77132ea6e8f38ebb82a9ec89f6d,0x0,0xa800ecada503638762252063bd9c046eca9821facd9967fa166689),
(0x1e9258c4611fa689b02e0abf95bfbf68b4a85645e86ea5d965441003,0x156185a84189fe204d918a9dacf42fbeadbf444c0447a771ceba5f0d,0xa7f2807e41b398e727dc87d88cfebfaba9af090ec14103b3f1dc097),
(0x5157749a1292bade1ea6b2fee6345729d1681d93039a66b3664f40639e62e0549,0x2ce7765f75c19b1d5abb32c9e9c9f2c7d2bcc1469b4dd3158dc883980ec175205,0x6d0bfad79c987739cfc233bb45914d5937d32ede14e76e0d5c0cdd14ca576e69),
(0x14fda187026afd58f1c8e490e747e1be3a43ec398010cc5e89816438d519e39cca37,0x0,0x12134f5ceb902609d77cca4381f5a4bef39b1067db24c04dc30d9b20983a7b5d6107),
(0x515c504c6fb437b8f731bd455223129136919225025dbc65e9aeded0a512f353ac35d401,0x0,0x4fbb046aea196be736d13aad3b80d8bedcf34434436ad245a1cff9636b606413477bc2a4),
(0x145d3cc10c064ea1a9a3ddac3965215df874770ba47c80d9882aeb27e12813744d6a1603ef802d,0xf3f5502c48e9040c5273c63e5c76fffab5b4d6ae746e7a63be979106e1b733d83a2f2eeba57c8,0x6a706bb4f4a8e874fb962266997191b7233cbcfb122484ab6f221c07259b826b4bb644df4061a),
(0x786f694db11d4d0815431cfc8b701755bf60c8098971cae9aef286c8a015cf7ee3761da26b26e141,0x4669b58cf78f620e9126d2b968ec7249dd413ca2994b89ad1bd3c4fb5377e25fd98e96b670afddfb,0x335a901457d1b4273c9e7558a71e52be09690ba10354f4a7947c5b74a251130a18e5470d25f500c2),
(0xe70bbb669f3b16b6762835234d66b8422604f0fde9490d3d,0x0,0x0),
(0x14b8586d818f00fd357dff3a880c5bbbccb66d820b6d872ff5a2d2410489,0x8e3663ee8b3af2c116a2a0f87f1747640c50ae59b78905d201e9973a22a,0xddf8374c1a776fa335c0f666ae9aa41cd5f82fa91c27df163435ab8619c),
(0x70b9eb15c29ac0a190c53a4dafa93c10df55137dde9143c5481e270906d0f4f1,0x2e04f92d1c4cbd78dace6eee76bf35ab741cd2cac8eee68cb6ffaeedf7103bf9,0x278b449c8419cf8c680176685677c8ab18b5a267cb18b167a01bb6f7eb09510e),
(0xef8b138e3d88d95753a31be515479fa36ebf6becb8404e25c8b8d6a1a706df6bd,0x723474ed79c5230edd5ecf305dd6f467c01dd2170c6fe377f859325ec4be5ea90,0xa46d00b738ab80ca359247648f38db555bc0ccdca16832c04aa4e7d6b3a5efa99),
(0x5555b0e2eb6ec8c0ea74fa976f4128601611541dd6b1e291759e003a4d75bd9e994185,0x1ce35b1d277d86b5b0a3487812c86ba5bda68e6f18075bd9442b51e2b502ab4392c902,0x43aa431dfadc9f4a18cefb27b4f7a47dd11bf9c92b644095aed3cd5828650aa6f2a65f),
(0x313adf7be9327970cb425c513cfee6faeebb0cca224c5b7dfdb06c7516ce7cb98747a5103,0x2af4d9680e2fa972670411fbda176096c9e5d79cca34cb38b3c3ac34141d0be347721d763,0x20c5afd8c1f71c663d2851edb19a2330109f05024bdf3378baddd89a50f128c1fe1b701b7),
(0x7eb15242121135269615b733d0c8bccca57ebef98559506e25b341ddb8f930accf4f9a2192c65,0x4282237530a999ad09352a20ee4e2791dc8110ea0d0d9945728f298b833e1de502730859cca07,0x6e11b41d120e850088ea8271e0c6d473f61a20d5f0a2726083f5e97ad049b42c06a5119a7013e),
(0x7881a9bdd82f5e0e33c1a7c1c916ef94a76a0ea6d9dd93cf167bc9d914040348eafebb15aae58cc1,0x617791fa249ac775b26583e8e9ffaf19a013b89003ad776ca1cba6e286874722b1b6cd670cb32dc5,0x4e954e0bdf01bff5a4620d81a304dad93c9d4f30f3a9c2f217a0a2bf050388a32f3a5a8111df6e13),
(0x3617bc9d15dab21a472eee5372379d78762e2b0fb79ae61,0x0,0x0),
(0x9a5d2de2a54d35e3c7337c74727a749a7b7225d7cf08608cc02cf5,0x0,0x8c3358363dad3ebe98479b4544d6752ee7691d6268d03d624f8ef1),
(0xbc8ce4b6210d095d1327417a747cf22cee1da41549c22c53c5534382fd,0xab3c694d8b3916709f85a84c912a6f6e7342ceb98920c2015ad8b72b0,0x5bc95fc53f4293dc598ab1e30687e72475ebead744ee4924dc334fcece),
(0x8d69ab8898c9c705ce5d711bd75db0c96197002887e9a602105e5a12317,0x7428a6f9d57d83ce4059fe5dd24764e9d5167edae36847c151524d20287,0x31caeedb746b6ed200b3c483439d680309d52e28e90253a4639c9d670be),
(0x1736e5e14ab978806b058326cda1b72151439db7280a8f98f1d8828d9a1f41320d0fd51,0x13c9cea36501575e4736c795aecfd06e5fbb88ed09232d245c8d391708334168b3a98fa,0x157a4a4b0f3c348dbd86756e925cf931520afd5b67b49a1249caae7dfd9b4dbb9f6d1a3),
(0x788910b63cfe44b5f9ee1aa13e03c0ae7b21ad5cbb5b8ce12ec9df02c2ea03a1f6ee7b8a2e0b1ac1,0x2a399dfb21b75dc41daa93fec29aef191334cc53c026d2871c85a2194a980013c933f6df24d93f3e,0x12c9af529e9d9219079c49b16b0eb6784a1d822046765e3557c07c42a89493838c12d17a135fc7db),
(0x5f7b9e2c4754cee0c41f7fe2404c27cfb7c0215809e78b23,0x0,0x0),
(0x22e8f9579e6070d74b94a8489edbbcc75ff722e35d3abed84b5b,0x0,0xb72780a0b23fb31e7fc674c6b25f579f035a1b18764f046b6e7),
(0x13a30c4149163f791a839ea8d956d6bf536be92345c5b97d1efc1,0x520838d0a3b5f91d0174f046a2f77a9e80631d4f4104ee054b09,0xb6fde610f46612d0a0a42129c9b359762a91651e890116a89e2),
(0x442b1160b1a356e65343372e8c101e103a5eda2a2e2ffe40e5f80316a3,0x0,0x40dd6ff99718e001d72a6887bb4a17552abe1106353e195d73abce83fe),
(0x2735c5bede2d33bbfb64697d86104578fd21d24b543a2c6729f20e638965b,0x0,0x1a967e92d8cfab82524c06aea96d476b79fe97ae89a43f1342d27aabf0a1),
(0x3b4649ef89de55352d08cb78c1aa9902300f05a7f4d0a244b46fa78ad2f22ed,0x0,0x15f6f3b8ae017dfd648df52bd674ce747ee222ae7e3062ad9f5ffcbd83f884f),
(0x768c93df13bcaa6a5a1196f18355320501c02a1cdb644e7960aa4406e8eb037,0x5e8741fa70df39d463967676441283815468025e1a89ba3f3639592cd19ea4c,0x23c52f449b1594e9c52b677aa64d7102654cd9b8a66dcd0c908718c874534c5),
(0xfd4e5ff5a72c20213e7395860b9f09e0daee2f79f79eb7c40430740b804cd74c9,0x0,0xcd89d8285a33c3775d00604e68b5153ec9f34b9437aa28f5875bed1903ddde71e),
(0x4ff4d0e7437a842b7d2794d0033f4c5c33f0775ad2247ee7324cc23c983fe9dd1da86638c63,0x0,0x4ca3d35c93e3cec20ea3d3996e2b71ecdc5ea28a94b67d2e9331913a2310f88c667ce3da5af),
(0x78936e62ec2a9b1e2c0ba741e3119dc960445e2165b978fa7b66b9474462a8d4bca09721c74c1981,0x0,0x408e1f862672470e5370afe7f7609a673d5d137c52901edfd5438f2a88607e80449e8e76ca4ccab0),
(0x91757704048fb3d38a8f480989622f848bd0070484cece65,0x0,0x0),
(0x2c8edc0b2209d99a056495630ff6349e353967d0104b5fc6d88ffa13,0x0,0x1db6128c9518383a900d2627454a040662b70f7cbff02340a9e9f2a8),
(0x2b76e12ce0666aaa311344a1a760beedaa5081f6145d8f87319dc85ce4fd38b,0x0,0x924a12761e3a4363769b0c523c8131a0870c30aa1902ff9ffb6b09246dc4e9),
(0x18ad44658efa70320f0585c878b12fec674fad7b64ffa76586c3cf3832adeaf7af2efa9a1,0x0,0x17f03081c8768c9ec4dbcac5a3ab06a64cf9fded291c3dc629eed65e60651e666b3005430),
(0x78946b293145ce88b6c317ff7c70aac00aabc71f05be120ea23162574d874a2eb5aabf6928f5e3c1,0x5f3523c9d360fb170ed10c7a8c55f38a05c9526a365a52ad5bbd328346786aa75d2bc05794d68df1,0x158a879bbcd7e5fd6e0365859b7ac65753813922aaaca405a53c7bb10d5b2c29f9f18a3683dd1354),
(0x22a0fc89aef8a9a0fb164045569d42668fdc5a7fd5,0x0,0x0),
(0x33e8f881ca38601373c38c9dafcdc3293a164f7e19d2954e7df7265,0x0,0x184a2685f1f77bcf56e1408a951822145de30652ab876ea4139fe99),
(0x168203c046ae71a86f31c9f85f3a408e9d02b0de5ab45d756703f16845,0x0,0x9860f7f47a70bd0b90fee62f6e82ec5cf9f86bd4390e42793b2c0ddb4),
(0xa496bb6e04db9f1fad1c14e83859fdd0f3dbb531edf315eebc0cd8792b5,0x0,0x570a41274b660efbfd290d26bbaacea5f1e5eb921c3a2caac66930f6f54),
(0x7d2973e60907b700899743d21ba2472dc5197dbb799567403a12441fd80bf7b,0x0,0x3a0724a2afbff2809388d9b2de3b71d89759352e7f7e094f6f79c5259004b24),
(0x5ddf16ec86c5c940673172dd94b9b561b3848866eafa9eb6e4587f69be8bf349,0x0,0x5b932a10b89f711e5f02a0bdc0a3116c170e556c7a81f0e12455ccdd777b513d),
(0xd30c95b4e521e0c8287dc8f8205cbe05959e6e9cc2985daf1366d799fa8040812f54d,0x0,0x34d4f685299fb3fd9da581db6ac24fb1f04ce16ec0d77ae8b6810fd2bb85ba81be10),
(0x4f68522bc9de19250f4c23a76b9d24f6f5e558d2e82fdfe3b69acbe5975613fae9ee206c45,0x2e1307dceca8d50a2e9a22f19485dbbb2eb5a035baf6fd8c8c88c99953e2b9e7df5446810f,0x3ee2754e70bc6d98a1eb949063e37f6361a815a5eecb47186c8abc18c7e5704da7a3746bff),
(0x8fed14ef5de28d932bba009f730cd2ff9dafb3a2eea7d882c6473ecafbbcf655a3dad715fa7,0x730a06499eb88bb93db5b60842cc26c977e181a6d42d6b7ac4d7d223b859cbd1f153b4778ac,0x521386328444657389917faf9827a8499822aa3670884ee2cc2e91bdc19cfcd97dfe5a6b724),
(0x919cdc2e2bfc353be53d2ea15165f9789c88c2a627e7b27d2c086e43333bb3d8f38e81a6dfff9d,0x0,0xbd8feb1b71d6d8b80ff983465cfbe32d3b951b6e544a6e38035fab9991dae784e72dd4decd54a),
(0x7895e6563c6cdc1599d6aa9d97687297e1a14131990bdfcfa876fb4fa66d70efa9b2035cfffa7701,0x75e19813b30639046f4a8e7e82f86735e1f759cb2ad0dfe7cb4f667bfe519c78f9ea083dd3bee38f,0x65ef9c68e290ae43044046882785d194ab6dba51adcd438fc43e1208c1af9725065130a8870b807),
(0x5a409ce595c43d6c2df28f30141b0ed27dba5b3a0d6f42c615,0x0,0x0),
(0x109a644a8ba91da03066aa1ea6020d2951cc18bdac79e5f5556ac9bd7f9b,0x0,0xc5d085e292755d36d8f3eceab973287de076cb34211adfcbed7f82c70a9),
(0x20c8dd0932c66fffcf92b8eb84cd0cfacabf21c824ba7c4e986dc0fcfdacd39,0x1e9fe256efb56fe8fd3c6f5b44b4a919a90e97fbde914093ce9bf9b828d316d,0xa6016c0fb66bf5eedb7d1fcbf45523d5b643591211b1147e9e702feb679143),
(0x2769ce4a36765737c58821ec91336b07f3b357f274e09df0cfd36761dfd61cd8e3fe9,0x3dc163d957c63c4a748a11effc1300d9a9ce5073170342b90bc2ca51510d67c6be33,0x16bd52f104fc9056ddad34264bdbf5504a3e73a3ad5d42b6776eefddc74132a83d163),
(0x6212464ea9847705c683bc69a54cf152c969dd3f84405c66f9a056103c927dda3de3559,0x0,0x6333e1e4f917abd813413bb18d01e5a1ad6217056e80581299796c684f1c7d7a2e8ced),
(0x12636d2ebfc8d6511538b353cefe6d3f85c3a73261f14b4d13c7bf925406d356827a0c0d,0x0,0x263dad94767cf5d7b7f3ffcc6e745cb17d60c8e74495a49ad43fcc73965b935c0c7d7ca),
(0x789ad661407080892d644b1f7eab4393c5422bfd9684b6801e0c40a32012899446243f092e0b1ac1,0x0,0x37b8642896f3a69d5f5841d99764bbdecaf221209e909f2a2c145923250ab6b47bbc9172ec33c5ea),
(0x4a5b61688960733a582c81e88dcf90307e055c6755b5beed,0x0,0x0),
(0xb2970eac26c27cd07037c9b151f7fb8ce73133c75635f1f1593c99,0x24b4984556467ce53a2709c4350b71204ad35b77bc6f650c8ada65,0xaf657984f676e3ab588533b9cb4d5bd21fb93796580a8a8ab39b5a),
(0x23949ddd96b9dbef63f771582a9961a41f90e529e70507435f7b51dbbad,0x0,0x10899cee590a958dac510303387d92e209f8dd5266b2e1986991a1f0187),
(0x73a3011029dc0aca04e4305e8a727c03a8deae3cbd29b28a35d7d381d079,0x401fbd054b42d2f729348230c443038cd0636c92d52025b5d2de6b8b9421,0x4c540ef720ec3ec58b0a1e4c43e2003402830bd86abf652ec48172ef7c99),
(0x1ce8c0440a7702b281390c17a29c9ee587be1fc44c05c9c6b924df7b41d91,0x0,0xc84e99a8925c39aadd00c839fa128f5d8d8f278cb739cb39a6c4da59ef97),
(0x94e8efe239bb7697c258fe067a6e2904085b36258f387676e95cdea8b8ac775e7,0x0,0x38418626899ad1b34bf89087af7a572ebaf5a3a8520e27c7304df217099d78482),
(0x2d843352e6258cffe327b3a57aec2c097b3582ec7afd4d3ff7927137594391611047,0x0,0x2074ddda313d636db9a0021e398c7de1d7568bfe2659af6b50b254c6636c7f7a19c4),
(0x126bbfb16dca74775353825159a672b67a504e216b8ce4334eb4791e59355de382d16539,0x0,0x2471d67c05ec58cc3af0ba17e7dfcbe254c732b63893a31c95e75917d5ca71406e466a),
(0x789d4e78f4a1245893f00271b9a66612bb6ae57985f76d6d6d448adfc5eb9994a658255d5c22d041,0x0,0xd4b65b050633d877ff929c7a4cfc6a10ed90dc59b1a3ef572124a5f9bbe9a97657abf6d83b68e9d),
(0x1a01ea27c9b59b0292600000307a1e773bdc2c47b15dd,0x0,0x0),
(0x21f9d8417042f088083d1e6a009c5236424e5397515461c80f343,0x0,0x926df384b9a76fa69e910a4e746ef60b7b4ac86e9269a1032edb),
(0x1a69371ade4408f9be6782a4667bdbaf93097522426912655832d69,0x0,0xad83886bcc86832d11e94074f9db676fcfc384bb462b75f21424f),
(0xaaa22374265dadbd0494df9a03ddbd49ce08bf9244e9350c14a165fbc1,0x0,0xa117a83bc049b1574d13a1cc4263dec4b7d8e958714016c21df247a2df),
(0x83c02f9d4231b6e6773123a5443044857b076d5cc49a448e266dd5d118d0bc0f,0x3fa4ae7ae3effc569606debb94e1b8cefd14678b92826f4253c3c711d4348467,0x14a2f32c2746e544e974a41ec2bd9441ab16b51bee913fe0b6061e50b412f501),
(0x4db65c15c20b52e1f04dfc067b38786abf205d58e119a93b43d507feaf46c31599,0x0,0x27d2bad8e8b6946111cda492fc2dcdc04c8960a1d87423795a55cd7c45ec11baab),
(0x789c51a137e050abf2d403db0826ec2b615376432c962bb9e45a51cefc5fe1d50d055445c6e3cec1,0xf2a72b7107f70c8c82dbda76d6e59a8cd46f22bc264ebe618f42a294b16864fcac605868c56e6fa,0x273c51816c237f282b95fe8ec96bb2557c9e03050b8cb766c6b68af209035d4655e75cc6ccc802ae),
(0x6a37facb69baead4b1c6e2426daccc8bfaa1bb6b43e405b,0x0,0x0),
(0x6d6ecee351d7fefcf8fda338826249ed71363d45999dc085664f2d0745,0x0,0x54cfce2dbf7119e548a4b83502689bcb2a8939dfd1f4a28d54474861c9),
(0x1d3f9f11380672ba08b96f27455f2c2161813d8ac841f94dad1d5445762440e6eaf7,0x0,0xbe59663a54f7b52bd62db06d73186a8d13f19226adfa112822a25322fa1dec06225),
(0x8f6860bb3ce21da383a6b2ae5c72932feb3cec35447ea215d5509e3830198323a02b71d,0x0,0x4822a900b60b16e730054a2bba285d9e2c91b0b717b95dfc278f24100db89f34d785d5d),
(0x1ae392231b6a658ea8af4180b1557b98fc1b811bbd25d0fdb99a0d8d8b27d5ddb83b7acb,0x0,0xddf5dcac18aa6a0215bca56a136658ce4f95006e4d44343b42a7277d960652dc637aff9),
(0x78a43895786b260f051cf8d1ac4e3e98e4f9e2b6f83680511233ebb7189fe4bbe9d5901264d329c1,0x40b3e1abd40f05e3726583436db47c74229f6c15df0f03c3113f16d9a7c38caefec30bdfc5e6ab47,0x3b73ec9b04ebe3a28c005be8b29bc4d8cbd495c75c4f165c8c5aa876661bdc40c22334b1cbb8ca2c),
(0x87cb61c3c22b21ac198e7a897d74de06856ca60fc979c393,0x0,0x0),
(0x2b08bf8c599bf56a353ba4302c6d7bc0091cc9280bd8a174f8b4e19871,0x23d81c8667c0eb84fd7935eee792dfda705dfd0548765249b48bf5d5fb,0x1bb8893b5413d164b2fea634c4db17ba477d19e402445be38540e964d0),
(0xb3ad34b9c55020867e13493a851ce9f6a6f0620514d8e10a4f5c89b1db86b98509f,0x0,0xb2d6c88de73e8ab8f600e45616089b4c96424dc1372c1b9c83dae40b6c27bd8054d),
(0x3fde91be09237b8fced0db07cd51472aad4549710adcd65ec8a79124116d71a9bf20f,0x0,0x326e659a11f6597e1f526359999a124ff412ad10f47f9962e84ea50a40e4c4bb62424),
(0x78a5b3f1198c6c72200840cba3a891e06724978b3efe776550cf47072012e7911b2f66a096fa7701,0xdf5b122febae20a1c4aeccdf4ef88d116d595ebe277961f292943c514779d3543f03d1f5f8a2357,0x1cc85532eaab0871dfeb9371931239d97eb90772735f8306f3ca4ce84b52e902f7169c68e948ea81),
(0x4099a9a8e17bf97eecb06223734f336d6806ce54e0c11bc63b,0x0,0x0),
(0xfe5d0c08f7d82663c3f6826b9a61cef2828ef110813dbab61bb,0x0,0xe7d7ed557563eb3b0a320a5fa11aaa01bdfc85c32f35eb15a3),
(0x291794443294cfb24359deb6e6f1aa4bf180c8490a70e2a434c11b18054803d77d3,0x0,0xb3038fe42056cec5f8d58afccccfa28896c051e29111eba4d001c2415a35f3efa9),
(0x35eef29982635099f865f4500f1d2f83ac7ca3fe9413143ce13816c4fe26fa2dbabb,0x0,0x39a4aa52cb1284d18dc3b508e5f0030143c4dbbdca936e68fcfdf9749580f563ce0),
(0x789dcce58d599375c0293cebc193bc1103274d1ac960356502740ba943a04afa97b2d3d3a6ebda81,0x0,0x29f9f856f78e31a6befec283c98a4f9b656edbb1a65bfa874c6ff60f8fbe7943723e06eba1808dcd),
(0x161f1f833af831b495411368f46794b4e59e8d6c2bee22c8691,0x0,0x0),
(0x9dbc70739b138fb29b113631da58c1607a0b9023096f8b88b9d6cba3,0x860a2ec1ee1d1672c4c90f58275b635207abcbf199306ceef9c94b3c,0x8014ac613b79744582e61d077a1452e848659a3298d7adf064f1986b),
(0x6fa2df5ad0d5963ee7938cba5869e3adc86e17d9081eb93e242b96ffbabc63a8d,0x0,0x59c8692e16b07900a286eaba975e5b0f5399695cad78d4ee23c1038216996d8ef),
(0x4e7e850bdad62da43ad3bef3062a7416315bca8b93edd5cf88af6d8b690905ec8d5,0x3ceba7edcc39e6348cbfbd5d438ae6ca7f388bc4ddbed93ad16eb2b16211beae376,0x2a979e87b69b03c0059ae60a63ca8b75d4b41a9e751fb92bb3e51e8912ddd204bc6),
(0x151fcc13c8d1acc2e1ca654efe5ddb4e4170b41040fa858671e343b9eb4889efc035a7601,0x0,0x866e629d919b28e3abf7e55790d07a3bdc65e43f1dd0c1762d2034d93574129d9c2e54a2),
(0x789ec9c0337cb5ecf9a008ec239bbc46a757d44c933bab3eff7a47f11501924ea9d7b4ba88942181,0x0,0x632d5f4ff9e98dc7afa2a75bcde524565df6d605a84f96b3b3577cecc2498da922a5803c7734659b),
(0x59d6b9aa16c6c8ffe0eab65a11a5ec0efad8b82a491d09d5,0x0,0x0),
(0x1754dc5d7418b46721e6d9ad5bd54472cd4a6486f4b5aeeae32f6153c5,0x0,0xa310a5818348dac555328dc8ebec23961aec10a261f8043cee0cbc8cc),
(0xb391974658ef878cbb871d0b8b9cac71cb65af41ed613f631759d9ef0adc46261,0x0,0x68a5c7d2f43df1cd4b66a1fac912c0fe3a6d5ba9b04de78ed3cb61245734c3220),
(0x181e97b22bd585027c53154be04abb682f34ea30e1f38c2310427154bbfdc48dabbf823,0x155b8494a5c56d1235388edb79e58b6d9152b3e3a63a22270ecbd0d5228e719e09f1d69,0x2de6800de119bdbe703c76369d98a5a8a712ae7cc865244696b963d8c3c5c8a2755d8f),
(0x151ac4bbe65ad4622cc8b2a2644163fb294de5a814360993c6a61dc1e84c395e8552a2cb,0x910fac065e1e8915694c041b501ace136f9026055e4986868330fd525a823439ae0055e,0x10e61f3dfecdb1225f345dd9d74362393b4188894f30beb94f1abbfa77d070ea15351ad5),
(0x71b7b2b47b63ce39bf086f02695654418741ff87bab4b437919d5e4b7dbfc0b07b5c9d1a7ca6afb,0x2b000549c4a6ec10dc5dd442e94704cb741aba206a7057782b1e26bbe24603c0db1c3799bcdec95,0x43903bb631e3dc3c7a13285e738deb2d6a80e96fca2a5966fe572470e14b223b4ddfbeedcf46922),
(0x78d32ddfc31a0b1d5af8f5f28febb9859fb61f813fc893800107d600f84c0c6f68a17e5781410001,0x5d3d510ca9e3189ac6a2295c9db6d0d025e087abe0cc7172b68e17e85658fdcf89f6d34c59c0cb96,0x39298621a3d053b9268caa94decb9e86b5e4a01bd8ef51089c21f6f2769481a370036e5196d3b10c),
(0x1abbb0c0ed6b860e52ed361ccc2d8d26ffaa89,0x0,0x0),
(0x61b1247abc5d4ac79491ba45c90829270972781ab1ef99225eb61,0x15f260c00e9078f40ff055e17f6a94ea547e97bd71edc1224eeb6,0x3a9159d2b47972b22199f30995eb8fde9a92629e60aa74425cef8),
(0x6bcdfac170dcf3053d72d00e02588404e2614d65fca5f576429b72a5,0x281e7c1f274943ff2ba37f9094a61e0e1c5dee4d4b227045b2aed892,0x346560deb2140cfe3b7255284ce21ba812669b0bd59683a0595e6428),
(0xb5eb97266e74da18d7b1bf17a3f594b0aa20c3bada88370037ebac45f,0x0,0x709a9e94ba853570fb7771d8336cc7fe3bdc79ea23ad208d304b80c9),
(0xb83ff05ef9c00fc588014f123e445d61904e946960e5e17c107c2ce7d93c23,0x0,0xac52716e701eaccc45252b5002e5c6dd8e2210b0ae3f47c59fe4ca84a74529),
(0x5f50e2247168a9307154971ebccbe3fb3217458ac576213ce43f5c2f38a2efe98a4d,0x0,0x47d18e89de8d71addf0cd8a2792e34dd3029ab3d54659fc82a662c0e4678eb3e7120),
(0x541118d38da4afb53ff7780854227bbef672a579703d2373ec2c7b4969c38e6cedea3385c9,0x0,0x4bb0477a3314caa6f937c3d1d8c9bfca48ca64e1c7fa8d77b7f815e3f7d3ef0c77f871e4bc),
(0x78de1031bf632a04f782e23d7154b7869fb23947e67f6d01c26ca7c2100263c10006954fe21e3e81,0x5e1dc9a867feb230e28fd836401f48971eb02e18371b8acf68b223bf0dbea594e6187c1de4052e92,0xd7f7a18f346ae8067fd2bbd3719224817d47088d52e119404f0cffdca1121fe5e3a501aa0ae7fcc),
(0x31fe3e87733f5d4f5429b534607082ca0968627a8f,0x0,0x0),
(0xa083609c398325893639110013c8b3529d177fbed4dd448c90ea4d,0x0,0x247cafe3233cf89eb7a6178716105cdb4c25ca64122384cac53e11),
(0x2a20098632811bc3d6c75bb9f54a565fd2467f5de5430073ec6156383df9ecc4dd1,0x2b5c87bc3d45e271e5dda982f14873d278e24d07d5ad9610c3c2c8f1473c7e26ff,0x1e15917f89540c15fed1ee269a1283493e59ca199dfbb1234d068902a10a8b08d9f),
(0x64b496c4d0bca6602d7497488e65b67d12f856351aede1dd86aa450253ecf647fbac5,0x37705cedc03dca071abe254785c74343b234b6982b876d2c088ee9f428850c0572bef,0x62bcca6bd98c9f3ea8a8474c044b2ba48c570074e2d64fc0c194f4f562055b1e7af8),
(0xc309d4234b37ecc532e8d6e27070b34ef9d658433dd3e284df8804a0d3c85c1cd3ab61aa09,0x6a8d65871c8ca3f3e338ee4d191244359396338007b640c9d144ecd14f5fe62d7087fabfaa,0x44cb91eb587d460d2afb837e68e0882caeaacb10229c0cca864602bb891ca4ce5279f913e6),
(0x630afdb9ec32663c23da3d1efd193b0e1aded7ac71a0c136f77ae02a5c8f32d7b26de8f7c7a9,0x1e68db7aec7009962d67a36988840e14788e79ddb39d337e84e301ab3915576f24a0c967fd18,0x37ba8de1496d1dae9e18bcda01a8b3629c616a037bb7ef32d397a62661c798c824bf44e1c680),
(0x78dc1585b47db0493b2ffbbda4919dd4424215e5532312fe63a5d00f4e402976f0bcf272603f7901,0x1f9dd681b55377a41333d19b9dc93c54e56572d6f03d20c49ea1339100c8b6dbec11ef8de10713dd,0x210901f1adb9a4080e9a03e8ce4c62be97c6b2f89e3485939098399f7db031a270b45085723254c5),
(0x8a2d69cc10270a5c3eb7fbbc874cc48f95c4da0764644c3,0x0,0x0),
(0x1063458f8089c62c88ab24bc4538708515318f2c90aadf91c2eefdb0cf,0xe71352cca75cf5755576776b8183f353af6f51f419f81fd63e1255bba,0x4a7768086fdc87cda3e94b445dd5defbd29b8a34827f3c765b0eb42a3),
(0x7a45e453e3b790e35f9634aa64041f3929aed3efc267de7c2875278a1d15bf3a9,0x0,0x4d70463a7acd8a4aec3ab07a55c757414b4a5dbca4c27aa9c61f6c2e1e1df795b),
(0x1b398fd6adb3df42a04871b9f044eaf3bac57586a2289db20396d0be87e12684c9c5,0x0,0x1534b56d6595c9ac61401d639666a31b120ab0376e7566872daf348115d890a9dc75),
(0x6ce63f5ab6cf7d0a8121c6e7c113abceebe78c568f77ff134c1890ba3e943e014d19,0x472356c27c180e8db39b520cd6f869b924c16e477713ccdce85aea80d74afa9a12a7,0xba5768cf2de6f76dd99629d4c1bb19316fe8e5418fd82f933e87aa5b5ecbd9f64bc),
(0x24a4a9a9622b692f1cdb8191d373c27bac591884b4c072d366b386ddfde51fde9db009bb9,0x132a51b8dee661fba1d1accdc28f86bcf959a0696575af1f115e899a6b6ded83b25c5e3a9,0x11306ef6a0398353a39e4d530461549b85e685c195e964df8a29f5aab71be206bef98f99e),
(0x4d28fb823c47892cc4b3f7862151f1b68b9a5ced9c144dd76da63caf89c021d653cf81076acf,0x4bd7393da44e1bec85044a34bb58fbfb17bb930035dc0b7773c7593f63f6c89393dddfc6fc0,0x2d96fc3f6dac0cc7e4cd8f2712788c3b323322c0b9690867e49e862726bc223f59b54201ecb1),
(0xff97c11f67acf6644b9423ec4e5f70acae6f5399d0095747e0271edc00e7f1fbd6b45b6b62b2b,0xfcd2c7962b196194bf57ec6f2720e6d54e16c6d725a0f95067b4ef26d1b83228b52df42ce82a3,0xd4727dfc2b917e17bbbb7d5cf9bd566ff60543f6ffe91f01b93d1dab50c73c3381d05b9b1f080),
(0x78ceba47d800c07567b904fab10b1c419e729e84ec0978da3d11a64d1297f018d10d5afa09ba7b01,0x4a999166b6a692cce92ab9b95f37a4d25d0516866265376cd47d4064baab8ec90d6a491583725618,0x28fe316e0d32e525fb0efc913162498ba946ce9d038dd8867e8b5bfbde4510276565632098212d9b),
(0x2c88ac43d9818f6aff4c3bab9b2f75a96d4cbe1b9aaf,0x0,0x0),
(0x8b51ae6699a0d350c6e1940e2b30edf084456e964ff4f895d1f,0x0,0x804926097d9eece862a803034643f47892ea4c9e13280050b80),
(0x2abf36a30e84aabe6199b031adebf655fa08f66c06c2a48ef2feaa2b,0x1518cb3ee15b3d4b5f220c855ace971da346e9df32293b5df097ede6,0x298898234eee22dd11f3df124b3ee48bb3aae8bf2eedb8ac0fe8382),
(0xa2f9004da759caf5d419efbd6713e45da88120abe8fddc1b55316418d,0x0,0x46404bf84ab8edf3aeb072dc15d32229ded42902fab70a655b6a9da2e),
(0x1fa2430cc56b140aad61c4fbbdce3297ca1ae5717dbc1a256affacf851a0bc21cc13c900b,0x0,0x1af3a916d9daeaec5f9f9d2d3bdb4915ce696f560a297214d869aa08883fc738c70a34ac8),
(0x7ece3f25c19c2a668ce259cddde7fd6dd475afb5906caf47dfc93c0e4849e7646cb8bb49c035,0x0,0x4c19daa7c55a6f4c1969da4441cb2e31b955b000cf99b73da0e8eab16435765c7b71b1d85931),
(0x78dc942ffc88d869be47bd9837811d8cae802b7a6d740dbf07d924882432e88a3a4b555ac222f841,0x4dfda209bc44301d5e5c92d781daad85d8f8ae174c6cce8db79c6f8ce2290a62f22bf6a1cc7bff91,0x38b7f551272f77cf6683286398fe3646bd474117066f4cc2afae7f1d492440bcdfad9d1b68dc2683),
(0x108c3ae9efce84bbd7ca87d87cc3fc09f881ecc4899f85c5e5f,0x0,0x0),
(0x253b848e5b90aaa6a587b1a719786ed93914995418142036ad9f,0x1bd958843a69b82661a1495224794f58457205763cbd76c35c3d,0x39010669a87ca3f26e6cd93fe7a7a1e9a9adcb6e015fc053d88),
(0x72d6d93c75f1d30ba23fb3f4cdd5b1c2592a0267b57f64efa4781c17ff7,0x0,0x31938942d506f396dd1961942f3de4974920ed5a8fe37cc1c34e47f499c),
(0x4b8a4d5362413ae7e610d13aa6a971fa27eb643ad01067d683df6911bed80f7,0xe5d753328c220af1cc64696c10e88f15709d0c82457b0e69b8d3c1de0ea19b,0x190c8b0f5a13be9da75e227fb09df25d276eb44a62abb01c1235e77db8bacb1),
(0x182d5ca64f7984a2b1f0b5035c10c986917cfff8c4a37bfef8dc3edd234e1822dab9a9,0x0,0xdd73b1301a5cc587c058f940d3ba32d25d2f685237d52463e762783b3057ebd2afde8),
(0x3c7aa9ef03f8b73642503da1188557d6391b73d8205cde54def7501129bfb1797d7185366e89,0x2af42922fa409676dc56aaaa7101859956f81e76d28e6f5e62d951dae2a67d2af9a5cf5b060e,0x3a579d534c2c2476d33e194f6be2c14c6498c5f7d8dff3f25bcb8f94770f41214209f576bc28),
(0x78f553de07f16e6c84a07b42310aafac7236e7b1a0aa364f3bfd08a010274d1b407205b24889b801,0x33c3793d8d2c2ac0e15f4f12ae4854dabba683e7eed43f28fd49058a4229bb76bf0941f78bbb6d7b,0x68c501f9d56533b81606956e8547bf9b5138478f142d9d70b3374e60221fa6601ca5f71927c47129),
(0x43e904256384321707616a1981e9a5b5787b68cc5ef,0x0,0x0),
(0x866efb96e966b0003ceeb0615f31f1f410103d130dc80ad0663,0x274674299d1060342319ea3aa81e294eec3e9c0e840855a6936,0x1ba0b6f9ff730498a2aaef4707937c1d055e3c4d28b1be60d08),
(0x1391e17362b7911074debe2098b858e8143c4d77b576ece225c97007,0x0,0x135d4a45e12b5c947d9413f935e04a57c23ab287c7dc0e3ad62c3149),
(0x6a2c544b27d985ae03d1be94c4616a94dbc69e91acfb5c7e59555b480999c97,0x3327a8df67c38c732f2f7e86f772aaa22422174fe28518183a7736d9109a0ee,0x239577386cf9f7f4862db5b5f49e7abf1cb83d4399aba72ffddfd3faa058543),
(0x9dc273c0853d5052e05f853f0f6e1a91491fb3cd709891c9344918b5ebfe59ef7ec7d,0x7282c4cbc462be47c8716a535c818dadd70698c7e33f3101ffa6a7a5229155c24246d,0x666ff4a0d5c1ad7562165c4112e3bdaa6dee130eba171efb0c34c9cda1827d014c409),
(0x14e6bd727fc617690c2cdb460ea593e14f912878c3f008442983019dcd777fb52504ac2d6d1,0x329ee783722f6e82911194caffd05ea0aea77309731c61968e74340db8ecbe608bdd5cb444,0x40dbe305d0643a91533a3812f9edc238ce1e4ac3a02ae7422cd988a1a7872985ae0be121a),
(0x78f65164af2b7db50abc6c1b6bdd6ab8b97e9a67b1bf0d99fe5f1b6258fbd5a115aca5aaf6724801,0x275af061e672801a6284abb1a87df7b7d935a93f2fb43890daebf876640701cf9ad740fb4fd03289,0x3e26b188e29398d42a9b5eb8e5fbc78622dde572f17a87ac23f7c46a325298c0a63a62f43886a33a),
(0x4dc70c9aa659c0b5e356cfb84fd443910b33b336659040d6b,0x0,0x0),
(0xd29a6a71015027808284a094e2717a45b4587c54d83aad5d1ab5,0x0,0xa4b75f520135e608c0612c214e4f7b27ce471a5bab3cd7149d4f),
(0xa418253e1c5551779252d6e81c32d344fd90ab386fc02850af113b0c422575,0x7fe5ca4b277bdff8086afb5e608e7ed0ca677d1d07647da7f16620a04364f3,0x1fcbdfcefd02e5f6577e45240c9ce2547a90ff8e66f46cd0faa4ec6d92966f),
(0x682953a3ecfc28366661956a55e6431b628d715d8a7499d0b7bb62b544b6497c5,0x486d0a64035e3100f2fd466379bffae93d894024c98a444badc7e71c1ae6b8a06,0x4c5574492126449d34b4e19f6b7a356e045f482f91d6e33316891ef3b5b94d043),
(0x1e1bf22d6280e39fb9983530bcd48f65eb5e83aef2b87533bab51e18b93083fa435,0x132b169f1d38c915a62b12b2df8d951368f339c9144ce864ed80cf450a0b14e24bb,0xa51a62e8d82463d75a818218b9c32a8d3b5c1d09e876dd6d57ed051fc282f00dc6),
(0xde0e1a0eb6768eb9f8c28847709fa18fa60b12025a49cde57cbad096e3dc6c96b55d,0xd3ad68df1fb2b431280a7edc39ba72da57bd97fdd2ad9f048323639cee448ed7da95,0x6c6b357b4fea9d7b1946ab416e3996636152462896c1abdaa3ab94f28268041085de),
(0x3b3b8982fecf82ca789a95bd76484e95e6ca4a2ea7272f2b30431385e836d740efe1a4a655,0x1999fd9d33d8fbf5ce24820c74a40743584b1a67c451bf0e7bb7026a0272e19e97e291bf72,0x2b6d51a5ec4191bf0d85d9d94a335c6aefb1385b2602770303171a20d984bb2e64e7c64e4a),
(0x7900b7e00ae0280ad04cae1b1dc837f20453121e4dbe06fb040c1ebd2766d5ab017e84e9b4cc1ac1,0xc83d50386e526412707c30a420fa11d9c0ee4df4f076ca78be18e979157ff871a2b4125deadc84f,0x14d339c8f67c962579d53d543f91583eaa9320fc32de4e2ff51b87266ad355e81bc4a918052c0228),
(0x199d5d055e0e98df44e613290e9a14c0afbac1192388d78f,0x0,0x0),
(0x38c9397029c0a8c3946b96a50cc73b52540bfd2ec3656622a8105d,0x2c99c79dd843af091866b3e43f3a2473112d2b9973cc28340c3913,0xa50151aed602f54e93e6dcee4a593ad15872eb962ff2eec006a69),
(0x421a3cdc909a4473aac53d5c20def2a730459a60f00e6b8fb7c52db1,0x2c3324047cc46d22eac8ad5940574f08d6c80af77784a82260a0031c,0x1ac1035bf5bdff420e3b8c78b11b0df9a418deba92bff6a194a73290),
(0x4e24073185c5d0b8de13ab50827b4846ff689d513232cc98fad0fa24190c8a7,0x41d81100943ab7450542c75acd54b8ed832f354d5fc752c240df9a63077e0cf,0x28aa852bac5dafc251a90dfb907903083bc3da1ed3c609ebbff1331a53507b9),
(0x5c3844fd520014f42d16f68e63fdbeacb7407cefbec69de493be65b9a9515d723d,0x5ab619bd7f066113bd91e5f83b0bcdf5565f26fa6302064efab730389a506b367c,0x229963e17d140237e59981991c63d94f4ba9297d36ed9d243affa0331aab7550cc),
(0x420279ff5afc48d16e9be7599ab1bef74ff60b293490b7a5e2855010f599f301f3f70fca3d,0x34cae23fdfb75f7bbde7ae88f996c4751ee1ef551d60f5c9bcb5da74eeb4fd4bbb6abc7158,0x3d4467c756b7bd61fd0941d3ad0ad07c0ebea219c9efc7dc5a694601ea18550d66b1cbf49f),
(0x78ef62def96c1204736d46128b3bb342655626c0b974062ca51a3361df7e624093b64d24146abc41,0x0,0x3da09bd26b02c44cafbe72495eb0e0170caef0701e5a549236c8e3dd668694418a830ee3eccb4c8c),
(0xa74ee533afd66202e77a03addf49bd0aff7b2085,0x0,0x0),
(0x22ef49fd0745efc540c89f73f4efd3bf019a232acfb0aaee21618dd,0x0,0x2282c59a98f4ff913c507c59c05779fa075a320037b1880da4e38d4),
(0xa5f09f71e28c32e8f3b8f566cb73cbda2174d6febdf198fc01cf9acf,0x0,0x742597dd5fb2db584215b2b9035759ff90d829345f31472936decd),
(0x4d9c77d9b7710d9c9327bd7a79252ca6a371d5f5ca8af4bb14b89e54581f442015e5,0x4a42ccbf095cda91272ed6fc717e35687bb0bffa7efa376f7bcad490b7351d998a68,0x46a68260da8a9b0d619ce73b33192930fb459b68df4c6227572d4ad116730c37ca29),
(0x7a934170277e2aab9c8fd83a6cd3245e392c16f9c0cca151286a7c44a241dccb5d1be08c9,0x650f19b335409f4163fd6c178c857a0a08d1e65bcd618ead996e1f1b3325c7c2334fc69d7,0x237740a68832b547933a5db57e8841a986347b949b26682d21174a9afe8b704c547383fcc),
(0x86a29e706060e47e5f073f50ac682a823e6c1d993dc9d6bef6f6d0c2001cfbba1cfaf055330d,0x38a429d5958f232ac6a43028be488778e5589d0d289752a9368dba604bed0f576455ae982d5e,0x4a4c877c467fbf635a7dbdbe493a9af14d1429d5dc822355a42d6039025de0551e7da1b202e0),
(0x78f9c8cb4ba9afefc8d51c15361a4d0a2da4d78b4d195a9bc6cc7bcc649f7ff55d6d00e405d269c1,0x0,0x765c3b82ed79916b8245f995030085e651d47f70e4d5c3a0231c27ff16673740731640da8b41cf8c),
(0x1270ebd2c88c52249a4f70ebc21b1110bf31545a1a482b981f3,0x0,0x0),
(0x318f79c67af91cc25eb57f79996f4e75c9bb29f7ea712b3f8e55,0x0,0x2659d4efdf08f10f5548acf04809a48d490c4d8e2b949ff3ec68),
(0x1be0b47fa52c202d554617b466775db707da2f27feb33cf8e4de1,0x0,0x1e6114da6e365752525da8adbb53eb34c5565f01d4a86b5ffa19),
(0xf797fe94fb5299f71f2df95ff15b76c5cf457c73a47c102260d04a0f5,0x457045fa57926f8cc8e18b1448c6079fafbdb987b14e9484b3266142b,0x4018be3fec084384f2aa30c4bbe7b29d745170398ca9d959e9bfc000a),
(0x1515fcd9fe8df14215d9640db6434c677150fe070012e35e3a193f0a59714fb6385e887,0xbc46882d18ae02cf3fdfa78fe7db00a775b7fc0bfdfe4ecfe0f7ecc13c01601b821fe,0xbe921d4c329ea2599c9317929ef6be353e4c24a9a231a9bd3cbbd7672b10f407100ed1),
(0x78ec6a79b65c2a8d5a2f4087d418d024c614aac6f6c9c473be940ed17decb1cb9de71d74cb7e6241,0x0,0x5d5662b2028d41f1f71923c1110f7a55814a536d783a9a523c06d246e7c66f13e76b6067ee777974),
(0x651ff36b22df4a008d0dbb3ffae27c487941874b8d,0x0,0x0),
(0x292ec62e5f4ed3582dcf105f2fc912d6e57bfba7a9acc5803b97,0x106c17d07b4a3f30184fe2c2c6031f3f43fdc77056d2effce9fc,0xd1cfaa3764207eb16eae9431f7349a237cf3ad08ae5beac2add),
(0x25ffc7a5b25afb73a154bd136c61692886b9908cdb415e30582a42f8a7,0x0,0x12575f2349a96f8fce93dd37b10aa1cdaa6532e009b5c745b245555b4f),
(0x155fe04d34532d710abfaa5aecf6c96ab480e0f27c2ff145851d0fcb3df,0x1c7fcc0189932883670ea4bec2ef59fc1bf04ef4089aa7aaa4673b59e,0x14660fcc77f6e3bb4bae291f85bec6d7a1066785c0861e3d928b1049ccc),
(0xdb16bb17585491c6ae2c9223fce1925a58cda2c3bff98914e71fa6bbfb53,0x1a819b8d069b30a85fcd5a2dcef18bf9a5f10ac2d7678d071b1f2c3b4d08,0x837cecfddd782b718902b7d51982791ef65de5700cfc490d5d10df3ce470),
(0x175883593f93a8a26f58f1567724a8c0498a96d892dba62b5c42336c9557f60f3331ee6b,0x10f65854745aa4c66208490c5cddfd41e1adfc464ed57c2afd7d6479e8bc54d1372a1ddf,0x16c66f3b62b6aa6d346e0ee3052032825e3b7cf6236a2d54cee733a6e753ac81d084c250),
(0x2eb106b27f275144deb1e2acee49518093146e34937a2eac5038db3ed294bfd53d9abc73,0x1db928b5f5845964daec48be33f87583cebab00287ee3a6289fdedea5b1568c0717ea2e5,0xadc7ac52a5157a7ae181b1fd925316b237b4f0469f2ca27eba26b19142054fa70806d56),
(0x791880b2442bd52174dd65774d8d29a0a5569db3d3a434d4231f3f430f2c049a75880bd420336fc1,0x15f2a6359af9d9b364ee1a6011af66c7d2db3eac0290af46aff22463cd56a713d7281782d9010ad0,0x3ce16931e035052d4b0683705c703ff99a3216b06922e8ee6cfa45ab4dfc3067ad37860ddef416b5),
(0xadfb3946100174b8376fea8a7f83313a49ad2f42aa149,0x0,0x0),
(0x3624431c5cc44c5bc9ffbea43f634e0138e1448c0895bb087fcf,0x0,0x2c9451504b73d52d16d7b6aed0537135afad58c85afd6590ff66),
(0x14959c65e602ffb9fbd61426a93bb0fc691aa1066839ec9ed9e5d1233,0x3fbeaea8010789139f6175c62ba926c618901c22160985421b31ec4a,0xff4f6fd68ec0deeea195bc6d6a98a15cdfbc3e46eed4bcbbc3e0ed4f),
(0x7ca4ab55ef6869e1cf62c28a031c07c69769bfb47cd04d1d175b78f788eba0dfcdc23,0x0,0x614f27a3a697886ea92d2b785567bbffe7e78b41de12c01ceef951c65d8b5d071e226),
(0x79216d22515ad77e7e9397a14f7efbcfefe65fbc2fbd84e9aebf6855a41742684dc100000290d741,0x0,0x17d6fed456e3da59e45fc18a71ecaa4bbbca737f72176a6c15a64dfbcdb72e8da08712cd4b0d43ab),
(0x28659cb8c3c15a1279f3215773d56887ed2d4505cb47118a99,0x0,0x0),
(0x3c2e6059c0a02b8f466c93cba81630fedd5a3dfd6e5f54e59466b,0x52de4f290ffed7d2411fb81e0c252f000e164ed660c1357d07b5,0x37717d28e6f7c41d6548e4b228dcf8811f81b6dd32cc8284b7cd2),
(0xfc023377d69eb667f6e6aae4cfbe1d14974eca44eee581cea6e01f,0x0,0x9ad7cc56819a096f2595bd0bc9c580de5c8e7eefe619235f32e4bc),
(0x1ea4c084256fe28c1a4cc26dbca6d54b3be259f12d0804efc1df76c4c7,0x0,0x18c1154d117d4cadda533dcd6a150ec8395457dd60629f7b6559104e07),
(0x19e216b51b4f57a5afceff0de23f9c131ddb875599dbe5203870cc7aac8ab3e01297f,0x0,0xdd2e7c29723f19b5c7c4b7dfeda282c9c6efed6dc8177a1a0431d4e37ff6284ad3a1),
(0x79138bd4a34323ed3b2cd9efb403804bb388a335559ac52cb41d7c525b780132d500d87592d9e201,0x0,0x53f0eedc7568a5197079ab83f5e0a43a953fd444678de499f69d493e08493873326b395c0f23a70f),
(0x27a79cb5accd9fc050cc0b6a0297ca1bf32dc249946a93c1,0x0,0x0),
(0x10d7e304c37e5e8c659e2e47dcdda83db7548787ef3045ebbf17c18a1,0x70e8bcb60c1599a6eab28895955d59de44671e798f17612ddc7d5129,0x56b8aa94503206b47bcd03aba3e6c3047350ff14abef97b66c58d7ab),
(0x21afc60986fcbd18cb3c5c8fb9bb3fedb28a4bfb738de8c8d48d458cf,0x18d7868b76e8d91c20c1acfa9d22646f746164fc10cb9eefcd8991696,0x1216ec573b481e021e9a3619616a6b4e8dce4cde54bc33af65397bde0),
(0xac4045f1ddde0d1b8c509f6d43cd6e5281926fe1c459c44589aef805fe7c49,0x8560ad9543f5c9ecd4f6d98d3bf9fdc9438f62dae73e9f9659e19ed3ed1d02,0x63d23537614803f13cee3831a50dd13783756c8033b1debf9ee19cc220a044),
(0x356887dae783667ae2196ae291a792103578075513975cc447142c3e74ad11be602edf4965,0x286a67817a8749b9e7b15c6b7856f6ab12a9de389930b42240bdb738e86b959b4fc3e53d4,0x24a747ec9b6f07b0989673d37207382f6203156e2d73390af82ec0269e260b58d2f4e9e518),
(0x792466c011f050d036b3179f6791334e1f37cde2ec013daee67e50ee757f490b6dc50cd5b31f3e81,0x0,0x1e228e8ac762cbeeba7898c8b3bdac03749e70880e53b5eb5e594f7505e1fd4414fd5e2e662fb0a1),
(0x662f51d12734d8893b05b5366e013a7d8b87feec13d,0x0,0x0),
(0x3886ae1330ec4d5d19e41586316860387113bdf52d773370c7cd1,0x0,0x1a0f39c6c8cceab9a8a546f53f344d3f96b2374bcb0951957355a),
(0xe21ab84cc3b1357467905618c52938d96a43dbbdfe4c56fe85b7b,0x0,0x37ce0b3eb3938acfbef8f11f1f72674a33dfd7e99f9c78c47dd5),
(0x1f28a540b1c22a546cde1b13637cc696ebbc36d2aff881e57bcf9e29d151,0xaea76435da20bc3ae2690c12f1bc412d46df8af1f4a2bf68ca623d692a2,0x8edebd40c054e950a555586bc65875402d1e5e20282b903fe8cf8aa6752),
(0x2f0cac9d4c9236fb65862a01fe230f88727050a3bf7a61be1dfe56db2174b86a9b,0x2bdb3be8d0676e44093a743dbc9e8cb0f54578e05a9f353a78c2aa5689a161a50d,0x2684c7bfbae06fd0c1794a6949642905331c40910f1b56b4d9c3ae5ffd8902835f),
(0x3f65b0fb383428ac010da6cc8d6358271853416cd04b45bc0773ac8d6c925a03b4915d,0x4a8c74566899213c1cedb1e653196bf6747b2e6785eacb1143afaf384f50529e75494,0x1b70cfb27da2cce971ba0cc337d4aa9d9c90ee25e2a58e9935ca242f99d569e60071c8),
(0x2bd488bd270dfa58020d0a46985a7038f771936116aeb64a384cbedabd92159e3823023b503ab,0x0,0xd1ed57e592b01c2829e9994f3921fdca567ec892f387f16a63f692de9562cfed72bf244e290d),
(0x792cd508f0b8e4dccfab8d28abb407c17e183f3495385659a0121ae99a8a74edd9df0211d3282901,0x3f55f04aca99348395d6fe19f1961881c5e9b4b0c058cd29b48bee5315d1e134a72d9a10a1e7e049,0x6e89d019742378354167a1c49d028028151eec6299892f3fceb4f436e6120cfd58d63aff07e21ed3),
(0x270b0557f0447c3b1cd6f53b2537bf83cf1778c2b1,0x0,0x0),
(0x70c72d551d90ff5dee691f287fb6bb6428ae867a72f89770b006d,0x5c66aff3d5dfb2f5944d867cc1c464f9762b5dbc5d48731282987,0x2f7be7f31707b1bcc7aec2cc3e9ec4a8387320a6a94dc614f00b0),
(0x621d5c1671ef5fa598974a255bd05f9a39ef4b7c1b0ceff88e8563e87f0a739,0x0,0x2c012ec72f950c206e0281028a962c7f76d933ecf4c23e280c6c0a3d82e07a3),
(0x1431139737cbbeb5244194fd1419fcbce97bda82501989e54ba15384d28155493fd76f9bf,0x0,0xb29a8e6c60148e0ad7d29f3e7b073146794918b8965e17427104e77a84b0460ad3b63040),
(0xcdbf3efe79e3d1a4e88b5e747626f948b8242e19f867d06148b697008f34a9ef12ae92ef44a8d,0x0,0x591cff22274286302b97bef42a53ec8cf91ec321c8373f92ada8351681f825009debcb7077808),
(0xa18b2875cdb3df9a7a956d2970c499ba189468324c1fbf2bcb4db20eaba6d2f819867225b023e8b,0x0,0x74a9c0daac397f87afc80df4e8fe91f665028b069cfaa427fa33570fcee2064ffe243786e44e36e),
(0x79285e585a46e7b3dbf011df1493734b926f4e271952824240782ff825b9f98bfde3ffa6bdd9fa41,0x3a75ef45d1d467082e4584b1c38cfbe01aa71962ea5459d4f3ca480c88e34287937b1a24cb4ddecf,0x78734b6228ba18f110e279b34a9559b4e9942114910512c9bc983430e133d839d80ed58c87df7b17),
(0x3331ed8578ea880e5f9d099feb1347b88a772b,0x0,0x0),
(0x206c40c06b03d4ecdf2cff14d6a4af0d7449bd19dc477d8ba727,0x0,0x1d52b6387fe07a4694796d1ae22995d1e36f9290207b0996fa1e),
(0x5f33dc60fe39d045458e6f3d7fffae315377f52053ab3b616737747,0x0,0x2bebe8cd0adf5f82ea5026396ac1cf6d024407f60b95cc2abe8ab09),
(0x93e21adb666b88f3b8396a0544b1234b37bd80d7c410a1edaf7e3f5b0b8cb,0x72a87186bc712abda3a52b1ecf6454158dc8d703574ae790b786e8f4f3aa6,0x37ad7263e26b2ef83cf4e0b3d5bcf7aeefaf1255f722d4f7b0f5ca55e0aa5),
(0xf109b75e3b96bbe740235da8e2423ce83480668eb217e4d2cc4e316d2ca003cd1a98d,0x0,0x1723162e6a0c1bdb9cd2468ff4444c6f67cbf26daf351f069191d85272ab03eb8ad91),
(0x2d31d261ab2c433b5c06a18faa6c6b6b89d8f49a336e92f15795ce62a47e9d94bb18dbd,0x0,0x12c6add5e91bc531205af15de4334cd0c56d998c90862265a47c016c6487029410a675e),
(0x7927df639cbc59f725c6db02b32f4022965a5fdf3239b3abd41f200aff2649cb2995e18bb8ce45c1,0x0,0x57bc20f5fea8b62070bec6972f9cc5fc941a844830c4f7ef88b6a9428f4e5e74503ea40e0cd0b394),
(0x8fcdb91c073a595e64f66b680536c03b07fffa4ee4d,0x0,0x0),
(0x65c675c153762ec3f1ab4d106b806b95cedf8a29ec7035edb0d,0x3b6e5f60a571247ccea6c6729f4021991d8de8bd8b948a33c7b,0x300748518c4d0eae9e6b3008d92075689ef6b3c4e75ff380636),
(0x1393fd91f7ebb0fbe662d3adba5ed268ff85fc7e6dbdf78a645275b1a9,0x103d38daa7ab91710ae5550399dbc2b946f9b7855fa18394feb2c37c11,0xca4dce2a4136da164e1805161d80736814b67c7874df4b2525964b394),
(0x2c3ac2c58f3cf199302be6b8aac1fe4fb26be7360f9b3753fa6daa5bc5163a03,0x0,0x1c3dcd241452153d4d088ffbf700b3f776c4bd7dbac44e6806f38b744717394e),
(0x8fd32fdd15d0880c4791b1e89d5c852c3f51e2c24fbe7eac7c3dac3b6ebf7d26964d,0x0,0x7168d5d771e0c41d82c6054805733c539d4e87f1b1f504762c08b6bb2e30dc89e1b6),
(0x7c1a69570865e0af0bbfa65147e51aad2272cbd49601f45fba0feb95b1b04cc746428b9821ab95,0x16d53420a3e270023cf2ba8139df3d4492bbb816b640a0d16df8b64f5ba50a646b5d44ecef27c2,0x322546db3f22daef62ac63be7731de76455c5e9ff4c6e58059a0effb757ab39861d73d2732a83d),
(0x7931cadefe337d6af179286b6035bc0d13a41b0d9a7de8a57bb38c102f862afa9a9cfbf152c14d81,0x5af09ae37276a475073bfcfa5f0b522a0e7ef6f7ebc378941db408447957a633b2b9fdff70d6a28a,0x248d9c4993333adcae8a895d852f08e2c1603ab2add5dc3a1202a7258f4c1f0c81cf04be46c8bfa6),
(0x8570d2257443cd8f45a287686180f60a97ceadd69b1e0b784b,0x0,0x0),
(0x10a614b1ff81b402b63381f962f7dacde30afe40c52509a0b5599fe1d,0x0,0x599235ed7ca801d901536808ced15cc28add46f408bf016e349f9052),
(0x82ba3a92670135a980ae1883b9140c4ff16b4b90def72b3601cd765c80663ac1,0x3b2f3e8562c3bc07568c5d56392b23b65e494114411bb8e5d66cb427bf181131,0x6fdbd2934d545c2fb674bd3ee053a52b759d623aa17e3ac74fd77c34f4d4990d),
(0xecf18a295ab23143393b8c6ebf745650dec3216a2402c41cb7ec9099ed5b608fec1,0x474afc51f76f7cd5938932b7579c05b1e46c747aab45ab82453876092728d4ab83b,0x137e960b4f4b9e29d328804383e7b4d8acbabea75424dfd5bbcdcf902198fc8533d),
(0xdec769958920292fb9502a7d329fe9e6c2029c23a0529d0af7b09c6416f63d6808c95a3e83,0x268eb546ff09bf5538a3f0b97604bd1d3a6e58662fe6aa7a2079df988884964c4489acd618,0xbcf9fb12df22634d6338b73afa0932c16e249bbcc737c3e6b1e5cf4260ad880b755b9aa732),
(0x79373fe922cb66b82cc3c94d7ee499d8195ebc5e2b875bb5df4acb4308822d09162c13c6d76ada81,0x17ae16b8c14254769d64b17899247f5b8cf3e667594090db1ac87cf679489766ba424d1a93e49c94,0x35d9b172f41352495fa21595d95cb4e53f8123aa004ab0c6cf859c71e551fd8b742ee9cee5e351c5),
(0x19aaaa8cc5b92d61e852fdf40b8dd13d3edc35798a29ec63,0x0,0x0),
(0x6171d14e81454bd423099f2d8837b153c2468018838394327e477,0x0,0x1666f975a0179ec26013ad4147f486363cd5529436625572b91f1),
(0x4be5bda1934c60223170ada3159cd2a743ffdcdf650d34e5ed475f6b1ccc40c51105,0x0,0x1a1f3b56cac2c9947777d14b5407e7e30a51e98f4e10a9d0fc5d0447fdc1e10fedb9),
(0x760a895fb302363d3dba09135c015cb203fb7cd296b71dd48f305da1c4dd6c1bf952a48a88bd,0x0,0x2b598ffbe1a77a8ffe635308477240cb4de57a276924a1a37f95d5abe55ebefd621d41971040),
(0x79472155ffc5c4c3f99c53f510e63241b19171259b4e7c54f61a47efd0367a7647f1336505d269c1,0x0,0x4d1d786fe1b173b9ed219e121bb6d9753f5c402c110b2e53c468d0fa3579dc563b18597791cef854),
(0xae16fdba3645ab9a5371efe645e90e09c00769a3adce7,0x0,0x0),
(0x9c16210a6525ab8751180afa6cb481d114117b42ecf0852d98dafe81f85,0xcd545bc940e60ec4a995524f4e3b82bf5cfe4c158c03b909202d8738d5,0x5309c7105221a1acd64b527d817751566696cbed0362742e7b3514aef4e),
(0x432d2910e1b54cabec68a3b5ecb898c4caac9cdd2ab7e247c22bf6945e50e4b6cbb,0x2bca10a87d2ec3c40342d9c1b83b5e63066cd278adf5c40e65c03a2376ed766d313,0x17e3a89643e6cde2e0dc86d9f05e100668676de5f1c13e67d0659288b919f626421),
(0x106ff89d59e8045d7cf2c5187d70f72fc4eb2c8c8810082ac7b692f528253a4dc2058dfdfc21,0xbffcd7441e03ec78b2364595e16367a112c1294aa68ae849e96d54eefcd64da47354d4e6d47,0x3b1d4e8ca85cb36a96f182b97bd70d42a3af4ec130d4d27496dab5885be86f115239b35a712),
(0x79489e91cd0b408d69da2ca4763a4fef586118c24c7bf174ed2ece17df18bfa4b959af714fb9fb81,0x0,0x749ce9f293737d0483af01d14c94cfa9978d1c8c732de5ce35276f786a1cd41e8954c318f5e97bb6),
(0x1145f1463e47131c8dbfb0cdd7c3bce974d38abcce872a019,0x0,0x0),
(0x492f9d833d01d05c80fc9fddd35077efcaef632a86f2c7ededcf53c5,0x2cefea95462309e194812c165467dfb114f781af26b795572e05b9a4,0xbf359a14a7c57bc8ae238157d7ba335784392b81687fa8494abf382),
(0x3e528c21c1f38b6ec5d72022e5f294b6a035d656de7558c5f3e473442d,0x264e77c85ee4ee77ccb05eb85f14fb1dfeb8331e31cc8e803900dc817c,0x5d9033dac441ffaaf6819ddd0c984027b3dcc4cc49dd604155bd3cf9f),
(0x34efd31adfe9a831e137e32f20a35665753fba6e05a198f15e33b6cfae8a2f5e9,0x0,0x44a2ed815f954fee51305ea31e7554398602b74114d1f291d69c204985f774aa),
(0x796d5fc29fd5f400f325755163f75b15c7c174a39eb974a98b153e326c29964473fd2debb7614f01,0x106f5b90cffa5db7dd8f655763e2ddcc22112b266930371fba347f3a0dbb0751675b7dd91d0e36ca,0x27fda0d8392bdcfd526481c38ed1065709e37720f3323f131f40301ad066f579cecaeb394361aa70),
(0x945a92291e08d1f7396029505e1237ceaa6c09cfdb9,0x0,0x0),
(0x4eb67d1e3b22c83d5d4a31998607540c672d95d4b6f4f25091c5,0x1a0be9ce58a23fe1c7fa4e9a810db73b2036c3164ca78ce601b7,0x25176e332c5c3b5b9af5eaac44ae623ded79c6a74f11d8ebe997),
(0x11bc1d018438eba29d0ce7732185ea3435b7ad2635e47494d2d116afd93e29f39,0x0,0xf2cbb962c26851a45f7a69b43d72fdd5f773a8ab18b86009bc7c2258e794123e),
(0x1160a5812b56acd1d4f04bd5af8d153abf4a288ea7793d75ec35e152405a9feef4b3c9,0xae99ce9b0d85bae59762c22f59e4fb16f3d897a215c8eaf08cd8a08d61a573a643a0f,0x351b2b07dfbabbf45d1a8400e5fc332f39454a0a85ebbec7da5a0c8dfd62175e6b11b),
(0x3537fadb94b971429c1fe83e69a01103e9d1428c0c85e9f59a6c9877122ce72dd65b667,0x218871f8cc1f4e7fcbe9601e8ba835d83c43d53a5212f966a377eed93fb6a8981a50fc9,0x1775c7fc49d477140613d3bb0880efc788b271bb61ffdcd0ce7f8ecfc5643f1451de1d3),
(0x1256152865071623862589e82c7d2e6d34f5c296297743480a8761669674b6d823955def99089fd,0x102841e9f167d46377a5e1c0e39ea11f0a77812e427224e61f530afa91b5af3eeacfe3a47cdf021,0x460a6ea722ed5c9c361604b2c84b32528ccaaaa91f3c2ebdc77501e39b43c8d3516b923f62f14d),
(0x797a4c2b9d4ef2ab58b8b1a226bd53937edc2922d2b61dbd45c0e547a4c53b57ebbd8e5355db22c1,0xce2be56fc705441f89ec616452966d9265cf10b7d57a9f1061b5e519815ca70c2d60f4be79ecffd,0x46a1cf3c018c69827b8a571144a04d81a5566f076c1e2ad52a53a053545cb81eca2427fe28b22ed7),
(0x1456d452e51957444cb49d057674207437ffe2b51,0x0,0x0),
(0x1c77e647d6589f596f391b1c690bdfc41de548527cf3bc4794ca151,0x1923f6c1fb4d8070a544344bc14ec32f148149d4f6628db45a48f31,0x3c8efff4b8768e7ead37848deed077f9ff085ea00d04b153bfe857),
(0x379431b7f61fce6433084516e7077bb0bd0e6251d3d6e7bb8796fd76452f57f9fc25,0x0,0x21122ece2f9ba3aa5f060ca9c7ca4d4cd062f9ab78f157202af506ed81457e68f97),
(0x797c49455ec00750e4ba0923a94ab3898af00f28e030ebbdee206e89247a0cc30d8d6213086e9f01,0x2f436743b3d1b0d581567345d183b93abf2c720bc5e701830d0ab3830fb47f37de22f6b36fb33d0a,0x948b0796e61c410ab203e5a2840c04060311ea926b140a16b5397e74ec46859b4a93464659ed3b),
(0x3c8a80b9315dd372ea2e54b919f8df40743a56614fd4027,0x0,0x0),
(0x1077093475a4f8dd5a003610c80cc706ca606afc0efff0dd6062d,0x9ded7d5146cfaf4840a27391223817fa5dbff27e89f2317a62dd,0xadbc9e9dc72305838c1a33524f6ab2ffa415d77663e69ab16ad9),
(0x3692d6187376b67f02d4961998e5e96a7f9e37f5ed230c949a19c6357cb,0x15c63b96aba43df0b959af86d1b1799bfad3e44ec7b205bfed5b919f7a4,0x282e3555ba2de29e4523efc381802d8a5e17136d841a1b42bd137a82fbd),
(0xd6a5fad33b8a5c52adfd6e52ca6895401db9e31eb3ffcccdeb0b397f116f64c949,0x61fab265555379daf8791eed061034104aba601adc42d967e74fa785a3b342a077,0x2ce8a44680730c3361a4bef626d9bc237e51e6040c26bd6071806f81b9ed594c2a),
(0x1c53a7a1884ca304c50178a607b80bf2e80296f2bcdf3b174ec8cd29519b960f65eecc4b2431,0x545138b6338c5978f406a84c2795c23675aec604391c2b1b7d700b252cd4e62019dce08d249,0x5da50908d5324cd3de010365f9cbbee1f1a6a5ac15f33bfa5bcbafb956c9084e622a516e0d5),
(0x54faf6e498e5e90e4f0469f2172823d8b807c3f3a9910b70edef1e15d60cac111654cbe6f3c9,0x28332ba1230556ef79256f7a49757488df20297a6e7de73204feec4a6bbfdd5a0045ef60c10a,0x2c5e2f5a05798583f559b5955374a31b0af1c23d5c2fc79f366046c325cd14e42e973bc49ffa),
(0x796ddefba30e3d65071e919701e0c640b2ee709914937294f0a771d03a1aabf907fd80c42fa49081,0x1b652881422698c1290ac23c8741279f395bbdad740a2ee8a9d7274e6b74101f7361816efabfdb7d,0x3cc7d59b5029b651064c919bb8b872d8457684bf819baa59b53089021adf492d204ed71c495cf7be),
(0x31b70b71ab29fad131fee4aa743cdcdb7e81cd7b4b,0x0,0x0),
(0x3ab6ffc5268ffc134510b6196d7fcd45148e5c9a7e085627057d,0x0,0x15729e5a3c244bc57c57e506d4da3d6352254e9dad4fc3473ab0),
(0xb024ff4f73aff439cf32224c4701d5aa2a288483d28763180e2d,0xe9011e5e8876f5f2f062250a8200322899409fff28b0aea9e1c,0x61cb01e860909d408cfd97e32f2a2385c19596c414a45a904fe4),
(0x1a9e975551cba7387c7fe38ee6f883ef8bc87ad930d907e4a6ced87,0xd3e12e0456aa3af33b7a68e6ee1caaa8c65270b926d35a2a042c0a,0x91760761ea9105f6bac5e2e42515a3219de0fbb94c7b21e734bbee),
(0xba5623553c91928b677f38e850c6a2a1600c1554ffdc61cf9306d13,0x0,0x8cbb9ab89ea6fe494d644e2b6a5872e6e72be987c504193a1cb6397),
(0x41ba331358801f0edb799a3d45ce2af1e80e90c24bdc918d2a032097469389,0x0,0x1d9104496cff6adcc16c9fe1258058ecb22bf09b3c91cf1ffaea6909b2f4db),
(0x1501dec35c18c1ec264a562b1fa53ff6bb02557198613d81cedc4603cbe4071f1bf9bd,0xb463e3a7765234660395510f7ee1c2ac1ccd6708eec0ff69c4c8a58eff983691fb1cf,0xdc23496acdd8cb7d2be4a3279e7aec265d36a7521436ea98dd3c0263450a0727fde8d),
(0xd212b3a198f793397ee75daf3c747fa34e030f7b07c329948b9649f12baa6adadc5345,0x55c3bac0bd074c3327f84ecdfb5fdb28ae4c1c4aaeaff41dccb1a14774c03e013734d7,0xa41a113b815ac7176576fd33a2e58ba8cde4eaa284fd4bd822c837a6101d197d956411),
(0x796867a35841e3c4cbb6ce8318d998d361d31e7a9245cee655041157bfe7578ee687e666cc45d781,0x0,0x625ef8702cb8fb062590c2b006a3917f456884dc0604144a336cc7be97957e553ef2a455e78ab49d),
(0x1d4f7984d2b3b80ae373fddfcef6b347dbf7a5980e8288d12b,0x0,0x0),
(0x662e8dd98409778380e4bfbb6893d7167cbc8d37706971617cced039b43,0x1bd8782869f140fdec9a86953902c026f51a0b157120e5f0fea0175a854,0x122c77576e5d3033acdac8974172abd0662642ccd3c309f74d4476d910c),
(0xd18d78e713c76a18af551d335577307e81657408511be0673f44e7d122d43,0x0,0x174d921d6a9a0bcbde7fa1ee3cd23234b16ca17d19471995cd8042d6a2484),
(0x75df9401fb202bade29fe06ce0130b59c060a0abfb8f410e672650fc45e4f3,0x0,0x165ce2bbfc33364e1829d81b1f37ba1de5ba49c76a76f4debe47530a15f4fb),
(0xb9de9e1623aa59804043d4560e5167bcf48d5c8cf98227c6d4c25bcac7d075670d,0x0,0xb1319477f1cd43a873bbd0c6b188d906be7af1c61a4ccbd76eaa6324a5a85a1989),
(0x16ec8181cd8292bd560d0d98641090ba19308a00f4e242b935a3fc895290bf32f340abf,0x0,0x6a117dd019d68e8b93da94be9c845a92c81edf9b948cdd1f26564ecb873401010009ca),
(0x798d31dbcd9fa37ca85b4056c1dbbf555b40f019a2f746cd5ec5cb0b1332913f3752a5ad64031301,0x0,0x366c397cbca95321749b6da9972a0c75e6a4bed5d9bbdf16cf8c9ca92144fcab4cf7d4af5855d557),
(0x25ab40fbbdb864781019bf281d4857f337b980c0f1b1375,0x0,0x0),
(0x5aa6fad1e895806204fb634ffde4cb0af113b08f4323e09f1a638f,0x0,0x2e4ab1a47149359069efd3808b288b793267bc7609138aa3484380),
(0x64913e40de05da6cbd86e22cbda9720a5f75678828eeb414b1856559,0x444f6ba235c2178da08bfb18ac57f03da3c89f190df72c7a7545d2dd,0x5507c7b8e5115c4344803b1b477dbb156021914217c9e3879d00d2db),
(0x64d1ab4cbf94162cab304c95a252f1be2a78d78f97c7387a22e9098c54c1,0x2d242a9e5196c959addea091f29ca45f342ac27ad6efa772d60ad6d9b99d,0x3f7dca32780dd94b3f049d7f9ca56429732a8b2781f8d0e33d0117e84a12),
(0x122ecc6e039bf639cd5e243c52105336e1155eac9038b3f75ccbad6d3ce9ccaf8cfa7,0x48e020abcbd8944a800a00618e184e3243f3646e0a108c77f24e2962c1d8223c28ee,0xfbd484e8e90b752025f5d6f5cb6f832dfb77463f4c2fb47bf0b36df159ab6ae9534b),
(0x245d98dc0737ec739abc4878a420a66dc22578c3f54aa0d93d10c75ba3cdab64b3965f,0x121a771b78edeb5f01d38c2c73366cac0732036fd1f2f7d5adddf723870d901bf7302,0xfab5d6e5ad92a64d79dca5b1baa08d1768ef57a9e9358fe7cc80ef7145147a07552c3),
(0x917663701cdfb1ce6af121e2908299b7088532a8ba4e27d7c510589d2b58711b255e7d,0x254d6237f6cfa63c5559370b7e9e8ea1bcbc4e605b7e47e5c986b0d81fa82ad2ad83a8,0x4b9de358deed6ff4ad6d741c3167251152b4879d82a6479a46b778fd7005bb81ebf014),
(0x79853c99f7b5ebc04fca9d7885f36f47d69c42e39dc0cb15057f7c50b9eb4ebd8a595bcf01c23a01,0x0,0x4fff23f5c1566b24b0de35fc5a2d3b9650d66f1c89371b06b36408b9347d92198986d09826ffba5b),
(0x6abc3fcd10eb959cfab2b70cbc2ce2a0b3e559febb1356102d,0x0,0x0),
(0xb5079231dcefa0bbc40ef688a08ed38c7861bc3949739a5471f607,0x0,0x1031146dbf34966d04e2040fa700c4a460b0b12b13d029327a3358),
(0x39b06da10f817d4c6711a5deb104f6a2de2dae9c841e1b5fb4bb78fec213221,0x0,0x388d51cca15479003ecac0038452910559acc64ec4459f20563e87d8b25a207),
(0x1eca5a4fc8582b85ae06eb9953c49b896aa001411098a489030690859bc0b7ab121189007f2447,0x0,0x8088ad200f78b91ac5c5740e1e13faa8015d1f5875de3cd03f999843155a27c3b3605481c17bd),
(0x799922a9143433e0ee45546e85d1723fb015e4f3a6179ae292826fc171c614237461c64d8b7d3a81,0x0,0x4e78aeb6ceca1fcb4217f2e98e38afc12ae29d46741d79591a0a2b875a7565ffb748407c1631d3e4),
(0x1dc7251b36a1cc9ac9521da40375ca36c173324d683d,0x0,0x0),
(0x1383fe13f848d17bf0311067dd52161c0a6dcad3f8ef1f3675769,0x0,0x30064120927bf723c7561d7d0a2a8fa94b20347f3cae5e0e1fb7),
(0x1c5965c8b37ef45454f78b81cdfb0f8e92ebd1cbb89ea4f8f60ab1d96c1ac1,0x161f3b765da903f663381e7b0b931dd47ba18ebf8c571864114eb907d609ac,0x6f3b446e1a5d0837f40aa6961f86cf5fb1499d8c96c98064a89e0ccacfc0f),
(0xdfc73ac2990134e3aff6e63e547f38bc4031182e991493c1e010cc6f8f4696fc88350ecd13,0xc0cb3a7475b3566e1d96418dac6ab6204e72986f028955af059c77183afb281e8ef0f27c89,0xafdb5732b714851f218a68e9785fd5f37239ba4541f13b5a54dd672cefe2d719ae1711c9a1),
(0x798739deb3cea2cbfaa31504d99884aed391b473bfbc3d667aba31a9a38ca30b370b82f3e269e1c1,0x6ac05777b992ea5d44d59e58371283aaecde26676311997973fe633707c18c6f58b9ac8d519cff04,0x1e881fb4945eecda652293de47425b503866752d3afef04c05844fff73ad046e7b0d644e7f8a2fa),
(0x129f5d9a45c743b4b7a8654600864d2494c8d15aa4b1a5a845,0x0,0x0),
(0x454c47b033e8a0525bed01db9df4405fe99ba5fec8d6c994bb555,0x5db8d89c0fc69e3f9397def6fb346c0e3fd914acb95621ecb240,0x3e7eda3882925359a69f78b1be4d881da1e43feccbf96c0c3e18),
(0x1ddea8afe00edf5ae42d037ea0b5ee634fbceee9199de9e995a51f5c7b091b,0x17d511c2969d4a2e0effd66ee7cc5878b35c5feea421d20bad9fb9376e9cca,0x5afa4319380b4a4cbb565a50a64c3cc4d738862c06cb31924c0a9add32a94),
(0x2e2b75143a6ad4a176e043c9063e45a9f8c22dea216880be2bac2a2e1585841b5d487,0x0,0x2a778483e518f2d70df1f4ce465e9d4598615e3f6e6fe7b71a934ca41cde37ed3f023),
(0x1404d7c3c5545232028b3d6429b50034b2de6d39107a0c85c1a7d4adb68a7df2656e1d5,0x0,0x111a389c0702d12000c2ab92a5bbae072bd70bcbab05bc5019d6ba869b75a011ca3b19b),
(0x1ef77dc2d53e6f255bef62f6f083fc5184b01f8e344210910ebd890ec18fcd6754af0fdc5,0x6da0e11c4241d0aa9960a539b6e347c183c7f4f31d2246ecff693440d72f4b6a6cd78ab4,0x2d5a67eabe8dfdf1f40c92fbe475c46046b2f742f61685b9565e5ef42a0f26dd0991c8c2),
(0x14f30e643ea32cd1162202c36ed64a4265f3e63494ef1a9e1a7d258dd075b6742e73c4bb91d49,0x289a21271d8d699d352b77666c8c74355fe06e0f571cfab75201eec446e5605458cbafb7d2f7,0x8391676e5746e4381cd6b6ed4ebfe42d00ebe87ffe5db779b6587c93b8e0473363090ccb234e),
(0x79a01a4d7ca6d6f0e2bef48b1e3b989ffc673f3d64c094ad750a4acbe15318c0ee29c10519f63081,0x4bce490ba8df3a5ecaf980de7c669eb3c6e7bbf5447fbeed652300a7c434e574a9e22b1fe84732d6,0x2702d0dd8a4d6fb505b75e6157ee07199e7ecc2f93dfa9eeda3d78cd18cdc22e17cc321031d68556),
(0x2127092fb31cf7bd6d0f686bdab66274fc77fca3d48500039,0x0,0x0),
(0x99843299d0f7737038b40918efb6b864dc9ca3f6b70cb1ef28d5,0x0,0x47cea171c023f35e6830e7139f08e51f7d550bfdabadac23e1a9),
(0x24a49fd7a491fb8dfd6311a288264784d78ec193c29da75ee746596b6b3cf,0x0,0x19d983f81dd4f5a251b27688364af0332c1791f0fc343610ca34024bd0986),
(0x6deddf86edb5f2a9f82934e79872d660ad717ec6db6d5674af5755b0f3c83,0x0,0x1752016a8ac2e3ea4f45d997a62140f46852d3403f6c24ad1604248af9027),
(0x14ccb1fb179a1d1a08e44bf291e83a700892ea6c62f68de57528f240664ad28f,0xc4d7838c7d814e2aa0738f99870f38067a84ccb35b37a5aa347fe2a43bc338e,0x11f361c0bb1e27d216bdbc7bb3bbe27068fa9247aa9dfd710f6dbb762979106b),
(0x143499259b7d86253a834687341d4844b49ff3ea60f7bf864004cfaebd13976ad27,0xf2c115480b62de126f20b6c8aefe34e648503fb7b1243f90b122a2bc962b26ccb4,0x12834928cef9142f23415aa411794ffc4e204f65e3c0971f18aa207d22361fcde02),
(0x3ce990af1f7fa926bb253fde175b469d1f94a8ef23072555449794cbb97310fe613831,0x0,0x1973273272af01d7744ff5e24db58256c4cf5cd74d8954f62da72c554cad17543cf144),
(0x2653a6450dafd53e82ae30eb0eb2364d408bc9b110ff97e73843d8e9319538ab1d3ed2d35ea1b,0x168c73034c7c2515155020801f7ce9573ef6fffb70bbc31fb1679d24347eccff3283d607f3731,0x297de3bdef55f583ebddc71a524ef5844f1c16d66c4bea922861cb624f972ec97242956f44e0),
(0x79a217fbc59fb54f91d9af5ef973b234ca87a0e7150c460b0e13b90bf07dffe48da478233f6689c1,0x0,0x7a8e75fe0b1c65e23eb9ac0e3abe9feb5b6412fd1220a621e736c5a1fb056e90bc0fc05c44b0e4d),
(0x338c0b44ac44ec23e0748920526281156be65155a032335cff,0x0,0x0),
(0x3c0df4692062a9293884513daca839f201bfd17b66e463ff1b99467f,0x0,0x1610d48e87995a3c9349e7bed4a5729e11d52e15bbf177335fcd6857),
(0x181ed478c2d2c037e2f53574d59b58cbc360ca08b05704595617ce3e866509,0x0,0x162e4603fe03d75d5b538b44c9c79e5ad255d3898c443e3564e37ee4d948e6),
(0x45336ce7ebad29069c8d89e3415fd0af2d3f5cac69da9ecb5d5f3fd587c8e20411f59,0x0,0x33b66fa2735edaad3246f09dbc81dda842651b9e2ab5d7122ab0b4111e569361c75a6),
(0x79a98f8f01b028a56ea537ee91eee009be260e95fe2c21baf77b7c5bf5e2462d5bfe5fa27f418d41,0xe712353e7b9cf12d84c1987a3086838ab4db4c0395408ff39e7476f11e1113d891b8bc38341997,0xd331f05e2bf46aa83792e58e62905ad2c0df4e0bb93236c536f92b3050c518e11e8dd2d91351589),
(0xcd69422c3a63692743ca114df454a11777f968de651e1,0x0,0x0),
(0x501550883b976bc09e2678dabeadc8aee2213d3ee4a74dd8c8b1,0x2649588273f81a010da07bf81e67d5cd2417e065dc1708519a82,0x320677a443e1f134d0011e0397aa347c38732951fccb7339c6b2),
(0x85bb97fb7f835c7028193ed1496675504e92dc8f39371375a53fb5f,0xafec236bd0a2954a42b414305fd490ca662eebda4ad826605f51f8,0x32db8e1baf362e3f838a18762141e89e8c4b56047678d19712c13bb),
(0xae37e27e229da0ec1c3ce355a51f03f24224a2ebe3c01ab5227616abb3,0x5823009b8df72e71e4af590c2346f1984b0f8d87b046f495040625f937,0x5a9ba029aa3ee4d259df44c9640f512b8353c08c394fb4151335fc95ca),
(0x42019f624e6dfb01df9871b88cf55fd08f30d648ba1ad5b03d97278d78771347,0x2eea003647030912637abb5b7c3c1ae54d5524539a91dac97603b1aaa96898a0,0x2250681ded2bed9a126708d59b8a2a51c59f9c54cce674565086fbb136f9b065),
(0xbfe681a5a96ec52219544e9700671c98f1a1bcffa66db3fe84680eb3c8e30968c493,0x0,0x91da47ee289baf6362e384d6d29020ddb234fd280fa332d3638b68bddf0d684732dc),
(0xb9834d35713fb411be32e7f648e5b808981d876950b24902b1d3d48c6e32d3e2adff35c8a71,0x0,0xb3cd875310a2473855b794ae4ad7c341c39e9266003c7269480f3540a8e5c1d262c9a2906c3),
(0x79ac0cd88819bef30f15d540f8c9a256aafc85faa62f51b51ebabf5bae6008340bd289502bf21901,0xeabd31946c2b45bef491c34087476a2d097def73b239da85accec66c1322aee348dab6ac90de436,0x5086d25e6246a2d587d7dd4822a724cc41691a1280e58f04d4c667bcb97cbfb46378479379c27533),
(0x55667d4a4db93b7f75ba49530cf6534a030f0111cc99,0x0,0x0),
(0x9053ffa1b45b5c359c8dc2f212fc6a1ebf2e925290eadc749cb,0x0,0x52f9fcea594e4118ebf6b6577a23370e0fd831c54eec2bb89fe),
(0x675decf84056a4fe4ac38b7c335e0cd648ea760eda476afd0dc6073167,0x5b9035da232cf9db2b007ba186fd736da22935e71ab6193de61423ba59,0x29bcae1e169def876c605eebdad0cbab1dc4f13e41f5c4c6440bc3e9a9),
(0x1012e40c6e89393227023e5db540dd0236c3dccc2afa8d6f134607f9016b15,0x0,0xfc148905a45fe291a490d2c587d6bbb789defe6dcb6f9fcaeb4b39f281788),
(0x2c9d268573c69ead9e1fb214d7c8b2f78e5a91dc100216afa574051f27074fe65e4d,0x0,0x235640af1de08770a9918420e8c98903011ff62ccb4e8800e4c6fd111be0083891ca),
(0x4025fcd6701ec824f3b40c66b446eddbf6795d0be8c7e918c804e8b3a5317cc6ea495cbebf,0x0,0x3ff0cf03f9d9e464f37167d74c5436c4a87b5255bf6d5fd6d57d3c7b7925bcea7c1fa5f67b),
(0x79b87fff8bf1c227b2d0ceec9959b1eefb866455e5b7eab973ca72b248312fcbbbbbe83050a9de01,0x102379b6aec6451c6a4b1326da5e3c864ce82f1e967d1d7fc0cc9603d0662f3ab57b8fd5c09a5d10,0x774101b61ebb586f15109737a877c1c8a24d11e9117f6321d4362579722b30985fbd327cac81ed52),
(0x849a3c80508c576d021c908eed3460e8822055822044e21,0x0,0x0),
(0x31f10711846c26f1d3bd333112fcf219d59aabec0d0b1a2ecdc47,0x0,0x60529196d752cfd8b7317dbe3b8d58176b18e8b3010c613c659f),
(0x29eb44765616df9b1f7c4926da0259eda6410a362b005e57a25ece3b0bd,0x0,0xad172fa06a04b6039956427455ef92f61282e806da30c1a7b777d480ec),
(0x221219dbd766eabbcc70756b84204dfff1517b3381bc73e4988223fac48a0d223453ff,0x0,0x11e174ca91af0ecb5d7c74110d2ece43e97619c7a231cf1f94b490e6531dd22c80ddf1),
(0xf6840644ad8af9e040e315aa166cf5a25c65885de756c2f333e485385bda7b698bf6fc31975,0x76a3726b15a7760ff06776dbc261d21bdb654638cdf64d59d32b5eeab0666d7cf0662626642,0x9b555fb5c759e18ecc78a843a7ac9536ac971a955af99eda2fd4ba72857d3f799f167e03570),
(0x79c07867091c92b594580fae0953a828846582e52ee6391f514b8ccb6586ef047e2ec1696198fa41,0x5c642eb9695e9c4255c5d4277c22ae7ee35de64502a0387e654887551cef3431529bef11fe0c553,0x58e97a82d3224e7b91a52eda51e7cf09837ce0350e7ded82e77ccc42bf773f65cc25b98b311d0d15),
(0x172feb64980d7008b4799ef889248eb7f66911438cffc3ae9,0x0,0x0),
(0xb405e14e63c6b3fe40610b24b1d64f184b7b15724d56ac13dd5f93f24c49,0x2a9d0e8fba48b6eeba51afc16dd719c11fcaf987adce4e70eea6aedb462a,0x20a5722c1a08853a38b5b8caa748eb07758dc59fa19367375b60d40d65a1),
(0x12948b5d0334461bc1cd04126d8aca7152141c2a223539da94f9ef20f877c5c7,0xe0d245fac7e47736f3be0703cf129a0898ab21ae18f4a9102b95b489d08ff6a,0xf35e71550fabc3f4b777338d96efefac5ea1fcf76807d02c734d1472add74b),
(0x46b6f8a76f41e3138406958f6288499a658d9ba26a1edf470a28d1be31f62cc6705,0xddb921631aad816e9551efe9c189752df36ea5bd7d303970b07bc32ac22b87552e,0xc575093aa3984747772d788784e696571a384fa3d75c0444c1dc7e76771f50f77f),
(0xa3871f0331485d1d214f39db93db2a350aa581c228b5174a605279cc7ca58147c8fe5,0x0,0x109c18be5a496ed3280355aecc9cd4aadbed3081c1a33f330d3562893b0117dc529db),
(0x1501c607902d2590a388fa3ce55654e3f6733014f66afaa7a6fa876274485313c8c3fed8f09,0x0,0xfa15508af49580f5050b6194e41b4fe1b91a16246f3981563db1b42456ecffb788590357d3),
(0x5407181e40b496428e23e8f39559538fd9ccbd0c04b1e54a9b2532b3cabe2bef8ff36178231,0x3ccf2b91c07b9e3bed6a738445843659b8c75f2489515346ee743ea76481110e56ed2f61d22,0x31f071bc73f7e4988cedd4d810753b21b5887d83b97240d6633efbc6eeab0c1b4fdebc52d8a),
(0x79cced83802a540b56c1c8f02eb5046a54c4b068fdd79880147b9a0abcaa99d13da674e308139b01,0x7825e610801c2690680c95ebea2368c13ae12f0e619e6e8cb06c7e161f2066b18cfb299cc59c8524,0x3298108768596de54dd525356d1ac874ed3d6e0ae4f0e65d3f635103079f5064e099a6636f8f601),
(0x700d105469f6ae420784d561de1e2d1983ad537cc9,0x0,0x0),
(0x63d795e87da8dad31807f4217a7724dab699bacbfac6ded0c6d,0x5ebc0c9389bc3b0df8f949ea0ad1f8c8aa2ca4cbde67609973,0x1ccf57f43272e0131663fcb13222334a4efe9e53b3acff4ca52),
(0x23a4a280337c1bbe840036e3439b77cc97a26ac7bd8235f27f12109,0xebc7443b5190c84b1b29b737fdc782f1eb8acfb454ac5df7d5ab04,0x141b882c9aba2fdf7ba051422816366b2fa42be8bd2d9c03a5b1b1f),
(0x1787af46a1fcee50c524243c07a189d902089230da5fdca4d6ae04e75,0x0,0xde6d1ee9650eaf91767a76fd03732b649a41b9aaeaf21fccbab09a96),
(0x30d2c728b7e27206ad3840115e116d171e55d6cd21c532898f194f701d50703,0xa137ed45b9231cf89741f7166f587f9dd9227974afe9a952318eac5e1f2201,0x1db22fb2a3e1af3aa4d371f31efaa97b2dede2fa141936f116d7bb501af0e3e),
(0x8a141b3f280c6a7ae1e315311e09488574d2963bf2baa2b676e64d98c9ee8ce5b,0x110a45bf585f9f4c1a6b3126650750d9acb145f7411ce1e7ab8f7e10bd61be1aa,0x893f33fc1602133cbbb781cd4ad5f0f5fb7ecf65bb2668de02a2ea083e985efd2),
(0x1aae8dc0860e39d87e515fe13bd5ce1b55c9368ba09019d1445cf2faecdaa32b8df37fe9,0x0,0x104f18dffaa5263063cb2f6409611584be283d4736972f1a5574025038ea55df82908917),
(0x79bdfab93dd7d59b24251dfbb0adaa4ddbfbe7b8eb7f6a1889c3143f66a9594cbe575a6d19c71a41,0x1cfa792dd3eb482b060e8f3099d2377c20f46b3837b056e2cdc1b208011fe1017812f5ab2c88981c,0x25455648784fb4669cd2454a65344e1a00f09a66ed42f1788cf29e8031418fd267d8a2157249f819),
(0xacd7a27edfff96178904c73ede805aa8a502f0dd3b41af119,0x0,0x0),
(0x18d3cb9e22d98ac986914ae573a6e5a7cc5cfc550ebbfe5b0a51f9,0x0,0xfe09e2c083a2f0e7d36a60df8f1e2bea7f3eca8e313b9567aedac),
(0xe351b3233535b12c8b89ecb03c988918bb6022f7da905f17015cfd205,0x0,0xa52bc8c3b9a2621597d5cdf7d331360c8afacdc1e8c697b7c6d01e968),
(0x3f514f0716db81c6d3c941b7560ddf11fcd0cf35fc7b3489b2106770cd4373,0x0,0x244b414fd2ab18d2f1e97bcd94eff54eb48b82b4317195033b7e6b9591dae6),
(0x239dbc73fcdb78ffd72134f72067cd7b63dbc5eebfa264328f2122e65524e47,0x207aece31c85f4659d53a88e01a4ed8895af5e53867382ec9cee5caf6eb00ff,0x7606d004e3098922e14f67f47d749d01e3c55b2ab14bc26c379b1baa70897),
(0x48ffb512575fef29cd9a7ef275ac031fb98bc69ffa4a85d6df1d0ca0cf2cdbf763e51dd,0x43d8ba4c11ea65c9e5e2e8570c952c820792e0855968a3e3906f0bbd0047b57b2c8e7d8,0x2449092e9b993dfcaabc04d05a9c9165d3b11be0772ed31d4fc84f81958c8d530e0cf50),
(0x79d2e8b622588aa3b07d4c214c5585f87e661d597aa2621d7f89820ba5aa14fff1bfb82515f78b41,0x57a37c4d7bc080cda7f28c8ee8507642361e38085fe40d873cbf6b5e798a05e8b38b572e36df15e1,0x37960d272ff230ac42ddb6b92d35d301a72d1c5a48e849271725b6db2405459cacf60babf81bbab1),
(0x2f955cf65c60dba89f5c7bed71d518e20dfff186c00b543,0x0,0x0),
(0xecf224bb31fe0312efd7ef48e9be5577d71e5c5b648e34adeebdb61,0xb1b7c56f19d8542fad2531ba34bff8e2203b840254201eda380afc1,0x9f078afdcd57008eafbd20d7bdad34908a010c4c701d432f9034fe8),
(0x9cdcba89bb7dbcbd0f36f6a10bd6a070e9e53037a68dd4e0792756c3fe41f,0x0,0x3db72e999aae4732b8d14d8c4a40cbef431a8d3d0406b56ac4a3d62068399),
(0x17e5a06afb9027c0cd515f9288cdb27137cbb380064c356088b6c4fb0663b17,0x0,0x7f32c31ae712c133e5f2041dfc476e4b088dd2e1c5321fbd8102176c7d4fa6),
(0x6c3422d4f0dfb2d793f88c1d04071cf95e96f66631912055e90c76ac6781e0fdeaf33,0x0,0x5521d5fe3e4277298ac2cf0f74c5374fcf026a3946bcff648cfc58c1d124ababcbd17),
(0x119ebd6c0cf96d6f7ae88950f997e887db97a48a7769d6fef2be61c52de92bb29a086f51,0x72e3f9208f7fcb8d89394749e21434b8244c24d0e8e77ae25406c3f0c3386fb1f8960b,0x11518fca835acec2c3a6ec3bd25c07784ff64914d34eaf368dceb3aed2c429ea1a950d80),
(0x119ebd6c0cf96d6f7ae88950f997e887db97c5c727276558e9002b327120e30ad4d5b4b99,0x10e83762c41df6040489ae72834ab3a856b05dc20af168b95488eb9d8feecf6add918e2ac,0x3c412fa48bcb66822750d6ef0f6d47343ff0fef70a5fd0b80588bc008dfaa3e15214e506),
(0x81fb9bc26949850827887836af9caa5bf8418e24015adf1eecd8b77b1507f60cbd1329799cea33f,0x43fef878dda520af58ea80d8ff54089dd856c000c66fdee802935e854d80b916a9cd75c5658c33f,0x5da11df86ea988b71589bbd5aa39fe4571bd4da7455d9464420082a2bd5f56f7d6c0ea68965d4bc),
(0x79dbe20642b4ecb7a50ff0b344a2dfb638bd7542e502c66157b23973e319b5253914afd3805f5301,0xf27477b53c7fb8c16eeda7ae3db595afad7f985be654b7adadbf14ef24b1c54ac0ee7e8206ff84f,0xce9d51f782b28d14389cd8a4408dac5a677cb21db381bb61b66a2216f7056a152a46fc7b26c05a4),
(0x64a98dc374bf5d44bc49fded161acdb93a42118aed13cf009,0x0,0x0),
(0x149cc35d401e5acf0aff39a81d43f5d35853036fc885204d0510953,0x10ee7d0a93ae9df78f174047ce8d99da789f85d0391100d181f66de,0x2b6e62458ed5b0cf9f03de913a29cbcc9c0b96d6d98dea3939fbaa),
(0x1c578ca03829bcdcaf1eef47283d4860237e3e07ade43aac09f34723,0x73c2aeeb89ad84b1d3500c86adda5d8343d9610b974e685e2bbe114,0x10bbcab14f34535aad274c9016e82ada912afbdd77316fe6a0c29a19),
(0x37cd400931c66e01069dd2c80d2f0513398d0a5aaf6b75c16348a5c41f3771,0x6700c23f6b04d0d81740539c1882645af8e0371049285cad7ed584b5295b1,0x2ed753e6de32f1e38b8a0c552bbb44fd91539c5fdb0d9ebd1637ffdc099a01),
(0x1f6374052bff9de093b8c690876a72dcda1c8166098fb567f1f8ab279122b0b,0xef4f3f5e7b69ab0bf29d103f8aec9e7d05425d22dc79f93deccbc589903c04,0x1c0d7e2dad03de22dde1d31699023c92aaa9a1b71031663de720d1d2d4f8574),
(0x376b98d921af52c084d23e972f17f2cdfb0b8bd1d4a69bc839cf1926514c6fba0d,0x1b31f13e84a8e5f412109d00578dfc055f1b71b4989eb15fdde4fcd871d577f517,0xa6849108528818f8946bce10dee4ebcde91109774eec6c9b071bc1a8d3ca88420),
(0x125c3cc62bf9faccf14d1f4e40877a8614ea7de3dcd98a291e4ee7f78bff55144085549f6f149,0xa98c9c4335d8e8139b83327885b882dbaeb092976fff80deca9125ff43d3f556c99134ec947a,0xcc123805a14231b297e13a5ebae6cec4ca624ea76bf93ea591c488e870bc377c3bf2516b1a12),
(0x79c8f0de3c12d12305509e76fce6a324ff1ca5aa9de42b63f9a0bfe7950fae12657dd65f0810f081,0x59bafeebbaa481723446d1c8ddcce5f07881d7d7998aaa79f6c6299548a9c1315ad3b61c46849d69,0x51edcb41bbdad652a7f6a476a0f518af677f793cb683daff6fbb4252d5734cf6c83ea5b75f2b6de9),
(0x665e239d0a71f9e44a44c4d6bdc4b9b7d92c8eac44a4a8a3,0x0,0x0),
(0x36ee493322a1f8e7c0b3fdc5ff3543f166bda016c034f267df852b,0x2bd43675b836283a8d9881a99c268ade2514bcfe2d76a7db3a4484,0x57c487de18d897bd26a639894766d9ccd19cb087d06d1e2ded3aa),
(0x160990b5d7c0e30f59bb35ab52e6ab9eedf7c7b95e73c29d2d3157e9c3,0x0,0x1175ff587cb6fcfd775a66a6a5624a25b6ad8c8bddf9cee8adc8005171),
(0x1ba6ce3a09a5ec840efaf1be6d77a89e8383db094cd839298a115716c8c78837f,0x0,0x10159efe17d9a7bd51e9753f9cbabb3e9566f0eeadf331e5cad39c7b33ac244f9),
(0x89501395b46932bec763a4f4e118741527fbc04acfae51b9061550c4fe166a914cbb,0x1069cc0ac96bdc27b1a5481a6fe5d797d324fd820c05097edbf1dca6296a9618a021,0xbe23fafbbe8ff02163dcb3bb9c603ed120cf4d6b6578cdca6aed9f5c4a3f5f1d04c),
(0x6eddc293e95e323686d7f16a13b471690c51d03c9ec5da592779adc35e6f347de332d41ec038f,0x5961e34dd5555d4461246e5311e22cf6d7558ecb9a0a5fe3a75203f46246cb0df0187d40db973,0x3d31b9601e57d283c80c7ab241920f2ea926f854a176a2142e47cd93806655c6c22ac4bcda794),
(0x79e8d975a51d1436f54673f624aaeab5030bf67a2ce13658ce21a347daa573048c6487325faad481,0x3825cc7431d3cc507b93bed27ec584fc9d9d4f257b7a93f96090273a62794988bc275faacefc9159,0x6f8f21e7ad7dddf4cb9a692cbd44f7534e732184157bea477780f5269457c5c7622db36c75c5b308),
(0x686c5ce89970df62179db71a30887846b9a7fbe481675,0x0,0x0),
(0x3f8a37a16734b6c0230b2c8dc3054136a60ae29b30a8f697a221460a2c125,0x9ce7a9d93eb9a66390e2f7db4aee8692e2ebb8c2a590f74b19ed58bb8f1f,0x23eaac976a8eb790013501c42e2668ec9f031977cd489dc1efdc813ee1d2b),
(0x4bf3367eed5d0271a9e35b41731c47f33cd2931b7c40ab24464f99a70736aed,0x5047915fb1369c62ec3c1e7be0077c22a56f9fab6ed88184754aa3c21542be,0xddf72699170fd199c5fd061efca69a200318c42a86dc9db9f959afb82e167e),
(0x79c573e751ef11fbb45bae878929771d64801f0f803e34fce845daafc6523601f465907ab0253541,0x0,0x3aac6385ea2b9a6c16212d5c67d548ae0a4427a896ca885f9fbe9c18a53af48aece7333936ef6645),
(0x5c4a592b552aaff0770daaeeb193b2ee41e8a2391bacc40d4d,0x0,0x0),
(0x60d04e0220db4387f4236a6b5c8366055a7e9ef36691f558e755a5,0x508958c629627d98d1ec7516a3a5cee86f3a8813482a2379ad3ba3,0x1c5c0113b5e85f662dfac2578d76df9da55d79fd5852254fcaef10),
(0x1178ffd61e9747a42954ec701cc64058971ce773c21f3563d451ee285d4ef7d6a416e9,0x6c1fb9ca541296e3f11fefa7abe67cbef07368c6eabdc6e573b55cfc50d3c4a140fa1,0xa78fca6ebad9ffaed9e33b2513766412431283fac0fd3bfec6985100d9d472696d2f2),
(0x6cc222e270b477890319583f152926ee35e4c9d185e9c3d327e26a620cff889a30a1523f41b,0x4bd578b938368d18e813279e8fd12bdf55e9959aabef8a10665854759ecfda6ffc3bbec323f,0x50fe703e13603e256ccb218fd76839040673bf07451aa0b09fcd39b7f49e8dea4a97710a724),
(0x585dbc57fb92a11f528497b341316fa18bc9e374f3749b6d8685b51e2029bc0f895ac17a6c59,0x0,0x1e74e65e1bd1c63ed96a34a2571c216a1780b8e7ad40a162c1b3fac5899fba098111aa91a429),
(0x79b97f05a246c77a49872d87a879bd29a3b32617e675d6aa6fb141163005e79d98d2693b5fd77681,0x40611de16ec2b8e6ee944ba46e922e4e868d33f0721ab83850b22d16bd9144fb07687fff921c836e,0x26af756d341344887a0e9ae7d5e25ecb891101349b3b7ef0b9ca458076ef89de5f89a1bff68f67ba),
(0xae204abc4847aed2590c4f2085a37011ff777e286aafb,0x0,0x0),
(0xccd2fefea330aba02e5ee5ccfb00feb1f22a7c18015297ae74d,0x0,0xa578607121599fa2d504c8b6c17d8bd0e7750f90b16b47e5bc),
(0x3fb646ff42100df7a92286e24be9c06d81822bd9798e076089a755ff,0x12386aa823ff1e7a91694876b20a8966a8fe8866365a5a94fe930aca,0x249e4dc8c3af5f95d4d7f34e05a1654fa22e36e758fd87097a8203b1),
(0x4ca74d6b1b7b50cdf77d8a4843553f455ae0817b1f1fa04ba77bbe2fd5,0x30bc923e4dae9b2b2d2ebfdbf36313f9acfc46319ba15068116f2a7f66,0x36206adc41fa9e8f9de6440a850e185a65fb9b4380d84f221fac6c73fd),
(0x463f0968798d400ae01fa1eb3d046d15d67aedcb94382784bdd1146a3679a5,0x376559e0bec10f4423f8c08372617794733f488bcb7e2e1dba09c3b7970a34,0x1cb399d6e99445675126a2c8180c0982abf092cd9098413a974f8a0205b092),
(0x483ae1bbc8cc72e11f38d6f259c6fb0aa4218fd07d006af70f1065b5af5c4b3bd6809365f89a53,0x1b74a9af95c469042c9408e57a4041302c8d0ddf9895009d682d40be5c91bac4241c9497ec02b8,0x43a04a68177e36feb530429d363bcb2aad69a7825bddb47900ec4914adfc3c66f14be05f2f8cff),
(0x6c585299ad32ac51aed5426b86aa788ff63257b997390d91d4d8c089b5fb45562e63d82de7cfcf9,0x55542464412a1254d936f3805e4303369bc8116e72524ab456dcbafe5839da4b28668fa28096268,0x149f0062f3a2a8eeefa4daf926814af982b0e43c0f6206bd5c3a800ca0ee144db2970721b12752b),
(0x79e35cece2d901dbe4afeab8f77fc7a1f4f8a2b22b6a4a3077d77e10c973964c5721e624a28ecb81,0x3b5a7f101d411b666410fe0dad0919838ce3b10a1f564fe0ec5b1889ec7edee6bd78fba83d62bc7e,0x71dca21d4003e31a910f3b1ef144ac7dda1f89d3eb37bea61b01bab7d364d1dc23499ae6b9a2c96d),
(0x167c072163cb39f441dddc72acbfa8a3b70582d955,0x0,0x0),
(0x132b46cdd0944fc8cc480fc7979c02869a9ed46394cc56e8d4d0d,0xbbfbf62e7cff84e6da26e18bdca39d5f4d43aed1bfc0d3f141d7,0x86e1188cbda5975e961d3bc826a1a462bb9f01a14077dbb40523),
(0x37e94a146f4f9675fd566f867903ec6134f29ffd686c58354dc83991,0x0,0x355d4d12bd55c06f3b2da0f4468d07fc0ef504fe9373a73923651307),
(0xdfa52851bd3e59d7f559be19e40ff6b90ae77f32f15b9fed39ded3a19,0x0,0xda3753e6491c70c020ce1108090c10adc3d7496349e3cb727288dd055),
(0x5e33ce021ff6a21031b54721fd8ac80c9236c39c26a4ffb6f668cc54f8b56d1a1,0x0,0x1b73f7313b33e5a0add52cf621b99bc658bf81c61b116686ce600507c0189dd7b),
(0xf477f82fee09bb02af54eb7918efb6711641b9c6b162c06e7828dd7bfa29c7baf7db45,0xaf5b72db9a42eae5120c149514f824fb300b1cca47caa743109f4e87a4bfba09423193,0xeae44454992f79718429a48db43359879dce9770e80d7e2c93f0492a4ed1268d5391d0),
(0x79f9d03605c30de3aeea06b0e67a0dc416ecfc7e234380c16a2715813a4612d63224b7ffb5b952c1,0x32a8ea7c5b996f812ea90b6de998b659ff1d05e307131ff7f5383f75100ce42501fac2b1886e7468,0x1e540f87c3e7db937a9ae8ae57ec8d34f71b355675afead6eb3b5c3b8f29ec78d25f6dc57595522a),
(0x34ae470d50304b5d3c1a0663a4f25220470de48b68346414f9d,0x0,0x0),
(0x2d91cc3fb261079b3953c70e455444f15166e7110cc5107b0b6dcdafc6c9070d,0x1cce45cd4ad320595edc4cac8680fd52cd04f316e30c30f001e451b0c454150c,0x2434007215b5c4b9eccae15308194d7d227541ebad07e5d7db318e171a4bb912),
(0x10ea875a052f94dad71fe17c842c7037b4d759aeddae82b77f2545a63d4f5cbe236d,0x579fcdeaa844a4222ab309d9b575264859c00ae90fb5912b30919b961ff02024736,0x10474f641e7a38f892188f3acde3c604fd7f337c008adf1ddd3ee7fb4a6a050f7bfd),
(0xd482445ae125bdfd2e8080ac3c6e41bbcfbf14239067f8a6bf24c67af2c39186a4841,0x0,0x518f6c43d8de975c31e744b7d46fbb08249b123eea6e10ba532f8ec8fe00ba0b26aab),
(0x7a044b9aa9382e9237b20b3e13f3c9accab4ff63966c6c1f1c3351142ec10000000000000290d741,0xea538c1b01c89b394e2c5675fa15bb8bf74b8134483e2b9647a0973642a77ed7b1979f2686c3bad,0x293e22cc09bc3704146ffc8cd597f2d5a2b50cc4b89b1bb95a379ad1e4630d39ad3fcd2006734ff7),
(0x509cd10902c29eb022b71611fe7a1814f9f7dab2a63ad016a7,0x0,0x0),
(0xa139a21205853d60456e2c2401a39ca373189d69f2e257e873b,0x455940cfade7112d89dd6330bb1197462679ad3607783011de5,0x6c7aeec50a5ac1a20d9a9f453be6d5305e53d0e116777346f11),
(0x325eabe33bcb05e794b07352cb006fefff1c3bf84c7ce74e0b5877702e09,0x0,0x10782e07bc353ac042677dd25a7c6467c2b62f24694f3717bfae181a022f),
(0x57d0df6a45119f86535174bebadcfe287ca26fc10e2352e51061cab319889c13,0x33f295700903bb5d929c225a87db6559f765252014b71e2cb3f427f6a29309de,0x1250869b805da162df2561c4b759d5a73009541f3a24b1d270283b504b9a503a),
(0x9aa187147cb0a537fa988d451e4e189c89eef9e1307679ae8db51348a1ccbec479402661,0x3f75990bdade358bbbf53d42f6dbfb9fb262dcd17accdba2d0a6a5b32bba3a52cb3114dd,0x446351ee0e6512c0e795e7217fadc985eb8bb160a5d79d84e481defa96f268e5da071da2),
(0x1a93c337856e5c659f123847e1356c3ae7b50e09993c35dada221d22e8fee8891573a03009,0x844ae2833db3efb1d83774aff9a6be30d2282290297bdbe935af1e96ec71ff9a4aab1049b,0xa7b70baeb879d0dc044fc40c55973c328a12d1872f2c68a087366c984a30177c7bfb551dc),
(0x109c5a02b364f9bf836b632cecc163a4d0d12aa6893f4ceddeaeb3b2eaebe1e3c47a3445c91,0x69fd50ec7ef39d6701e8f3c76cce85b9c5a105d36e29432f2a62086af35ecd253c36b55dd3,0x36a4835fb4febee74bb3ae57763a8a8fae66421ba9c994dd5230eeb4999fdadb4879e2df08),
(0x7a0ec7d77af2a1beaf8153258fa7ef00088a8f17fca3dfac3794ac209afc572265ec9a646982d6c1,0x37f2bec9da752f296564910b0453db79d977f306c00ebe8739ef1e0b363c54f02c89b21a87ef2e8a,0x3dad247bee737607d2160ff1210322793f929376cfc75964eed79621d0ae5a9b03c167d2f1aa30b7),
(0x166ff171cc65f72d7d6d50c781d09bd1c534dc5505,0x0,0x0),
(0xcb1ec4e7a1ca9ea9fe40bfaebedc0e89888bd0a16dd35a0baf7,0x0,0x2878a4f515e687c9c1903eefc5dd2ece784432ca869adde2fdd),
(0x1c62ae14785755ad459aef572b3d900714edc4f16d07298eed5cb29c6e9,0x14057f1a366d2745b4d960bc22613338092f602c129cedc3555168790f8,0xfbb02b5029516003e08c21c561a6aed6e2294620fc2483e674367fdd8e),
(0x828a2334211fd1e1ff2ba91a3199c6dd98856cfc214e3aaa9c745055bab8fb91,0x262eaa8c4f8cf842b60603d7feb1947c96d49414d25fa8a3bfddcf6e5eb872a4,0x51ba75c10468ef0c573ee5057505002a38a00a25346187696519907d75388eae),
(0x117371976534dc07bc53bd20dbfd1ac05204713f1ce3976323fbf8cbddeb9cbf216002d,0x1052e503add1171e635a68b86a3129712a36b7be105fafcb2162d946ba1dde43a4387e6,0xd88e0e47774996aefb3ed7ae1eb3687e2251042dab035dfa6fbeb14219ee0c6e90919d),
(0xa32366757d6e16ad90de129b9e8a2e84c2bb0062af607651462d3dc165b29eed37a81b2c0d,0x2e0d4e7e497e3c829ce5e6203e34778ede7468d032b5f582e234014f62a7a1da32383ff025,0x9ab4934cfa0a44241af855d567f7e3633f6c6fe30492a6b5248f169c9f75f19a8be6be9fd5),
(0x7a0d4853d6ece89deef1b0c666b2cbf109ab0537a9cb39e6cd435271078e5ca907ac743ce0dd34c1,0x2409ea91ec070fccb5d748f6889e89bee2098510f03b4016d5d76aa291137e56e0525b79ce2e1d8,0x119e248ee60d4dd87c111bff42043ef3c82abf2dc991cf535cd8705fcb6262b923dfa56864191803),
(0x4acd754a42d4e0c020e3738633442eef14bcaba2b655bd,0x0,0x0),
(0x2ff3433de0dd552bca67690c5eb79783a97e37c9b7aac216bc5f65,0x1097c871605af6ea816d0fef4b93972325b3d5ce514cef4e649db1,0x1b04ec55f438958b534446afd829f7c754dda941066788e0d51c68),
(0x1a6d7179df84e6bddff3610576cf9496349b001b3953737ef591f3d2b35f,0x1525ec3fafb4a684872b6ae978cf911ee56a464f425f5f941455551a6d48,0x10e66a2824964bfa1c70e57f174deb9371b239714b2d062e89cce225cb6e),
(0x841513395925cb13f7bf035c33a567b3d188cf0ad5e59d3f9dc080f3e3a61a45a7,0x0,0x1707dcf465260356bcab98e672f26cfa61ef53447eb74665d08334bc75bf539ed1),
(0x1082a2672b24b9627ef7e06b8674acf67beb751ffbd333f28b0887dd8b66c72b905,0x3783c8c304f0e6cb34410983e3473c830e95354ef43a27d2325d23a7a5b6e99d6f,0xf856fe3dc1fa8d2b0cb7f1053d76d25b7777799661483bcb3614002a067f784c16),
(0x5195847fcc30780fb566dbf353668aadfa9bdf389404f2e2270278610a49c485714f9,0x252612ede0aebd7356ca22e3c9c3e0742eac7797d5b3e3f8f13df2c06f8ca4d34153e,0xe6764939ba49f055b612ed985946f6e76edb2e75093a52fdc295e787f04004491c40),
(0x28cac23fe6183c07dab36df9a9b34556fd5a497e6c2214fb2774d42cf10bb789b59be3,0x1ec1eb09358f4271a326a26e6e6cbe12998eb3aa562fcd261c131dc14f9bce74096f13,0x51c34f23bbf76ff529aa116be9967d01aafd420d82ce91a74b95cbd1c7c6dbe176282),
(0x523497b06dff72714ec7e7ca21102096517f6ddb1861ff42ff82b47c952bc95fb34ebe70bd5,0x36f404a7f56bb471ec00f7daf6ca2ef56042540a862370ddda76559d53ca836ab00599cfcec,0x1599bdc4f5be6adeaefb26972399fb6e5f29280b3736739bba2a1f1ad43c53f0077484c7caf),
(0xb4777501517ac93cbef2dad9bc956789fee9bec2d79de3ee50c2fa674b668bca64677f740b399,0xa9c53a658d3e4acc976eab0ccea118f30aa3075d94b056e975655058f42feb82a81cc38504b31,0xaa4398aaffeabd509ceedf4ac81743f28f4f8556661d10cb72a59bc92d748c63fe6a41b01a6f0),
(0x7a0b4900843a295734a1fc407fa889a53283d320228cb545424536903f1ca17d295c0a76b60ecb81,0x36b7556d8ed50538c6a2f677984c2b29c1bd846f1151757274665bcfece6d8b9a37cfbe92813288a,0x54f561692d29ffa33f64224c0cd954a2af631e54062d768c2dae03f99da6d0ffaeb477fea81a25cd),
(0x2c8effa618663f0bc18356a32e8d28022b8afd80c7bfed,0x0,0x0),
(0x1116cc5e0ec1af7d1747d9be5cc69a23f5ee55a5b6c86af05c9909,0x10552411e02d96353a5c5aa104c98eaf079aa9e3e90cb4ecd28f2c,0xe5f259580a8b4c1502fa31ed8381fe067df702870b07f1f5ce43b),
(0xdb71de3d214631da36dfea9d79a359c76a8deecaf2819c6855c029d175,0x7c6fd017b5c11051b8bb9bdb0500ae7691e896a88c810191c8bf9ccc6d,0x6cc4675b4da03a671514e80613d8213d33e3891d9c01adfae94c29fc53),
(0x1ad2fe6e2b62f78a784c7a4520164ad76cf0e215322e0b4edeb94ececd79f5f7d71,0x14fc88ed0976f15181ecbf45e83403fd22b769b336460c56049335b966d74e570a5,0x6d3586a3c7ce3f968e1a8b9c22162e74359d65043bd8fac2a3fe0d5939b43026d8),
(0x12bf041f2e0221ce9d223252def4943d9cf93a0502bf0a9e0376fef2aa7fa1f9a22a7d5,0xf10b384ba325fccac85bd1a39b3d0a051dfdc59c659c25dc55ad5cf78cb84374ecafcb,0x129aaa15bc5d2a7c5c1970d9ff100efaafdbe3a63b2f146238a93cd6308ee6663ff7c2c),
(0x2bb0927932d8140e6a930cccc7827fe54071900d457dae4a3bded26c2839a4f4a041119e17f,0x1770d96c0a90172f4fc21669d9575e3b3f4120a06b41339ee9e89ad950cf1bd8ba790bb9f05,0x738ed2f365d130805545ad43646e21f32d18e95ab130c6fe3a62882fd86a3ee6b72851f493),
(0x7a1dc3eea41cc86299b2a952cb9d05e704898eb0c33c20a946663b0d56c68a3b2566e574d989de41,0x0,0x75e68e7477146b684539ea6f9635f9c6fca3cfc38214b0bc5c81cf110a3ce57676075dfa5a435931),
(0x32a12b67f55440654f4d440e3008c05a16732e3bd9023,0x0,0x0),
(0x20da6fcc0ff417e3eeb8ebff89e67f8499551bfa1d0937153b8b,0x0,0x67e43b51914ab610e844a53e2d608b3e0f228e8efff10499490),
(0x25584d14f6227728185c344379cccf66ecfcbdd291d0cd2dffe2d9,0x0,0x158117744e428ab7d252b28bd0b40b05f9563679c580a50daca9e5),
(0x28349c9c7d2d0300ae99e45454f538baf1120442037c0a1a24114278e5,0x5c8dd788300965e7fef7c048fa882cacabc0fcbd3d7dd67b391db5670,0xe2f1dff39aa451dc56f6045033b4fea24540d110b28de5e82da9cec8a),
(0x13834865ae5466557f1bd777e25631238706a871ed86db2bd3b14dbdabc3ccf6d11,0x6e472ffe8f0b5a73f7b17bbdd3098576c814adceec1a23eeac300f50f95cb562bd,0x50cae08fc5c17e8f80ae2db8ce430492afd4b2445581deed3b50d8c09995721461),
(0x4cd4ed105e6c52f0a47da0680b33617be4a96fbfb77333b997e8b3fc571dbd20ebd5,0x4c3f6d7d616973a819d1a077bf7367669dfa1cb6c4e26797ccab304b7e33b5f8b9e7,0x209457f84d9080ac342768ecb5c82f3951b66fb981a1f16e1d24834b76702fe34882),
(0x7a204372c0cd7e22753d41338baa5b05c90ab9b01273f5c59ce1b1a5be34396774e8ac993df97701,0x0,0x7147980c45f485be5e12ee965e2a69e5cad53537562c1641c3b20cbb52f66b3dedd3b175f2a04b9b),
(0x6fe9f46f37fde40de84f570f173d316037a45245e8033c7b,0x0,0x0),
(0x5187f093064a76a421bdccec8014911e03d92df73dda5770ab7,0x2e946b68d6490e0134c4891750cfd8faee1f1bedd6bc4ae46f0,0x2ad970f2720e0a9a8a9fd12c6e788324b2c56077220c177d22f),
(0x7ac979d51bf9d9e270d7733092e3a2d3d5d53033fe0ef0aedbd6432679b,0x77bc83b43f77779ab3ad3136ad182ed0148028bfc0e890b71e5b508717d,0x4624809a804331e5d47b7f964a486566a84b15234d6a3fdfc37bc934c6b),
(0x7ac979d51bf9d9e270d7733092e3a209c60c25c3cc861f18babe5a638ad3,0x4f4ead3bd206c35d71b0d4cbae1c3c926f408a30acbf050b07a66624032d,0x7a82eb0f782ebecd56c68a0aaa360d469c761172c89f13e9b162f81fdcd8),
(0x1705c6d7f53ed8da752865991b8aae703c44b520071b67a7abff2242aa259,0xbe26dc80d440b7aaf0d1f0f80ac044f59b95d6c9aad102bd421530e94abb,0x89477f7962518ac599bf2dbc9bebc3f172547229fe895621fe5ed31915c5),
(0x6c3f1a879f30885953aac7274e3f9878f5cd8fc5b58910240b749e93eeef2ef0ca3,0x3fad753732d7edfdd3c01b14179257b71cc7976618d0fbca3ec527804544b7986aa,0x2cfadef6191f8403c05591d104baa86cfd65aaa2fca8f802db5719cecfdf7484fab),
(0xd1ba4366c46e082d121ae1dc279b376a5c065972c544f08aa71242d5f85ff08b4f189,0x0,0xa3cd38fd16add0c5d53250a70192a8c0436ed64e7310f994b9a116af3627e4f6bc554),
(0x539036daf243d741f536b5fdb7c7d81460ad3b48be345451f073a9d219b7e27f094cdeb,0x3e05e77d6dc490190e9792aa3d2f2ad20989a93a3ac7cda02fe2c7f2c8cd0142c0be0,0xdf81035a8e37352b3f494784f1f88db03fa24547f21a08c892feb41a93c193046f4ba4),
(0xdf2e3b1cf6b884c905622d4d8897664b0a5d4b5c216dd5d504fbb33344cd71b29b1da19653c6eb,0x194510d426489bb44e7b25ac8aeef305db5ebb1056094d6856e05cda629d4e4a9eff0a42d56270,0x33c683847958955aafc9f8a4298d22c33c0f8b41f90ba3151736c2ead8c30c57ca8f404a3e7b48),
(0x7a0d4853d6ece89deef1b0c666b2cbf109ab0537a9cb39e6cd4352714d37b1c090fa8cd4c7e0bbc1,0x4313ff47d322d8d7acbb7c6a908e9f1a4f6077544fa1ddf3851804c0e0a6c4f4fb9547444fbe62f5,0x79f516c59ad7f96afcad2a0bd47a5f3342223fcc6e789be547af1fff3a827172b1a10cd42f117c15),
(0x153d28f2496720b28ee94066965387abbe4a16a76e88ac5e53,0x0,0x0),
(0x418b9f595421af6532782419742a89596c862d2e993f67b262c3301,0x0,0x91f6e838a6f06333c95ac05d83a8da431d7f1a39a7100a3b538ffb),
(0xc4a2de0bfc650e2f97686c4c5c7c83fe19bfa1942c8f05ebc113a91,0x0,0x8f0742284400d9279dce9020a2f73a84b643bf2ceb08806e74c5718),
(0x6765242da72559a727d0693f7ebc998b7c7b596bda32f04324f50a321cdd2e1,0x0,0x38e66ac35edfaa11df7ab4d608fe4a1e2bc2e2fe060233890ade870ecb9f3e6),
(0x16af227f76afa30f6af7b1a52358998a332cbf6df2f86c47b1fcfd972e4d757d12c45d,0x0,0x739768ff07f3dded753fb13c24e8c3300a485b05dbce9add204e391b723e69c783f20),
(0x7a28c2294794070ace24d84cb5435f58742785ca178b9025e68ad8fadae9b7ddb4f8a353457c9c81,0x0,0x6f3c5a34f06e192ebb3118ca71b3673693692c9c24af9f7f53e41d77d8a93a0031a4234879e9030d),
(0x180d10b4e7b4ee8258581266ee542ceabd4d5a502581b7ab,0x0,0x0),
(0x4460ab72c96f21e202248348a747a85c481623db9c7cc183570aef,0x9cfa41df8e8489229ab7b259b17e6d2701a31bfc8c7998cded0c9,0x3a080105e9c33941bc78f3269640f071beed19a834709394b20eac),
(0x16bb86adbd4a68a2e913fb2ea2df770d74605f9be7afe1c5d12dea78b425,0x157afff0dd86679b8a2389b229dd37e0b2d08550be501df7c4558fa0eb63,0xa98144ad076ff67c0641402277de77e76d69d120ebbf47b455a69f65718),
(0x5aee1ab6f529a28ba44fecba8b7ddd66b4e322ff801477f9fa4dcd8ffb5b,0x442710768658659b892f75ad84f47a639b638072de73870d1728e754a4bb,0x53f8b5a4adf1c75abea607c5f69319dbd6c6e4872113fa6169201b9d1ab3),
(0x348da6f8a540425265686ade5dc409e68d6904ded6cf186a6fc9748859347df5ec9,0x2edc399763f47ef80f4aca2b676fb6e0563a09eb54dd14532bd90d274667686dd4f,0x9eccb791e50822bce2989cf19400a12a62ba1791d5588a9d166b56f5221e057177),
(0x691b4df14a8084a4cad0d5bcbb8813cd18c91a6c7918f4e152d2a7f411487a2cef1,0x29734743c96e68bdf52a0c9cf94e3368064eec5b446cebf447ddae84556e4291c04,0x108923b7883bd695d6846944cfc66260b47f55a1dea31d7ca640d05a9e1f215e459),
(0x3d3a9151e984ddc2ac388be8d86f9defeaf96d9272355384fb0f07631f2be98574b1feb4d,0x0,0xffe232ca98564d627b6f005f74eb05f95b0028925912dd85200a17987a8b54588bf0d7d4),
(0x7a3b4146739afbebb66a4a5d6ec2a25c8926bb5a8b77fa17d2d727dfc9430d98c38ee17f2a867d81,0x108b1d59c68330237ffe362886b4e02455cbc6639476e488d5273a08ca512a43dd7d0561f14fc76e,0x769acb0e858a2ed6a4e00680d686050ceda57d96f5fa90d4df05c980ec5a43b6d1dc23c83a0571c4),
(0x327dc294f2031ba062af6f94f7b792874941b36be9cbee651,0x0,0x0),
(0x106ef9784d8978fc49410b3fb5b6de9defb00636383c57349b50b89,0x2acf15e192e1bbb37cb36590fe8a3968238fabc8bbb5cf3bf4daae,0xca25b3768353356c504969f7f329bf56a2339e0b48b021b7715620),
(0x5a2e3e954f8b05fc73d88a69d58003236d00e67e587e26014eaf19da13d51c41,0x32778455826dd3caff0e0a3fa64b3186dfc33ddc858cdb0b7ad7fa704d6b012e,0x414863fcf86c3b0205fd65cda56cd8b1dc3b8951de4ede16a8301272b2a8481a),
(0x809bede86ac1deca1f073a815abd73ecc9b3a4308b9c1bd770b3c2739bc88e3c481929,0x1ce717e2788f6d699f075df422246f62e341c27af9db54f374aa77f3106068fbf0cb7a,0x2794da7d34d640df3054b718c6b2b65a6502587ef57d2f584ec00566cbbd94e5acc842),
(0x28bb4077aa8a5f26421c6dc9f95e32d1aca2904c086d5f75f055e2ae9cf00c6265f739845b05a43f,0x2793d0fdfd7c1be6a7f275f083db9b812e2238909c1540659923034b90ca608a0ea92f1a98f0ad17,0x1a24718976806d7114d799ad4752a805873dccb34ed3a24b3420292ee6e9f96a601e59aa319bda66),
(0x7a31c166ff9f1d72c655495dec1a987505e7b0e48ce981a88aaeb4c553a547f0f8a450a1a018bfc1,0x0,0x415fda5425b08856d40eb550295effdfa899b116102e3ed60aee1f64aaa54fcc87cd8827b7776d5d),
(0x5593e9730f2089d669a27d9a4fb663e19c653ec4dcb94df,0x0,0x0),
(0x13c42437dae8a3e83799777ee8c2258205f704f6ed03c216ea6b,0x0,0x5bf5d7e3b58f765503d85e430c4583157c78dda8b4e66ed0cef),
(0x33111a13009ed03999184c50ab7952b341742e05ee397a2903bc6f599,0x0,0x2732721c5320efb3b9fd8b7efaf0a116ce477117c3674269b09eb2806),
(0x12ba1880d1ed3d39ef3d62146131c8ab37bc8f60dd3a59496d9c955bf7b75,0x0,0x2e829bc04954db8596c04f4b9bf7a2738aa67fcd10b40b29e04a0b958995),
(0xbe0ae598a1a25893125b99e5feef9286eab54599a5bdf4f060140699c6d48e5115627,0x0,0x44826447f9e1b22ddd1a50f7427f28a991456d82b14d61ad03ff504b4ad30a912edc3),
(0x7a38413d95975241b7caea8e2a2179d3a3cb1634ff66f9023b80cf240cc5258b61b47fc5d76ada81,0x431cf6cccc076f29936e671da1c4e29d402cf5bf9df5956ef22ef79fb42d1a951d41ba329ec40a31,0x76a15674458687f153f88c9515c0fad39c7bac045b5da4347396925f59b0ed632bfa7c83d73ff352),
(0xd92888bb0d01bc953c9271611d04a7a15d0f0969682413,0x0,0x0),
(0x34c970807ab667d23bc121e761f0569f10a8902b631ff31a99594423,0x15c0b1cbc4276be043728b86a450b44a585308efff7b41115b7199f9,0xecda4c8dc46a53e99810ebf6c80f43c807409930ee717254e001aed),
(0x49b0d0350d419170661684c4fd6c25bd2e67ff9db6d39fff11f44af4dd45dadf,0x2795f41c64321301d0d281950e7ee385ecb6fa0b24d9227fa75b60299d68d91c,0x270a623ff44ea18274af9f3a3e1969c3f5bfcd905922397dc84805d1506bf7ea),
(0x49671f64d8344fdef5b06e40386eb997602682c47c04d76b4745ad9693f3570f8d,0x1422fb23d25b32e4d9b1829c01f5403d3bbc938e9f39e1d0937aef7986320694e8,0xa70baebb1782ed2da3f6e4e01099258dea5aee65bdb3b48eb5a155b59fbfc4852),
(0xbaf48a5e0666885d474398fb935e858a26ad8a5d2c3b02876af27cc5b5e1e022740f3746131,0x4da05fee60495fa3011bea1c89660e5d19d4b2a0cf36a57dafbdd8b4aee410d82ec5922b792,0xb8ab18338d3562a21345849ee8e8f4b23dc8bbc5ef64d41a76c7ba6fd42e33000fee8353661),
(0x7a5043737e4f7e3888c2ef5b1d3cefbd6f887afd2f93364a50fdd796089be017826ec1696198fa41,0x1751ff74b088afb3b6abd89052b26c512a270d142e2244a81ba0538c090a2817ac510e99690d946b,0x2aaad76ef0756c8175e15b707afb1883f35fffc62fc2f442a21a8459b6d498c91802006a12ef5609),
(0x46acd1caff200960cd5fa8d8f64a0193beadf6ab0fac797,0x0,0x0),
(0x573df1fb6af4499b929be2830c596a3430e6e1e077c2353e8045,0x0,0x3964d53046bb5877ffd16e0538f3d9fd6de4a000f6892542fbf4),
(0x416e757c90373734adf4e9e2497f3d6318fac954be8d7c08f47b5,0x0,0x2a43ac59d7d80860a0433b533341b52b3baecf389980dee7baae),
(0x12f7a5f05f456e4c21341ea4f3d33f2aedfaef1dcc1073f6d1586b414f5d9,0x0,0x11200fd3b4f267caab92685d43dd146550df8a981c03cbecedeb8d63e4940),
(0x186edcd49c698b2db741887d924a1dbde2a0dc174827a997284a489b84574a64b,0x0,0xe1e4bba623e6f2cdcd0671bb50431275193fc098226aa3b5f356c1fafdf77624),
(0x3b140ff6163333878a1b7507a0b935ea1f2416114991a65ee373d7292c614a86b05,0x0,0xb4b654a15aaad2055c0262447f76433dc4571c82de8124cedcd3977417e8649973),
(0xf4436c2594e49cd5b7022307a050fc59ed65010ef0f99cbce340f4205f6c5e855214f160f1fe5,0x803206ce0dab1663d0bc7c894af508a5e2f3870503e5a95d17f6dafb841b9b10a6fb0e523a770,0xa9d8e2a3e81d2b96ede1eefeb3d68b4320544b59a98e5c9eed304d9c9f6f6a1012d9aef984da7),
(0x2dcca4470beadd68125066916e0f2f50dc82f0255fc5bfd0eacf8399d0d77ad4b730772214768f,0x0,0x1b1390190b434a46200a8a861f46dcd656d7f6a0fa077f9454f3f7b838dba465c3e243b3509f2f),
(0x7a5ec6edd3d7879210eed20c9210926c0d2dd9a3875822cdce42efefcb1ed46a1c4b0393cc5358c1,0x0,0x2923f00fe3b94302caa61b4ec2b566b1e9964220d3350a731de5526f492583a3d21e60481e51e17f),
(0xb435169cb5c6758334c3cc1033e89156096e2bbbbe69441,0x0,0x0),
(0x6f1f0cc15623ac0d05afb8614956a6ddf8704df778e3b3f6ac8d23,0x6ca34ab53d5d7a26b862ead76d1e9cf12fe677730b418e2d783c21,0x50cbd4c54c8eea9ffdc09dd5cb001652d158324a38f513c5d75c02),
(0x4651a612588292e03d9932ad9068b33f960924df69180aaa4a9e47f31,0x389a5b6d7f28d589ea3c3a5bd825e65e84c50006904300b4c2d9ce997,0x16d680f4aba411496dcf17e0f4dc489bc6202863c3200ef387456d84a),
(0x206bb70699964fcd73947c1bf77cec9ff47af2a5e9c3a8b12dd0a5febcd7b5d22cd1964d,0x0,0x18248a553277a32a4360fa17ecd46fa96e6ea68d5d1401757f1e3e6e5365a2cc856602e6),
(0x7a6147b11a0f67e79abae57aabf74e066bc9c9222f6cdbd19eff1c281d75578d1de28e6ead336fc1,0x1176fa328f7d818656d52276a5f61f9192a45d84a2bbc54eb9e821261426c300d7a5d595eee715a8,0x7997460976f2d9c2dfbdf3c62dc8c2095b879567bb331c15e06b0e101576e546f54026e9d3d24b0d),
(0x5c5de958fb976042d11c2c4e48cd1bda25822e617ad68993,0x0,0x0),
(0x6800bdfe714932233bf3f8e322d125eabdf73b95939e13fc5db,0x0,0x449504fca9594093b4e85cfc4a545a26ade55d64fbe2f610dab),
(0x31cc24d87bbfaa65296bc00217cb9c5a84a7875a0153a2dd54eeded29,0x89b754e309dd096db6a80c910e4b9ac0333ff88cf8be3ff60b845c16,0x2c7cea99ea5478927e8a0ca8404082d22f845a8a283975dd5aeb96da6),
(0xdc16b018896de9a77a41286d400af3ec42fb6053823036ba6ca42b6133e5,0x0,0x4c0f7a1c8f473ab32b278fd175ec36b3b27587b5667d737d8eeca35a93fe),
(0x9b6d142a05ee631f6e139b6dfdf7f41fafaf94ecf071454f075a8523f554e156c5,0x40a9678827cba1a51db759d97c18d50ad1ef821996d57cc5b2a2c15ebc9c0b761c,0x4430babdabdc1cdfad789072e2e4e986c843de40d9d7e5a282a2c1b0288919a2f0),
(0x1d2473c7e11cb295e4a3ad249f9e7dc5f0e8b79e4a698137fa1ecb5d993ad67b53d,0x0,0xcbf9d077aef97a9111d6e4448c1506d0bd498146147e8d26c755b0d4bf2bc4c73e),
(0x4791dce7ca1d3bc8b824b3cbf9910224ab20a679e912e8d8467bb45bc9cfa30652a9b937,0x0,0x15e6c8b53d6c7d94687fb16c03bb40f36d28f42b69b18dc89644842d7dd4416d9e4d0396),
(0xa31fb165e477d76c1fc9e889f096f567aa9cb82a126aaf4d88559169777714e52ad193d53ddf1eb,0x1412a2b8d5d8e1355d83281781bcdb66060ec1933c87ea7f381958195d348a7714fa698113c2d69,0x62b56fda21b650b52adf9104c089fb3fa26cf6e14f57b46ea147f5d18120d5b12e7fff63fcd22be),
(0x7a57c50c6b59e19117d76e677471380dbff58a1e33c3ffee27570134422bcc0137c3fe1c32d6e981,0x6eeba45ffab0180d787c7cdb44fbbb5ab2381eeaf8c300f26ea81c59bd00e456a5b3064e0a68cc1b,0x280f43cb8eea7ba7911fefa8a6f3496a2731773bfe3e141f58664d2423e3c9fe2ef9f9dc8745830b),
(0x9c4deea417267f59df4474f23d0c7a486fe6aa9a8a1,0x0,0x0),
(0x1ef018da295949bce9a90e0ae806a5138765b1faa9581356dfcf21,0x15c0fe22f7b38d08b2a9622dce258c12982c95a0ffec8ff5fb0f5a,0xb4815610a6446455ca2865de163aa3e476d41d8c892c408028676),
(0xde98308f05a7eecd3898d88cf04e8afa0bf68252041f40080ffcb1c3f9,0xcdbbdd1eda4e3fae5f128881a9df0ba656456e9b820527a7a67a9bdf73,0x5cb7518fe696c7b1948eadf73affb4e7d3b4cf361197e8d8d6b3e5c846),
(0x10372346e2a2c178d87b857803d49fc11f17fa08dd097a21535bc64e939511fb0502085b,0xde2320571d8993da3382135393e5da6052034a0ed104abdaa57df2f81d8909525ca0eda,0x4bef6612ef009c22b36a8651aebd81592c58379f51c9a39ba7989514b197f6acf21e2a5),
(0x2f7fc351d0380902e1023383021880c64ff8d7cdb39e7e5457b895358e07e64e6fd0225673f25,0x16909ed8e707e2c5649e59d2cef1d18138db34ed68b7198db0d5cd4682c3a88f06dd59ee370a5,0xab7567020049dc6767446c7113d8959e79a400efc84c28d769bb4768abdd6e45b64807be09d8),
(0x7a51c3bc6f744d34a9f0eb271f25999eb17191bd0062bd09b12364c7790b870b850f48e98bca0bc1,0x78fe2917ffdd3ed30e66ec6f46b0825588fa5083a9d6fbc0e8e1bfe7872d2139b91071a33c4209d9,0x66c050bbe2f967a4dabc6da7345275902b045099da67a3817ed8bc656b0dc6071a00c5ec0fa22306),
(0x1ccaafe15f430c7294ba5a983a225c841b571da55c5657,0x0,0x0),
(0x1e11dd6e93a8062786c3ca62f73703a9ed429731b70f017d2234d,0x0,0xaa105746afa4165ef456946537bba65978e968e8ef9552a2e38c),
(0x26960ab641e7af8dbe95c3f7c89d15898763802959f9384014fe20d85,0x0,0x52435410d2de36e880554db2913bb4e674f10bd8c5914f138709f12e),
(0x446ffaecb8f8e9a1b012a9e276a20891ff26d75e6f8101a2b2ea6188e16e4d79,0x18285d6f22cf0c30c92980ca7fcc976226d8bca999ed9c19f121692a42782963,0x35eab8d337155cc0166b9e169e388713d94b27710c0ac5cd00f43133bd5c0bdb),
(0x11cfa4addba3c7cdb472db76901feb7affc44f395c766e96726d6fc188480a4af01,0x4a7fdcd66c4073133f79df2303e4925af68e7b20b73d186ef0c3be93cfbda63304,0x665936368b5951262021f4a1c02fd601b80b77f675b6bc1795c3658d369dae5691),
(0x7a61c7d9a18e259f2d4ecffb65231a57a3f649061c8024327f32e404aac05da6232ad0f45f5951c1,0x0,0x2b85ee6693cc55a4e8a3649c3016b8ee126108d0df1fc2ab209171cddd61ade38ae5c38a4aabddaf),
(0x4f116d913147d0eaa7dac1188d30ecb9817907c11f0369,0x0,0x0),
(0x9aae973a07c97fabdf6a4abb97570a73d24e7a695df24fc1c661,0x1f338834a224369be9e312d02a73f9e6c140d3f1f378d89fb268,0x97c60facadcd1a0ac54e180561afc0a89016bd8eb3dcc9710c03),
(0x1bb5ff4c47c16178ddc51a1da185c45678ba1aea2014ee7714d4552b5,0x25dc3c76c154bb7498b434ea2819eedb8ad1d99d866393809b41b988,0x12d7ec61f7cc210a7fb65e2a4b34b8cae04849e88e9d2365af2cd5815),
(0x17ac4f39359a671c2d9255d5852201e8dd3585fc8b13963f9dd1fe0775a13ad05d9d9,0x0,0xec4320d47be906340158b2215c7f88a82870c05ee1a1e8d53de40ee8bfcb19232494),
(0xaafb2866e38cadcdabdfe586fb36890545fd36041255c6302e89c1826bf24d460070debafad,0x3b4ee56e31ee2c4b728da5845a5111ff53b46784551dab9cfb4f374ed769d6e3c9b6da9b228,0x4e89ba4fb68c5cfd0a6fa64a6b2f7c48e4d190d7093169d37045b482d52866c74366b6e263e),
(0x7a6448aba66273697948050cdf52c995065980ea6a1fe61dfd501bc49bc531d05bd0cf87f4808d41,0x4402ccb7c3ea2c7c33d1cb54cb100f2c9788232258d4dd33fac9b713db157b8bba5b02cb721ad301,0x1a876bbbf6e9321e21ebc4977d6a1076c56b73d8307cc8e04b85731097d562ac0943e6e68505b23e),
(0x2a3818435d129039986e2c5f549d14be2f7edbc15ccb0449a9,0x0,0x0),
(0x5006722731f15471e7755d1e62cf1b8d7db83a3469c2cf450409aaecb,0x0,0x67a4b2fca9b16f6197cd428aa6f564e11b44be43e722116cee7b6981),
(0x15a3e96edfa3f1637a61d550a4d26f975526668e4bebb40c18f40a53a8c0e28c867,0x0,0x2c92f2842235ff0ca244b15980d1a635ae93513a5a2550e997debf49766faad949),
(0xea2ba28d74a5d8a3a4dd887a968be2e863d58c1a766bc7dddf8623ad9eabd56f69bbab,0x0,0x76acf32e0eb8d3ab3e9c7751c8901135d0f58806fe023299fc8dbfcc2e4779ec9594e),
(0x7a76d03bc2a60c9450abcac7fb28537506c82b28ace351f10cd82ee04b914448819722ce255e87c1,0x0,0x485dbf458f64945fd5b8ff4e44cda14e119ac1fefd23185797b2a6172969fa3a739246fe32ce4831),
(0x48003919ee11f1663f175e7ab9e0acdbfcdb89,0x0,0x0),
(0x5be4a1f231794a1cb0828fd6014db053facf666aa4374e1f615,0x22494112f3d99e414803b2f8a5268ee42f19d82a3a1ab8bd670,0x12bb143ac8e1121109fd5881bd33643cf8298d2b91911a0884a),
(0x3a5028846de5968736b33c40ac291c451dbe820b503f37613bb7a5cbc1d,0xa592cda7c26e853a822198ca14b465b1719226f7a4154e27d1d7341063,0x30060b65ed5db45ed3eb5eccbcdc5ed2911ec7e1d82adc5096c693b5fd5),
(0x2d21495b7d8d4f1f653577018d3d50fc9dce89fb6f6b1396ba0e00c9197acd,0x20d92399fe181945467b125eab9023ae64003acc30256bbc41477ed80bce8d,0x599c626256f4ea262b79b4474e1c23391a8af0994ad3f494203ee2734dfd7),
(0x1a63c0d741b08b4e49bc7d70a648e4c5555e75698944c4a6cffcc5194a1551cc669,0xc5235a583de14e7f832af39c64b8394efdf80a44fb6cba8d756bd836500592576a,0xe8c1097e468e059861780333c7e516190fd1a6b2eee7ad40c91f0f03fd08740d72),
(0x16694d95be57263a17224d569213811a6eb88b37575873bacea275e38a99c6e6ecd5f2f9,0x7f90d5a51eab65f0fb37d8ab4f2b24325b03729979a1e671eb27b8c8563cad7a046be6e,0xa1cd550029d43871b936498cbc07452acc0546a78f0fff17daea0a8b303618b4f4a0015),
(0x326cee90ec441602b40d2e02c8abe27b791f1e0317e7746654fb136293ae01155589d9e81,0x17a1a799f4a6a48918b0bb92384059032aa75f8e1ea2621c90ee73ee3e3c07ea74596c4a6,0x27c7b6231c3151a1faa91874245c5277c54a26b1df8f209fbfa5b0ebf91eed10e25babb1),
(0x7a66c989f4f709592e39e6034137483b36716175f23f38924cba595a3edde120bad79d93d1bf4dc1,0x63640f76763d007d90cedded8016aef941e694b2cbf9cbe6cf0424e98db62aee1045049fb40ee262,0xd64a4f4efd9d474ec2b22167d42b13919957d9c6e9abbde8165e284be72b534c60bbefcdd2c3720),
(0x3b7f6ada414cb9d5133da722453e8044937c7aa214dfc6d,0x0,0x0),
(0x522d81204ab34c1a1ecd6ba9bfb78ca480983afda52a501fdf1129,0x35fbc89688de7a9be3cc4f17005d3443770da2ca479785092470ea,0x14dcb9b0e93dd036efde28d3e4f25e33ceb9a64fa4c65263fe4661),
(0x10f79fb3661465843ba09b4cf012bc5da4d96c51f89c8a5582b0afab2b1,0x2bd91ef8aca9246234ad03a3c2ed5d511c122c78d1728f3904ffbad549,0x97ac8384abd3810bd651604db7a070cb00fcc24dd623e5c8cb1f448410),
(0x295b954548d1b77251577a8b892daa59081d55f39985c06f68be8c499f45,0x0,0x1f8d6b174971074c3b88c6d7fad96d5397c576357c4c6b74c2a4b2214e6e),
(0xcdf35f4414aed553f5af6eedfa0cb6db58da3a384edaa2d13824e077f8a299b,0x0,0xc295c86a8d2ce6d820e9da7845f934851c353e9aa74bdddb68851db052fa070),
(0x953406232b88ad62a3dea637a7ddc8e1c3140c1a6636813f1b64b0157dd496b346fd47,0x0,0x22ac01f89760ac88213b395fe776346d6a9ee4e40d8199340b3ea60488db32a8c94918),
(0x2c4b71d270ec937948a6195885d5d7a305e93ce41e49faaec8303ebd42a290c5d4c90527,0x0,0x1478283815bf335069a08dd936c41b97d769e3b921d0492c562090dbbd12fc0571bcca9),
(0x1afdf95c3cd029dde8453771f18e4f67579a2425d400047faefc41d60576e4b874c86fca97,0x0,0x155c814470e1ddd4d926d8055a7de8efb7421c51dfa583324452a86db811a049edb4b2327d),
(0x35482d36b24f4d54f99a79e59d3ad1ffd7edd6a3e705eb73e31f8ea017cef33cc552c5ba464717,0x0,0x4321e4d1a5fc1a401bb59867ac20dd4e87e5e53a2900f6969664dad24fac0780b917d1e474a5a),
(0xa32d0a778212dcd43c69154f3184231f8548615ba3f62332d1839fd76db8ba81d8efe010ff3b3f7,0x0,0x83731865424fba66b1638262b2db2d1c8d495a64846c492ac75e1d726db2554ed237c0ca95a2ca0),
(0x7a61c7d9a18e259f2d4ecffb65231a57a3f649061c8024327f32e40edf5239ee9d1c6705c91a51c1,0x0,0x487cf902ff075ad73b8781209c2fe40efb32ec4f8db84e4c7d88ab655d2b8f45cc99bcc424a85f1b),
(0x9485da34026ec0bc72725f4debae2ed8fc64c79d9689b8315,0x0,0x0),
(0x31ad451ba5504b3707c781206f5004ee391d99b3a1fdfd61176d,0x276f34132a103694aaced64ee01ffb02f50acb8415b5ffb5e285,0x27cef4d530e9c47eb1c8139e619e83a24e64c234e1c143bee57),
(0xbacc0bba93f1679170d8df72205d6ca78a156cdbeaa2251e43a6d928c70e878fdf43,0x7a2e97273047e5323da514dbd19e9c71c733aa9ff9c21f60ad41ece93693b62d89df,0xc98b10772973fe8037113f08df9612b5da8fe76c76ffa140041069f60fd464a650a),
(0xb025bf8fa5680e568df48f3171016f20ab1a2d062ea6c57ea4b36582b12d1d284065b9063,0x22517a49ee1f27fe969b0703ef827293bbeb3ade61924b8a1cd17fab2ac25d66b40de4b0d,0x1ed444d3ba47caf7b864e37797819793389043fb702ddcdfe8b2d14c940c9e5f3af3ede7a),
(0x2c096fe3e95a0395a37d23cc5c405bc82ac68140ebb0cfab8ed8972f61a7b1d0cdbd518e7f,0x0,0x2b24d5b91b14776b3d746c505117452c6bce57341c60354c61ea0d0071f92169d7e3be787c),
(0x7a86d8e524f8def9b545131edecc64aef9fe54c7d77107e5dd9599af65589273b8cf00ac1fa881c1,0x0,0x6bf439269b5d3339683a9e427e08fafc42d8e7bbd005349fc3af66b681a058bc0d479eb805baa998),
(0x9123b015105a7c91dd4ff70672b4d6e727497a7b4c9fb0b49,0x0,0x0),
(0x254317ff34c9fc32af715c13e3b7604ab75c4e9ecdb6163dd1492b8b3,0x0,0xf24161f55651e53acb05039dda04569c576e65d59ce6655e93236f59),
(0x1580e3aca7a368b4a58e281780d0f9b19e07480299f635b6726eb443074ff4b245d,0x0,0x130cc0b597cf7c8f3014e44b870c69ab043b999acdca8b52dae15078b4b065af998),
(0xc5db6edf20780dea294d81e441c2d179c99fe0b637d27159bc02b21be83f77565c60f3,0x844109300f04f8195db2392ec6e5deca44764397d934492fed0ffdd8ebd02334302398,0x37cb522acd24fce50340a92a8001e640b7a6fbb349e9a95795d853e5de08e0600bafd9),
(0x7a79d1b52785e613b9c06a35b58febf33115f2c23fbd58e95f3102e6e74d8a41d3ec0bf1df0882c1,0x23204016187e23e05dbea28a842aed7b844dfb2dd1b57957aeec0dde1fd4d92ec5f814fa5eccbed5,0xc5d9adf0822311710ab30933dafba1bc2a055895a4c466bf0cff0689adc15cbeec32b3ee51206c4),
(0x2eb8a78937cb13d56e7665be85ba550d154548ad7c3513313b,0x0,0x0),
(0x5bc37457b1e5a0bb538e6e19773278ef812cfba3b262849969e23c61,0x0,0x57bd796de755e60ab18f60b87e52e28e220e6f177742d5758037cad3),
(0x16f0dd15ec79682ed4e39b865dcc9371ba2ceb86c6aa1602b615b81e9,0x61941caf648d13fe516cdd8f318c2643fe380b7c42c97c0d0e005023,0x204f0e169477452907efa0981b14ec0002608486305c95fb6cc9fa01),
(0x81c0202da458e2d430f8d6fee50c046a5e4c58b01deadde7395a370fca69722a707,0xff9c149461062d8e288613932e099243af51aaef69452084309a97b1a04290ba1b,0x719b79ceac9e9bbb3c903cba53686c8d7c80f55b0b0a65c35bd59868abf5beab710),
(0x2d32c68f91387afa324c0f51f2570f61e2ffaf823e1c9b3df61e31f51ecbc7a4744c5bff9,0xf5b01d8fdd568acf7cfe2768b15490a220ea5a57e5ee184f033987feaf2aece925f320a0,0xf781d32938991d383ca0b22ea7b54e925c6efeebe1d7aca61d060a6350b5f5bc67cc96c7),
(0x7a8e5da1f571eb55086a2d55f8bf0493a2468315de7dbc15a99f9f04a15f11f31e6e9a6486f26fc1,0x4879cbb2c7c2d3cd703abf86a8d7603337d39ddf934c8b61725bdd14dde0002dd7f8643670e1e719,0x3fc195df34015962d20599054383958b318ecaa2826952d33f1a608b05bd06de7eb61bdac33cb8f3),
(0x259f1c017cc109570672ac0e9599fea62bd74135dafc7a44b79,0x0,0x0),
(0x70dd540476431c051358042bbbf1080a296a06afee01acab5e3,0x1d3ff8f04cb93cd13fe7ac6e764a5a9ad9148a9253cc55637e9,0x29ef92998da5a4cfa717e72873da9382f67d075e247bb07f9ac),
(0x1ec0a72dfc791eb17a87a5cfe01cbaf9a5f4e792b8093d7e0e99ff91fecdf,0x40783991a9a0a2e7181f9d834bb448e4e627c516b73a92789550c49248b6,0x15a8d849b78feb77b39753dc0bbf19bb0556e18e5bc8790315ec509d453eb),
(0x300d0537da7d3ff54f73f314ce2ce430714221e916a7529e532badd04738dd,0x1cefff94178fdd8be10a11c63ac6f52f89bc849551addf82f196561ce7fc6c,0x119f78c1bc820744449689ad8e1c6ffc467ed3e9d93340cb63943bedf92c00),
(0x1ef384410f8fd03346fadfcd3643ad7369872002e6534477240012019be9aa88bca4092d,0x17015b7360584dd0e0953877e5f64a43b58c3a0c899180933dcd978cc148697e093fd925,0x175bad9f3335d850ef049dc6a3ddbb8130b66187be34d9bc2a4c768f31dd64daf4debbae),
(0x3de708821f1fa0668df5bf9a6c875ae6d30f38e2e572ceb8af11134c6980ff211427b7c3,0x15bbdd04f07646420f4b55b15626a4b1be5ad780b0368709e8bae5e4a4762ea60b4fd607,0x26c16cfc43c70179babe1da976e8a56cf7f1746ea4932586ef1ed512c2c0dc89edd4aa49),
(0x3de708821f1fa0668df5bf9a6c875ae6d30f652a6dddb9ef2a408dc3fdd0c7927b7c61b45,0x0,0xd8ca3017b45065b8a3f8e74140a5d7809342ad9008151e7a299b3717a3b4bf40050c3f38),
(0x7a87d98074de929747590595079925a48953aae4c64f9a6e648c8974fb0524d76947d8fe6b029381,0x44202b62a453f7bb48b4afdae6bb82d3d14d2c06b72e1ae31b7d64def6e5dcd2116449c235206ed,0x6c1d7aec021b963dc409548965da8026e00471c42e0517c6e7d920266311747a329c1b5b1b5d7b5e),
(0xd4f766b3cdad96d40a4bcab303a7ba7193a6bc37677a9ae3,0x0,0x0),
(0x5adac51ecaa6d1e1ee876ce678ebe592b966c6d564178a18a2cd8e27,0x0,0x22ba08231dcdfdd1b0f56c82786e7db2f5149650fc97c6f42620c71d),
(0x612bc6f389c80c00a1d22a40fbc04f6b94ee0090647c654ffb2cec8c3db1e7e70d,0x0,0x3092f75343f6e71c4812db80564d86f5c0ce6f72d829f87b696fa95daeb4516a98),
(0x7363fc41339d8e40c029922d2af45e4fbe40ff4fbe4cc8da34ed5597aa40790d76f,0x0,0x220cb274bf816363ddf5e323d74fff4c6090daabe32f1aac26f7694c90731a95466),
(0xc606402a474f8311521435f7db1a6c2563979e232292395627795e4ff6fef3f9afbfcaae94f,0x0,0xa7e46ba96775cd43a831a7cadeba54a2bcd5769c013dae3c0b8dbe26061a5ae785c3c8df395),
(0x7a9b66de7943cbace36d6bd7da424297508313e254cca9664a2f36c4661213d7485e1e08919f3e81,0x0,0x366d5ed7d00a81151c78e87ee39d092e046f60890d8b929b0e26d95cd7c0e792ce5dadb1efae5b73),
(0xca083686403ea72790baeaaba17899a72514c13799,0x0,0x0),
(0x3cedc9d6d2195f919b6767c078b67bc221af4d82192bd265aa53,0x0,0x43f29c7d8070cb5b86bdba64803abd052e0c72e1ebdb3e08879),
(0x78d5c5ee5d23fa1c91270f2f2265633e7b6c3eaacdb61f3876a459e5,0x0,0x16c02a4fad1633f83dd508c577e41376213e713cf7e9c0bccbf382da),
(0xf38ee2f473bc84219492ba9b015465b2d3b1a9217647af8758a728bc67,0x0,0x82708d1cc58845b6cd70b19555ef52438e1a96f48d93735099e94e7878),
(0x13e1088c1db641f4d1a55dd508c2c8745f1b5ba90829865b307f94626a3b93,0x0,0xc68b62ecaaec4f2f8174136aaa193e3d1154cb2ac895033bac9b48c6dd6be),
(0x34bec20cbd49b8ca934d339221a9c99c0038a527e2136b3dfcfd7b1532a5cb1b4f,0x0,0x1febb171e225a2580c6f310154443cff4f7beb67f9bf70587c89631a045651ee29),
(0x2a19440a2281ac1fa1a7359a11e1cff404f5329d2b7c3753c5af3b2037273caeee4da49,0x1633cf82c32468229f9783b64a0cd90b3ad0160eb26eddc52ef18c6143474f4a192b990,0x1d9e13c1e49b1e9bb1f3d45a3a955bc356291d9bfc5499fabc6b685a845fbc8cf6437fe),
(0x7a9ce804b6d7733c24f13a9e7a4f75e253749d6dad0ad251658d6dd67db0fda4255269c0afbcb501,0x2f60bd773eeb071bdfe6f26bbd1ccd10582d74ad54b97b3129237f949cae518ad9ad16875ac8014d,0x59f1c9754fe80cf7d62964038fd162c4a405189f73fced627c162f3c90586ee143ce449ab55ecdd8),
(0xeac5853c08586791a0cf560023e5a789b1e62688168b,0x0,0x0),
(0x9935395c329cf9803156d1a601c6a9d72abd177b1e3215151c8f39ab,0x0,0x6ff27f61e8dcb0f7a0b048538154a9cea020c8ca63da0f0137de3bdc),
(0xd8ec7d3ede52f091b441b4958df457778a260e17d71b1e8fcb31754ca321fb,0xb4f0f516b07adec703ef36b902b0674a3935386a39cd81dddd82fa908417ce,0x3768cddeece0a09d19d18f3973f1f37efa58a0d716debd22d3e52a04c75dd7),
(0x344d7f868df30307c86009a104ebcbb6768b6e389147cba7e0557f4c4ceec2664928f7afd9,0x2d27b196107b18a1e5f1d1fc96d7f383c451be6821d3819638fadfbc840fc7c6c524f8b3,0x3266a674cec6f8e41a8b30752ba1341e201fbeccfdbaf96fc1f415c48d71947a1510491ef9),
(0xd890e40923c2388c39ada7deb860577f82d955cc8e1962c37b942992c6bfd694003ba2deb955,0x590848c3213e4d450d17947efde995dcbb36713cb1b22ac45514be05dfa341605dd12f98744a,0x4fa2ed7d3f26db95691e3113a0f6a08fc23bf8b3d2b6e70294184f40129dacf0233de49e526),
(0x7a9fea5e7cd354ecc618a7f147fded0b1f22f767753ef91e4a01aa7a51dcefe95e98670876031081,0x4d781a6908e137aecf276a5b694cb2787d5fbc65a335256a015bfa182a9229403dcb9a8b26292794,0x4efc4ef930f4d75c10760dfc374265edba38f7f53c6d40e454e793166abfba027b4f2797682042),
(0x2e7e0308f5c7569d4bf4ff675a7bb2945e1e1e8bd66128a3c09,0x0,0x0),
(0x4585835d111895d12a65b0bd9df6ca38e5087fb1e0d87f1e32cdf629,0x392bf79d144b7fae9faeb19ac830918247e2c0b5697767b1521c96a2,0x145c47636d5228fde5d81e26aee4e9d9e733fb8bff992b8d251c49d0),
(0x13f4cab4dcda8dce43b8379c5170928e62b0bce2e48f66698642470d55be93db9,0x59bafa18f24c70d0dfd3b6a4f310602aad6226bed00539f050e40b98254f4e5b,0x264979c8d69469c74d9ef8233b326f6d3f343f91cf091af8701a66088a77ac7e),
(0x43d252477519ec4d370d62a22276202a6968aecab788d6cbc03d1100dcedfd49e29d795,0x3ea71b69f5b31c1099495cfea95afc9526f4a5a0945430ead1fb9bee6adb83ae2b0a485,0x203b090e245d9b4134d6e3667c1c22390294b42381371d4ed1dd86e6695a0b0d933c3a),
(0x3cbe36c10fd91fab87f674fec66d5bfefc384b51bccabb85175e361a6a03cc2a770a7a31273,0x2a8ea4230945f78656302e9f27c63453272cce4a94b40d599278ded7aa6150a5dc2a164f06a,0x34e00c242399decc2945f1bbe656e3cfccd5f0eff29d0274400e2f6548044b50bdf33b62931),
(0x7aa9f2b46a87aa5d04a2109ecc862f5660671311f727e856c5d9de9f6f09ce10a05a701449b9b4c1,0x7332a6fd09226d4f8ea92658ef5446b25ef40ba9d51c664a57e3282cb4ae755c05df189da37162da,0x419fb8cd55912ce60c165eaf02b21b6c4098ef7414d022c8db5379e4bc19bb5c7505a138c97ed1ba),
(0x7e01863b93ade695247952631a78cff4a1727f37f5,0x0,0x0),
(0x161137fbdd9a273b17b5aa019b9197c627036a67425265554744adc79,0x0,0x78bb9b039b27e8dbe4f7a349a92de78e5fd7ad7925c46a75c354d925),
(0x4233a7f398ce75b14720fe04d2b4ea17e6220703e5634e4584cd6f4c3,0x0,0x1a65917f3c375213409fadfdebea47a0cfe92dd2c11bba2554640be90),
(0x2b540b27f3cba883e2d045e7b9ebcf7ee777ffd70a29012aae415725aded087eb5,0x0,0x2318dfb59dab330e4dd400eb49d1834d1591e91c9a5c160659823c0cb1d9f1b533),
(0x1c89aaf00be657312d9dd8e8d20b026d9d3057b82de40449e9ab7cd3459a98cc7fd49fc09,0x0,0x178a584bacf6445f4c2a9a5c99f8b614ea90ae244d153924a00a00a6d3d70ebbdd8d7a2dd),
(0x7aa2ecc9fc3bd5e1e58ef9e4a1a5cb7d7381692981fe927be2bd0dc19aa524d344e0e7deec200d41,0x1c10967fb2ea3a0a36f82edf38eb0386047efdb189635d5d6aada2d273a6302daa6df4885c0a9d0f,0x91c7cae392cb7c1f20466969768536892d102a6cd3c818ecebaae9f191a2a8f93782ae76cff0587),
(0x469c47d9b659d946e085cfbd1eab2a8a164668935b866c0c17,0x0,0x0),
(0x9009681dda73832b2679848cdd33dc07b76fc401f86fa782ff946c787,0x0,0x64f4c3430590446555fae854a2dd558834f0598894fc7839e4a6365bb),
(0xc5bed6becadd2b8867800f931432269db65de11f094feb0ab9a5a8cc3cc6602cd3,0x0,0x7301c381281b069080156452a4cca3769cc360daa7b3c5ad938331930c94068b73),
(0x188a0b9ecd63655ffc175d53091f915e1b10683bfd49d9e6679b2f96b46714d0f12b46c32ae43,0x2e6f7f8f4211c5bea2d28efc0a62749bbe7c62ffb12a66c49a3d984ae90b37d9e0dbadb17371,0x2c127ada9ce0b4ff9d88d17ad66022efc9d2d1b2eb0b223072d0747907aeb342ef40608b7049),
(0x7ac007c08c4482c8f2729fc3ac52f8984c414266cd6411509ff10cd273478ee4fbf8ff3034912c81,0x6ebdbf0ec725b5d3862e06e67971abda68d74c3974b351a638dfb54c0ee89a9b1cb952d8a74683e2,0x3695d14cbb6d2195758c455d3195c332f8b439809a7ef8c693a4ae9265a08ae37f0e057ec4ad2fcb),
(0x2674ddca137b1da332b6f474d1d28f3b3f0e5875a512a3,0x0,0x0),
(0x89ba6cade9ea36bae41ab77692c6a370fa30388c7e2dcd525a5ab,0x0,0x1445370fa5cc575d22f955487dba259512fb96c3bf3232961b81e),
(0x1b543675412c7a7dd23a5a032c8fe4a1f406af36eb1d99054f08e11ce23b5,0x0,0xa4992e1c73c967b07717240ff5013170dbfb857d57bdd897347c09e1289b),
(0x16346c3f44f423863acf69229434e9c15d63f64fa128e7fe1e82a4fa71f759,0x0,0x822c2b6af42a43af9dce1f25896f6e4cf750ce57051082ebcaaf20c7982a4),
(0x6c40f2fb341a7c709716cd7f24ab36dd313e4e93d608e7c89a6020116cec417a65,0x0,0x169741dc3df4c9fd0705ba69a39093c6bb73cdbfacc8bd4550ed2fdd33a86a8eb2),
(0xa66c1d44edf6a119511b926f3aabb91517bb81c099dfdf7225cf0afd779b24d2a88c544378bb,0xa10cdac452a7c3b99285dbffa69eeecbd19c7f69ee776a6bbe57123b8ef19b11216e9145326,0x5140395c7ff93441b414121d8467c54fb5744886d0c8a601683461068c9d1c293b7ef31b4fb9),
(0x7abc03a5f1aebed6f7bce1825fb8dcc2fa3c9cb403f6a3161cee81c75f1f022ae6aa1e6a0fbcf701,0x60a7a5705f870eb5d41ba6a1862e43637cae1e33bfc372217c03075588e013d345830d121bbe47c6,0x456ccf3d57075d23d6f7d544ba6d6e76ae3617b03aae83939f71422b425583f45823744dfb940008),
(0x2f9d6126b01f73d747b1a0eba63a2b1f886a7b655ab6bea16b,0x0,0x0),
(0x103d14744999ef3204823b9755d45b9b9baf7eccdd5f35efd0ad14a74ab,0xa24fa00b9309b11cdb7509bee4607b3c47ad1d7530d302526d98172db3,0x70b5879fe4976e4127fce197f0a9ae1c64594abb8dd1a981a8df294210),
(0x4b28016bd9292f5b597813f781e09164376ea769559c157e8ba50633ea9ca35,0xc3a603ca352b71c524d2ec207ff2d43d7a0197e28471926b6666c5f7cb4f1,0x30c09cf6e09d5f6d0a41f16293bf1f68a70b51ef7784ca8bb048e4db9f20636),
(0xbd7d4fb9ec672a4900de5e7531b93fa115c9f88ea97717136b6c222ef662fab4b4fa5,0x97574147bb2da6ce02cdcaa79f19875a765aab3162d4057a1de3fc688e30b5f8c4a29,0x9ea3f59295224a365ec1ae50382b21a7c1e912592e58f05d30ffa8cdb1c9449a3219d),
(0xb49b6ffd3552544d94d3f207b36490a588c399be9091a40e9b43d26c944e6ff22f45093f,0x4541ae9ca7fb305893bded0a74f2c7008f088b03edfc6b99003db3215517e26ba3c587d9,0x815a08e01d2904e1120d50f76594d9e4e2dc1dc362bd191b77794d2addfc446defb4d765),
(0x7ad11a9180f7bd4721d0897e655a8e68d228444cd2f6394f6d89aa714224824271211e7632eda181,0x0,0x7837ae2582c9470a8caebd788910afc46d90e8e07ed2dcc1f6f05c75693b4e1fa42a99691e9d7795),
(0x165eece97c2af722a1953aed27d4add6d3f730b753f73bf5177,0x0,0x0),
(0x22204fdbdd46903645e6d7d74f78e72990c3f03f8520c1a0062f5cb9601bba1,0x0,0x7f3e40d170fbba81c3dedf21b07d50f98717f1423b6a69fcdc7b996a16e01),
(0x9704df8666b180b4bccc324fc7a7776ef41c5f3d2fba80093e62ed851588291c7e9,0x0,0x15e480666c7c56c7e93282eea956b5d6bdbd3e26cc15e47affb6db6d6958da49ba0),
(0x12e09bf0ccd6301697998649f8f4eeedde12a3a3d3ad093e9e6c211e0f5983fd6349,0xcc8ad1b37f3dee1a0c71874bddac4ec2198863eba9dd7676dae44fe2a908d536e6e,0xdcf4c6625e808b2877079f0f9d925bbb5d46741feb796376eae616f86a6b8d5d962),
(0x24fcec4c0fba64f52446a6298cb71aef3eb17dd53dcfc26989f0dea80b5e5507123279ad,0x18810990b90157d4f31c7da6ac91809446550abd705d8ddd3d61bd58636caa1550f2d09b,0x77e419bd801897928b6b28a0cf86f588c18a5b6eb72828ce6528a2afd5815463ba5ef86),
(0x11ecd2439c5f448d0ce47ce682c17c7d9151e5a31fc183be9b6eed3e6464a292f01acb4b53f,0xa20005e1661e950e1f8794b050e718b70e038967bc3b52fdb698d1b0c7c2a0e2323c3241d2,0xa67021f2ac81675e4ad75c4d0de340c92390ae2f81a5bfedf10a10c13279580d342ef51ad1),
(0x19c46e4130c8f28ac288738b5bf622f480e5ba5264fbcc3ca67a4389204898988833954af149,0x95436c726e4c51904293ed78d8224840b55e33622b41593c3cbdcdc7bab39d55da0db2db917,0x42f2764d94664ee1ab13526c46bfff402ab73763093bed447ffc0e7b9da1640f578a9af8352),
(0x7abd852c3991020be67a175ab051e82b69c9c9d1e31347fd06a0370261593f5f7160fcda82e0bbc1,0x53f7cbe48993b4e917a986c4df51048e30de3fa0df01cac7a56971efb413b50658be7ed4ef53770c,0xb07adc4de6e12f948d5034220e7e2cbea983762f1be72be11c4115e4685ec522050d957fa7103c0),
(0xdffd732b5185af5f74a8505746c39ce6376d62feac4fa5,0x0,0x0),
(0x28b3c2df0e5bedf4496971d47ece8bc4ae0661da56851b635c91,0xd20bdc5a1857693c5458e019afa5633b7956f85fafe9bedb701,0x1f87ce3683fd934f6b63d261efe8dce248caaeff0b61e2a28eda),
(0x59ade887d3f0ab4c85466717998ad1a1548a7bc14601b08866718a46b7,0x3d909a5a5f5e9e6cc482340e588c6df0667b41622a3e300902350f798a,0x3c12376751d0ba2d771601863c56652d266b8c95da90e8a00554be5f9d),
(0x8852387900ae561408933dd3c2b92198a196ba596eaceb5d74fef337591d2b,0x2759adc5b3e1bf9902c8cccabfb10c8c60cbc8a390ac081d532524199e9172,0x78265c6fb90b82854b1c3faf6c3cd8606aaea21c203eee2fdaffaa1013df59),
(0x6197654ab2c97221d26d7327fea199a1d9cc56b9ceccc2f0308f42349e98d80a0c2701d,0x0,0x46250f7833dd045dfa85500782981d5c0bd32b096ea5440b359bbe93754e94195dcfbce),
(0x15be857796b9d647fd2c96ea6741ed8509d0ffe54c088f59453f91a01424def7d4dca2a1201,0x12e2546acffedeae87451d809a55dbb9b06d1585107253d5565f7f0b0598ce6a1f99a1e728e,0x7e158b07891a52833ee90ab25fee1c0cc1e8f12447f6e1b7cf5546cecc87c3c5c0732706b1),
(0x7ac28a6130c7407711dde3aeb07ec60b3934b9a6e12ffdd627dd88235230be10dbd0cc85d14d9041,0x52d7195c8b360da63f297a9bb6461777e1d7a8ac62f8e8f3d163f0f6971ccb3f4a6f7edfd0834442,0x68ee11c6d4e482f9db96f29c10ac1b39329cee943666d2bbb06bb983d8f2ec5a83aea2824a8c9278),
(0x615a399a8ddd4e9934ab99242ee32d2ce6c25ca231319c25,0x0,0x0),
(0x64381e745e51994c77b246180a7f427945018fe2ac40076a71f1d3541f61,0x46eea15f836c77b595c6ce3bca2f06a0da094de7ee3160d804b8f2ea50bf,0x2ca5ec9b4177bc1e7958d41f742b3be59d885808cf8d0c0dc46946aeb263),
(0x7ace97a96403a1024a46fc305ca28d6910b767012bc10594316cae8adda5a4a1afe6fb019d8dcb81,0x315bacddd162dd65e596157f04b32b813d3c243293623b180e6b05d971ba55f24995c06f9f40b14c,0x72421f4dd74bbf828e127021eef7f952355fc3630906fbed4fa58db91cd91c423082211a53d69c43),
(0xc1535eb808ee55a6c2839fc07eb85d6195e89,0x0,0x0),
(0x25ea2accc45b68942fb54844ec7973219284e7d5ff06513a7027,0x0,0x112172de3c3ad97a054f395e7a6b499cd548cc7fd19def931f0d),
(0x13304bf9f5b21abe33e2a594b9a855148c0efe9aa6b96336057a05f53a13,0x0,0xc9301ec56be8b3d51bac5a5044302c0a26f7a6ad5738232c99b4b16b0b6),
(0x210e32e1983fd011a7616f3d33d2fa84f6e5a770b8a7491778c1ddec524753,0x5e84ce569c1bb163eba1f50e509a9b532b81dbbdd91f5719db13fb32c074f,0xa3148f5a518627580397b001216a6b23c18b2ae927b517e51362465399575),
(0xf21afeaa4e1b60f14ceea1bd429240daefc5d54eb39d015e1d75a76373c5c573,0x0,0x89e8c86b219c274a34bd99c47b0291739d8cef52dca7ebc8d5cde7d8e62b996e),
(0x1f474e9fcf356d5ef6a102550a92945d57d2b37ed69e5ac1d9365611846a83531d23d4d1,0x0,0x9d44f9a0f2a337025f77d33d94bbf33a8801158e96592b8e93e34c096904f43d2a988c5),
(0x7ae12e4fbafc0b4ce68f5c09931c455115686ff31aa9601672aff57ec201d039f14ae39c12939381,0x6be065a7276d3ea9d242f5f357e124040090b966a53a724e1ee1d7e938ef162f0bd4665338dd28d2,0x65663a14f8aeacf0854b64c203d7f06605d8034879b17ecdf3b4e67a6a032751817849889b2000b),
(0x65720704af42f653df9e5d9dd1710a6a39a35c114245d,0x0,0x0),
(0x8e8384336216b749998a65995d6dba9cb4cbaaa6517785f18b5,0x42bb9f92ab4029ed9de5292cd2b018d00ac7302128f176677e7,0x62b0d27f3abf567fe59b1ce1038f44c407594e1427de913a8c4),
(0x11d070866c42d6e933314cb32b301b2f3b3e0adf344eb968e14d,0x449a014b8d4fea0bc1cceef7f668688f5f630a0ac13bf646aef,0x5ab6ecf8c29bc8446fa7b3bdbd9335082345f5691d46640597e),
(0x1c4d26dc38a79596240a0686340326692d08357665430cfc5a50c0db4e3,0x16d7ed9fabf8d9d3fc5df37605e250044a9d98c770db4ae7f18ff52492c,0x1b0263d80860178e0ca123718da70beb7ed4abd95925e3c7c2c502245f3),
(0xdb16e413b97357891af54d7bab0f70ea561dd07bfb3a1208af802fc144f87881,0x0,0x9f1e9866ca088d8b3e524fad206ee5e6ad939fae7c7835d20c1fd3d4ead2b40a),
(0x88ec985e8bc0a3cf01c71a82aff250739406ff155f357a72a4827ec05f1ba2fd6532b,0x5c4c4cd6a5f6dde913df44520b684626a32c2bd0af7515f1b2bc4f89d3e6574d50c27,0x5aaa2ace667f0ec3bad34eead8328f2405636a588f82021865538373b30ae83e16ff6),
(0x4f104fce6de5e50666c889fe90dd24f4f0ec670a126913c0ecc262830eb65d3b3a6f2498af,0x20e73fc61ef4fd518654d3d90547b582f354b2b5f7bbdd6fdb735f39492616314441b5b6e2,0x1d31727c36da4fa40a04e23d8aac726d530553154eefb88d37421a8f739ee05dcd3813c002),
(0x4ae8a85cc8c76c394ca9c81e1c2845dfc1b33ab38d9aac6b4e0d2aa07687c64a54a00b2e01974f,0x0,0x12aedba29063b26053fa2a5154e3638a9a0b7566f2dc59375e45dceec216aab61386ad2b2c2250),
(0x20c5c9a897d73f59118a478d2c519e91e4be69aee50522c350f4b223df39b28bd7c1ebfca453d53,0x0,0xcd83ba5c23d05ea030b4b3d40c75e997d6705663475f8d8ee41b42012704e738cc7b3042374372),
(0x7ae5b43839672d8e01c68c51663212a319ca0c4eaee3ade818d1eabc4894f8fd989358d0db407901,0x6d231e686a1f12e44804b2837661acc7950ee90937fd3c9571cdf9dfc4a1555210dfa19a94a894a6,0x6863a80fa2711cd68225594707c20bd05a316a23ae91efc0c310e5277506245bd2533a62a485961e),
(0x2f3b0ef77fdd7feb3d24b2cc894c76565508393dc8333f2a1d,0x0,0x0),
(0x15583365938df8840769bbe3072608691d199add1c1bd36b98e944f9d2b3e3,0x0,0xde7e5e9f04228adcf69830328e3b733ccc93ff5c9b91aef11d066a7ab1969),
(0x1c03c37551aa562d49bac699f961eb0c936a78c2c3925034af08d597c05f255,0x0,0xfcfd80ad6d14e02f597c2da9320a461a38e4091c2c3084187b6a791ba75e70),
(0xc41f98e9e1a7ab2d2c99413b0e8c2fb43149fda6b30103ce9c35bdb9d69ec8e2a3,0x0,0x82ff569079a5dae9f9643d514f6eed74135828db2774ca59b57e0d6da282069074),
(0x74b1c5f1bf204dc191be92f845dca8dd50eb9f1316667f6981800bc6a9b47ef29c7daff,0x0,0x8d127958e465e74b6492bd661726878830c83be590d928aaaf9d710f28997b2c0c86cd),
(0x10ddb19bf09fab3cfa108b3de218e467fcb1f39dbebed5e870fa024ab6f69944c04d27de7,0x0,0x4181c2b42591a3ea88ce74637089c468f8497c072425184f6b70cf4e4ec729742f6a2d24),
(0x7ad8a393cc904454109ace1df42718a24b0fca91f2e0b41eecc3b08d1c7409d47ebd33586e913b01,0x0,0x1f20da9bfdf74e477995db5c745f1b1ba58d48ea8c26f9941964fc504b32599f566c514a3c493f5b),
(0x168b4eaabb6a9d2a533627583d3e51ce8705783bcb0534c7,0x0,0x0),
(0x1b322f774034bdf675ffbcf8980f2bca11d48f40e26592c89c2b,0x0,0x69fba06720f5ce73195e87cd43c7f07e6c3297b6bd7d07f5f51),
(0x388c3d3e50770e2df0cdd08105657abcac11376de7e4b36dd18fcf497,0x0,0xd33a89dfd5d9183851b1c6dba8496acdb474a8ad20a2c8601fc91aa9),
(0x1cf03bb9718e958ef7691f582ea59a4ab164b619a794f02471d2fd96ab646ad,0x0,0xc6532e69f9e638fb55522a14c65045e9288aa3fafce16a8511a368cd7ab6b1),
(0x3618d6a5da581b75126173a848b3733e4d30ba68ab67a6baa51991a09e70822d43,0x0,0x357e1308633ce3f82f08e0cde50c1e1d6b6f05e2667f0a16be61e1cf453230aaa3),
(0xfdadffe6e3e13459c07e7e347f5389058262718a5e249c88105e82cd68c4cd2f3b0915,0x0,0x8fd6ee9d4e4932a3536164555207c0b502b0940bfa95a82ded98ef4038dc6825249fb),
(0x310439dd25f208b48390b0f4b6c62d0ebf8473c7c82bd5ec5521fea77d561da688da4d798b,0x0,0xa59b72b58b48fa9e4baf52638777eb67696f0d1db88210544b4a24b35212aefb2ba6e26f8),
(0x7adda9d2f7c76a160af0c5afc7cd4c9d41cbcffe5a6ad11a2314529f61d24224a07235896f270341,0x5fcfdde1a14583b8f7882a5034fb3eb9f7fd420a8e45f39f37eed5ffddd82934f779da647d0643e9,0x1468db16f0a7242ccfefd49839d210bd612877e92ea003b1b1e25a23b404a6aec4bc760496310532),
(0xe230ac75e7a9dd135ea0de2fe6fc5cbead5709eeda80762f9,0x0,0x0),
(0xa66749f764bd8dc3674bc48d4ba0b6737c891ee27337e12488851fb25c8b1,0x0,0x8e54ab693c9ce62af4cecab2253a855479086be1a6e161c190d117e07022f),
(0x4d2b3d128910e179aaae17245a31cdde922c2d94be61b216bea03ae85d172c513a0773,0x0,0xe3497a32bfdb384935e8d8fed924a31070f9bf27b7219985cb33082a631d01c2a3391),
(0x18f7e06ae8d35f597c250f40da4e4579d0f7c0650b8bccb56ddc827d39c7ea99b3aeda2d81b1,0x0,0x13929b6cd63d5e885e5ff3019a87f94807763987fe34956a2c8b0d62c8fcc8ba47fa4ccc0c4e),
(0x7ade2a7598e1c7c2160d4e639f46139b47f66cdeda708515d1ee491dd231b34979b5244c759a6641,0x2e9f4964e3d9b69c35748adacc13bed6824da07cb0159ab22c8271655cd13560c828521adde9a9d8,0x356acaa3379fa8aadc36ad1463307f342a3759c4cfa894fca112afa58eabb0015e5941defb0c382e),
(0x74e54ca6c65cb35119cedc188f31b72fb70e69935f460581,0x0,0x0),
(0x2f84ea5dd7a8d500dadec0269828c0067b7bc4495821dd652119,0x0,0x6f1d2b43b1665f86d7aae069baa82e3e489687d79f3584691ad),
(0x8e8ebf1986fa7f02909c4073c9d642f877de1e60ac7606ef9777,0x0,0x5e857d37ad3baad2ba4e8064a12003b367ae8d874c8e87cb39e),
(0xc09ea28fee8b3a82c2dd56b1382f24dbb226130159d47dc3db957af745,0x10594f4142015caf4378e34fad875a7ed1125cfa3a84495c510f2c1f33,0x31874be77d244cbcb16c7a140a0fd1f9232a4997c80d8ade6f0b8b8832),
(0xbfd95c17d0c21b4ac61163a0fe8e6a0dbb6c6137566cfaa37beb8c49868eaf5,0x0,0xe408a159328db9a9c54abc2068d9946ada4cddf252e3e9430a8ab5c5044abf),
(0x318b8c9f004f85bf750665e2562dc72ede75086b7d3b29da713f6987cad964e46db7ccb,0x43973d031c9dad14a658df8f263ab47ce9890059f327e98d67389c2abdc0456c9d5f90,0x9619c9fc815f07064c701e280c1875d1fc1cbf8c812b6e4491ff99df7163d0ffe89b44),
(0x441fe15aa06d57e740e8cc17367ef1e071e12c43f7faca2424f2f6b7f6b9288437299350d,0x7d03b9cad860d8d08a15407317f06e98dbf9a8c599df8bbaaee2596d56dd7c1243de6842,0x205f5920d3a7744b9a8eee8bc1c6e30cb4723b1fee75960695ff20fdb2b889df64b852a53),
(0xaa4fb36291115bc22245fe3a083d5cb11cb30869252342be863a3093c43624d8ef38dafcdd,0x8beef1efa11550752f7843c5d148142ca446640f7643c8aa0935be237a30453fe19ab9b5cf,0x329f69de41821fd4e78dc908a6829475be2878cb8ea4f9e260e0a98931911ae90b45f48a3),
(0x7af2c62a1eb4aa40e5c8cdcec3714578a2b36329d810755a88d4e2a2629ae1b62f0d45d9f9bbc0c1,0x6f29b23f0bb3aab6a638c2f15d9d4412d0c5e83eedbcea0c70c1247749ab0fffdacf729e2669f94d,0x60bf8fd8a322145636791eda2675fb948e62708139b19ab047ca676beb939f0420f646faf398a495),
(0x330eda3393a7016e606b214ba9f2094156895c46725038d,0x0,0x0),
(0x1365351839b36688ec75800fbf8cbb741c6a3cfd9fb8f5ce0d073d55,0x0,0x121d3ed007bd63c2d65ea0677cf757030e743f6ac81a8ce4e67f185e),
(0xe00cdf96188ba43535845595eb7c761a6c0414b22994e1b23a341d84e3b,0x0,0x775b969c38d5113f79e338ffe8a3d34b17468fee6bb19530e34e65747c7),
(0x3740131726a44607d8eb27f150bada5067dfc8c0dc446b5316719666c35d95de59e1,0x0,0xedacf210e4ee2bdff06537f9be771235ab3306cba6e4eba514def43dea63a209309),
(0x4241d6e4c356fffb692200e663d013ce6c925c3e312723fc7526fb3b1c05d5c6c6b075,0x0,0x34532dc0bfcfd3b8d4de9920cb9cbaf7de68b18a66d2f3490469e53fa1aaa10cc08991),
(0x8b43cd036348dc195a9115ae40a979b1701a7ea43822e7a17c02ab20e2c0e87d96021c2a39,0x0,0x221d8ce5ae6fde549f47ce6971bd7fff10a0a4c4ccd63a92a7023730a3fc9d505e8c9aac1c),
(0x22d0f340d8d2370656a4456b902a5e6c5c069feea0b04f2d8e8be0f6eea03edf32a0c799dd5,0xd5f9ef00a6d5263b94a48257f4e6c795de87cf5f84ab255d4eae43a11fa7b9bbf9a891c2f1,0xb3380fad18c4e1727bdc3e18357fff54c6904e8b6a7997d2e906721285f3cab31218ca6d3b),
(0x7b09e91b0f14208c267531e34bc6d8b4a21579d7c3750ce70df966307269a621b91420b649007901,0x6b15f12a6b7ed7e5b84a076fe9d06c69f3120ec24e2789dfff39b0c102f8044e65431f53ef9deae2,0x72b9aa3a04e6950de18ddbcd9a1658b15c7207fa1de6255968396081bdf4af7accd6e4d6da556c6d),
(0xb86ed56c9463ade9369f24e7bb0fcc1f7d8d465dc6f1,0x0,0x0),
(0xa0366f30909fc7d9d69891b0f54026a185683ac62521e79c41105b,0x60375101f79ed38d55bd2ef2b6e5bd1b4156ffd9511fb0593e5086,0x6e00f7bef08b81a557dca2fe9dc6890dfa7fe7d953849b237ef7ab),
(0x7828d3646c77d5e360f26d44b7eb3dd6c5eed73db6585ce1dc509cb,0x0,0x3188ac64d4027a9bae500f6646fa9c84e4802c3011760fe3895e975),
(0x5eb9f7f52095ab4bfc7466414cdbe4dffc39c695e5734dc441dae2d4ed1ccafa9d,0x3a68cbabd37e628ac413779486c4517fa0cc90edbfadf7c6623f5c06339135d70f,0x197a9029179f504a02c09bafe679e4a3e41d88ff6c6fec43689599cce220d02f2),
(0x16eabfb3e69d158c07186d09064726d40c342a0b105b7c7bef81b6a9524d8d374830fb,0x10c84c1d919ac5ceb66ecd8b5ecea47d320068b78a801c1dd9a47b8ba8672dc8ea14bc,0xd099f3812a5c0060d1f0a6584fcba70dac53f3fc372bbd0bc3cb1efa5e8e56d056893),
(0x1cac40b8a22185ccbfa36c9946b6249725f84d85b8c3c6601352b5fa198f3ab2616f8166b19b,0x11d00f2b9e51ead4ce24595c23e4c319c14acf8989ce964400aca923cf2e88d7433cc25927c,0x5e8243cc51e515091431b1bf7557cd6e72a6c441f5ed51286a62664c9002074bbc8d44efdd3),
(0x4ed9b1fbbddc2ff30f016aa58274e49fa86ad4ec3db08a9fa01d795c88e383a86451173eed459,0x5bb186acfea78f7c9a0075ef936fab663a02562a2fb4028be68fa67ea538453f3683527a47a5,0x389baac71610c4f597c37e832c35ef763fc30325bdb46d3b10bb57ab88a489677468122a333a9),
(0xdaafc3a03090acfc1b9dedc707d03212cd184a8b3ad3f1a81ed693101c6e7016feffd6253ecb6ef,0xc102618a97a7cace96ace46edf1121ca8f7f701fd2be19fc17a795b63640cfd69f34371c28419bd,0xbbf438ca2b91dd8c73f9d6531e220aacbc9b729c8e444097a9f3b86567a7cd7cf0f574cfeabb407),
(0x7b02de0a1b51614dcf88d5bff4651c2a935da9ed60a01fb9b1bb5d515e3047b8e5c938cba6239081,0x2e87c5e06cea94dc077ac51aef0d696acda907a6ae23d69a4d272a825aef4759d9832d47fdd85b3e,0x3e091075e2150d53d559e372d9fb5e93f29ed01e066c9c3bbe41df9233ab37a4147fe42cd559e431),
(0x1670069af0275b8ad3f003d54e52f1219d5b72b,0x0,0x0),
(0x6fb78d567c1b5144efffa02b05d3d37833c9bd4669df633f304795,0x1790c4cf9b55252054e515c776f3dbf6856d0729d86b0487b388f,0x16617bf93dad2c16fc24f40cf2120c002a4da6e6bec0d76f3d2df0),
(0xf0361b00928d8c939d2f6053ac80febe20fb129c22c0eef076a8ab5fc2ed276e9e79,0x0,0x9ae486e3a3972b63b47bc61f2482abbe9d1c126382cb9292f1d646addd7e191353c4),
(0x13b470370c059c881be4e2e6dd2694e598adcd4ce33a994a6636702eb0e1b335f4eea3,0x0,0xb4a50e3e74bd32c47f7d7e6a88d495dc78341423c6c6347c7f4cc26972ef39556c25a),
(0x8c659f8835a7fb49c6bed0ace7b2e4e3dfd25adf8ddff6dfa4670a3cf1c40db4ac0d26b,0x1c91efe180a32cc4befd78b7b0b90c527da9ffc313f110cf8de59209e971c1ad97d5963,0x2c91889cf48bf8bac60a67b50ba3b0b93e5aa7e6fbf1802a53a6779bca85b067a2a659c),
(0xe35b51280363d6dea8e860ccfff5a2c94423ffd4e6f62d9937ab8e7ace044497e7f5ed5f97,0xd470c0bc98fd266976e38e030535a3df8a97717411fcb0243e1b60d46e3ef8b252d16b13f4,0x419232ad5528160715774778915fca70f22f3c4077ff476ac76870488dc9211d4fe93e02b8),
(0x7b05e2bc6111f6c37faab3d667785057c07e7422870506e1b35c39430a5e39a16b36101d6b923b01,0x0,0x781cdb7bbbde3f86af1c22ec129af0efa7e7d434f2ca67f60772b797db733f72ae41d335f4d21e91),
(0xc0bbfa4c145fb33a6864215625406bf570d2ed354f,0x0,0x0),
(0x4b61484f411b84278f52869f59a89727458c444209fd33a80107,0x0,0x1e8c3d1499434eac5cc2738ad45cf746d96c191085da3a28d8e0),
(0x5398ff76932ea7f0458b33407878809f004695aea0e965014d3be6307c7b,0x49b0268acbe9a26a5cab14874cd073bdc371334cbafba3bbcd84ebdbdcf8,0x3354bfe36fd544cd92a06362251fa8cef00bb9727dd69fddc1f0285c9399),
(0x14c81e26547f23d3e0290db087c405d729fff300a6005314919c4b4ff7f918720f11,0x0,0x8c7d15448fcf23896af9489cb6861f8c1053487dcdbf6c66ba69e43222f2ad29328),
(0x29903c4ca8fe47a7c0521b610f880bae54ce144cc4fa87dc51f910581882b88706d5,0x273bd05236fefcf43ba811cc2038ebe593ac130eafdd8e71126ff43168f75c910527,0x1e9e8b92a4dcd8df7f9ee056f8c7ab71ac6381060ff06465bacdfc2a809fe6097cff),
(0x1a3d11f452cd689af3f48dc8cd86676a44dacc7991774a6189cede8c81097c39f29ccf384d9,0x6d8965cbc38830b2a35ccbae775d89536bb9b7bf29ee52a98679c7be8f7f18ad971373f7d1,0x14c41814e576436f45f09ad2e084932a8451a647c996afc69b6c34c187f14dc5d61732f9206),
(0x7b18813b3875a7bef27e4d2b0c338b298d067947b679a937ec381f89c9f23d1fc9630a406dfb1181,0x28d7eccc110a72ff4eec8baabaee7ae702e08a4eb0f7eb4158adaa3a361f1217fdd44fc129993367,0x705f7b7db60239030fde06a17afad1c5da5c8cd66e0d94d6064ddb85d398d61c3c4664201c4f402e),
(0x1d15ceaf23b5d53eebfcac45fe937aee7292d9ea13abbb,0x0,0x0),
(0x1fe2c8709f62fa97680dbafba2949b1900f19144eaf9bdaf9ff55cdbe89,0x0,0x1847ad9fb90825c9a3f0771689e525f002f2afab06218258196f7510601),
(0x711105ab435e5501442bb80a6ca89ddafe2c784c73de96bc2319b9bf3b81c5f,0x0,0x159f275b0e2ec006ef4e80b3b9f7f9c8590e53e766ad3b5d3e5e80e3f27f4e8),
(0xc5ddc9ebb5e514c2374c82123e27144061a97436509ab1e6787e671d16c9db9b,0x0,0x54e21d9e89ff66d184176ab4b023b8a2800a0158048533e6b3a8aba85dc4dc30),
(0x11dd50fe3356cc42cac8cdcfd54a834265e6f3444130af1f41afc8acb41ed20114002bbdf17,0x0,0xf27afe0f2158a6046427877733806c3ed2884a6890e6d25b189aa2896ff1436d86d51d0644),
(0xd65fcbea681193218169a5bdff7e271cc6d36ab9cc4e49e8380e82254bd02302bc5a890f79b,0x0,0xf2d95d97637a9a100f063ebea7a6b704ebbb3078cdfe5356d9c2b912c917991abe421111f),
(0x7b19021799c2177c3d4faa2c19b57075862b66474d4735575179548353cc37c1fd5e8d4aa6239081,0x1f6c410f7e8ced19fe68f219cb038b7d7965d1ba0e4edfebf6d1cdae928e96931a5ece566e05b65b,0xc23280bb071d2f70210d18c9aa45ec0c64928809788a0d82f4893a791eaae3421ca82d95e7a0114),
(0x1c8e047b51043c94c8b8686c8fc6d356b2fb3814b47209,0x0,0x0),
(0xacce476b7772ad9f72cf773511fdf71a672d22a989fb6a30b6513,0x0,0x951a93eeda0ea1eadf51b4255c3a79db4dc2cfc81bc208830f026),
(0x20526d37c7cd811d8cd77209fb2755443485a6f701aab484e5580ab8b,0x140e8dacc29b21369745ab54738cdd369d2c606ede843ab04aaa48d62,0x1aa8270ba489a7afe7e530535bfb99983118d8828b4d2ec32d31fc712),
(0xe4dfaae0bc107005ff0e94c42d2ec6cbc08c6a3667beb0a3ad8ef96d7957,0xb30ed0d1f89374cff92b01361f040d9cab29d24cbaed9008d0e5a7984ff3,0xc9b4cd858a353728ed360b202aea527ee915b725787f7e30d574cd3ddc8f),
(0x1839f0dd63c8196b927c721d37ec588896dcd0c0487765f2d7896710f008de9d,0x0,0xf6f36687d3c027e851df9f4b9e2b635e4bb854acfc5067405eb25d3a64e8ed3),
(0x8a242feca58872a9c35c8568634f3f5dd2cd5b1dda03fb36b171f33b989ad8be10836d59,0x0,0x5cd9fa7d1deacb0cfaa42e2cda7c7a892e6287aaaaeb68636914c8db0c8ffbe0b0c5228c),
(0x451217f652c43954e1ae42b431a79faee966924041abc8cc2c1d193d90909068f0ca15d8d,0x3517c43a18bf8b16e5ba93978ff31cdbfdef8b24c75256ea96ea83495801c512c10943e97,0x9709d9d62854db00ce20f0acc7315b9bcc69c401df34b0ba412a5e0ea68d1746cb92c4c1),
(0x1f4c32db9d80e9fa7642f639a67ff45b41c27cbe04a9661a15b299347fd4ce52f859e625891,0x10076147d4c24caaa462c3cb3b7aa1f18972864d6d0ee3297863b25c4352de7158b46f815f4,0x110a1844d49968fd7b5ab6f7ccf874d1df44f43329b4f17e35e300ecc8a1fc0ccedb38be621),
(0x7b12770d307e6a1371029893fb06b036c9ba74df5f9bdcb4a15139142c65e056e60d9d7789a4d3c1,0x527d169abb045d8e29b6678107028870f2bcdd589519e6a5870ca23cc6d75e837a390ae51ea9fcaf,0x2fe7bc7d1b1ed103bdf15c3fef9aefc68f4ae6d459d7486097554adc09a18b412ee5e89498f1ace6),
(0x26c0c08c58fad6f54f8af15db7255a1db54081353b5e2f19a51,0x0,0x0),
(0x416544ecd6274abdf63a774e24ea6e8280061c7b99404f4168731,0x0,0x76567984a04b73472e5b13afc207b5c04601aaddd36d76349e57),
(0x9f66d80149ffc62f082e82ce79eaa5806e6e52e728ba3321000591,0x0,0x1a221e3bd97baa00493401b7f0382b916bafa270d69957f16c71a6),
(0x232cd83d2521260a1ef5cc767c5ecb779af235b877a02eb5501d57b861de5,0x214dde4bc2a64708bd81c175f821591894504fa618bcab8cb356060440162,0x1d106e223686ca79d47ea9fc4f6c819bee1a651e1d3368b4c16c22646fb82),
(0xc6faccc3e6af0fb8e346bd4c048e65695d013feeb890f5411509dcba674191cc37dabc7,0x0,0xc0e53f6c0710fc74166a3f93ebbf4725c0d72400aac90f14af03a67196497dfb309629a),
(0x5a29a4c8c487531fc6fc0dc6721085f3be24a2b1c5871ff29c3385bd9e04a013793603a6d,0xc44cdfff35525703b5b6ed55f491afdab951c8f7e7c33b2f84a3598cc572861bab2635c0,0x25cd2a7c77e6f008be7912b4524b2800b046676b710c57c3352f3e65929342f38759a8938),
(0x7b34b46976193b3568853e382928d0cfd12ced3f75e80f886399748452dcb5e2e7e53491a1037001,0x0,0x34bdedd8ff28ea5b9705f11fd08fc5751812cd6b7a6d8103d87e6a607f86b313108e89fe3f477abc),
(0x45bc7a5909c5979ba7151459829afd00bc17e9622aeb6a7d9,0x0,0x0),
(0x821bc5c45edb46fbc79ab4177f24e6eb319953e0d2e093c15111,0x20290734acf46d48151e6925fbbd779d307920a31de7643fc12a,0x6a39d999a4114b4b74e5bdd2fc161d2393dfe4f3a1554de6679a),
(0x3cda68aad2da30a59bf6797b4419b9f4a7efeb54c6e7bec9a975d6e7e45889,0x313544b2a7d510d655623e55aa24e6eb4b2e23d32fa28eb3f3cf6a20102433,0x2725176e72e2206ce61d421bc0969b6f7b57d18dccee87235277412f24143e),
(0xf369a2ab4b68c2966fd9e5ed1066e7e469ae18210c908b8f1abfc8b6e0d53b,0x0,0x1e8f36317419dd8e4542cc4fe5c5f46baafcd961ba4654e0f4758ff4cfd128),
(0x5a1758f4e62906052de5e5d97dd2165413fbe9069712deabc2a377a34a96c34ff,0x0,0x2c3c83a6879d2a11d42a334a457914737f879125402965bc3dbce9f5c061d5964),
(0xc03aedea0e6e2fae7d4aac1dc9c7df9e0464db3b6a73f6d086caff1fecfb5ce8aee7e61cdf,0x0,0x5f07954faef598c2a2a3b40ec01dab907b4c26391516d964d04f3b5e82d43d031aa873fe98),
(0x7b48dcad59988d47d9c094a0990ce014e0ab25e480f21ce1eb3e574de6d46e8649cf6bcdec7ebb81,0x7793990488b1892c0f4881bf3960b42c009ade83395cd1464f2a38e9e32dcaa9de0d1e4fe1b5dc60,0x560b63d6ef8bab5fcf02df2150b2d76ce569917155670e7bdf5bf1e1dbab997c93b0a9dbab70f227),
(0x134376d15b5728a03cb15bafe47dd809df8da5dcf5171cae3,0x0,0x0),
(0x5f17968c4e3d71a4c0bf735d1f120208d56ee85ce65af83eed0a66ab3,0x1438d4c81c2f4df9e94a1b6fcab6eeeb8c98e7413c53b883332e80690,0x56280f47c860529986e341a8b0c6e941960db78596e976ef714147d6a),
(0x2c77f7a8559e990d7cf62664c27bd06df851971d0114e3e991b4cdf61fef11b4fe5,0x0,0x21de2078ced65d099b664999529c5b2b5a60522625ad41afc608f4f9c0aec805947),
(0x8567e6f900dbcb2876e2732e47737149e37899f85ef770515f6280ae63a258c7d25,0x0,0x4d028df786e0ce6adc22706458b4fc8fec9173738d89735b8f3b008a54a61ab207c),
(0x15f69bcae824f9ff6e21732ee15903e542da639fa896eda41d1c0eec541b267e0a3092e59f,0x0,0x4c3e4a241cce8cb7af22b6d66a69c2267abc22f14d70ed14ffd6b0df5ed6c13a0086e4db1),
(0x7b54753abd142c1eff678c13018ad26823a924d5192d1c5634a754ba7b53cd8a7ef53b8e3b067d81,0x465e44c9846915911967e4c8b0b20546a19d88a6ce43966c26aa868548fd6931ab7e87413dd75b7a,0x1faba8910d3dd79910a91a2a819e2d8ce9ae976506f0b93d0beb32aa78853e1e4603f8f0ba00536b),
(0x18c8ee974ad343c04c23cd9e715511037577d8d64c831f95,0x0,0x0),
(0x12eb2f5ddf787b7bdf9a1551552af01b8724a0a96196b7f09f8e7f1,0x0,0x8c81fc5b7a08a8f49054c93f52b4c43fe8896565b368ca1107357d),
(0x25a257f97cca6ba42a8d42e80aabb1723f759ef9c8351a2f8c5d886069,0x0,0x7e9cd0bc68ee1c8c5f08321e426c8a0e0f5596a3c9ea1a762949fd8bc),
(0x167e06941b94fa551d6e6cfcae609cf10de8ba652094a1c931da5f2a65c69,0xea0548f567482705f69c2801e1789713c0ab6e7f628e57ff27a33f5221ae,0x156145f230ca2932f16433f30987525d1197f494b0e4f3aa09fbf908cd69e),
(0xc47ae9534dd206f52ffbddf7b6fb541a6889738055785905a517167132a5a5a6689,0x72cfb976a692beab8e0fda480a855be93d804468877f52859f5c6c1d36b7048cecc,0x60c2fcd5cbcddc4250975d2d3fcc243a9e3ac79bc7c7a1602d822177b2bcd23d00c),
(0xab9bcf2c03942837898877594a930a5a9032676514199f989d93ca4fb6e5e72d1f866470874013,0x0,0x3a7818a37a1f42e55faf3f63bc8ab109719e7551657fb9704bd7302c2425b7b7199883fd8affaf),
(0x7b57fce7a2927ce7eada15c82d99af7117a43a4f80720573d04c3fb6630c1002896c7ad6402373c1,0x4e4d5ce986d76191fc0e6133076fbea7862542cb2c8e614ee54042236cfad030982aa778a2e7be98,0xd84b8c0a7bb4541f02db59f2914fb6eb52d89ffc3e4cd1facb5486e1abe0fc5c5506e51a2bbf7f3),
(0x9802c19489d25bd4aaa9718e80c4d66252cd9ac86cbb893,0x0,0x0),
(0x858d6f421c364da2afebb9adaa5fc095b575d35c0d91a4d73e28503,0x0,0x1006c16ca15ba299f0ffeb01de69958f110c47b22dc84478fd7938b),
(0x9518e1914216efb3fb7d9d8e4d105934b7e4bbcf45eb769adf5c9efdc31,0x0,0x9187b4c0439cf6facd50ae8ca64f60f53ae706f55f30ea0355682ee9bb),
(0x60fbb10f2b14cc060576f919184a58b9003ff98baceb6e24ba354bb5b641851b058383cd,0x0,0x4cb4e751ac94ee89d4e2a46c34d8593ab26e89f76fa1a141878c44cd7929ab8c04726247),
(0x448ac791506674666a2b16a1b0e154badcfdc6f1b460de7994ded7f933b83188c990af5f4e33f,0x0,0x43ed49c27e0fcb7b7cc7f30471e6804147e67cb3d2a68c7c6d12326a0fdfce1ae2ef61ad1fa1),
(0x7b587e02505f5f980d2e6a4a18fe7f2a058feff3287f9ad398c182e60b2067fa620c11f9875f3e81,0x0,0x6dcd2aa53ee952225c9b9977e47f696ffd90a66d20c3ffe5c073ea78b7312f52e9b79d1190d60701),
(0xff0b4d4295b1bae6dd52d27ecd9dd53565e2d0267b923,0x0,0x0),
(0x13d0c74eeb4d599d94ba2082a93adc28c2a3651afb7e210181cbf082c6683,0x2e4127484af28435fdc4a8f412f41fa79186706c8d5e80e816e2b31aad90,0xd3e56aadafc58b3a19e9249af5665385cf8c7cc136ca801a89fad69a70a2),
(0x3f8b800df883896b0f3671b008c3f2e208eb0593d2c17469c193b3c81d4f0a588dbc9,0x1ac3de88af2910cef7401d6b1ade00c00478bddad360c1f8acf1fb71a3e3894e48d58,0xfdfd1d28f267ddcdd4fb9bedaecee313499925fda940757183ae5ccfea36e9c5fa85),
(0xa5d0813b74932b9a6e882f143a3f5f4db509812449496fca3ee3b9a9b6eeb65cf4bf112b1,0x5615733ba22f171ed68cdd09d3a367b39331b83285ada04dba8ab63c6e5f6a911e01f4a99,0x4f719e27cb4ac66b32a2614723d30330c3b30cc19676998fd9d8d5cd0d56d6d7295f7e211),
(0x19e894314a36fed02145475b2919e6e424497df3c15f11b40f3b31f9837f1221363572dab85,0x1588ea1a716adb88437e0037fd81516aa31636e9a4d857b7b5ab91f0a6b166b7c8635ff0e18,0x2a99a4cd74fdc37ef88d00b79d75fbf2dc3f87e216f31c7bfc5ef65c9fa5aa7b65c1f2a165),
(0x7b5c86e98faf0ab665466251771b7f3dbc2238388cbfa87f0eb6f4bd3c68f2011f3277a84611d741,0x28ee7796e027ce0da5462a604533421408fed2e2a7f2f82c12a9191607b781ec2da2000c630fbc63,0x4d4ac8a3d3aa4f73deccf1958568a9776f5a512ec9948426eb61cfa0d327c8a61dfb27a3ff75ee11),
(0x5662b6ba04e14d02e9e56b37fd699a7610f623e589d643d01b,0x0,0x0),
(0x149aebb5bec9fd6e81ea48e30af3758e782b4f6c6b6873baa1f6f,0x57cf54b3974bb6353198a0db5dd0cc40fd94e0c3312230f1ad2,0x11638ebfba7fe14cf7807045f62add466f2ebde694f927581554e),
(0x4a9ebbc9c66fc7deb0b37ba25d734183562a6ab834d48c404e3d089cbd4a8a7,0x0,0x242fcc77630cd0e8fb301004d7ce4cf5569505f00b4442eeaa268ecf5a097b6),
(0x24294242bcf0c55c93a34a66e3c74d7c762a6394b1f7e63b6f29a690bad54816117,0x0,0xb15434bc6335d6dac0ea726ccd62a6ce378b20a01325f964b69877aa70f9e7d598),
(0x3d5dc4622182d7ed4acb6b92fb2b888ee6cb7d80d583012bddabbb354204117e566c2b,0x0,0x26dcc1537f07033cf067f10ae7b60ca4b03da3a2cefeb443551261829554c1e14792b3),
(0x48df593487cb6069c8d18fbe8a43b229b20e527d251c4e6f16b01d9ed5f786d141ed793,0x0,0x35fff19997c2a0fb9cba9a346d47108a06745d84533b88ec8642e88e1480cc1b01325d),
(0x7b53f42404b78779575ef2e8ed52cef92384ae71523e2c9e5abbc2155157e655addd9a2219ae7b41,0xbebfaa612a598d88fd351836b99e36c92b6d09bf69c35cfdd2127b23c42ab3f74291fd7430f1331,0x4dd48736c5fa018088a6abf6434b04200d9ca64f3c392e76838afa5e5e9d945c31bdfbff1bab9b2b),
(0x5083d2c9a10312be702294b5bcebffd75ef66a6e6edeb71,0x0,0x0),
(0xaab6733ff668d1100b8937d644ba51c6649092e8a6784b601ef46f5,0x439f0230e4108634a9819092013f86e2be7156181534ee8843b247e,0x2595c2141071de8dadce3e6e6f221a9dad82beeafdd0578ce44c923),
(0x19d5332563347937d4b0e4092e5f2db303a789bb6426d0594d9b83486685,0xb0286e2d9d875bdb1f96a70996638d3bb1c7424f5e5d20aeb71a7ceebb6,0xad7efef698a6240cd01ecf1e3c3173e0cd68442f745d4fead43b2a6711f),
(0x204a7feebc019785c9dd1d0b79f6f943027c134b30b19e8846c9374b2798b,0x156a2bf1641ee157b06e5de6a0c63099406dc27503a37f171a16e640605aa,0xb925435d41e2e13b13a75ec91eee964c501d16383ea075d412ee32a2b2dc),
(0x60df7fcc3404c6915d9757226de4ec05aa639a6a789a531b3e91af13fdb35,0x1c9eb8ff38a78cc7d88ddd1908817e619cac84d3d91d7c5ab0a1e4861d0f2,0xd5d114e1c05f5667addd2060da701b54d17562691cdb8b955b63699a6e16),
(0x2e2a82e750ca46a1469a1f86685f187e11e920c78851a412e3b7729206e6425,0x1e40ff850eb11dd3aa3ea89c79d788b84db4005510179e80b86550eb6239411,0xfb4d2fb359040768973d1c5175e624912e531e74d9d67447ccf9b4883dc6ad),
(0x1c1c2274985129c172dd17f1f6cce709c3cd62d64f917155a3a09c197974ef1ede15,0x5a764b9b8b1bf4b04daf00502f0601048faa3d538b400fc3c61be300481581165bc,0x11a332e7272343f724c12f78138aeb9de5f0b37a4d8955a9d74dba725b3627032320),
(0x1f39575cc37ded91e762eabc4ebc7fa5167c967b5d0357c932f472cb7733af222f9fc0bd9,0x1b338119f878570feff27402808715c8433fab46916037ebda354fc04f87e6a5ee7ba6cea,0x13d9be70aaaac1199a5cc398b18df8d76f328c5855643d1737bec89d9a4c7817cedcd7ff),
(0x7ce55d730df7b6479d8baaf13af1fe9459f20806a7d1eaee96082245307f9be89df5e0815,0x445e01577360f5d55753af84a66646b1713965c2db6714b8a1a64a37386d0b6f968ccf01f,0x29e499885d8242f3ede6bf8a2a15f26afbfd2c1961192813206a6ce8cdbf28b7dadae24b0),
(0x7b67a008d427de1f534b9c0eb03a8630eeac965020924dc6e2acd9b2d327f108e39d33810290d741,0x35fab2631659f2c0c1ff877cc91622d54e4d3423fb8a7b19fdf5859878a7aa431e86e44e12597f2a,0x56303164a77c0b8ad5b8c440fec804b2733bb2d64ac05a80bccf2b34f657fe389c4cc35fb0865952),
(0x9a08dd60629f73c5e22c50fb43a9fa0449b6d4240bda06c77b,0x0,0x0),
(0x1d98df7181e10d583abb5a272d348be28126ce5fb53a490ff294086d11340734f,0x15f6e9b3935d16a6ccc3e65ae7e75938f1e70be52a689729c20eb36ae208caf9e,0x164a26cfb8b3faa507dc6b48684eee9f5aeff77698868a27d90d6d17f1df86273),
(0x5aa42c4b9dc138de33ddc417fa70ec659adc0ce40963f462f622c550680821b1e5,0x0,0x37e9424fedaeb8f05b8b8472e352d85cfe0bdc3f6f9c4894634d87e4fcb41d345d),
(0x6d4fd47b64f0ae81a6de0aa1af0c1c257018a5b50b15c9d6e961dc5a60c4a8d17e74463b946079,0x0,0x2ae8ea48f0b2d717bc4708d262004dbed2f194b36722e069a966c918bb02f9260ae5fdeea59d9d),
(0x7b671edf4cf3b5005d60aa00869cabc6438bd311ac2ae2d3a4ed1135f1fde52859b8fddd535b6941,0x0,0x37a5d9228cae7f7d3c321f02e29786cd8008ed72bf2119a3997a4b8c5f15042e28e1b3818a62ccbd),
(0x47c8863ecc986ecbf1310f41cd78fc728b3e50623,0x0,0x0),
(0x1aa6489a38cf10a5a594084d763c85c6dc5cb47f205c032885dbc5,0x8a190d0bc520abc271cd4e477b04294a0ee908cc2a0b624600582,0x109034d2d6a675bcf4869e9ad197ced1a44db6678e09c06d96db9e),
(0x117f8495bb22fd87338b05bf948d529ff2abd73e0df3e728f8b30f7895,0xb2554af85d184ce614a2626c70277990b6d9a35a250570219f914af44,0x11473ad8309bf0849583adc32b00d90323da089a103c604c6b76422367),
(0x4ebdd4a1ca1d74e067f199de1c7bf687601ec7920e068969560535efa6d,0x338f9162b4357cc6ee96b273d1c64d5489ae8d7606d169638c5db16a019,0x2ddc9b354084b2065259500cb6996d11f2b165025bd0e88bd1ccabf41ed),
(0x3d15559a72f178c876f9b401b98285d5cb492f3a3deb118fc4a0288b6d203edeb959,0x0,0x3a3f3f06105be8c46fc5a08ea289d804784c8aab26ca747f67e5b6545791e162c639),
(0x7b8c7a1a0c0799517ff5303904f14d9a4a534612b62b5caa79543c51105e705fb0ceb770e5d40641,0x231a6f82bbd759896be339d8ed3395596de7382f978a37c9f37e98c557a9d7499f391afd649c3fc7,0x41e1e57db57973c627942b500e5fc4ea6b1a494d3f7fffa291563ef5595c8667bc09bef784c27925),
(0x37e60b6e53a11b880cf4f52cbc0aedcbcb9db0bd0b8f1b,0x0,0x0),
(0x172b03ecf51bf0fb72e70734b486de694b8b09c7eecab525236087d,0xcba5281c9cceae6aea35ae58250652c4fdcb78ab2abbaa470e99,0x2f60cf8e1b083a47ade78db9917a22ceccd4d0a77542a6fe12538f),
(0x3165693406d5415e9a0aa069f00c64775144730813bd0fbf3bde89c20f65,0x9bf263bfef5db69630f22a62131e1f307e6a1a68982c71085995a3d39b7,0x2a79381f38f4cd3036f9480b7656849accdc89ba1f498023b8c57b447fb1),
(0x4f545f5e7fe148458fdf84f36275c6f0bc16dd71f307bc2aca78ae9f9a63b9cd,0x1f403f06a17941e46df8b5226df3d31da17d663999e18c8bf2d0ea6c29282309,0x2ec54e82dfaa493308f93da6c2e9d0732b83e749c2c233622f98513669857f5d),
(0x9f2fe685473bc1b5883aab8040b052783b77cc577b168009982be5761f12cea7a3196b,0x0,0x5bcdc18391ca263d1021017762d64bbd9fe0c8f8e3ad0c60524f4c0973f63d30e5ee53),
(0x7b8c7a1a0c0799517ff5303904f14d9a4a534612b62b5caa79543c51105f705fb0ab307e76130641,0x0,0x129c621f211703cdbecf39a31105131d7983d929ab5090daca94fd8224804f6c87b70d99ad8925cb),
(0x25efe3ab90b7ee915c781ba299f3ef4b44efde258e0df1,0x0,0x0),
(0x3185dd5572cdb7e1dcdd2f8988ef56259879a4858e94c019c0d9,0x315451ddc5a0bafb272df0202014b7b28f0a5a134a5f947b1b9b,0x1fe7f1b6372867576c5fd8cd1de583a234a6a539b49f201c7202),
(0x39fc7de8cd2c600eb65bfc694a17eee609e8165b15e9c4a7a521fc5,0x2c15f7a7097a5d641a8fc62f36fe70908bb9516517840398ed3ade4,0x106ed8f5f6246f3ed2497008f8ab1622ac3de1e21e6463eb5fcd01f),
(0x2e279d2800ef462535de8f94be5db1c0e5eabfaa9c3a8626a5b80501601,0x850f2fa1470261ba8cf68cfc08964e5d8fdc001803ad8c8ab2c7712b55,0x144155682ae58c6516d676c44bac8ed29f6da34a4b453b4425f762c68b9),
(0xb89e74a003bd1894d77a3e52f976c54d7c7dcc77a1aae53131c46e12c09,0x0,0x2106f53ebd7496afab52fe831872a63ce0935ae008a6253edb72427d5af),
(0x3e41cf2c05c2c04e1139c50c5307c1413ed23fea473dffbd5e0ca4c0e677149,0x1f3e511c0b741cad4822ec8bc3b0d6cfdafc6a9ed3d6607c2cc42051be3a0be,0x2e5d967d4c9ad7ffc335a2e3292dd3655c12d8186d5a1cdb8faa008e63ca72e),
(0x7b9208915140d3fb4ba6df9527344396d3ef6e36caa531d98b01e4c688b64826adf71da26b26e141,0x5627107d79835580e691408e6cb6ddc76bd9c48f616d98522434a678e3ee58ddc378dce53eea6796,0x4e1c880c88f685385e7a193506a46b0384fb28bb3343eb02265728c18e2d02211397f54a0f9c36e5),
(0x3dc40f41e39429f1543dd2237d8ede72eb4d027,0x0,0x0),
(0x94d629dc8ebc12ac229ef416aebae4fc981dc07304b00eeae812e1,0x56402b6b83f3699f6d244811346cf0aded8ffdee3f539b166c6686,0x690228474e97581dced8420f582df05d1061d5f8cdaa2d06c49d1b),
(0x31c821c0653da7bed3146a6416317b08fcc1489b82b19116385bbcc5d,0x2163144bc754c20de6f3e2ef3984117f4d74aa9ddbe2449eb22a41d9a,0x11a59d33eef0068b07b9dc18eed9bf221e1982f6e38794329cebcd441),
(0x3bdb151a5f18157df66ef8feaf9378fc52d860f64e16622b72e11cfad9c8af8fae9,0x34f7b1b1bfcf5edbb1fcb293e30da4e4136f555a714e15fafeac76012a19731556c,0x1e912c2053570978e48182a563785337d75d2211860d799c2096b4c2677a0d5f35b),
(0x218ada1df635678f8a139f91330df02f48d6752c8e753569bf2d30fcdc549b72baf6beb675039,0x0,0x1ad5fd8a5815eb554cf9b89f235ed5e3d7fc952df2910288f9c84fe86be2d4740506b00a117ee),
(0x7b9d2633cb0a6fd70c6ab15daa96add741fdd771e718cd251bd657b210b25c2fa49883d789832441,0x4540205dc4f95c4c512ab0c7c374d80bb9e831bb6239822bdfb95363a8d6767c258d030b11427f98,0x35a39eef362b89b67ea018106933f9a363c320d2500cb8ab402085ec07f965b1630cd05f142e6ad0),
(0x12fd467e4a7b41132f755992a05ed7feb4b1c5a80d536d,0x0,0x0),
(0x17134c9e4fdba7f45879cb7111fb6b49713e94da45c12f3ed6fd,0x136dfca4aa1578c7a77213e9bbc1558521c17e827d22dba8ebc3,0x440510b21b4934ddc9d9e75485ea84ce2bd010e5bce99850623),
(0x1821059d576a21753d67ad23b70b0fbda104e537cbe258105536ef375f036f,0x828cb7c09b27cf5bdee4be36f97643208e559b40f4059d4664d154893fb09,0x10af7442495086417c59a77d12115a941380c4711226acd1b77ab5732edc51),
(0x486310d8063e645fb837076b25212f2e05134b4d36135954ba78aa88efc7a7,0x0,0xf67c0e416c863c0343805018ec97d3c0f80543f7814c153658353ebf7c809),
(0xe4be3fc0a8150d0d7e1d30ede27f708a25f60a482868c02853a96507c80d4dfd96bf,0x0,0x7134971ba4777d770e192cebb2ca580479f800d337b55e7c2d24a086ac372b6561fe),
(0x7b900347bc1cbbed33650622390a8bc0d1b421927c13dd4abdeac49b7ecd9555a88c177731d90e41,0x3ae20a3bf9a2aabfa64de69d37c892b726719fce666c9e8374843b1323a05dff1f9d31a2b2309a58,0x4963550c80b103173cad99d77481ed95ee38a7028f68618a1788601155c583883b78fab35e078783),
(0x1870ac1dd71738e30eb676e7edd1f59453adee0aee6a47,0x0,0x0),
(0x2e431373e570f0f006a416ccaf75503dc66cb4add6541299ab93,0x91ebc1fe3d3ea755141e6d85d74ea5b591d443ae9c2fd1cf0a5,0x2bc308f0f7f95de4fbe24dbbaceae77cf46b8bb048bbef462b47),
(0x174fcccd669de968f358af7d2462297382acf7aeb56c54210e9a63,0x0,0xf94fb34420505904123256f9c5a247f499f4b816724d3efc344de),
(0x2d8365baf91bc7a74e32a2c6d41bb973eed6f8e7f50c0c4614120b8967,0x0,0x1363a4873138a8fefe96e9b2950ee3a6ec0bd34d48ffb6b3555f73ab93),
(0x6f7bfcdd74317f3d98da2592ecf5896678348e10de8cf6296d273cc11dff0c3,0x0,0x57874a122c3ad5eb38a24e898bed8e825c3e8dd81bf0e30b2f616145b407851),
(0x101ceb8c01cb2763e717876e3c3f7cdbb59fdb316e600dff5f807a38ec4c12e45,0x0,0xf0b531c1f720e2ae5b91698941dc8bfda473a464f447427b560a7a156f591340),
(0xa0902f3025df658483cb768b7a5ca5316400e2564d7cdfe7ecdabc454421cd72149,0x0,0x8c286f9fc904b3884300a02c40907d46fe1e0f02ec5efa641c606329974c361f199),
(0x62e9c7a397cf6f48e940f7cc606cabd45cd6ffaf12c7601348fad3c53f9a62b2f48d2a704a897ed,0x0,0x32035564bce41589b81351d0a2c447d42c9be0de5fdc5ac092c0c81fe35b07a5c321b2c09b022ab),
(0x7ba4398c7dc34b1b239135bf7887d6c9740cbf9ad77938181b3988b68f80fb5fb1b074236b26e141,0xa5b1229ff442a24f06b5f07a37ab8f077ccbf5ce6ca33bad8a4ee0765541fa3f59afea5687a0574,0xc98f9f43e1d1036ba678d34fbfbd934abcfbe24b897df2ed7238dc42df77565850a822aed71556e),
(0x56443386d5c3144fa399962b15d04b151ca7fcec423be45d,0x0,0x0),
(0x19547dec073b43a693622f0a386a1c5f5f39e507a2b6092c235532b1,0x0,0x13c3cd7221132a7d7fea8d0180df1a1bce9883599be7c9cac3ce0112),
(0x61830ebd979aba9f8b52323c654b24ce323950441c16f00c203134de1783,0x0,0x331a965fd03f0c3ae1196d6bc3ce225a7c03991e9a877c478149fbf13374),
(0x1860c3af65e6aea7e2d48c8f1952c9547c7e42a932c06260922a30c77f929,0xe6baad86b50eb5d6efd577d835f841f2541df613ab7c09d5ca92eb971952,0xe53145f286849a59191f383d2a2660ed0ab04e732ef167f28f3a3278f967),
(0x3b3ed231f94f028084b3fbe5195400c7fd67eb585375c02a588004754aa01da9d,0x0,0xf1ec3061096b7677129e4317613a0553b1a0cb5c134bd1332e8cd4b566e50bc3),
(0x39299cce378b3b6a0009a80a0b700cc0f64e2fd224da541e64b6fdfdf27308851e9,0x0,0x32c3a4f069f0b7b309b99fb2eb711f0fdd7de40d12fd9e419c0997dfdd9c21c94d4),
(0xe4a67338de2ceda80026a0282dc03303e032e4e0ccd7ca5e3a83455d6ccf0918c59,0x7e17c11dd6ec5b18b70e52c468bfc18bb3ab71c8bab1c97362504c4816eba1bfacb,0xaf8beec4941e28545e078d985246a8f0f8c2abea0920c9f9ca513f78081157addc4),
(0x62e5550d85ef79f43ce25188a5a18052e3a47470ffa771a1314a57e7dfefbf83fb9610ee0b4454d,0x3ef633d8dbb3c4a01135742e6cbf0feb6d9c27829277c143722ece3d944f5266490059f481c3f64,0x1fa56f157581d40589683d89740b4ea3ddb27cc05b5dcf154b7e97ad46994024e9e28572c431b6f),
(0x7b9eaa50e76b58714c1ae5eacf09e0679c8d918bdbc703f8abdf096183785215a7d0cff32da1d501,0x6f5ac1f4fa4ca7bb591f553c680d39264a478712aae2566b73a96116b39d45c430f6189b5094a9bc,0x790a0c962b47293865acf8c429e6511d9696d3796ca104be37027364e110d230b83a79afa1931477),
(0x5e8d8ec8fdf76b6edde98b17c8da1f8b413cfb2aa6ac5997b7,0x0,0x0),
(0x12f2ab711b38dd5e414d53ad5f2a82b7a997150eec0274238f52b1b9c5c2a6b,0x1195a8081f653e413a324f459c69151fe011857099ff4f6c4acbab81d15e382,0x4df78d3694fb67448bca7e01e27a271a33661b71ccf5660f93ac1bc3f79f4),
(0x14a8bf32c9c7dc33712c12f0e3542870b061f78103743f9c5d9bc455224f9d155e0e81eb61,0xae1a4dc9991b9388ef92f1f45c9fd49d58531f5c0bf1f97748713e945320d28c26a6f7980,0x68681861da6437e799b778b44433a725dab0b1dade890fa49173b2bc001cac81b6cdd2f11),
(0x7badd4697b7ae15a348bb52f3d7343e1258a58bc470015bad6ed1ab4d4387cc83b1d82a34934d901,0x3ca7e238daa87eead742f059ea6e6a1506579b8a1d65e5726a934de070c85f04848aa9685766544d,0x9beedb9c23688cab9dbc0d41cfe1dcf70cc57d6ce4e2b00eb9e63d7392605802f5c72a5924e929b),
(0x81709dd3ffdec8414ce15f9e34ecd244202c666fd3e35,0x0,0x0),
(0xcf3105b2665f13fcc0377e8df06fcad7eb2ab5ccfbce803f895d37d,0x46673ab5bee7b14097f315ac21865309be866945e80bd5db681f394,0x5470252eab67db6941be8e8fbac3cba7b989b91a00867775628afb5),
(0x3ec6b1e25ffd61adcdfb3063a06fd7d14dc59e7842f62ee6a0e217f3349f,0x70492dbddf7f3b5e61d3cb2fbcc9f6db6b1343658a5b2fa884aa55307cf,0x114829df2b68e0172b3818c52c590dc3d1f14be127dcf223e3d4d1474b5b),
(0x21231df7266899efa3293eefdb58ec43a3cd889fd6c940d7172164dafcf6c6532f3,0x1cc9678954985425e413385e04b326390e2876154c9420480a8c2637668467f55af,0xf15259baf0b08a2a3fd17dd716552c2c7c4e35ea72a5e7c03df3f9a8c68981b29f),
(0x848c77dc99a267be8ca4fbbf6d63b10e90f96e657a96327f0e06289ad31c070025f,0x5aaebbe87c72cf51ceec6e5655f8be606e9f73435ec62bb30dedf8bd1cd059a5c4e,0x70522289423427a94f2281f94f83398331ef1d356086179536912db86179a67e804),
(0x7baa4a6f05d0d84bffa4801362e34f541f0ee64549b5b4349397631725029b9e5eb71da26b26e141,0x29f85c4745181ea4ba441c69ec34d99c47de4b4292abc655d590bcefddd90eca52cad2a63decbcbf,0x1ad742b0c624c43ff7a44c9a23885ded7bde1a9283249c95828c68818bc9eec2704aff1eb6d7fbd8)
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
private def e1 : PLift (validTo 30) := more e0 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e2 : PLift (validTo 45) := more e1 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e3 : PLift (validTo 60) := more e2 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e4 : PLift (validTo 75) := more e3 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e5 : PLift (validTo 89) := more e4 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e6 : PLift (validTo 103) := more e5 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e7 : PLift (validTo 118) := more e6 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e8 : PLift (validTo 132) := more e7 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e9 : PLift (validTo 147) := more e8 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e10 : PLift (validTo 161) := more e9 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e11 : PLift (validTo 176) := more e10 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e12 : PLift (validTo 190) := more e11 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e13 : PLift (validTo 204) := more e12 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e14 : PLift (validTo 219) := more e13 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e15 : PLift (validTo 233) := more e14 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e16 : PLift (validTo 247) := more e15 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e17 : PLift (validTo 263) := more e16 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e18 : PLift (validTo 278) := more e17 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e19 : PLift (validTo 293) := more e18 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e20 : PLift (validTo 306) := more e19 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e21 : PLift (validTo 321) := more e20 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e22 : PLift (validTo 336) := more e21 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e23 : PLift (validTo 350) := more e22 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e24 : PLift (validTo 366) := more e23 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e25 : PLift (validTo 381) := more e24 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e26 : PLift (validTo 395) := more e25 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e27 : PLift (validTo 410) := more e26 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e28 : PLift (validTo 425) := more e27 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e29 : PLift (validTo 440) := more e28 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e30 : PLift (validTo 455) := more e29 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e31 : PLift (validTo 470) := more e30 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e32 : PLift (validTo 485) := more e31 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e33 : PLift (validTo 499) := more e32 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e34 : PLift (validTo 515) := more e33 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e35 : PLift (validTo 530) := more e34 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e36 : PLift (validTo 545) := more e35 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e37 : PLift (validTo 558) := more e36 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e38 : PLift (validTo 573) := more e37 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e39 : PLift (validTo 589) := more e38 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e40 : PLift (validTo 603) := more e39 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e41 : PLift (validTo 618) := more e40 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e42 : PLift (validTo 633) := more e41 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e43 : PLift (validTo 648) := more e42 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e44 : PLift (validTo 663) := more e43 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e45 : PLift (validTo 678) := more e44 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e46 : PLift (validTo 693) := more e45 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e47 : PLift (validTo 709) := more e46 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e48 : PLift (validTo 724) := more e47 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e49 : PLift (validTo 738) := more e48 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e50 : PLift (validTo 752) := more e49 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e51 : PLift (validTo 766) := more e50 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e52 : PLift (validTo 780) := more e51 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e53 : PLift (validTo 796) := more e52 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e54 : PLift (validTo 811) := more e53 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e55 : PLift (validTo 826) := more e54 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e56 : PLift (validTo 839) := more e55 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e57 : PLift (validTo 855) := more e56 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e58 : PLift (validTo 869) := more e57 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e59 : PLift (validTo 884) := more e58 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e60 : PLift (validTo 898) := more e59 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e61 : PLift (validTo 911) := more e60 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e62 : PLift (validTo 925) := more e61 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e63 : PLift (validTo 940) := more e62 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e64 : PLift (validTo 954) := more e63 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e65 : PLift (validTo 968) := more e64 14 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e66 : PLift (validTo 983) := more e65 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e67 : PLift (validTo 996) := more e66 13 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e68 : PLift (validTo 1012) := more e67 16 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e69 : PLift (validTo 1027) := more e68 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e70 : PLift (validTo 1042) := more e69 15 ⟨by decide +kernel⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 46000 in
private def e71 : PLift (validTo 1056) := more e70 14 ⟨by decide +kernel⟩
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
private def relevant (n : Nat) : Prop := (2*n+1).Prime

private def skip (n t : Nat) : Bool :=
  decide (1<t ∧ t<2*n+1 ∧ t ∣ 2*n+1)

private lemma skip_sound {n t : Nat} (h : skip n t = true) : ¬ relevant n := by
  intro hp
  obtain ⟨hl,hu,hd⟩ := of_decide_eq_true h
  rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega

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
        let x := (bits%65536)/2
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
          exact ⟨(bits%65536)/2,hx,hn,hcpr,hp ▸ parse_sound checked hc⟩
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
  ⟨join u.down (fun _ hl hh => scan_sound e71.down v.down hl hh)⟩

private def init500000 : PLift (Valid 500000 500000) := ⟨fun _ h h' => by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w0 : PLift (Valid 500000 500069) := extend init500000 69
  0x1c002c20c0c2b13978917869c9a0208351ad28d710079445de5098a308410ea628c210422082a0386c96e8981a782e102c108a2529e2592850c160855620a1882150504080130001c006c008c001c00ec2181927d9c2d72851a502cc50982150a87915cad8dd14e1c310422c3915fad804d0cd1c314318420885aa04710bc22c81314160854180e6001800070c3020493602ced897204106a8902236857f3cab080920b042a861cb5050c1e08441a406958ce01c84eabee0a72016860b8420865c470982110603280010002c001c003c005c001c002c006c001c20c08128905fd684b2502e102c108b06bbd419471d1416085598ff1d6e0e3abf36017081608541a2e4d011593462d982014c1e8c2628c2104422d0c6102c10a83815400f4001e000e0046007e000e002e0016000e1820ea606f5612892d3143058211664dd1174ef444d8d3c7c34d114a608b205630e183d0c610823104a9dcc37d6211145882860b042ab1050c6108219070228007008cc001c002c012c001c003c029c001c00bc027c001c01ac002c001c006c0b0c001c002c005c001c304281864c3e8a8265284dc9131461082195a9013041a15e6d94440ee70a94a10422e182e102c10ab9d2e63d1887688a020845fa943f8e248e3b184c514309c21044a0a03900010a441021cf8e3eb6d8cdd90a5a19ef280c209821547c6a0218e2860b042a95de78b8a2628a18c205821d561472dc310ba5ce05c20982156104c10684809400bc000e6830e098d9344fd2c7451620a182c10ca1b1754162082117bad1551114b05d101e08541035f8a3996c5880b430582114104bfc93e2ae889e58f1ca1c31431840f044a0e015003800298003800780058003800b802f80038005800780038125801d8003940c1a040942b62ac4a88ce38f46148c2704329f627aa298e130422a3d9bcc5e107b7fac2d0350123134170836087420006001400cb ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w1 : PLift (Valid 500000 500116) := extend w0 47
  0x304098c615314109c3ce962e283e1082191608245854b4c4d5918572ea0820d45491041a9d3cc9f8c233e27a63092f48729b3c1e08741421a005a00230007000b000f00070017002700070810b4db1b2ed0d6bee98c2922c4184208652fd26ac3fb284108875349ea2dd1d36602d09983e2882154fccd1fc70582150807d8014850415745e409bc2f186103c1088b840b041aa5898a78e21b648405b00c9e45fb226bfd01d684f1252417081e0894101e2003a0007001b000b0007002f2810b0a154233445c5ba02c410422820943434a820835d09423648e182d0c17081608741be88b958595754c6aee7092922628c21043ac099a24bcc13141f08260874181c6000a0007000b0850263fefeb0b208a22228e182c10a82704a5615d1620e1882115de50ec605a18c205821d04e613468cc229184106af6030ae2c8e26282e102c10e82835c0084000e041e10204090ba0dd7136fba420c96308160855cfbe3fdb14640b8a0b43184208754e7bdab43084108837e8f2148310c76ce07c2104222c1068303240074000e5020e90c587da1deb4f1becb1c3143104328945b56119245c505a182c10c85069d8c31aba32626898a22282e1082195990351870c2708410ca6648d638e18c205821d0705c80260003c001c023c002c001c7041594bcaa0fe3898a2c41042a99147aa3aafb486102c10a820ab65006b82fc51840f04222c1048256c6ca83245d018420845d497d31c9cb1314588308260894181560028018b0007000b006b00072c302048c506b4de18240a638c2058215658ad11702cf10422cc7305190251870c610821d0caa7aea79804e08705918420845a324431c50c6107c10e82827c004009a6000e001e102040dafb345a5cd13fa60c21042ad1922e28a18c20582194d9670f313079d2c610821904c56c12b239b96386286208551c293541f081608542011a00100007004b000b00070027000f ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w2 : PLift (Valid 500000 500183) := extend w1 67
  0x1c003c030c001c206092e274450ea708129a25186108219048be8aaa3bc811146102c10aa024aea8a0ca128c22282e108221049dca116940b0c71840b042a9c9d521724b058215070c180080002c001c005c003c001c002c035c001c00bc006c001c2060c1a758b46c8df201744184208554307820d42c5b88fc039452fec893a58d1923e28e18a182c112ba8962f5285c650c2058219080b8800e8008c001c15ec002c001c003c023c001c002c214890ad11ef8d2045eb8fa658d4258b8a0b84208741037b72a43d31084e340610821148b2c4450582114736006b6117e40d1050c170841108105ac00c4000e00ae001e000e3860a345ae2dcdae20369e3b185c51114610821d50c4106b860b842084413dd4501852680f3e58e32050c6102c10ebb96e40a3082d8817840b0432c207820d080ac80210017c001c008c002c001c50414b21179b58553a70c20d82116103c106835530a90a1de78a460782115914d1840b042ac3960ee380414c2f36c5024f4c6fd2c6103c10e84051c008c1820eefaa78c04a15b2468828620865bb2450c41088265aca03e7268da382c108aec2db05e01dce3aa0b351a23d9a9e2628b1070c170841168284ec003c000e00160eb6000e001e007e000e10657ce726d083fbd21e240a183c10a82713f8551faa45305820d04cdcb8dcba2e28e188211691cecad09b0678b8a3862860b84208a41825a002800b30007017f000b0007021f001b0007000b083821409201b04db144c1441608345a18820d6f902083572a2d31f1444505c20982190aec8111607e12c6104c108b026ee35c1c6e4531ca408e38a18c21044a08123002400038e0810204881278a165881e58c120410ab307384a3082117ac91de40c21042a19a395475b12715a5641786308410abb67d758659982862086535943081e084410232000e002f0007008700170007000f000b0007 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w3 : PLift (Valid 500000 500226) := extend w2 43
  0x4670007000f000b0007001b00170007000b000f00070818c060d7cc81db42fe483c106afdde5411146883862860f043a8627a23c9268fe92238e0b842087418266faaed912456ea0a309401608458420835430782114104820834003c18304081027f0cbde3c0319be88a4c9a0b84208559fcb1a20c205821517084106b58bc541ae9a809eb34078903a28821d1e08252d76f5441250c21042a0a2010010000384181057ac27f5c71b612b02e1082116880b431840b042aa49305ab2c5c51c314309821d7b04682b7c556546d91cb53452303e102c10e8307cc00700e2e000e002e0016000e0436302042d0e21acdb1c8d3478e50c72050c1f082e08753146883860b042a92397561b3b345c51042a189a8a9625c81c47171450c6102c10eae28a184e1082154812c651c6102c10c8407840030000e00161050aa9ff125a12339c344104229cc686b8d1016c4184130432099be84ab3c421f1e8ae3441842085546787d85845230b8a3441c31431840b04520c1d3000b00038011841c18658613ba2b1086382f451c307a18821969167083205882860f04322e10820d0a458c5cf156b3467f2c50c410aa0825d993468838617840b043a141bd000f000384343b9cbf918f08a182e105c10883614367ed0ddca1430982114451841f042a0953764ac29ae9e260963ec8143184208753f25a40ba202d0c170816087410366001c000f0007016b000b00070812bc81dd81e685557105f9d546102c10a864a8b10a9c02c7962860f8420855611d65719ecfd5470e982872850c1708411284867c001001fe000e0016002e000e004e38204081b72a7040be22283c106b0d29a4b6341d3541620c20582196c4c76b0fe3888a3862860b043a98a2c40582116b607253710b8a3082e0854143260016 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w4 : PLift (Valid 500000 500298) := extend w3 72
  0x2c001c012cb04081837867cc591de402f0c160844782095092c45902228b101708410eac41041a0d7790f7dbc3b185e3088a1b042a09aa2cfec02d883862860b042a2e1082150614380060001c002c017c001c5040c283676ea028e2682c71c16860b042ad461840f0422a8922628e18a18c21043abf8c7505cf2511c95280a638ec61840b0442c9bbc56148b280f86582f0c410c8309e400101822609f64484bbc21d79e2c41840b042aaab678b1050c17082e0865377c941744d6980b042215936e5e438417084106a0ff38610821506135801a0001c003c005c001c015c002c001c04ec003c001c002c0a8c001c005c2041412282ab6c8f8d9a248e0b0422da9e78a97ce1947178c2086541e522e5f1aa61395b1145a245b1c305c205821d4f491041a102590032000381cf86359a360ac3487d0117e60c238e182e103c10e82657db825d1d50a80820d5a556dbdd147fa80bd4a1842087418496002200071c1ba10bc2678875d0511f55680b32582e1082190cd8392fb2380add4143184208553f79c3081e08541c4760012000b0007000f003b0007000b002f0007001b000f0007026700870007083020ac5fb8897017860f840f042292922f184c50582155bffc812b10f3d546d707638e9089f306990218e2b1870c2608a51640a18c20582150611680008002c001c008c105c001c002c006c001c003c09bc001c005c015c001c00bc002c001c00ec180c001c002c00fc001c056cb04147a599d358619bea83dcf5a623e59e296482d0c610822170c17081608459d943a480582110a29274f81645284d111450c1708160865af12a43082608453c718413042a0a221003900038414123fb7c85c19e04f11640a182c10a85562554c5ea50ce3882116524d104220c329c3cf584534690e2754050c410aaa2115ae35b281e084584208441042e006e ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w5 : PLift (Valid 500000 500348) := extend w4 50
  0x7006b182820a838fad61f36caa08a14e1841f042a2c104a530e29fbe3782d01840f042a0d2dcda43712854a503c108be2898a0f840b04320e2ff00040003802980058003800b8618138d43d41ac44f05ac605a18c20582194a1b290c205821106e544155a156954472900f84208543aa000bf6846c91f1416860b840f0432d10360854145e600120007000b0027000718b051409bc0621b7441ecd1041afd4a148c3a28d1050c1f084110b0e08541041a15215cb9645230b8a2084511d68081258c238e18c2078221562857b02860f04220a2e700213a141870ce2ca1b99434a488b2070c610821d50c41068f0412096820a02e0fb9229648821145d4a25e6119d14f178c308410ebdee6898a22282f0c6103c10e820b74000c000e06c6005e000e001e0016000e1020ac78fcadf804baea02083418576a598a6f09461041a9460b820d561cad51114410aac45ed41608b6a0d1050c1608641c59a000a001b0007000b000f00070818224fbac3cb23a2898a0ba20b1070c50c6102c112bf82aa3b63dc6e5584fdaca82e76948160864b82090aa951b2a76211146883863082608645c2104220a2c10052000b8003807f81df8003805980058003960c1020489c9350730670b5658f8a20855e8c2c40582114dc905820d442ec017f109853050c1e085502a680e5ca178c0b431840b043a0c2b300250e083876a4501a77c55a742b0366268ecca1c3104323e104c106b89bf38fb885990224805c2104329b1017b23da962628b1070c410e830a9400e0000e0016052e000e18316ca7c28d707cc910640c20b821567a50c2104220946485f4df1ec1345cb2c41088256f62d513144451c305a18c205821d697a6a8238e2861784208841c52a001600cb00070023000f0007001b ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w6 : PLift (Valid 500000 500420) := extend w5 72
  0xe06360016000e0036182060937caf2a300fe38c210422094369f6db182940b041aea0d5053c22e4cc1a8c1b0432897ca22e282c108a12c05585b32c1e0844106b200180007000b03330007003b007700070017000f00070023000b0007022b002f0007000b0c1021ad8607d616093450c4108aa97a0cb6301281608451c7111470c410a9104e010985706f653c4106b1481d145883862860b840f0442a34a14309c2104320834f0032000380b380138003800781d3800384281b429c3ac8804b0aa3084108a7fe68b2388638a182c10c9359f31a83079d01ca40d1070c17082608741316b740b7083e10820d41fe702e108219041a280128002c001c017c003c001c002c304083830e9ec65d6171416863081e085525cffdae0ab91d2184208552c4b1c314305c2104320997650ac0aac9405883860b042a8c9fd216ae60d1017081608745a18c205821117084106828ce400dc000e05d60126000e00360a86000e002e0016000e001e0046000e00160ca6000e01b6001e000e10265d192cb83b4e68d3205e30c205821906ffe8250ef8dd923a480782110e9956a23b92863902fc81840f0432a3204451a202c10e830cac00681020a0986384c57467f4d128c3a28b10610821d6bd5290b3ca1714410a83759fb85b832b668d1061082154106a1d2861082110618e80160001c0d2c002c001c009c041c001c002c005c001c003e6060810252f4a028d9385c518420855174b05820d591c1608356bd344c51842085410241edd11034e80b32070c410aa2282c106a183daa8bce58e8a3082608741861e0026 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w7 : PLift (Valid 500000 500484) := extend w6 64
  0x2e000e08ee0036000e03160016000e001e00f6000e00160046000e004e001e000e00a61030a09091bd31818144572982228d105882087520c4f1041ae18a18c21042a1d00daaa0e79223840f04220966fdaac2952844510422b6c65aa762058215071e580060001c1a3c002c001c50a0d70365545d44da83b181e084506730cb42c8e2b18410a9a0409f4795d7139d344c505821117081608351c71d146104c10aaf641481708160854107820068081826e94dd51be660a3205880f840b04320d4479cecbc1b0412e183c108826b1c2116e11e1660a9f30471c50c410ca0a9b3ca5886880b840b0432083b7000e000380058043800380078c282830cbb2acab8c82583e10821126082545bfa43aa66886920b840b0432081ab85aa62572870c50c2608554b08a420835ac79c266963862863081608854640c2058211071d380150001c024c005c001c00fc002c001c00bc20408323a4439b63bfc9e286308160855a202c106a082412af17baf785ae50a182c1088368942e4d31094609820d0a930b406e650f8a0f8417042aef922b481043a0c399000800038005800d8003800b801d800380f182398003800780058003840828304b8a11436f8f8a0b041ae811a06562145e62a0d10610821962f2c6103c108a9ad955f9884106b58e2628a183e108219081c3801b11040833291af8ae8b1c0a22228e888638b8a3081608745820941900bc30582110409fb15d4b432b1b4874c905c205821576302f0c50c16085549296a08211061bc80148001c002c003c001c304081a06b22bbb881e082595053545690344184208643a53012d1b08ee4a17144108a6759a632429e308410cb8613041a063710002060c73c11386172c651c70c1686308410eae0066a8a4617141e08543b3f52aa890e9a3081e0845361b9c1df180dcf1612470c1e0874186c60008000701c70023 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w8 : PLift (Valid 500000 500534) := extend w7 50
  0xe0016001e000e0226019e000e004e0076000e010e0016000e18b0e0c1b06822cae8a183e1082117c16a0278e0f0422d50d406a30a1882150aaa32238ee21662f6b7f00b759a3d18410a8b841304224e10820d0822780010006c001c002c005c001c00bc70a141260d7484b7ba90e1882114632c4f1c41088b475a5dd5d16f246103c108a08341bd499e2ab93859900f0422b9513f604fee9a8278e3a28c20782210622080030001dd0e095da6f2c0e4434aa21e482c108b2f780d8be2628a1882150caea415612c13450c1f08410aa7a49e2eeb386103c10c8390c400b0001e000e2820a14182695b0062c03860b041a2d0c61082114313e6b088a2c41042a82090aae35780b804a4983a4810422c218e06d8a0ca1840b0432a806a2238e3081e08541c8420010000b00070017009f0007000b14103060d82c815447424a83f25d01f142e08559a6280bf9e7898ae78b8a0b842087528c13041a9fb678a18c21042abb52f39b8017082e08441482a0026000734282040d1680f635f05e183c106a0825b4d7d546108211651c6104c108824fff3c13c02da668851304f1c4451c305821d4c3851131450c17081e08741880e003e00570007000f03470007001b000b0007341030a15377e6a0ca2da98e8a208454f426a0a2a58d1070c6102c10ebe28b101e08441026344d1a8c0b48c13842085596a602c106ba28d10410aaf0b3874518417042a0e3f7002600078003800598182b6753fc8be3a28b1017081e085412d6db541a394286308410ab3a4955817f660a18c21043a094889a430fd381708160845dfa9c362cc1b4707a18c210442083ed002300038a0c18a0e8dce5505b9094c4451620a18821970c6104c10885436a3a8241d28887922cc81a2082197c514309821541a4b5f1310d461a204c10aa6f2ea63081e0844207b6005c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w9 : PLift (Valid 500000 500586) := extend w8 52
  0x7700070027000b0007000f1410557eaa033b28671c1f082e08552893bf6470c50c410a87728b5a82ad668ec61620e18821904cb8252145034416083511458830816087418996002a0007000b1410306eee3203ba20c8143078211565cd16b4b1e240bc6184208755da22bdb10caedac35f281622882197c922d510397a4328a6882150725d80060001c0f5c003c001c005c03fc001c030c002c001c04ac009c001c002c204082b1bf0dac88320431c6102c10aa13dd6a89c922c405c2104320c2ad1d4deee8b238820d76650dd92308410abe23e233be202754877ae70821950c1608341096200060007000f001b00070023016b0007081a5146b1c788609ba02306682d0c6108219040d66fbf67743608251b66088ca171450c160865ae85138df0582110625180040002c001c1e5c005c001c002c30c081025c1ed11b7f3441900b04222f0c1686208453db04bcdf1619f6a0df4678902582e10821d74250f8a0f431840b0432d3d329898a308410a83924c009c000e31649d06d2ef0bf206883862863082e087410216c4afa19f80611c61082111608250412a5b03f57c2314d5b517841dea476c5fc91431840b044a0a48700770c0828569833c4eb2c5880f842085533247a303e108215483982a248a18821569870cfef08ec680b221567b5843c91f64098a3863081608a40c8fe00ba0007003f082826ff7da8266cc07c20582117532e35914ddb4ac0ac61042a3410256cb74a37c6880f840b04222c104ace48a18821164e0a90824a18524745143104420c47100100003800780058003803d8a081115bf4fad97c41213c78e50a54a10640a461c310442f8a2e28c21042aa02ca234133868c91a202c10c9704938995605d04d11144108a38e2f184108b081e08441c8c20088 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w10 : PLift (Valid 500000 500651) := extend w9 65
  0xe0036002e000e01c61870a197710dcb431a48e182e1082154a9020835bd0623b43ddb14852f2c50c410c82402f1f1b82975385230c2058215796ed4c5c505c2104320a5510013000380078005800380138c081830a820a8ab8deb9a3136685e1082154f8d44ed0e0922b1870c5e0865ed8d447d90368e3b187c50b821d5e8594c160835a20a18c21042a0a54500370003800580078003801f86081b6ed3b92708f120491c50c16085413a4b1a63a481ca40e18c20582194106820ad3762d0ba3d18d0124710422ef5e4b0af82c106a548171426085414a720070000700cf00530007004b000b000702cf00230007000b0027000701f70812cf714ae29b96eae210baeae22288215048c5792e2c2385738160834135a663e0f08b3920b840b042295f69d61042a0e52900070003808380078003815180058003800d84081855871db2d0ab2c756158c3863081e086553959545883862860f0432bc61d1450c610821904fcdb9aa3b1e9e286308410ab05274865d982f52817860b842088414a3a00340007000b002f00070017003f0007000f01d30007081851608123e37d405b392308e286308410cac41041a9238820d1786208358e940bc314318420864102682e5116b4b1a20c205821544b07d9f611a8c208455a2cb546a3098a2086424a120076000b00070c1114ef314c4842a033ef9e208441065ba04485d1430b820d41048b041a9747828ef881f8465a1dd219ac2fc814318420884189f6001e000f0007000b004b0007005308303060d4a701fb4298e291844518420865a8c2b181f08410aa839501fe7341e08457b94527745bc9131450c360865840d54b744a2502c1088313b40018000e11304093ff17ec0e96582d0c1608457519c26b4c16b943518178628620885095db2c0d105883860f4305c205822170dcd11949426b287890308160874249b2004e ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w11 : PLift (Valid 500000 500693) := extend w10 42
  0xe01b61020415523d1085f1840f041aa18820d6006a4d914305c21042a2d53e60d7923860b431842704328cf110da164c9776445413c17860f430582210a2e480250001c006c002c001c003c30609a254c571c367d3158c30816085566d3460898248e308410cb6d95d58640b5a83fa48fe38a6383c10e8396e400d0000e0016002e000e06de001e000ef861a09a3ae80d324e1a8c2c414310432e8a0b84170422a0d5eb0ba2b328671c5880b4305c2104421d0a821a22ae894607c210422a18c20782117820b5510c713146883081e088410b5e0008001b00072c105693abf5911f23bac3081e0845cdcb05a18c20582150409e1653ac2563d014e4097205630c21043a98a0b041ac930896d8a84a171417081e087414b460046000b0007001700b30007000b01130007000f18883474834c574917141f08410aab2044c6308dfcce0bc20b82150c9987a2248e262888a286308410ea99357b6849650d6389461842088414b2e002800071c2820aa5c81aa2a85d0111fa80f8a0b840f0432cd2a78d4605c21042ac205820d04ee04e11d260d101ec405821554c3b8c4f10c20b8215052c580180304141386668c8e58824a1431840b0432b4d65212524711c6103c10c8306d1088aa2f528260835ba660ec61d141f08410ca495d010422bda99e5ba386286308410c8415e40088000e00460016000e18751c8360dd1789865b422196328e238e2860b841704421c3a5db7a62867387f65082116b1c17081e0845ccdb606e02e882c40d8219042b780028051c001c002c30a09fe45531228f4453903441042a086387a9541d240fe382d0c6108219610820d5c511146108219160d3091cd7102a4f1620c21042ab101686208455044e1db1c31842086420aba0004 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w12 : PLift (Valid 500000 500750) := extend w11 57
  0x38007800580038414526a96368e3e2898a2c405e182e102c110b0d826a8f7f306102c10a8777956208e119fcb1620c2078215522ca03d1876302f0c50c6102c11282991400d8005e000e0016001e000e00960306000e002e004e000e58504083305c220b6260960b4310422cdbea231c81114410aa6b40ea0708a90cf0ed8041088a6f9f94e5310ffd3050c160845840f042288a0b840f04220a6390010000580038161840dfc68be0b00ea23056074dd3c55b73c45903860b043ac1bd5a5a1554fbd71bd93417e28a183e10822105316800e0001c002c008c001c021cb04af5ce6b8fbd48aa2c49e88f1ca1a202c10c8b5157e4ec710d6df90f7050c6103c10ab148158c3441c31840f04420e61d00160003801780078003803d8005800384541050a0dd82d8571234df5441c91c30582154f1414b02363384108aa04c1a20c2078215729a70d106102c10ab44184208443bc2ff48758cd1c31431042aa72070c1708410c8298440024002e000e00160dde000e00460396000e001e1820eae0ad475e15419c3269638c81f146102c10eba28d105880b042a086ba818a25785a90218e20845840b041a083bc77db584a30c20d82114c518420845114b1f1416c41c307822107300800e0001c005c002c001c20439506faa0f9258ca38ec61620c207821d04caf7a235a95013144108a8c9cc5178748cd1042a0d87a4e2f745883084108b19231d81d146108219052fa80028003c001c002c00fc001dd041c12674cd413ea60e188211616d06b0c9f07507612c50c410ca188c758694919124410a824ab7624e611c59431c814305c210432e18a18c2078219042f5801102040d06a185647ff3d11c24b1c309821504951fe98b1a9406990286208542a7229758431c688386208550422141a077c374b083c104a48e308260845a20b1016085414bbe000c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w13 : PLift (Valid 500000 500810) := extend w12 60
  0x7005f000b0007001b000f0007000b077300070057008f0007281353204d5c146f6ef647451c31840b04322d84c0a2c08510fd613144451430582190c086ab7f9e2f648c238e18c2098219160825a20c210422ee9ce18471f14170816088418d760062066f0007081030615d872026f00cc0fe5602f082e0845229dea0b101e0845b72474514305c2104329f92bf41c231b229ac82c108ac405820d0935380088002c001c003c00fc001c002c00ec001cf041d53085ab745874573b83ecfd01a20821577b906397c7ffcd1c31430582196652c27081e084418d320010000f000708685621b884bb10b41e298b106107c10aa47ab478f884106826accd11cf24f1df2456302d0c1708160875d0fc6a0d3205230c205821d0234980138005c001c111c002c001c20a0860a160d76e11ac37328431c50c1e085509c9447e9b3c70c50c610821d48a4d143184208559c714318420855b143a428c81840b042aec61041a154a2627646852c41068b041a0c68500330a1813e23387b1cd18d246f900b042a35b4e4f17e40ca38b23882156880b84208542b7f2955158864d942daf098a2228c2078219632d9a80b314688308410e8399d400ec000e001605be000e001e046e000e00361071a867ff7d70486dd117a942084412ebffcae2a26688c720160845840f04220d45c490afc427e66888a0b43184208650b74f1b724611c1708410e8299a40008000e10204929dc88ac2204960b4307c20582156131f32d0e7e418b238ec9484a30e8a0b043ab14e5aa37edd015b2461082190632d80140002c001c008c038c001c002c015c001c009c006c001c04ec5040c2baa64b17b08e7914017081e084594e94444507821157826d2d09e2ad5604108876c8abcb0350963e2898a3081e0865d530d31842085410ca2000c ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w14 : PLift (Valid 500000 500871) := extend w13 61
  0xd8003800b80058003813782bd8003800594143824829a022b268e8a2c41042ad3cdb504a4983081e085525d3a43863082608542add2856903f8e2b181f082e0865412d24ae09a4a1c31840f043a1074100400003801780438003842c30204a80f52176a4f1fd245880b042abf9234405821116f1861082117135f4c4ae509e38bc61431043ada1a78d7b678d79306112c4a900b842088418e660052005f0007000f000b0007004b00270007000b000f0007001b185824873e98f7c5390328e0bc31042a820904a3e18992f882ca05820d724fed8b82d18a88b342a23e7963084110831c940040000e30222093aa9c29426888ca10724410aaa7155d5be2d5268a04a1d8c2862087515142ab435e48a1882156b1c50c4108831c5c00c400f6000e0f5e0016000e002e19e060810248f53a8358e2e2888a0b042aa182c106824cf46d51d0e602c106a8e7ed585c5184208654c2603c106bfb09e0bf14688286308160875bfa60a72026084420e0a00520007000b001b00070830204156ffad3179b3468838620855c31430582116844d1041af298993ac23862862085418316b6e4f48ef89d34e1c31840b042a2f0c2608353141e08354c19c0f840b042a0e6f500110011800383a980078003803580058003801f8a29cfa0a5a58479214eb0a638b8a26283e105c10e910abad14aa24d62541d1470c410aa2481a20a188215416dad5143c9446883083e087420dc600560007000b009300071429116d1307c8ba26f09e285962628a18c21043a8c8a78d1050c410aa1193500be386208442be366aec8b5206883082608554ab3a420fb3817081e086410db2009400170007000f1838306ef0278965ce1d1444505c210432eee7616d6210e806b9744ea1290ad45402608655f2ad1ee0d101686138420865c3184208441cd920086 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w15 : PLift (Valid 500000 500919) := extend w14 48
  0x1e30007000f0c1a506f1d5bc996211141e0835193e80d1050c410a8a6d84c35c58a982c41c309c20782197ffd85519689c3948111450c36088582260e184c108849ebc000c000e00460016000e2870a4c2827071b4c44900bc3184208553a40b238c20b82151f081e083591ba80a7204108bbb52d9de01d54b1620c207821904c4a0f19ba218e2f1870c410aa39286882c4104320c7a1002000078003800580138003840c1830e0d72b200b5f18db0a4251850c260855c305a18821145e983084108b0a483c106836e3b5113a409461431842086511c8a42628a18c21043ad8e6789fa588211053ca80018206081055b928b5c6ec911146106c10aa1f89e251850c1708410ca5f2850c41088f04120dc544f14593454250e18c210432fff435050e694c6090328e2c4143184208a414f12001200070017089830a98094047053c7c51c307821560903a282c10882680853bb7c6a30c2058211451cd152660b8a2228e18a18c207822971884cde6110a33468830816086418ef6000800070c29306094e0f1cc38470c41068ba203c106bf21425686db13c625a708c9226282d0c4110ab186102c1088704082a97302a88079a3c34c1d14410ab084106b084106a9184106b084108829dbc001c0016000e001e056e000e001628e0a96edfbcde1a714a4257cc11b241708410cbac33535c13f8ad314c814416863081e0875cefdc82e0ea81a222283c10a831d840040000e0126001e000e022e00ae000e00360016000e00ee002e000e001600a6000e001e0076000e28d040d1a34f1f7245630b101708410cb49e9fae368e22288215755394c51422902e103c10a8a060912058d7155660c2058211260825c307c209821141985551314178630826087418ea60020 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w16 : PLift (Valid 500000 500991) := extend w15 72
  0x61629ef58d545e8a7094605c20b82155b52daad0acb3a23dd963d181708410e85061534942ce48ca382f451042aea09a2228d1050c1708410ea2c8178c20845840b04221081d002c00038e081051a0818606d826aab88e38d460782115e30b10178628613043288c4e131426084509134588308410ab07d3853198278e0b4310432d638ce382e102c10a8b0412ac607a18c21042ada38a18821108405800e8002c001c038c0b3c001c002c008c001c003c005c001c20a354fccf1cf3347a3098a30826086523f280fb92208451646e29747f424cb035975cae37867484c333c170816088414ffe005a003f00070c1033ed5d8e988b2017082e08459edf444c51620a18c21043ab8a308160844ebb740cd8188a1531a20a182e106c10cad1cc11145880f842087414fe6001a000b00072c1aa55b6cae8952594da11640c21042a09f03dad4300acea1d61840b0422296a6fa42599501c31840b042ac872782e104c10c831f940074037e000e00161032e9fb48f6044999d5163cb1eb942cc8171450c17084112827e6074c5c0b3c7c3a709d201608552e40c21042aceb306a30bc6171470c6108221053ec80100001c008c009c001c006c00ec001c003c002c001c206081035402fe6d0ecca05a184c108b441840b0422b3b678e18a182c10a8272c2a02e6cc1d44b1842085562bc2a090653507450982194104829f3400280456000e0016001e000e00be0036000e014e002e000e043e0016000e011e00ee000e00160166000e002e0966000e0076001e000e005e0016000e004e0096000e001602b6000e582060810b491fd2b096f9a21a48d101686208652f940b84208445820970c2e0835cb4e0b64588308160854283549b290a7934017084108a8c13422e8c207821171cc8d51842085410f860018 ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 46000 in
private def w17 : PLift (Valid 500000 501000) := extend w16 9
  0x14c001c002c017c001c2064c1331455fcbe2d196ec5c1229346882860b0432883065bba24a4888a3082e0865af245390286138420865607c55456302c10882a0dc0074001e000e2860618133ad541b6238e2e282c1088bc314318420855d141708410882439f14c63b982e2882117167e2ad0db4a175246883860b431840b0452f13aa33b804a302e88208540d05e0020 ⟨by decide +kernel⟩

end SixteenthPowerCheck

theorem OMA.solution : OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H1_R1.H1 := by
  intro n hn hu hp
  obtain ⟨x,hx,hb,hc,hs⟩ :=
    SixteenthPowerCheck.w17.down n (by omega) (by omega) hp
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
