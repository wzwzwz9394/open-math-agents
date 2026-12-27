import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1
import Mathlib

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H3.R1.H1

The target bounds the total nontrivial 5-quotient sum over the positive-discriminant generic
locus (A, B nonzero, 4*A^3 + 27*B^2 < 0) without rational 5-torsion by
(1 + eps) * V * prod_{p < Y} (1 - p^(-10)) * H^(5/6), with V = 2^(4/3) * 3^(-3/2).
This file separates the two independent inputs of that bound:
1. H1 (elementary lattice-point count): the number of reduced curves of height at most H
   in the locus is at most (1 + eps) * (1/5) * V * prod_{p < Y} (1 - p^(-10)) * H^(5/6).
   The region {A < 0, 27*B^2 < 4*|A|^3, 4*|A|^3 <= H} has area exactly (1/5) of the box
   {4*|A|^3 <= H, 27*B^2 <= H}, whose area is V * H^(5/6); the sieve at p < Y gives the
   Euler factor. Probe: the ratio count / ((1/5) * V * H^(5/6)) tends to 1/zeta(10).
2. H2 (Bhargava-Shankar Theorem 1, normalised): on the same locus, the average of
   |E(Q)/5E(Q)| - 1 over the curves without rational 5-torsion, counted against all curves
   of the locus, is at most 5 + eps. (|E(Q)/5E(Q)| <= |Sel_5(E)| and the average size of
   Sel_5 is at most 6 on this family.)

Unconditionally proved inside this file:
- main: H1 with eps' / 3 and H2 with eps' (eps' = min eps 1) give the (1 + eps) bound.

Credit: @bigdegenenergy
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped BigOperators Topology

/-- Elementary count: the reduced curves of height at most H on the positive-discriminant
generic locus number at most (1 + eps) * (1/5) * V * prod_{p < Y} (1 - p^(-10)) * H^(5/6). -/
def H1 : Prop :=
  ∀ Y : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (({E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}.ncard : ℕ) : ℝ) ≤
      (1 + ε) * (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) *
        ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) *
        (H : ℝ) ^ (5 / 6 : ℝ)

/-- Bhargava-Shankar Theorem 1 on the positive-discriminant generic locus, normalised by the
number of curves of the locus: the nontrivial 5-quotient sum over the curves without rational
5-torsion is at most (5 + eps) times the number of curves of the locus. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : {E ∈ heightLE H | (E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) ∧
        ¬ ∃ P : E.toWeierstrass.Point, P ≠ 0 ∧ (5 : ℤ) • P = 0},
      ((Nat.card (E.1.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) - 1 : ℕ) : ℝ)) ≤
      (5 + ε) *
        (({E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}.ncard : ℕ) : ℝ)

private lemma primes_prod_pos (Y : ℕ) :
    0 < ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  refine Finset.prod_pos fun p hp => ?_
  have h2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
  have h2' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast h2
  have h1 : (1 : ℝ) < (p : ℝ) ^ (10 : ℕ) := one_lt_pow₀ h2' (by norm_num)
  have hinv : ((p : ℝ) ^ (10 : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith

private lemma combine (S N K X ε e : ℝ) (he : 0 < e) (heε : e ≤ ε) (he1 : e ≤ 1)
    (hN0 : 0 ≤ N) (hK : 0 < K) (hX : 0 ≤ X)
    (hS : S ≤ (5 + e) * N) (hN : N ≤ (1 + e / 3) * (1 / 5 : ℝ) * K * X) :
    S ≤ (1 + ε) * K * X := by
  have hKX : 0 ≤ K * X := mul_nonneg hK.le hX
  have h1 : (5 + e) * N ≤ (5 + e) * ((1 + e / 3) * (1 / 5 : ℝ) * K * X) :=
    mul_le_mul_of_nonneg_left hN (by linarith)
  have hc : (5 + e) * ((1 + e / 3) * (1 / 5 : ℝ)) ≤ 1 + ε := by
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]
  have h2 : (5 + e) * ((1 + e / 3) * (1 / 5 : ℝ)) * (K * X) ≤ (1 + ε) * (K * X) :=
    mul_le_mul_of_nonneg_right hc hKX
  have h3 : (5 + e) * ((1 + e / 3) * (1 / 5 : ℝ) * K * X) =
      (5 + e) * ((1 + e / 3) * (1 / 5 : ℝ)) * (K * X) := by ring
  have h4 : (1 + ε) * K * X = (1 + ε) * (K * X) := by ring
  rw [h4]
  linarith

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 Y ε hε
  have he : 0 < min ε 1 := lt_min hε one_pos
  have heε : min ε 1 ≤ ε := min_le_left _ _
  have he1 : min ε 1 ≤ 1 := min_le_right _ _
  have hK : 0 < (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) *
      ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) :=
    mul_pos (by positivity) (primes_prod_pos Y)
  filter_upwards [h1 Y (min ε 1 / 3) (by positivity), h2 (min ε 1) he] with H hN hS
  exact combine _ _ _ _ ε (min ε 1) he heε he1 (Nat.cast_nonneg _) hK (by positivity) hS hN

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1
