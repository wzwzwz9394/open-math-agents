import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Dual linear Cauchy-kernel orthogonality reduction for MathOverflow 503713.

This reduction inverts the Cauchy-kernel system in
OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3, collapsing the
(n + 1) * n / 2 inhomogeneous bilinear Cauchy-kernel unit-sum equations
  sum_i w_i / ((r_k - a_i) * (r_l - a_i)) = 1    (k != l)
down to only n homogeneous linear Cauchy-kernel orthogonality equations
  sum_k u_k / (a_i - r_k) = 0                    (0 <= i < n)
with dual rational weights
  u_k = p_k^n / prod_{l != k} (p_k - p_l),       p_k = r_k * (r_k + 1).

Geometrically, the primal rational function H(X) / A(X) = X - c + sum_i w_i / (X - a_i)
has a free level parameter c, whereas its reciprocal A(X) / H(X) = sum_k u_k / (X - r_k)
has no free parameter: the monic degree-n numerator
  N(X) = sum_k u_k * prod_{l != k} (X - r_l)
is uniquely determined by r_0, ..., r_n alone, and its n roots are precisely the zeros of
the linear Cauchy sum.

This reduction splits OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 into three hypotheses:
  H1: Dual monic partial-fraction interpolation (N is monic of degree n, solves the n + 1
      dual anchor-product equations, and satisfies the partial-fraction evaluation identity).
  H2: Dual-to-primal shift-antisymmetric reciprocity and Cauchy-kernel inversion.
  H3: Pure homogeneous linear Cauchy-kernel orthogonality existence for every n > 2.

The companion theorem necessary proves that any solution to the quadratic-shift formulation
satisfies H3 (given H1), certifying that the reduction is lossless.
-/

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Polynomial Finset PretzelQuadShift PretzelAnchor

/-- Dual monic partial-fraction interpolation: for any n > 0 and n + 1 integers r_k with
pairwise distinct quadratic values p_k = r_k * (r_k + 1), the numerator polynomial
N(X) = sum_k u_k * prod_{l != k} (X - r_l) with u_k = p_k^n / prod_{l != k} (p_k - p_l)
is monic of degree n, solves the n + 1 dual anchor-product equations over Q, and satisfies
the partial-fraction evaluation identity away from the poles r_k. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (r : Fin (n + 1) → ℤ), Function.Injective (fun k => r k * (r k + 1)) →
      let u : Fin (n + 1) → ℚ := fun k =>
        ((r k * (r k + 1) : ℤ) : ℚ) ^ n /
          ∏ l ∈ Finset.univ.erase k,
            (((r k * (r k + 1) : ℤ) : ℚ) - ((r l * (r l + 1) : ℤ) : ℚ))
      let N : Polynomial ℚ :=
        ∑ k : Fin (n + 1), C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))
      N.Monic ∧
      N.natDegree = n ∧
      (∀ k : Fin (n + 1),
        N.eval (r k : ℚ) *
          (∏ l ∈ Finset.univ.erase k, ((r k + r l + 1 : ℤ) : ℚ)) =
          ((r k * (r k + 1) : ℤ) : ℚ) ^ n) ∧
      (∀ x : ℚ, (∀ k : Fin (n + 1), x ≠ (r k : ℚ)) →
        N.eval x =
          (∏ k : Fin (n + 1), (x - (r k : ℚ))) *
            ∑ k : Fin (n + 1), u k / (x - (r k : ℚ)))

/-- Dual-to-primal reciprocity and Cauchy-kernel inversion: if n + 1 integers r_k not in {0, -1}
with pairwise distinct r_k * (r_k + 1) and n integers a_i not in {0, -1} satisfy the n + 1
dual anchor-product equations, then a_i * (a_i + 1) are pairwise distinct, r_k != a_i, and
the pair (a, r) solves the primal bilinear Cauchy-kernel unit-sum equations. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (r : Fin (n + 1) → ℤ) (a : Fin n → ℤ),
      (∀ k : Fin (n + 1), r k ≠ 0 ∧ r k ≠ -1) →
      Function.Injective (fun k => r k * (r k + 1)) →
      (∀ i : Fin n, a i ≠ 0 ∧ a i ≠ -1) →
      (∀ k : Fin (n + 1),
        (∏ i : Fin n, (r k - a i)) *
          (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) =
          (r k * (r k + 1)) ^ n) →
      Function.Injective (fun i => a i * (a i + 1)) ∧
      (∀ (k : Fin (n + 1)) (i : Fin n), r k ≠ a i) ∧
      ∀ (k l : Fin (n + 1)), k ≠ l →
        ∑ i : Fin n,
          (((a i * (a i + 1) : ℤ) : ℚ) ^ n /
            ∏ j ∈ Finset.univ.erase i,
              (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))) /
            (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ))) = 1

/-- Pure homogeneous linear Cauchy-kernel orthogonality: for every n > 2 there exist n + 1
integers r_k not in {0, -1} with pairwise distinct r_k * (r_k + 1) and n pairwise distinct
integers a_i not in {0, -1} disjoint from r_k solving the n linear Cauchy equations. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ (r : Fin (n + 1) → ℤ) (a : Fin n → ℤ),
      (∀ k : Fin (n + 1), r k ≠ 0 ∧ r k ≠ -1) ∧
      Function.Injective (fun k => r k * (r k + 1)) ∧
      (∀ i : Fin n, a i ≠ 0 ∧ a i ≠ -1) ∧
      Function.Injective a ∧
      (∀ (i : Fin n) (k : Fin (n + 1)), a i ≠ r k) ∧
      ∀ i : Fin n,
        ∑ k : Fin (n + 1),
          (((r k * (r k + 1) : ℤ) : ℚ) ^ n /
            ∏ l ∈ Finset.univ.erase k,
              (((r k * (r k + 1) : ℤ) : ℚ) - ((r l * (r l + 1) : ℤ) : ℚ))) /
            ((a i : ℚ) - (r k : ℚ)) = 0

theorem main : H1 → H2 → H3 → OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 n hn
  obtain ⟨r, a, hr_ne, hr_quad_inj, ha_ne, ha_inj, hdisj, horth⟩ := h3 n hn
  let u : Fin (n + 1) → ℚ := fun k =>
    ((r k * (r k + 1) : ℤ) : ℚ) ^ n /
      ∏ l ∈ Finset.univ.erase k,
        (((r k * (r k + 1) : ℤ) : ℚ) - ((r l * (r l + 1) : ℤ) : ℚ))
  let N : Polynomial ℚ :=
    ∑ k : Fin (n + 1), C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))
  obtain ⟨hN_monic, hN_deg, hN_anch, hN_eval⟩ := h1 n (by omega) r hr_quad_inj
  change N.Monic at hN_monic
  change N.natDegree = n at hN_deg
  change ∀ k : Fin (n + 1),
    N.eval (r k : ℚ) * (∏ l ∈ Finset.univ.erase k, ((r k + r l + 1 : ℤ) : ℚ)) =
      ((r k * (r k + 1) : ℤ) : ℚ) ^ n at hN_anch
  change ∀ x : ℚ, (∀ k : Fin (n + 1), x ≠ (r k : ℚ)) →
    N.eval x =
      (∏ k : Fin (n + 1), (x - (r k : ℚ))) *
        ∑ k : Fin (n + 1), u k / (x - (r k : ℚ)) at hN_eval
  let A : Polynomial ℚ := ∏ i : Fin n, (X - C (a i : ℚ))
  have hA_monic : A.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hA_deg : A.natDegree = n := by
    dsimp [A]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hN_eval_a : ∀ i : Fin n, N.eval (a i : ℚ) = 0 := by
    intro i
    have hne : ∀ k : Fin (n + 1), (a i : ℚ) ≠ (r k : ℚ) :=
      fun k hk => hdisj i k (Int.cast_injective hk)
    rw [hN_eval (a i : ℚ) hne]
    have hsum0 : ∑ k : Fin (n + 1), u k / ((a i : ℚ) - (r k : ℚ)) = 0 := horth i
    rw [hsum0, mul_zero]
  have hN_eq_A : N = A := by
    let D : Polynomial ℚ := N - A
    have hD_deg : D.natDegree < n := by
      have hle : D.natDegree ≤ n := by
        dsimp [D]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (le_of_eq hN_deg) (le_of_eq hA_deg))
      have hc0 : D.coeff n = 0 := by
        dsimp [D]
        rw [Polynomial.coeff_sub]
        have hN1 : N.coeff n = 1 := by rw [← hN_deg]; exact hN_monic.leadingCoeff
        have hA1 : A.coeff n = 1 := by rw [← hA_deg]; exact hA_monic.leadingCoeff
        linarith
      by_cases hD0 : D = 0
      · rw [hD0, Polynomial.natDegree_zero]; omega
      · have hne : D.natDegree ≠ n := by
          intro heq
          have hlc : D.coeff n ≠ 0 := by
            rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD0
          exact hlc hc0
        omega
    have haQ_inj : Function.Injective (fun i : Fin n => (a i : ℚ)) :=
      fun i j hij => ha_inj (Int.cast_injective hij)
    let s : Finset ℚ := Finset.univ.image (fun i : Fin n => (a i : ℚ))
    have hs_card : s.card = n := by
      dsimp [s]
      rw [Finset.card_image_of_injective _ haQ_inj, Finset.card_univ, Fintype.card_fin]
    have hD_eval : ∀ x ∈ s, D.eval x = 0 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      dsimp [D]
      rw [Polynomial.eval_sub, hN_eval_a i]
      have hA0 : A.eval (a i : ℚ) = 0 := by
        dsimp [A]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hA0, sub_self]
    have hD0 : D = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D s hD_eval (by omega)
    exact sub_eq_zero.mp hD0
  have hanch_Z : ∀ k : Fin (n + 1),
      (∏ i : Fin n, (r k - a i)) *
        (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) =
        (r k * (r k + 1)) ^ n := by
    intro k
    apply Int.cast_injective (α := ℚ)
    have hq := hN_anch k
    rw [hN_eq_A] at hq
    have hAev : A.eval (r k : ℚ) = ∏ i : Fin n, ((r k : ℚ) - (a i : ℚ)) := by
      dsimp [A]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    rw [hAev] at hq
    push_cast at hq ⊢
    exact hq
  obtain ⟨ha_quad_inj, hdisj_ra, hunit⟩ := h2 n (by omega) r a hr_ne hr_quad_inj ha_ne hanch_Z
  have hr_inj : Function.Injective r := by
    intro k l hkl
    exact hr_quad_inj (by dsimp only; rw [hkl])
  exact ⟨a, r, ha_ne, ha_quad_inj, hr_ne, hr_inj, hdisj_ra, hunit⟩

theorem necessary : H1 → OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 → H3 := by
  classical
  intro h1 htarget n hn
  obtain ⟨G, hGdeg, hG0, hGsplit⟩ := htarget n hn
  let P : Polynomial ℤ := X ^ n * (X + 1) ^ (n + 1) + G.comp (X * (X + 1))
  obtain ⟨hPmonic, hPdeg⟩ := quad_shift_monic_and_deg n G hGdeg
  obtain ⟨y, hy_eq⟩ := monic_splits_over_int (2 * n + 1) P hPmonic hPdeg hGsplit
  have hP0 : P.eval 0 = G.eval 0 := by
    dsimp [P]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp, zero_pow (by omega : n ≠ 0), zero_mul, zero_add]
  have hPm1 : P.eval (-1) = G.eval 0 := by
    dsimp [P]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    have hz : (-1 + 1 : ℤ) = 0 := by ring
    rw [hz, zero_pow (by omega : n + 1 ≠ 0), mul_zero, mul_zero, zero_add]
  have hy_ne : ∀ i : Fin (2 * n + 1), y i ≠ 0 ∧ y i ≠ -1 := by
    intro i
    constructor
    · intro h0
      have hev := congrArg (fun p : Polynomial ℤ => p.eval 0) hy_eq
      rw [hP0, Polynomial.eval_prod] at hev
      have hprod0 : (∏ j : Fin (2 * n + 1), (X - C (y j)).eval 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
      rw [hprod0] at hev
      exact hG0 hev
    · intro hm1
      have hev := congrArg (fun p : Polynomial ℤ => p.eval (-1)) hy_eq
      rw [hPm1, Polynomial.eval_prod] at hev
      have hprod0 : (∏ j : Fin (2 * n + 1), (X - C (y j)).eval (-1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hm1])
      rw [hprod0] at hev
      exact hG0 hev
  have hPanti : P - P.comp (-1 - X) = (2 * X + 1) * X ^ n * (X + 1) ^ n := by
    dsimp [P]
    rw [Polynomial.add_comp, Polynomial.comp_assoc, X_mul_X_add_one_comp_shift,
      base_poly_comp_shift]
    ring
  have hanch : ∀ i : Fin (2 * n + 1),
      (∏ j ∈ Finset.univ.erase i, (y i + y j + 1)) = (y i * (y i + 1)) ^ n := by
    intro i
    have hev := congrArg (fun p : Polynomial ℤ => p.eval (y i)) hPanti
    rw [Polynomial.eval_sub, Polynomial.eval_comp, hy_eq, Polynomial.eval_prod,
      Polynomial.eval_prod] at hev
    have hv0 : (∏ j : Fin (2 * n + 1), (X - C (y j)).eval (y i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hv0, zero_sub] at hev
    have hcomp_eval :
        (∏ j : Fin (2 * n + 1), (X - C (y j)).eval ((-1 - X : Polynomial ℤ).eval (y i))) =
        -(∏ j : Fin (2 * n + 1), (y i + y j + 1)) := by
      have hterm : ∀ j : Fin (2 * n + 1),
          (X - C (y j)).eval ((-1 - X : Polynomial ℤ).eval (y i)) = -(y i + y j + 1) := by
        intro j
        simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_neg,
        Finset.card_univ, Fintype.card_fin]
      have hodd : (-1 : ℤ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd, neg_one_mul]
    rw [hcomp_eval, neg_neg,
      ← Finset.mul_prod_erase Finset.univ (fun j => y i + y j + 1) (Finset.mem_univ i)] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_pow] at hev
    have h2ne : 2 * y i + 1 ≠ 0 := by omega
    apply mul_left_cancel₀ h2ne
    rw [mul_pow]
    linarith [hev]
  have hy_quad_inj : Function.Injective (fun i : Fin (2 * n + 1) => y i * (y i + 1)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hfact : (y i - y j) * (y i + y j + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with hsub | hadd
    · have hyij : y i = y j := by linarith
      have hdvd : 2 * y i + 1 ∣ (y i * (y i + 1)) ^ n := by
        rw [← hanch i]
        have hmem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
        have h2 : y i + y j + 1 = 2 * y i + 1 := by omega
        rw [← h2]
        exact Finset.dvd_prod_of_mem _ hmem
      have hcop1 : IsCoprime (2 * y i + 1) (y i) := ⟨1, -2, by ring⟩
      have hcop2 : IsCoprime (2 * y i + 1) (y i + 1) := ⟨-1, 2, by ring⟩
      have hcop : IsCoprime (2 * y i + 1) ((y i * (y i + 1)) ^ n) :=
        (hcop1.mul_right hcop2).pow_right
      obtain ⟨u0, v0, huv⟩ := hcop
      obtain ⟨k0, hk0⟩ := hdvd
      have hmul1 : (2 * y i + 1) * (u0 + v0 * k0) = 1 := by rw [hk0] at huv; linarith
      have hne01 := hy_ne i
      have hge3 : 2 * y i + 1 ≥ 3 ∨ 2 * y i + 1 ≤ -3 := by omega
      have hb3 : u0 + v0 * k0 ≥ 1 ∨ u0 + v0 * k0 = 0 ∨ u0 + v0 * k0 ≤ -1 := by omega
      rcases hb3 with hb | hb | hb <;> rcases hge3 with ha | ha <;> nlinarith
    · have hprod0 : (y i * (y i + 1)) ^ n = 0 := by
        rw [← hanch i]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩) hadd
      have hbase0 : y i * (y i + 1) = 0 := by
        by_contra hne0
        exact pow_ne_zero n hne0 hprod0
      have hne01 := hy_ne i
      rcases mul_eq_zero.mp hbase0 with h0 | hm1 <;> omega
  let a : Fin n → ℤ := fun i => y ⟨i.1, by omega⟩
  let r : Fin (n + 1) → ℤ := fun k => -1 - y ⟨n + k.1, by omega⟩
  have hr_ne : ∀ k : Fin (n + 1), r k ≠ 0 ∧ r k ≠ -1 := by
    intro k
    have h := hy_ne ⟨n + k.1, by omega⟩
    dsimp [r]
    omega
  have hr_quad_inj : Function.Injective (fun k : Fin (n + 1) => r k * (r k + 1)) := by
    intro k l hkl
    dsimp only [r] at hkl
    have hyq : y ⟨n + k.1, by omega⟩ * (y ⟨n + k.1, by omega⟩ + 1) =
        y ⟨n + l.1, by omega⟩ * (y ⟨n + l.1, by omega⟩ + 1) := by linarith
    have hfin := hy_quad_inj hyq
    have hval := congrArg Fin.val hfin
    dsimp at hval
    exact Fin.ext (by omega)
  have ha_ne : ∀ i : Fin n, a i ≠ 0 ∧ a i ≠ -1 := fun i => hy_ne ⟨i.1, by omega⟩
  have ha_inj : Function.Injective a := by
    intro i j hij
    have hq : y ⟨i.1, by omega⟩ * (y ⟨i.1, by omega⟩ + 1) =
        y ⟨j.1, by omega⟩ * (y ⟨j.1, by omega⟩ + 1) := by
      dsimp [a] at hij; rw [hij]
    have hfin := hy_quad_inj hq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hdisj : ∀ (i : Fin n) (k : Fin (n + 1)), a i ≠ r k := by
    intro i k heq
    have hq : y ⟨n + k.1, by omega⟩ * (y ⟨n + k.1, by omega⟩ + 1) =
        y ⟨i.1, by omega⟩ * (y ⟨i.1, by omega⟩ + 1) := by
      have hrq : r k * (r k + 1) = y ⟨n + k.1, by omega⟩ * (y ⟨n + k.1, by omega⟩ + 1) := by
        dsimp [r]; ring
      rw [← hrq, ← heq]
    have hfin := hy_quad_inj hq
    have hval := congrArg Fin.val hfin
    dsimp at hval
    omega
  have hA_anch : ∀ k : Fin (n + 1),
      (∏ i : Fin n, (r k - a i)) * (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) =
        (r k * (r k + 1)) ^ n := by
    intro k
    have hfull := hanch ⟨n + k.1, by omega⟩
    have hsplit := prod_fin_split n (fun j : Fin (2 * n + 1) => y ⟨n + k.1, by omega⟩ + y j + 1)
    have hfull' : (∏ j : Fin (2 * n + 1), (y ⟨n + k.1, by omega⟩ + y j + 1)) =
        -(2 * r k + 1) * (r k * (r k + 1)) ^ n := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin (2 * n + 1) => y ⟨n + k.1, by omega⟩ + y j + 1)
        (Finset.mem_univ ⟨n + k.1, by omega⟩), hfull]
      have h1 : y ⟨n + k.1, by omega⟩ + y ⟨n + k.1, by omega⟩ + 1 = -(2 * r k + 1) := by
        dsimp [r]; ring
      have h2 : y ⟨n + k.1, by omega⟩ * (y ⟨n + k.1, by omega⟩ + 1) = r k * (r k + 1) := by
        dsimp [r]; ring
      rw [h1, h2]
    have hleft : (∏ i : Fin n, (y ⟨n + k.1, by omega⟩ + y ⟨i.1, by omega⟩ + 1)) =
        (-1 : ℤ) ^ n * ∏ i : Fin n, (r k - a i) := by
      have ht : ∀ i : Fin n, y ⟨n + k.1, by omega⟩ + y ⟨i.1, by omega⟩ + 1 = -(r k - a i) := by
        intro i; dsimp [a, r]; ring
      rw [Finset.prod_congr rfl fun i _ => ht i, Finset.prod_neg,
        Finset.card_univ, Fintype.card_fin]
    have hright : (∏ l : Fin (n + 1), (y ⟨n + k.1, by omega⟩ + y ⟨n + l.1, by omega⟩ + 1)) =
        -(2 * r k + 1) * ((-1 : ℤ) ^ n * ∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun l : Fin (n + 1) => y ⟨n + k.1, by omega⟩ + y ⟨n + l.1, by omega⟩ + 1)
        (Finset.mem_univ k)]
      have hk1 : y ⟨n + k.1, by omega⟩ + y ⟨n + k.1, by omega⟩ + 1 = -(2 * r k + 1) := by
        dsimp [r]; ring
      rw [hk1]
      congr 1
      have ht : ∀ l ∈ Finset.univ.erase k,
          y ⟨n + k.1, by omega⟩ + y ⟨n + l.1, by omega⟩ + 1 = -(r k + r l + 1) := by
        intro l _; dsimp [r]; ring
      rw [Finset.prod_congr rfl ht, Finset.prod_neg,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      simp
    have hsq1 : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
      rw [← pow_add, show n + n = 2 * n by omega, pow_mul]; norm_num
    have h2ne : -(2 * r k + 1) ≠ 0 := by omega
    apply mul_left_cancel₀ h2ne
    rw [hfull', hleft, hright] at hsplit
    calc
      -(2 * r k + 1) * ((∏ i : Fin n, (r k - a i)) *
          (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)))
          = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) *
              (-(2 * r k + 1) * ((∏ i : Fin n, (r k - a i)) *
                (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)))) := by rw [hsq1, one_mul]
      _ = ((-1 : ℤ) ^ n * ∏ i : Fin n, (r k - a i)) *
            (-(2 * r k + 1) * ((-1 : ℤ) ^ n *
              ∏ l ∈ Finset.univ.erase k, (r k + r l + 1))) := by ring
      _ = -(2 * r k + 1) * (r k * (r k + 1)) ^ n := hsplit.symm
  let u : Fin (n + 1) → ℚ := fun k =>
    ((r k * (r k + 1) : ℤ) : ℚ) ^ n /
      ∏ l ∈ Finset.univ.erase k,
        (((r k * (r k + 1) : ℤ) : ℚ) - ((r l * (r l + 1) : ℤ) : ℚ))
  let N : Polynomial ℚ :=
    ∑ k : Fin (n + 1), C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))
  let A : Polynomial ℚ := ∏ i : Fin n, (X - C (a i : ℚ))
  obtain ⟨hN_monic, hN_deg, hN_anch, hN_eval⟩ := h1 n (by omega) r hr_quad_inj
  change N.Monic at hN_monic
  change N.natDegree = n at hN_deg
  change ∀ k : Fin (n + 1),
    N.eval (r k : ℚ) * (∏ l ∈ Finset.univ.erase k, ((r k + r l + 1 : ℤ) : ℚ)) =
      ((r k * (r k + 1) : ℤ) : ℚ) ^ n at hN_anch
  change ∀ x : ℚ, (∀ k : Fin (n + 1), x ≠ (r k : ℚ)) →
    N.eval x =
      (∏ k : Fin (n + 1), (x - (r k : ℚ))) *
        ∑ k : Fin (n + 1), u k / (x - (r k : ℚ)) at hN_eval
  have hA_deg : A.natDegree = n := by
    dsimp [A]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hN_eq_A : N = A := by
    have hdiff_deg : (N - A).natDegree < n + 1 := by
      have hle : (N - A).natDegree ≤ max N.natDegree A.natDegree := Polynomial.natDegree_sub_le _ _
      omega
    have hrQ_inj : Function.Injective (fun k : Fin (n + 1) => (r k : ℚ)) := by
      intro k l hkl
      have h1' : r k = r l := Int.cast_injective hkl
      exact hr_quad_inj (by dsimp; rw [h1'])
    let s : Finset ℚ := Finset.univ.image (fun k : Fin (n + 1) => (r k : ℚ))
    have hs_card : s.card = n + 1 := by
      dsimp [s]
      rw [Finset.card_image_of_injective _ hrQ_inj, Finset.card_univ, Fintype.card_fin]
    have hdiff_eval : ∀ x ∈ s, (N - A).eval x = 0 := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.eval_sub]
      have hA_rk : A.eval (r k : ℚ) *
          (∏ l ∈ Finset.univ.erase k, ((r k + r l + 1 : ℤ) : ℚ)) =
          ((r k * (r k + 1) : ℤ) : ℚ) ^ n := by
        have h := congrArg (Int.cast : ℤ → ℚ) (hA_anch k)
        have hAev : A.eval (r k : ℚ) = ∏ i : Fin n, ((r k : ℚ) - (a i : ℚ)) := by
          dsimp [A]
          rw [Polynomial.eval_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp
        rw [hAev]
        push_cast at h ⊢
        exact h
      have hprod_ne : (∏ l ∈ Finset.univ.erase k, ((r k + r l + 1 : ℤ) : ℚ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        have hpne : r k * (r k + 1) ≠ r l * (r l + 1) := fun h => hlk (hr_quad_inj h).symm
        have hsum_ne : r k + r l + 1 ≠ 0 := by
          intro h0
          have hl_eq : r l = -1 - r k := by omega
          apply hpne
          rw [hl_eq]
          ring
        exact_mod_cast hsum_ne
      have heq : N.eval (r k : ℚ) = A.eval (r k : ℚ) := by
        apply mul_right_cancel₀ hprod_ne
        rw [hN_anch k, hA_rk]
      linarith
    have hdiff0 : N - A = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (N - A) s hdiff_eval (by omega)
    exact sub_eq_zero.mp hdiff0
  refine ⟨r, a, hr_ne, hr_quad_inj, ha_ne, ha_inj, hdisj, ?_⟩
  intro i
  have hne : ∀ k : Fin (n + 1), (a i : ℚ) ≠ (r k : ℚ) :=
    fun k hk => hdisj i k (Int.cast_injective hk)
  have hA0 : A.eval (a i : ℚ) = 0 := by
    dsimp [A]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hN0 : N.eval (a i : ℚ) = 0 := by rw [hN_eq_A, hA0]
  rw [hN_eval (a i : ℚ) hne] at hN0
  have hprod_ne : (∏ k : Fin (n + 1), ((a i : ℚ) - (r k : ℚ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hne k)
  exact (mul_eq_zero.mp hN0).resolve_left hprod_ne

end OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
