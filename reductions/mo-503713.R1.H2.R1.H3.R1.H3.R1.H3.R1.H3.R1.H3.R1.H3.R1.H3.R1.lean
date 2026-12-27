import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Quarter-degree even-odd Bezout determinant reduction for MathOverflow 503713.

This reduction transforms the dual linear Cauchy-kernel orthogonality problem
OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 into a single
2-by-2 integer polynomial Bezout determinant identity at quarter degree.

Decomposing the odd-root polynomials
  f_R(X) = prod_k (X - (2 * r_k + 1)) = A_R(X^2 - 1) + X * B_R(X^2 - 1)
  f_N(X) = prod_i (X - (2 * a_i + 1)) = A_N(X^2 - 1) + X * B_N(X^2 - 1)
cuts the polynomial degrees down to at most (n + 1) / 2 and eliminates all
2n + 1 root variables, rational numbers, divisions, Cauchy sums, injectivity
constraints, and disjointness constraints. The entire system collapses to the
single integer polynomial determinant identity
  B_N * A_R - A_N * B_R = (-1)^(n + 1) * X^n
together with rational splitting, odd constant terms, and non-vanishing at +-1.

This reduction splits OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3
into three hypotheses:
  H1: Even-odd Bezout determinant to odd-root dual anchor-product equations.
  H2: Dual anchor-product equations to homogeneous linear Cauchy-kernel orthogonality.
  H3: Quarter-degree even-odd Bezout determinant splitting existence for every n > 2.

The companion theorem necessary proves that any solution to the dual linear
Cauchy-kernel orthogonality target satisfies H3, certifying losslessness.
-/

namespace PretzelBezout
open Polynomial Finset

theorem coeff_X_mul_even (q : Polynomial ℤ) (j : ℕ) :
    (X * Polynomial.expand ℤ 2 q).coeff (2 * j) = 0 := by
  cases j with
  | zero =>
    simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Polynomial.coeff_X_mul,
      Polynomial.coeff_expand (by decide : 0 < 2), if_neg (by omega)]

theorem even_odd_shifted_decomp (p : Polynomial ℤ) :
    ∃ A B : Polynomial ℤ,
      p = A.comp (X ^ 2 - 1) + X * B.comp (X ^ 2 - 1) := by
  let E : Polynomial ℤ := Polynomial.contract 2 p
  let O : Polynomial ℤ := Polynomial.contract 2 p.divX
  let A : Polynomial ℤ := E.comp (X + 1)
  let B : Polynomial ℤ := O.comp (X + 1)
  have hA : A.comp (X ^ 2 - 1) = Polynomial.expand ℤ 2 E := by
    dsimp [A]
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      show (X ^ 2 - 1 + 1 : Polynomial ℤ) = X ^ 2 by ring, Polynomial.expand_eq_comp_X_pow]
  have hB : B.comp (X ^ 2 - 1) = Polynomial.expand ℤ 2 O := by
    dsimp [B]
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      show (X ^ 2 - 1 + 1 : Polynomial ℤ) = X ^ 2 by ring, Polynomial.expand_eq_comp_X_pow]
  refine ⟨A, B, ?_⟩
  rw [hA, hB]
  ext d
  rw [Polynomial.coeff_add]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d
  · rw [coeff_X_mul_even O j, add_zero, Polynomial.coeff_expand_mul' (by decide : 0 < 2),
      Polynomial.coeff_contract (by decide : 2 ≠ 0), Nat.mul_comm]
  · rw [Polynomial.coeff_expand (by decide : 0 < 2), if_neg (by omega), zero_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_expand_mul' (by decide : 0 < 2),
      Polynomial.coeff_contract (by decide : 2 ≠ 0), Nat.mul_comm,
      Polynomial.coeff_divX]

theorem X_sq_sub_one_natDegree : ((X ^ 2 - 1 : Polynomial ℤ)).natDegree = 2 := by
  have h1 : (X ^ 2 : Polynomial ℤ).natDegree = 2 := by simp
  have h2 : (1 : Polynomial ℤ).natDegree = 0 := by simp
  rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · simp [h1]

theorem neg_X_natDegree : ((-X : Polynomial ℤ)).natDegree = 1 := by
  rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]

theorem even_odd_comp_neg (A B : Polynomial ℤ) :
    (A.comp (X ^ 2 - 1) + X * B.comp (X ^ 2 - 1)).comp (-X) =
      A.comp (X ^ 2 - 1) - X * B.comp (X ^ 2 - 1) := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.comp_assoc,
    Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, neg_sq]
  ring

theorem even_odd_natDegree_bounds (p A B : Polynomial ℤ)
    (hp : p = A.comp (X ^ 2 - 1) + X * B.comp (X ^ 2 - 1)) :
    A.natDegree ≤ p.natDegree / 2 ∧ B.natDegree ≤ (p.natDegree - 1) / 2 := by
  have hneg : p.comp (-X) = A.comp (X ^ 2 - 1) - X * B.comp (X ^ 2 - 1) := by
    rw [hp, even_odd_comp_neg]
  have hneg_deg : (p.comp (-X)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, neg_X_natDegree, mul_one]
  have hA_eq : 2 * A.comp (X ^ 2 - 1) = p + p.comp (-X) := by
    rw [hneg, hp]; ring
  have hB_eq : 2 * (X * B.comp (X ^ 2 - 1)) = p - p.comp (-X) := by
    rw [hneg, hp]; ring
  have h2_deg : ∀ q : Polynomial ℤ, (2 * q).natDegree = q.natDegree := by
    intro q
    rw [show (2 : Polynomial ℤ) = C 2 from rfl, Polynomial.natDegree_C_mul (by norm_num)]
  have hA_le : A.natDegree * 2 ≤ p.natDegree := by
    calc
      A.natDegree * 2 = A.natDegree * ((X ^ 2 - 1 : Polynomial ℤ)).natDegree := by
        rw [X_sq_sub_one_natDegree]
      _ = (A.comp (X ^ 2 - 1)).natDegree := (Polynomial.natDegree_comp).symm
      _ = (2 * A.comp (X ^ 2 - 1)).natDegree := (h2_deg _).symm
      _ = (p + p.comp (-X)).natDegree := by rw [hA_eq]
      _ ≤ max p.natDegree (p.comp (-X)).natDegree := Polynomial.natDegree_add_le _ _
      _ = p.natDegree := by rw [hneg_deg, max_self]
  have hB_le : B.natDegree ≤ (p.natDegree - 1) / 2 := by
    by_cases hB0 : B = 0
    · rw [hB0, Polynomial.natDegree_zero]; omega
    · have hBc_ne : B.comp (X ^ 2 - 1) ≠ 0 := by
        intro h0
        have hlc : (B.comp (X ^ 2 - 1)).leadingCoeff = 0 := by rw [h0, Polynomial.leadingCoeff_zero]
        have hm : (X ^ 2 - 1 : Polynomial ℤ).Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, X_sq_sub_one_natDegree]
          simp [Polynomial.coeff_one]
        rw [Polynomial.leadingCoeff_comp (by rw [X_sq_sub_one_natDegree]; omega),
          hm.leadingCoeff, one_pow, mul_one] at hlc
        exact Polynomial.leadingCoeff_ne_zero.mpr hB0 hlc
      have hB_deg : 1 + B.natDegree * 2 ≤ p.natDegree := by
        calc
          1 + B.natDegree * 2 = (X : Polynomial ℤ).natDegree + (B.comp (X ^ 2 - 1)).natDegree := by
            rw [Polynomial.natDegree_X, Polynomial.natDegree_comp, X_sq_sub_one_natDegree]
          _ = (X * B.comp (X ^ 2 - 1)).natDegree :=
            (Polynomial.natDegree_mul Polynomial.X_ne_zero hBc_ne).symm
          _ = (2 * (X * B.comp (X ^ 2 - 1))).natDegree := (h2_deg _).symm
          _ = (p - p.comp (-X)).natDegree := by rw [hB_eq]
          _ ≤ max p.natDegree (p.comp (-X)).natDegree := Polynomial.natDegree_sub_le _ _
          _ = p.natDegree := by rw [hneg_deg, max_self]
      omega
  exact ⟨by omega, hB_le⟩

theorem coeff_interpolate_top_succ (n : ℕ) (p z : Fin (n + 1) → ℚ)
    (hp : Function.Injective p) :
    (Lagrange.interpolate Finset.univ p z).coeff n =
      ∑ k : Fin (n + 1), z k / ∏ l ∈ Finset.univ.erase k, (p k - p l) := by
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, div_eq_mul_inv]
  congr 1
  have hdeg : (Lagrange.basis Finset.univ p k).natDegree = n := by
    rw [Lagrange.natDegree_basis hp.injOn (Finset.mem_univ k)]
    simp
  have hlc : (Lagrange.basis Finset.univ p k).coeff n =
      (Lagrange.basis Finset.univ p k).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg]
  rw [hlc, Lagrange.basis, Polynomial.leadingCoeff_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Lagrange.basisDivisor, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_X_sub_C, mul_one]

theorem sum_dual_weights_eq_one (n : ℕ) (p : Fin (n + 1) → ℚ)
    (hp : Function.Injective p) :
    ∑ k : Fin (n + 1), (p k) ^ n / ∏ l ∈ Finset.univ.erase k, (p k - p l) = 1 := by
  have hdeg : ((X : Polynomial ℚ) ^ n).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Polynomial.degree_X_pow]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : n < n + 1)
  have heq := Lagrange.eq_interpolate (s := Finset.univ) (v := p) (f := (X : Polynomial ℚ) ^ n)
    hp.injOn hdeg
  have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff n) heq
  rw [coeff_interpolate_top_succ n p (fun k => ((X : Polynomial ℚ) ^ n).eval (p k)) hp] at hcoeff
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow_self] at hcoeff
  exact hcoeff.symm

end PretzelBezout

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Polynomial Finset PretzelBezout

/-- Even-odd Bezout determinant to odd-root dual anchor-product equations: any quarter-degree
integer Bezout pair (A_R, B_R, A_N, B_N) whose shifted even-odd lifts split over Q with odd
constant terms and non-vanishing at +-1 yields distinct odd-index parameters (r, a) solving
the n + 1 dual anchor-product equations. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (A_R B_R A_N B_N : Polynomial ℤ),
      B_N * A_R - A_N * B_R = (-1 : Polynomial ℤ) ^ (n + 1) * X ^ n →
      let f_R : Polynomial ℤ := A_R.comp (X ^ 2 - 1) + X * B_R.comp (X ^ 2 - 1)
      let f_N : Polynomial ℤ := A_N.comp (X ^ 2 - 1) + X * B_N.comp (X ^ 2 - 1)
      f_R.Monic → f_R.natDegree = n + 1 → (f_R.map (Int.castRingHom ℚ)).Splits →
      f_N.Monic → f_N.natDegree = n → (f_N.map (Int.castRingHom ℚ)).Splits →
      Odd (A_R.eval (-1)) → Odd (A_N.eval (-1)) →
      (A_R.eval 0) ^ 2 ≠ (B_R.eval 0) ^ 2 → (A_N.eval 0) ^ 2 ≠ (B_N.eval 0) ^ 2 →
      ∃ (r : Fin (n + 1) → ℤ) (a : Fin n → ℤ),
        (∀ k : Fin (n + 1), r k ≠ 0 ∧ r k ≠ -1) ∧
        Function.Injective (fun k => r k * (r k + 1)) ∧
        (∀ i : Fin n, a i ≠ 0 ∧ a i ≠ -1) ∧
        Function.Injective a ∧
        (∀ (i : Fin n) (k : Fin (n + 1)), a i ≠ r k) ∧
        ∀ k : Fin (n + 1),
          (∏ i : Fin n, (r k - a i)) * (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) =
            (r k * (r k + 1)) ^ n

/-- Dual anchor-product equations to homogeneous linear Cauchy-kernel orthogonality: if
n + 1 integers r_k with pairwise distinct quadratic values r_k * (r_k + 1) and n integers
a_i disjoint from r_k satisfy the n + 1 dual anchor-product equations, then every a_i is a
zero of the dual linear Cauchy sum. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (r : Fin (n + 1) → ℤ) (a : Fin n → ℤ),
      Function.Injective (fun k => r k * (r k + 1)) →
      (∀ (i : Fin n) (k : Fin (n + 1)), a i ≠ r k) →
      (∀ k : Fin (n + 1),
        (∏ i : Fin n, (r k - a i)) * (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) =
          (r k * (r k + 1)) ^ n) →
      ∀ i : Fin n,
        ∑ k : Fin (n + 1),
          (((r k * (r k + 1) : ℤ) : ℚ) ^ n /
            ∏ l ∈ Finset.univ.erase k,
              (((r k * (r k + 1) : ℤ) : ℚ) - ((r l * (r l + 1) : ℤ) : ℚ))) /
            ((a i : ℚ) - (r k : ℚ)) = 0

/-- Quarter-degree even-odd Bezout determinant splitting existence: for every n > 2 there
exist four integer polynomials A_R, B_R, A_N, B_N of quarter-degree bounds satisfying the
single 2-by-2 determinant identity B_N * A_R - A_N * B_R = (-1)^(n + 1) * X^n whose shifted
even-odd lifts are monic of degrees n + 1 and n, split over Q, have odd constant terms, and
do not vanish at +-1. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ (A_R B_R A_N B_N : Polynomial ℤ),
      A_R.natDegree ≤ (n + 1) / 2 ∧
      B_R.natDegree ≤ n / 2 ∧
      A_N.natDegree ≤ n / 2 ∧
      B_N.natDegree ≤ (n - 1) / 2 ∧
      B_N * A_R - A_N * B_R = (-1 : Polynomial ℤ) ^ (n + 1) * X ^ n ∧
      let f_R : Polynomial ℤ := A_R.comp (X ^ 2 - 1) + X * B_R.comp (X ^ 2 - 1)
      let f_N : Polynomial ℤ := A_N.comp (X ^ 2 - 1) + X * B_N.comp (X ^ 2 - 1)
      f_R.Monic ∧ f_R.natDegree = n + 1 ∧ (f_R.map (Int.castRingHom ℚ)).Splits ∧
      f_N.Monic ∧ f_N.natDegree = n ∧ (f_N.map (Int.castRingHom ℚ)).Splits ∧
      Odd (A_R.eval (-1)) ∧ Odd (A_N.eval (-1)) ∧
      (A_R.eval 0) ^ 2 ≠ (B_R.eval 0) ^ 2 ∧ (A_N.eval 0) ^ 2 ≠ (B_N.eval 0) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 n hn
  obtain ⟨A_R, B_R, A_N, B_N, _, _, _, _, hdet, hR_monic, hR_deg, hR_split,
    hN_monic, hN_deg, hN_split, hAR_odd, hAN_odd, hR_pm1, hN_pm1⟩ := h3 n hn
  obtain ⟨r, a, hr_ne, hr_inj, ha_ne, ha_inj, hdisj, hanch⟩ :=
    h1 n (by omega) A_R B_R A_N B_N hdet hR_monic hR_deg hR_split hN_monic hN_deg hN_split
      hAR_odd hAN_odd hR_pm1 hN_pm1
  exact ⟨r, a, hr_ne, hr_inj, ha_ne, ha_inj, hdisj, h2 n (by omega) r a hr_inj hdisj hanch⟩

theorem necessary :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 → H3 := by
  intro htarget n hn
  obtain ⟨r, a, hr_ne, hr_inj, ha_ne, ha_inj, hdisj, hcauchy⟩ := htarget n hn
  let pQ : Fin (n + 1) → ℚ := fun k => ((r k * (r k + 1) : ℤ) : ℚ)
  have hpQ_inj : Function.Injective pQ := fun k l hkl => hr_inj (Int.cast_injective hkl)
  let u : Fin (n + 1) → ℚ := fun k =>
    (pQ k) ^ n / ∏ l ∈ Finset.univ.erase k, (pQ k - pQ l)
  let N : Polynomial ℚ :=
    ∑ k : Fin (n + 1), C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))
  let A : Polynomial ℚ := ∏ i : Fin n, (X - C (a i : ℚ))
  have hterm_deg : ∀ k : Fin (n + 1),
      (∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))).natDegree = n := by
    intro k
    rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hterm_monic : ∀ k : Fin (n + 1),
      (∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))).Monic := fun k =>
    Polynomial.monic_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _
  have hN_deg_le : N.natDegree ≤ n := by
    dsimp [N]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq (hterm_deg k))
  have hN_coeff_n : N.coeff n = 1 := by
    dsimp [N]
    rw [Polynomial.finsetSum_coeff]
    have h1 : ∀ k : Fin (n + 1),
        (C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))).coeff n = u k := by
      intro k
      rw [Polynomial.coeff_C_mul]
      have hlc : (∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))).coeff n = 1 := by
        have hm := hterm_monic k
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hterm_deg k] at hm
        exact hm
      rw [hlc, mul_one]
    rw [Finset.sum_congr rfl fun k _ => h1 k]
    exact sum_dual_weights_eq_one n pQ hpQ_inj
  have hA_monic : A.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hA_deg : A.natDegree = n := by
    dsimp [A]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hNA_deg_lt : (N - A).natDegree < n := by
    have hle : (N - A).natDegree ≤ n :=
      (Polynomial.natDegree_sub_le N A).trans (max_le hN_deg_le (le_of_eq hA_deg))
    have hc0 : (N - A).coeff n = 0 := by
      rw [Polynomial.coeff_sub, hN_coeff_n]
      have hAc : A.coeff n = 1 := by rw [← hA_deg]; exact hA_monic.leadingCoeff
      linarith
    by_cases h0 : N - A = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have hne : (N - A).natDegree ≠ n := by
        intro heq
        have hlc : (N - A).coeff n ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
        exact hlc hc0
      omega
  have hN_eval_a : ∀ i : Fin n, N.eval (a i : ℚ) = 0 := by
    intro i
    dsimp [N]
    rw [Polynomial.eval_finsetSum]
    have hfactor : ∀ k : Fin (n + 1),
        (C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))).eval (a i : ℚ) =
          (∏ l : Fin (n + 1), ((a i : ℚ) - (r l : ℚ))) * (u k / ((a i : ℚ) - (r k : ℚ))) := by
      intro k
      have hne : (a i : ℚ) - (r k : ℚ) ≠ 0 :=
        sub_ne_zero.mpr fun h => hdisj i k (Int.cast_injective h)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hp : (∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ)).eval (a i : ℚ)) =
          ∏ l ∈ Finset.univ.erase k, ((a i : ℚ) - (r l : ℚ)) := by
        refine Finset.prod_congr rfl fun l _ => by simp
      rw [hp, ← Finset.mul_prod_erase Finset.univ (fun l => (a i : ℚ) - (r l : ℚ)) (Finset.mem_univ k)]
      field_simp [hne]
    rw [Finset.sum_congr rfl fun k _ => hfactor k, ← Finset.mul_sum]
    have hsum0 : ∑ k : Fin (n + 1), u k / ((a i : ℚ) - (r k : ℚ)) = 0 := hcauchy i
    rw [hsum0, mul_zero]
  have hN_eq_A : N = A := by
    let sa : Finset ℚ := Finset.univ.image (fun i : Fin n => (a i : ℚ))
    have hsa_card : sa.card = n := by
      dsimp [sa]
      rw [Finset.card_image_of_injective _ (fun i j h => ha_inj (Int.cast_injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hev : ∀ x ∈ sa, (N - A).eval x = 0 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.eval_sub, hN_eval_a i]
      have hA0 : A.eval (a i : ℚ) = 0 := by
        dsimp [A]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hA0, sub_self]
    exact sub_eq_zero.mp
      (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (N - A) sa hev (by omega))
  have hanch : ∀ k : Fin (n + 1),
      (∏ i : Fin n, (r k - a i)) * (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) =
        (r k * (r k + 1)) ^ n := by
    intro k
    have hN_rk : N.eval (r k : ℚ) = u k * ∏ l ∈ Finset.univ.erase k, ((r k : ℚ) - (r l : ℚ)) := by
      dsimp [N]
      rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single k]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun l _ => by simp
      · intro j _ hjk
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hz : (∏ l ∈ Finset.univ.erase j, (X - C (r l : ℚ)).eval (r k : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (by simp)
        rw [hz, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hA_rk : A.eval (r k : ℚ) = ∏ i : Fin n, ((r k : ℚ) - (a i : ℚ)) := by
      dsimp [A]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    have hprod_split :
        (∏ l ∈ Finset.univ.erase k, ((r k : ℚ) - (r l : ℚ))) *
          (∏ l ∈ Finset.univ.erase k, ((r k : ℚ) + (r l : ℚ) + 1)) =
        ∏ l ∈ Finset.univ.erase k, (pQ k - pQ l) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      dsimp [pQ]
      push_cast
      ring
    have hden_ne : (∏ l ∈ Finset.univ.erase k, (pQ k - pQ l)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      exact sub_ne_zero.mpr fun h => hlk (hpQ_inj h).symm
    have hQeq : (∏ i : Fin n, ((r k : ℚ) - (a i : ℚ))) *
        (∏ l ∈ Finset.univ.erase k, ((r k : ℚ) + (r l : ℚ) + 1)) = (pQ k) ^ n := by
      rw [← hA_rk, ← hN_eq_A, hN_rk, mul_assoc, hprod_split]
      dsimp [u]
      exact div_mul_cancel₀ ((pQ k) ^ n) hden_ne
    have hQeq' : (((∏ i : Fin n, (r k - a i)) *
        (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) : ℤ) : ℚ) =
        (((r k * (r k + 1)) ^ n : ℤ) : ℚ) := by
      dsimp [pQ] at hQeq
      push_cast at hQeq ⊢
      exact hQeq
    exact Int.cast_injective hQeq'
  let s : Fin (n + 1) → ℤ := fun k => 2 * r k + 1
  let t : Fin n → ℤ := fun i => 2 * a i + 1
  let f_R : Polynomial ℤ := ∏ k : Fin (n + 1), (X - C (s k))
  let f_N : Polynomial ℤ := ∏ i : Fin n, (X - C (t i))
  obtain ⟨A_R, B_R, hfR_eq⟩ := even_odd_shifted_decomp f_R
  obtain ⟨A_N, B_N, hfN_eq⟩ := even_odd_shifted_decomp f_N
  have hfR_monic : f_R.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  have hfR_deg : f_R.natDegree = n + 1 := by
    dsimp [f_R]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hfN_monic : f_N.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hfN_deg : f_N.natDegree = n := by
    dsimp [f_N]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  obtain ⟨hAR_deg, hBR_deg⟩ := even_odd_natDegree_bounds f_R A_R B_R hfR_eq
  obtain ⟨hAN_deg, hBN_deg⟩ := even_odd_natDegree_bounds f_N A_N B_N hfN_eq
  rw [hfR_deg] at hAR_deg hBR_deg
  rw [hfN_deg] at hAN_deg hBN_deg
  have hBR_deg' : B_R.natDegree ≤ n / 2 := by simpa using hBR_deg
  let D : Polynomial ℤ := B_N * A_R - A_N * B_R - (-1 : Polynomial ℤ) ^ (n + 1) * X ^ n
  have hD_deg : D.natDegree < n + 1 := by
    have h1 : (B_N * A_R).natDegree ≤ n :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have h2 : (A_N * B_R).natDegree ≤ n :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have h3 : ((-1 : Polynomial ℤ) ^ (n + 1) * X ^ n).natDegree ≤ n := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hneg1 : ((-1 : Polynomial ℤ) ^ (n + 1)).natDegree = 0 := by
        rw [show (-1 : Polynomial ℤ) = C (-1 : ℤ) by simp, ← map_pow, Polynomial.natDegree_C]
      rw [hneg1, Polynomial.natDegree_X_pow]
      omega
    have h12 : (B_N * A_R - A_N * B_R).natDegree ≤ n :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
    have hDle : D.natDegree ≤ n :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le h12 h3)
    omega
  have hD_lift : 2 * X * D.comp (X ^ 2 - 1) =
      f_N * f_R.comp (-X) - f_N.comp (-X) * f_R -
        (-1 : Polynomial ℤ) ^ (n + 1) * (2 * X * (X ^ 2 - 1) ^ n) := by
    dsimp [D]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.neg_comp, Polynomial.one_comp, Polynomial.X_comp]
    rw [hfR_eq, hfN_eq, even_odd_comp_neg A_R B_R, even_odd_comp_neg A_N B_N]
    ring
  have hD_eval : ∀ k : Fin (n + 1), D.eval ((s k) ^ 2 - 1) = 0 := by
    intro k
    have hev := congrArg (fun q : Polynomial ℤ => q.eval (s k)) hD_lift
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_neg] at hev
    have hfR_sk : f_R.eval (s k) = 0 := by
      dsimp [f_R]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    have hfN_sk : f_N.eval (s k) = 2 ^ n * ∏ i : Fin n, (r k - a i) := by
      dsimp [f_N]
      rw [Polynomial.eval_prod]
      have hterm : ∀ i : Fin n, (X - C (t i)).eval (s k) = 2 * (r k - a i) := by
        intro i; dsimp [s, t]; simp; ring
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfR_neg_sk : f_R.eval (-(s k)) =
        (-1 : ℤ) ^ (n + 1) * (2 * s k) * (2 ^ n * ∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) := by
      dsimp [f_R]
      rw [Polynomial.eval_prod]
      have hterm : ∀ l : Fin (n + 1), (X - C (s l)).eval (-(s k)) = -(s k + s l) := by
        intro l; simp; ring
      rw [Finset.prod_congr rfl fun l _ => hterm l, Finset.prod_neg,
        Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_prod_erase Finset.univ (fun l => s k + s l) (Finset.mem_univ k)]
      have hkk : s k + s k = 2 * s k := by ring
      have hpair : ∀ l ∈ Finset.univ.erase k, s k + s l = 2 * (r k + r l + 1) := by
        intro l _; dsimp [s]; ring
      rw [hkk, Finset.prod_congr rfl hpair, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      simp [mul_assoc]
    have hsq : (s k) ^ 2 - 1 = 4 * (r k * (r k + 1)) := by dsimp [s]; ring
    rw [hfR_sk, mul_zero, sub_zero, hfN_sk, hfR_neg_sk, hsq, mul_pow] at hev
    have h2pow : (4 : ℤ) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]; norm_num
    have hrhs : (2 ^ n * ∏ i : Fin n, (r k - a i)) *
        ((-1 : ℤ) ^ (n + 1) * (2 * s k) * (2 ^ n * ∏ l ∈ Finset.univ.erase k, (r k + r l + 1))) =
        (-1 : ℤ) ^ (n + 1) * (2 * s k * (4 ^ n * (r k * (r k + 1)) ^ n)) := by
      rw [h2pow, ← hanch k]
      ring
    rw [hrhs, sub_self] at hev
    have h2sk_ne : 2 * s k ≠ 0 := by dsimp [s]; omega
    rw [hsq]
    exact (mul_eq_zero.mp hev).resolve_left h2sk_ne
  have hD_zero : D = 0 := by
    let sy : Finset ℤ := Finset.univ.image (fun k : Fin (n + 1) => (s k) ^ 2 - 1)
    have hsy_inj : Function.Injective (fun k : Fin (n + 1) => (s k) ^ 2 - 1) := by
      intro k l hkl
      dsimp [s] at hkl
      apply hr_inj
      dsimp only
      linarith
    have hsy_card : sy.card = n + 1 := by
      dsimp [sy]
      rw [Finset.card_image_of_injective _ hsy_inj, Finset.card_univ, Fintype.card_fin]
    have hev : ∀ y ∈ sy, D.eval y = 0 := by
      intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact hD_eval k
    exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D sy hev (by omega)
  have hdet : B_N * A_R - A_N * B_R = (-1 : Polynomial ℤ) ^ (n + 1) * X ^ n :=
    sub_eq_zero.mp hD_zero
  have hfR_split : (f_R.map (Int.castRingHom ℚ)).Splits := by
    dsimp [f_R]
    rw [Polynomial.map_prod]
    refine Polynomial.Splits.prod fun k _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Polynomial.Splits.X_sub_C _
  have hfN_split : (f_N.map (Int.castRingHom ℚ)).Splits := by
    dsimp [f_N]
    rw [Polynomial.map_prod]
    refine Polynomial.Splits.prod fun i _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Polynomial.Splits.X_sub_C _
  have hAR_odd : Odd (A_R.eval (-1)) := by
    have hev := congrArg (fun q : Polynomial ℤ => q.eval 0) hfR_eq
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, zero_mul, add_zero] at hev
    rw [show (0 : ℤ) ^ 2 - 1 = -1 by ring] at hev
    rw [← hev]
    dsimp [f_R]
    rw [Polynomial.eval_prod]
    have hodd_term : ∀ k : Fin (n + 1), Odd ((X - C (s k)).eval 0) := by
      intro k
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      refine ⟨-(r k) - 1, ?_⟩
      dsimp [s]; omega
    have hprod_odd : ∀ (S : Finset (Fin (n + 1))),
        Odd (∏ k ∈ S, (X - C (s k)).eval 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha]
        exact (hodd_term a).mul ih
    exact hprod_odd Finset.univ
  have hAN_odd : Odd (A_N.eval (-1)) := by
    have hev := congrArg (fun q : Polynomial ℤ => q.eval 0) hfN_eq
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, zero_mul, add_zero] at hev
    rw [show (0 : ℤ) ^ 2 - 1 = -1 by ring] at hev
    rw [← hev]
    dsimp [f_N]
    rw [Polynomial.eval_prod]
    have hodd_term : ∀ i : Fin n, Odd ((X - C (t i)).eval 0) := by
      intro i
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      refine ⟨-(a i) - 1, ?_⟩
      dsimp [t]; omega
    have hprod_odd : ∀ (S : Finset (Fin n)),
        Odd (∏ i ∈ S, (X - C (t i)).eval 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert x S hx ih =>
        rw [Finset.prod_insert hx]
        exact (hodd_term x).mul ih
    exact hprod_odd Finset.univ
  have hR_pm1 : (A_R.eval 0) ^ 2 ≠ (B_R.eval 0) ^ 2 := by
    have he1 := congrArg (fun q : Polynomial ℤ => q.eval 1) hfR_eq
    have hem1 := congrArg (fun q : Polynomial ℤ => q.eval (-1)) hfR_eq
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul,
      one_pow, even_two.neg_pow, sub_self, one_mul, neg_one_mul] at he1 hem1
    have hprod_ne : f_R.eval 1 * f_R.eval (-1) ≠ 0 := by
      apply mul_ne_zero
      · dsimp [f_R]
        rw [Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun k _ => by
          have := (hr_ne k).1
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          dsimp [s]; omega
      · dsimp [f_R]
        rw [Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun k _ => by
          have := (hr_ne k).2
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          dsimp [s]; omega
    intro hsq
    apply hprod_ne
    rw [he1, hem1]
    nlinarith
  have hN_pm1 : (A_N.eval 0) ^ 2 ≠ (B_N.eval 0) ^ 2 := by
    have he1 := congrArg (fun q : Polynomial ℤ => q.eval 1) hfN_eq
    have hem1 := congrArg (fun q : Polynomial ℤ => q.eval (-1)) hfN_eq
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul,
      one_pow, even_two.neg_pow, sub_self, one_mul, neg_one_mul] at he1 hem1
    have hprod_ne : f_N.eval 1 * f_N.eval (-1) ≠ 0 := by
      apply mul_ne_zero
      · dsimp [f_N]
        rw [Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by
          have := (ha_ne i).1
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          dsimp [t]; omega
      · dsimp [f_N]
        rw [Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by
          have := (ha_ne i).2
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          dsimp [t]; omega
    intro hsq
    apply hprod_ne
    rw [he1, hem1]
    nlinarith
  refine ⟨A_R, B_R, A_N, B_N, hAR_deg, hBR_deg', hAN_deg, hBN_deg, hdet, ?_⟩
  rw [← hfR_eq, ← hfN_eq]
  exact ⟨hfR_monic, hfR_deg, hfR_split, hfN_monic, hfN_deg, hfN_split,
    hAR_odd, hAN_odd, hR_pm1, hN_pm1⟩

end OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
