import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2
open Polynomial Finset PretzelQuadShift PretzelAnchor

private theorem natDegree_sum_le_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℚ) (d : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private theorem prod_fin_split_comm {M : Type*} [CommMonoid M] (n : ℕ)
    (g : Fin (2 * n + 1) → M) :
    (∏ m : Fin (2 * n + 1), g m) =
      (∏ i : Fin n, g ⟨i.1, by omega⟩) *
        (∏ k : Fin (n + 1), g ⟨n + k.1, by omega⟩) := by
  have heq : 2 * n + 1 = n + (n + 1) := by omega
  let e : Fin n ⊕ Fin (n + 1) ≃ Fin (2 * n + 1) :=
    finSumFinEquiv.trans (finCongr heq.symm)
  rw [← Equiv.prod_comp e g, Fintype.prod_sum_type]
  rfl

private theorem shift_antisym_of_dual_anchor (n : ℕ)
    (r : Fin (n + 1) → ℤ) (a : Fin n → ℤ)
    (hr_quad_inj : Function.Injective (fun k => r k * (r k + 1)))
    (hanch_r : ∀ k : Fin (n + 1),
      (∏ i : Fin n, (r k - a i)) *
        (∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) =
        (r k * (r k + 1)) ^ n) :
    let y : Fin (2 * n + 1) → ℤ := fun m =>
      if h : m.1 < n then a ⟨m.1, h⟩ else -1 - r ⟨m.1 - n, by omega⟩
    let f : Polynomial ℤ := ∏ m : Fin (2 * n + 1), (X - C (y m))
    f - f.comp (-1 - X) = (2 * X + 1) * X ^ n * (X + 1) ^ n := by
  classical
  intro y f
  have hy_left : ∀ i : Fin n, y ⟨i.1, by omega⟩ = a i := by
    intro i; dsimp [y]; rw [dif_pos i.2]
  have hy_right : ∀ k : Fin (n + 1), y ⟨n + k.1, by omega⟩ = -1 - r k := by
    intro k; dsimp [y]; rw [dif_neg (by omega)]; congr 2; ext; dsimp; omega
  have hf_prod : f = (∏ i : Fin n, (X - C (a i))) *
      (∏ k : Fin (n + 1), (X + C (r k + 1))) := by
    dsimp [f]
    rw [prod_fin_split_comm n (fun m : Fin (2 * n + 1) => (X - C (y m) : Polynomial ℤ))]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hy_left i]
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [hy_right k]
      simp only [map_sub, map_neg, map_one, map_add]
      ring
  have hf_monic : f.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
  have hf_deg : f.natDegree = 2 * n + 1 := by
    dsimp [f]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  let g : Polynomial ℤ := ∏ m : Fin (2 * n + 1), (X + C (y m + 1))
  have hg_monic : g.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_add_C _
  have hg_deg : g.natDegree = 2 * n + 1 := by
    dsimp [g]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_add_C _]
    simp_rw [Polynomial.natDegree_X_add_C]
    simp
  have hf_comp : f.comp (-1 - X) = -g := by
    dsimp [f, g]
    rw [Polynomial.prod_comp]
    have ht : ∀ m : Fin (2 * n + 1),
        (X - C (y m)).comp (-1 - X) = -(X + C (y m + 1)) := by
      intro m
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_one]
      ring
    rw [Finset.prod_congr rfl fun m _ => ht m, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
    have hodd : (-1 : Polynomial ℤ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hodd, neg_one_mul]
  let Rhs : Polynomial ℤ := (2 * X + 1) * X ^ n * (X + 1) ^ n
  have h2X1_c1 : (2 * X + 1 : Polynomial ℤ).coeff 1 = 2 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by decide), add_zero,
      show (2 : Polynomial ℤ) = C 2 by rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      if_pos rfl, mul_one]
  have h2X1_deg : (2 * X + 1 : Polynomial ℤ).natDegree = 1 := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega), add_zero,
        show (2 : Polynomial ℤ) = C 2 by rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        if_neg (by omega), mul_zero]
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [h2X1_c1]; norm_num)
  have h2X1_lc : (2 * X + 1 : Polynomial ℤ).leadingCoeff = 2 := by
    rw [Polynomial.leadingCoeff, h2X1_deg, h2X1_c1]
  have h2X1_ne : (2 * X + 1 : Polynomial ℤ) ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at h2X1_lc; norm_num at h2X1_lc
  have hRhs_deg : Rhs.natDegree = 2 * n + 1 := by
    dsimp [Rhs]
    have hXn_ne : (X : Polynomial ℤ) ^ n ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
    have hX1n_ne : (X + 1 : Polynomial ℤ) ^ n ≠ 0 :=
      ((Polynomial.monic_X_add_C (1 : ℤ)).pow n).ne_zero
    rw [Polynomial.natDegree_mul (mul_ne_zero h2X1_ne hXn_ne) hX1n_ne,
      Polynomial.natDegree_mul h2X1_ne hXn_ne, h2X1_deg, Polynomial.natDegree_X_pow]
    have hX1 : ((X + 1 : Polynomial ℤ) ^ n).natDegree = n := by
      rw [Polynomial.natDegree_pow, show (X + 1 : Polynomial ℤ) = X + C 1 by simp,
        Polynomial.natDegree_X_add_C, mul_one]
    rw [hX1]
    omega
  have hRhs_lc : Rhs.leadingCoeff = 2 := by
    dsimp [Rhs]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, h2X1_lc]
    have hX1m : ((X + 1 : Polynomial ℤ) ^ n).leadingCoeff = 1 :=
      ((Polynomial.monic_X_add_C (1 : ℤ)).pow n).leadingCoeff
    have hXm : ((X : Polynomial ℤ) ^ n).leadingCoeff = 1 :=
      (Polynomial.monic_X_pow n).leadingCoeff
    rw [hXm, hX1m]
    norm_num
  let D : Polynomial ℤ := f - f.comp (-1 - X) - Rhs
  have hD_deg : D.natDegree ≤ 2 * n := by
    have hD_eq : D = f + g - Rhs := by dsimp [D]; rw [hf_comp]; ring
    have hle : D.natDegree ≤ 2 * n + 1 := by
      rw [hD_eq]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (le_of_eq hRhs_deg))
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (le_of_eq hf_deg) (le_of_eq hg_deg))
    have hc0 : D.coeff (2 * n + 1) = 0 := by
      rw [hD_eq, Polynomial.coeff_sub, Polynomial.coeff_add]
      have hf1 : f.coeff (2 * n + 1) = 1 := by rw [← hf_deg]; exact hf_monic.leadingCoeff
      have hg1 : g.coeff (2 * n + 1) = 1 := by rw [← hg_deg]; exact hg_monic.leadingCoeff
      have hr2 : Rhs.coeff (2 * n + 1) = 2 := by rw [← hRhs_deg]; exact hRhs_lc
      linarith
    by_cases hD0 : D = 0
    · rw [hD0, Polynomial.natDegree_zero]; omega
    · have hne : D.natDegree ≠ 2 * n + 1 := by
        intro heq
        have hlc : D.coeff (2 * n + 1) ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD0
        exact hlc hc0
      omega
  have hD_anti : D.comp (-1 - X) = -D := by
    dsimp [D, Rhs]
    rw [Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.comp_assoc,
      neg_one_sub_X_invol_int, Polynomial.comp_X, shift_rhs_antisym n]
    ring
  have hD_eval_neg : ∀ k : Fin (n + 1), D.eval (-1 - r k) = 0 := by
    intro k
    dsimp [D]
    rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_comp]
    have hf0 : f.eval (-1 - r k) = 0 := by
      rw [hf_prod, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
      have h0 : (∏ l : Fin (n + 1), (X + C (r l + 1)).eval (-1 - r k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp; ring)
      rw [h0, mul_zero]
    have hcomp_pt : (-1 - X : Polynomial ℤ).eval (-1 - r k) = r k := by
      simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X]
      ring
    have hfrk : f.eval (r k) = (2 * r k + 1) * (r k * (r k + 1)) ^ n := by
      rw [hf_prod, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
      have h1 : (∏ i : Fin n, (X - C (a i)).eval (r k)) = ∏ i : Fin n, (r k - a i) := by
        refine Finset.prod_congr rfl fun i _ => ?_; simp
      have h2 : (∏ l : Fin (n + 1), (X + C (r l + 1)).eval (r k)) =
          (2 * r k + 1) * ∏ l ∈ Finset.univ.erase k, (r k + r l + 1) := by
        have ht : ∀ l : Fin (n + 1), (X + C (r l + 1)).eval (r k) = r k + r l + 1 := by
          intro l; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; ring
        rw [Finset.prod_congr rfl fun l _ => ht l,
          ← Finset.mul_prod_erase Finset.univ (fun l : Fin (n + 1) => r k + r l + 1)
            (Finset.mem_univ k)]
        congr 1
        ring
      rw [h1, h2]
      calc
        (∏ i : Fin n, (r k - a i)) *
            ((2 * r k + 1) * ∏ l ∈ Finset.univ.erase k, (r k + r l + 1))
            = (2 * r k + 1) * ((∏ i : Fin n, (r k - a i)) *
                ∏ l ∈ Finset.univ.erase k, (r k + r l + 1)) := by ring
        _ = (2 * r k + 1) * (r k * (r k + 1)) ^ n := by rw [hanch_r k]
    have hRhs_ev : Rhs.eval (-1 - r k) = -(2 * r k + 1) * (r k * (r k + 1)) ^ n := by
      dsimp [Rhs]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
      have hp : (-1 - r k) ^ n * (-1 - r k + 1) ^ n = (r k * (r k + 1)) ^ n := by
        rw [← mul_pow]
        congr 1
        ring
      calc
        (2 * (-1 - r k) + 1) * (-1 - r k) ^ n * (-1 - r k + 1) ^ n
            = (2 * (-1 - r k) + 1) * ((-1 - r k) ^ n * (-1 - r k + 1) ^ n) := by ring
        _ = (2 * (-1 - r k) + 1) * (r k * (r k + 1)) ^ n := by rw [hp]
        _ = -(2 * r k + 1) * (r k * (r k + 1)) ^ n := by ring
    rw [hf0, hcomp_pt, hfrk, hRhs_ev]
    ring
  have hD_eval_pos : ∀ k : Fin (n + 1), D.eval (r k) = 0 := by
    intro k
    have h := congrArg (fun p : Polynomial ℤ => p.eval (-1 - r k)) hD_anti
    rw [Polynomial.eval_comp, Polynomial.eval_neg, hD_eval_neg k, neg_zero] at h
    have hpt : (-1 - X : Polynomial ℤ).eval (-1 - r k) = r k := by
      simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X]
      ring
    rw [hpt] at h
    exact h
  have hD0 : D = 0 := by
    have hr_inj : Function.Injective r := fun k l hkl => hr_quad_inj (by dsimp only; rw [hkl])
    have hr_neg_inj : Function.Injective (fun k : Fin (n + 1) => -1 - r k) := by
      intro k l hkl
      dsimp only at hkl
      exact hr_inj (by omega)
    let s1 : Finset ℤ := Finset.univ.image r
    let s2 : Finset ℤ := Finset.univ.image (fun k : Fin (n + 1) => -1 - r k)
    have hdisj_s : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hz2
      have hq : r k * (r k + 1) = r l * (r l + 1) := by
        rw [← hl]; ring
      have hkl : k = l := hr_quad_inj hq
      subst hkl
      omega
    let s : Finset ℤ := s1 ∪ s2
    have hs_card : s.card = 2 * n + 2 := by
      dsimp [s]
      rw [Finset.card_union_of_disjoint hdisj_s]
      have hc1 : s1.card = n + 1 := by
        dsimp [s1]
        rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
      have hc2 : s2.card = n + 1 := by
        dsimp [s2]
        rw [Finset.card_image_of_injective _ hr_neg_inj, Finset.card_univ, Fintype.card_fin]
      omega
    have hD_s : ∀ z ∈ s, D.eval z = 0 := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz1
        exact hD_eval_pos k
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz2
        exact hD_eval_neg k
    exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D s hD_s (by omega)
  exact sub_eq_zero.mp hD0

private theorem primal_anchor_of_shift_antisym (n : ℕ)
    (r : Fin (n + 1) → ℤ) (a : Fin n → ℤ)
    (hr_ne : ∀ k : Fin (n + 1), r k ≠ 0 ∧ r k ≠ -1)
    (ha_ne : ∀ i : Fin n, a i ≠ 0 ∧ a i ≠ -1)
    (hf_anti :
      let y : Fin (2 * n + 1) → ℤ := fun m =>
        if h : m.1 < n then a ⟨m.1, h⟩ else -1 - r ⟨m.1 - n, by omega⟩
      let f : Polynomial ℤ := ∏ m : Fin (2 * n + 1), (X - C (y m))
      f - f.comp (-1 - X) = (2 * X + 1) * X ^ n * (X + 1) ^ n) :
    Function.Injective (fun i => a i * (a i + 1)) ∧
    (∀ (k : Fin (n + 1)) (i : Fin n), r k ≠ a i) ∧
    (∀ i : Fin n,
      (∏ k : Fin (n + 1), (X - C (r k))).eval (a i) *
        (∏ j ∈ Finset.univ.erase i, (a i + a j + 1)) =
        (a i * (a i + 1)) ^ n) := by
  classical
  let y : Fin (2 * n + 1) → ℤ := fun m =>
    if h : m.1 < n then a ⟨m.1, h⟩ else -1 - r ⟨m.1 - n, by omega⟩
  let f : Polynomial ℤ := ∏ m : Fin (2 * n + 1), (X - C (y m))
  change f - f.comp (-1 - X) = (2 * X + 1) * X ^ n * (X + 1) ^ n at hf_anti
  have hy_left : ∀ i : Fin n, y ⟨i.1, by omega⟩ = a i := by
    intro i; dsimp [y]; rw [dif_pos i.2]
  have hy_right : ∀ k : Fin (n + 1), y ⟨n + k.1, by omega⟩ = -1 - r k := by
    intro k; dsimp [y]; rw [dif_neg (by omega)]; congr 2; ext; dsimp; omega
  have hy_ne : ∀ m : Fin (2 * n + 1), y m ≠ 0 ∧ y m ≠ -1 := by
    intro m
    dsimp [y]
    split_ifs with h
    · exact ha_ne ⟨m.1, h⟩
    · have hk := hr_ne ⟨m.1 - n, by omega⟩
      omega
  have hanch_y : ∀ m : Fin (2 * n + 1),
      (∏ j ∈ Finset.univ.erase m, (y m + y j + 1)) = (y m * (y m + 1)) ^ n := by
    intro m
    have hev := congrArg (fun p : Polynomial ℤ => p.eval (y m)) hf_anti
    rw [Polynomial.eval_sub, Polynomial.eval_comp] at hev
    have hv0 : f.eval (y m) = 0 := by
      dsimp [f]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
    rw [hv0, zero_sub] at hev
    have hcomp_eval : f.eval ((-1 - X : Polynomial ℤ).eval (y m)) =
        -(∏ j : Fin (2 * n + 1), (y m + y j + 1)) := by
      dsimp [f]
      rw [Polynomial.eval_prod]
      have hterm : ∀ j : Fin (2 * n + 1),
          (X - C (y j)).eval ((-1 - X : Polynomial ℤ).eval (y m)) = -(y m + y j + 1) := by
        intro j
        simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_neg,
        Finset.card_univ, Fintype.card_fin]
      have hodd : (-1 : ℤ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd, neg_one_mul]
    rw [hcomp_eval, neg_neg,
      ← Finset.mul_prod_erase Finset.univ (fun j => y m + y j + 1) (Finset.mem_univ m)] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_pow] at hev
    have h2ne : 2 * y m + 1 ≠ 0 := by omega
    apply mul_left_cancel₀ h2ne
    rw [mul_pow]
    linarith [hev]
  have hy_quad_inj : Function.Injective (fun m : Fin (2 * n + 1) => y m * (y m + 1)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hfact : (y i - y j) * (y i + y j + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with hsub | hadd
    · have hyij : y i = y j := by linarith
      have hdvd : 2 * y i + 1 ∣ (y i * (y i + 1)) ^ n := by
        rw [← hanch_y i]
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
        rw [← hanch_y i]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩) hadd
      have hbase0 : y i * (y i + 1) = 0 := by
        by_contra hne0
        exact pow_ne_zero n hne0 hprod0
      have hne01 := hy_ne i
      rcases mul_eq_zero.mp hbase0 with h0 | hm1 <;> omega
  have ha_quad_inj : Function.Injective (fun i : Fin n => a i * (a i + 1)) := by
    intro i j hij
    have hyq : y ⟨i.1, by omega⟩ * (y ⟨i.1, by omega⟩ + 1) =
        y ⟨j.1, by omega⟩ * (y ⟨j.1, by omega⟩ + 1) := by
      rw [hy_left i, hy_left j]; exact hij
    have hfin := hy_quad_inj hyq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hdisj_ra : ∀ (k : Fin (n + 1)) (i : Fin n), r k ≠ a i := by
    intro k i heq
    have hyq : y ⟨n + k.1, by omega⟩ * (y ⟨n + k.1, by omega⟩ + 1) =
        y ⟨i.1, by omega⟩ * (y ⟨i.1, by omega⟩ + 1) := by
      rw [hy_right k, hy_left i, ← heq]; ring
    have hfin := hy_quad_inj hyq
    have hval := congrArg Fin.val hfin
    dsimp at hval
    omega
  refine ⟨ha_quad_inj, hdisj_ra, ?_⟩
  intro i
  have hfull := hanch_y ⟨i.1, by omega⟩
  have hsplit := prod_fin_split n (fun j : Fin (2 * n + 1) => y ⟨i.1, by omega⟩ + y j + 1)
  have hleft : (∏ j : Fin n, (y ⟨i.1, by omega⟩ + y ⟨j.1, by omega⟩ + 1)) =
      (2 * a i + 1) * ∏ j ∈ Finset.univ.erase i, (a i + a j + 1) := by
    have ht : ∀ j : Fin n, y ⟨i.1, by omega⟩ + y ⟨j.1, by omega⟩ + 1 = a i + a j + 1 := by
      intro j; rw [hy_left i, hy_left j]
    rw [Finset.prod_congr rfl fun j _ => ht j,
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin n => a i + a j + 1) (Finset.mem_univ i)]
    congr 1
    ring
  have hfull' : (∏ j : Fin (2 * n + 1), (y ⟨i.1, by omega⟩ + y j + 1)) =
      (2 * a i + 1) * (a i * (a i + 1)) ^ n := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin (2 * n + 1) => y ⟨i.1, by omega⟩ + y j + 1)
      (Finset.mem_univ ⟨i.1, by omega⟩), hfull, hy_left i]
    congr 1
    ring
  have hright : (∏ k : Fin (n + 1), (y ⟨i.1, by omega⟩ + y ⟨n + k.1, by omega⟩ + 1)) =
      (∏ k : Fin (n + 1), (X - C (r k))).eval (a i) := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hy_left i, hy_right k]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have h2ne : 2 * a i + 1 ≠ 0 := by omega
  apply mul_left_cancel₀ h2ne
  rw [hfull', hleft, hright] at hsplit
  linarith [hsplit]

private theorem cauchy_unit_sum_of_primal_anchor (n : ℕ) (hn : 0 < n)
    (r : Fin (n + 1) → ℤ) (a : Fin n → ℤ)
    (hr_inj : Function.Injective r)
    (ha_quad_inj : Function.Injective (fun i => a i * (a i + 1)))
    (hdisj_ra : ∀ (k : Fin (n + 1)) (i : Fin n), r k ≠ a i)
    (hH_eq : ∀ i : Fin n,
      (∏ k : Fin (n + 1), (X - C (r k))).eval (a i) *
        (∏ j ∈ Finset.univ.erase i, (a i + a j + 1)) =
        (a i * (a i + 1)) ^ n) :
    ∀ (k l : Fin (n + 1)), k ≠ l →
      ∑ i : Fin n,
        (((a i * (a i + 1) : ℤ) : ℚ) ^ n /
          ∏ j ∈ Finset.univ.erase i,
            (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))) /
          (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ))) = 1 := by
  classical
  let H : Polynomial ℤ := ∏ k : Fin (n + 1), (X - C (r k))
  let w : Fin n → ℚ := fun i =>
    ((a i * (a i + 1) : ℤ) : ℚ) ^ n /
      ∏ j ∈ Finset.univ.erase i,
        (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))
  let L : Polynomial ℚ :=
    ∑ i : Fin n, C (w i) * ∏ j ∈ Finset.univ.erase i, (X - C (a j : ℚ))
  let HQ : Polynomial ℚ := ∏ k : Fin (n + 1), (X - C (r k : ℚ))
  let A : Polynomial ℚ := ∏ i : Fin n, (X - C (a i : ℚ))
  have hL_deg : L.natDegree < n := by
    have hle : L.natDegree ≤ n - 1 := by
      dsimp [L]
      refine natDegree_sum_le_bound Finset.univ _ (n - 1) fun i _ => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
      simp_rw [Polynomial.natDegree_X_sub_C]
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    omega
  have hL_anch : ∀ i : Fin n,
      L.eval (a i : ℚ) * (∏ j ∈ Finset.univ.erase i, ((a i + a j + 1 : ℤ) : ℚ)) =
        ((a i * (a i + 1) : ℤ) : ℚ) ^ n := by
    intro i
    have heval : L.eval (a i : ℚ) =
        w i * ∏ j ∈ Finset.univ.erase i, ((a i : ℚ) - (a j : ℚ)) := by
      dsimp [L]
      rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        simp
      · intro m _ hmi
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hzero : (∏ j ∈ Finset.univ.erase m, (X - C (a j : ℚ)).eval (a i : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hmi, Finset.mem_univ i⟩) (by simp)
        rw [hzero, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [heval, mul_assoc, ← Finset.prod_mul_distrib]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        ((a i : ℚ) - (a j : ℚ)) * ((a i + a j + 1 : ℤ) : ℚ) =
          ((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ) := by
      intro j _
      push_cast
      ring
    rw [Finset.prod_congr rfl hterm]
    have hden_ne : (∏ j ∈ Finset.univ.erase i,
        (((a i * (a i + 1) : ℤ) : ℚ) - ((a j * (a j + 1) : ℤ) : ℚ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hqne : a i * (a i + 1) ≠ a j * (a j + 1) := fun h => hji (ha_quad_inj h).symm
      exact sub_ne_zero.mpr fun h => hqne (Int.cast_injective h)
    dsimp [w]
    rw [div_mul_cancel₀ _ hden_ne]
  have hL_eval : ∀ (c x : ℚ), (∀ i : Fin n, x ≠ (a i : ℚ)) →
      ((X - C c) * A + L).eval x =
        (∏ i : Fin n, (x - (a i : ℚ))) * (x - c + ∑ i : Fin n, w i / (x - (a i : ℚ))) := by
    intro c x hx
    dsimp [A]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod]
    have hprod_eval : (∏ i : Fin n, (X - C (a i : ℚ)).eval x) = ∏ i : Fin n, (x - (a i : ℚ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_; simp
    rw [hprod_eval]
    have hinterp_eval : L.eval x =
        (∏ i : Fin n, (x - (a i : ℚ))) * ∑ i : Fin n, w i / (x - (a i : ℚ)) := by
      dsimp [L]
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have herase : (∏ j ∈ Finset.univ.erase i, (X - C (a j : ℚ)).eval x) =
          ∏ j ∈ Finset.univ.erase i, (x - (a j : ℚ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_; simp
      rw [herase,
        ← Finset.mul_prod_erase Finset.univ (fun j : Fin n => x - (a j : ℚ)) (Finset.mem_univ i)]
      have hne : x - (a i : ℚ) ≠ 0 := sub_ne_zero.mpr (hx i)
      field_simp [hne]
    rw [hinterp_eval]
    ring
  have hHQ_monic : HQ.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  have hHQ_deg : HQ.natDegree = n + 1 := by
    dsimp [HQ]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hA_monic : A.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hA_deg : A.natDegree = n := by
    dsimp [A]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hXA_monic : (X * A).Monic := Polynomial.monic_X.mul hA_monic
  have hXA_deg : (X * A).natDegree = n + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.monic_X.ne_zero hA_monic.ne_zero,
      Polynomial.natDegree_X, hA_deg]
    omega
  let D2 : Polynomial ℚ := HQ - X * A
  have hD2_deg : D2.natDegree ≤ n := by
    have hle : D2.natDegree ≤ n + 1 := by
      dsimp [D2]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (le_of_eq hHQ_deg) (le_of_eq hXA_deg))
    have hc0 : D2.coeff (n + 1) = 0 := by
      dsimp [D2]
      rw [Polynomial.coeff_sub]
      have h1' : HQ.coeff (n + 1) = 1 := by rw [← hHQ_deg]; exact hHQ_monic.leadingCoeff
      have h2' : (X * A).coeff (n + 1) = 1 := by rw [← hXA_deg]; exact hXA_monic.leadingCoeff
      linarith
    by_cases hD0' : D2 = 0
    · rw [hD0', Polynomial.natDegree_zero]; omega
    · have hne : D2.natDegree ≠ n + 1 := by
        intro heq
        have hlc : D2.coeff (n + 1) ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD0'
        exact hlc hc0
      omega
  let c : ℚ := -(D2.coeff n)
  let R : Polynomial ℚ := HQ - (X - C c) * A
  have hR_eq_D2 : R = D2 + C c * A := by dsimp [R, D2]; ring
  have hR_deg : R.natDegree < n := by
    have hle : R.natDegree ≤ n := by
      rw [hR_eq_D2]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le hD2_deg ?_)
      exact (Polynomial.natDegree_C_mul_le c A).trans (le_of_eq hA_deg)
    have hc0 : R.coeff n = 0 := by
      rw [hR_eq_D2, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hAn : A.coeff n = 1 := by rw [← hA_deg]; exact hA_monic.leadingCoeff
      rw [hAn]
      dsimp [c]
      ring
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.natDegree_zero]; omega
    · have hne : R.natDegree ≠ n := by
        intro heq
        have hlc : R.coeff n ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hR0
        exact hlc hc0
      omega
  have hR_eq_L : R = L := by
    have hdiff_deg : (R - L).natDegree < n := by
      have hle : (R - L).natDegree ≤ max R.natDegree L.natDegree := Polynomial.natDegree_sub_le _ _
      omega
    have ha_val_inj : Function.Injective (fun i : Fin n => (a i : ℚ)) := by
      intro i j hij
      have h1' : a i = a j := Int.cast_injective hij
      exact ha_quad_inj (by dsimp; rw [h1'])
    let sa : Finset ℚ := Finset.univ.image (fun i : Fin n => (a i : ℚ))
    have hsa_card : sa.card = n := by
      dsimp [sa]
      rw [Finset.card_image_of_injective _ ha_val_inj, Finset.card_univ, Fintype.card_fin]
    have hdiff_eval : ∀ x ∈ sa, (R - L).eval x = 0 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.eval_sub]
      have hA0 : A.eval (a i : ℚ) = 0 := by
        dsimp [A]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hR_ai : R.eval (a i : ℚ) = HQ.eval (a i : ℚ) := by
        dsimp only [R]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, hA0, mul_zero, sub_zero]
      have hHQ_ai : HQ.eval (a i : ℚ) = ((H.eval (a i) : ℤ) : ℚ) := by
        dsimp [HQ, H]
        rw [Polynomial.eval_prod, Polynomial.eval_prod]
        push_cast
        refine Finset.prod_congr rfl fun k _ => ?_
        simp
      have hH_ai_eq : ((H.eval (a i) : ℤ) : ℚ) *
          (∏ j ∈ Finset.univ.erase i, ((a i + a j + 1 : ℤ) : ℚ)) =
          ((a i * (a i + 1) : ℤ) : ℚ) ^ n := by
        have h := congrArg (Int.cast : ℤ → ℚ) (hH_eq i)
        simpa [H] using h
      have hprod_ne : (∏ j ∈ Finset.univ.erase i, ((a i + a j + 1 : ℤ) : ℚ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hqne : a i * (a i + 1) ≠ a j * (a j + 1) := fun h => hji (ha_quad_inj h).symm
        have hsum_ne : a i + a j + 1 ≠ 0 := by
          intro h0
          have hj_eq : a j = -1 - a i := by omega
          apply hqne
          rw [hj_eq]
          ring
        exact_mod_cast hsum_ne
      have heq_ai : R.eval (a i : ℚ) = L.eval (a i : ℚ) := by
        apply mul_right_cancel₀ hprod_ne
        rw [hR_ai, hHQ_ai, hH_ai_eq, ← hL_anch i]
      linarith
    have hdiff0 : R - L = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (R - L) sa hdiff_eval (by omega)
    exact sub_eq_zero.mp hdiff0
  have hHQ_form : HQ = (X - C c) * A + L := by
    rw [← hR_eq_L]
    dsimp [R]
    ring
  have hphi : ∀ k : Fin (n + 1),
      (r k : ℚ) + ∑ i : Fin n, w i / ((r k : ℚ) - (a i : ℚ)) = c := by
    intro k
    have hne : ∀ i : Fin n, (r k : ℚ) ≠ (a i : ℚ) := fun i h => hdisj_ra k i (Int.cast_injective h)
    have hHQ0 : HQ.eval (r k : ℚ) = 0 := by
      dsimp [HQ]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [hHQ_form, hL_eval c (r k : ℚ) hne] at hHQ0
    have hA_ne : (∏ i : Fin n, ((r k : ℚ) - (a i : ℚ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hne i)
    have h0 := (mul_eq_zero.mp hHQ0).resolve_left hA_ne
    linarith
  intro k l hkl
  have hdiff_ne : (r k : ℚ) - (r l : ℚ) ≠ 0 := by
    intro h0
    apply hkl
    apply hr_inj
    exact Int.cast_injective (sub_eq_zero.mp h0)
  have hsub : ((r k : ℚ) - (r l : ℚ)) +
      ∑ i : Fin n,
        (w i / ((r k : ℚ) - (a i : ℚ)) -
          w i / ((r l : ℚ) - (a i : ℚ))) = 0 := by
    rw [Finset.sum_sub_distrib]
    linarith [hphi k, hphi l]
  have hterm : ∀ i : Fin n,
      w i / ((r k : ℚ) - (a i : ℚ)) -
        w i / ((r l : ℚ) - (a i : ℚ)) =
      -((r k : ℚ) - (r l : ℚ)) *
        (w i / (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ)))) := by
    intro i
    have h1' : (r k : ℚ) - (a i : ℚ) ≠ 0 :=
      sub_ne_zero.mpr fun h => hdisj_ra k i (Int.cast_injective h)
    have h2' : (r l : ℚ) - (a i : ℚ) ≠ 0 :=
      sub_ne_zero.mpr fun h => hdisj_ra l i (Int.cast_injective h)
    field_simp [h1', h2']
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum] at hsub
  have hfac : ((r k : ℚ) - (r l : ℚ)) *
      (1 - ∑ i : Fin n,
        w i / (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ)))) = 0 := by
    linarith
  have hzero := (mul_eq_zero.mp hfac).resolve_left hdiff_ne
  change ∑ i : Fin n, w i / (((r k : ℚ) - (a i : ℚ)) * ((r l : ℚ) - (a i : ℚ))) = 1
  linarith

theorem solve_H2 : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n hn r a hr_ne hr_quad_inj ha_ne hanch_r
  have hf_anti := shift_antisym_of_dual_anchor n r a hr_quad_inj hanch_r
  obtain ⟨ha_quad_inj, hdisj_ra, hH_eq⟩ :=
    primal_anchor_of_shift_antisym n r a hr_ne ha_ne hf_anti
  have hr_inj : Function.Injective r := fun k l hkl => hr_quad_inj (by dsimp only; rw [hkl])
  exact ⟨ha_quad_inj, hdisj_ra,
    cauchy_unit_sum_of_primal_anchor n hn r a hr_inj ha_quad_inj hdisj_ra hH_eq⟩

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.solve_H2
