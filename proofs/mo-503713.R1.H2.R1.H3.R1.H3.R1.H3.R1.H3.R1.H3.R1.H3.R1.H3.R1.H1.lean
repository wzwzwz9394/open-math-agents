import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1
open Polynomial Finset PretzelAnchor PretzelBezout

private lemma odd_of_prod_odd {m : ℕ} (s : Fin m → ℤ)
    (hodd : Odd (∏ k : Fin m, (-(s k)))) (k : Fin m) : Odd (s k) := by
  rcases Int.even_or_odd (s k) with ⟨c, hc⟩ | ho
  · exfalso
    obtain ⟨d, hd⟩ := hodd
    have hdvd : (2 : ℤ) ∣ ∏ j : Fin m, (-(s j)) := by
      have h1 : (2 : ℤ) ∣ -(s k) := ⟨-c, by omega⟩
      exact h1.trans (Finset.dvd_prod_of_mem (fun j => -(s j)) (Finset.mem_univ k))
    obtain ⟨q, hq⟩ := hdvd
    omega
  · exact ho

private lemma not_dvd_sq_sub_one_pow {n : ℕ} {x : ℤ} (h1 : x ≠ 1) (hm1 : x ≠ -1)
    (hdvd : x ∣ (x ^ 2 - 1) ^ n) : False := by
  have hcop : IsCoprime x (x ^ 2 - 1) := ⟨x, -1, by ring⟩
  have hu : IsUnit x := (hcop.pow_right (n := n)).isUnit_of_dvd hdvd
  exact (Int.isUnit_iff.mp hu).elim h1 hm1

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  open Polynomial Finset PretzelAnchor PretzelBezout
    OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
  intro n hn A_R B_R A_N B_N hdet f_R f_N hR_monic hR_deg hR_split
    hN_monic hN_deg hN_split hAR_odd hAN_odd hR_pm1 hN_pm1
  obtain ⟨s, hs_eq⟩ := monic_splits_over_int (n + 1) f_R hR_monic hR_deg hR_split
  obtain ⟨t, ht_eq⟩ := monic_splits_over_int n f_N hN_monic hN_deg hN_split
  have hs_odd : ∀ k : Fin (n + 1), Odd (s k) := by
    have hev := congrArg (fun p : Polynomial ℤ => p.eval 0) hs_eq
    dsimp [f_R] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, zero_mul, add_zero,
      Polynomial.eval_prod, Polynomial.eval_C, zero_sub] at hev
    rw [show (0 : ℤ) ^ 2 - 1 = -1 by ring] at hev
    rw [hev] at hAR_odd
    exact odd_of_prod_odd s hAR_odd
  have ht_odd : ∀ i : Fin n, Odd (t i) := by
    have hev := congrArg (fun p : Polynomial ℤ => p.eval 0) ht_eq
    dsimp [f_N] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, zero_mul, add_zero,
      Polynomial.eval_prod, Polynomial.eval_C, zero_sub] at hev
    rw [show (0 : ℤ) ^ 2 - 1 = -1 by ring] at hev
    rw [hev] at hAN_odd
    exact odd_of_prod_odd t hAN_odd
  have hs_ne : ∀ k : Fin (n + 1), s k ≠ 1 ∧ s k ≠ -1 := by
    have he1 := congrArg (fun p : Polynomial ℤ => p.eval 1) hs_eq
    have hem1 := congrArg (fun p : Polynomial ℤ => p.eval (-1)) hs_eq
    dsimp [f_R] at he1 hem1
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul,
      one_pow, even_two.neg_pow, sub_self, one_mul, neg_one_mul, Polynomial.eval_prod,
      Polynomial.eval_C] at he1 hem1
    intro k
    constructor
    · intro h1
      have hz : (∏ j : Fin (n + 1), (1 - s j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by omega)
      rw [hz] at he1
      apply hR_pm1
      have h : A_R.eval 0 = -(B_R.eval 0) := by linarith
      rw [h, neg_sq]
    · intro hm1
      have hz : (∏ j : Fin (n + 1), (-1 - s j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by omega)
      rw [hz] at hem1
      apply hR_pm1
      have h : A_R.eval 0 = B_R.eval 0 := by linarith
      rw [h]
  have ht_ne : ∀ i : Fin n, t i ≠ 1 ∧ t i ≠ -1 := by
    have he1 := congrArg (fun p : Polynomial ℤ => p.eval 1) ht_eq
    have hem1 := congrArg (fun p : Polynomial ℤ => p.eval (-1)) ht_eq
    dsimp [f_N] at he1 hem1
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul,
      one_pow, even_two.neg_pow, sub_self, one_mul, neg_one_mul, Polynomial.eval_prod,
      Polynomial.eval_C] at he1 hem1
    intro i
    constructor
    · intro h1
      have hz : (∏ j : Fin n, (1 - t j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by omega)
      rw [hz] at he1
      apply hN_pm1
      have h : A_N.eval 0 = -(B_N.eval 0) := by linarith
      rw [h, neg_sq]
    · intro hm1
      have hz : (∏ j : Fin n, (-1 - t j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by omega)
      rw [hz] at hem1
      apply hN_pm1
      have h : A_N.eval 0 = B_N.eval 0 := by linarith
      rw [h]
  have hpoly : f_N * f_R.comp (-X) - f_N.comp (-X) * f_R =
      (-1 : Polynomial ℤ) ^ (n + 1) * (2 * X * (X ^ 2 - 1) ^ n) := by
    have hcomp := congrArg (fun p : Polynomial ℤ => p.comp (X ^ 2 - 1)) hdet
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.neg_comp, Polynomial.one_comp, Polynomial.X_comp] at hcomp
    dsimp [f_R, f_N]
    rw [even_odd_comp_neg A_R B_R, even_odd_comp_neg A_N B_N]
    calc
      (A_N.comp (X ^ 2 - 1) + X * B_N.comp (X ^ 2 - 1)) *
          (A_R.comp (X ^ 2 - 1) - X * B_R.comp (X ^ 2 - 1)) -
        (A_N.comp (X ^ 2 - 1) - X * B_N.comp (X ^ 2 - 1)) *
          (A_R.comp (X ^ 2 - 1) + X * B_R.comp (X ^ 2 - 1))
          = 2 * X * (B_N.comp (X ^ 2 - 1) * A_R.comp (X ^ 2 - 1) -
              A_N.comp (X ^ 2 - 1) * B_R.comp (X ^ 2 - 1)) := by ring
      _ = 2 * X * ((-1 : Polynomial ℤ) ^ (n + 1) * (X ^ 2 - 1) ^ n) := by rw [hcomp]
      _ = (-1 : Polynomial ℤ) ^ (n + 1) * (2 * X * (X ^ 2 - 1) ^ n) := by ring
  have hs_anch : ∀ k : Fin (n + 1),
      (∏ i : Fin n, (s k - t i)) * (∏ l ∈ Finset.univ.erase k, (s k + s l)) =
        ((s k) ^ 2 - 1) ^ n := by
    intro k
    have hev := congrArg (fun p : Polynomial ℤ => p.eval (s k)) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_ofNat] at hev
    have hfR0 : f_R.eval (s k) = 0 := by
      rw [hs_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    have hfN_ev : f_N.eval (s k) = ∏ i : Fin n, (s k - t i) := by
      rw [ht_eq, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    have hfR_neg : f_R.eval (-(s k)) =
        (-1 : ℤ) ^ (n + 1) * (2 * s k) * ∏ l ∈ Finset.univ.erase k, (s k + s l) := by
      rw [hs_eq, Polynomial.eval_prod]
      have hterm : ∀ l : Fin (n + 1), (X - C (s l)).eval (-(s k)) = -(s k + s l) := by
        intro l; simp; ring
      rw [Finset.prod_congr rfl fun l _ => hterm l, Finset.prod_neg,
        Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_prod_erase Finset.univ (fun l => s k + s l) (Finset.mem_univ k)]
      ring
    rw [hfR0, mul_zero, sub_zero, hfN_ev, hfR_neg] at hev
    have hcoeff_ne : (-1 : ℤ) ^ (n + 1) * (2 * s k) ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      obtain ⟨c, hc⟩ := hs_odd k
      omega
    apply mul_left_cancel₀ hcoeff_ne
    linarith [hev]
  have ht_anch : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.erase i, (t i + t j)) * (∏ k : Fin (n + 1), (t i - s k)) =
        ((t i) ^ 2 - 1) ^ n := by
    intro i
    have hev := congrArg (fun p : Polynomial ℤ => p.eval (t i)) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_ofNat] at hev
    have hfN0 : f_N.eval (t i) = 0 := by
      rw [ht_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hfR_ev : f_R.eval (t i) = ∏ k : Fin (n + 1), (t i - s k) := by
      rw [hs_eq, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k _ => by simp
    have hfN_neg : f_N.eval (-(t i)) =
        (-1 : ℤ) ^ n * (2 * t i) * ∏ j ∈ Finset.univ.erase i, (t i + t j) := by
      rw [ht_eq, Polynomial.eval_prod]
      have hterm : ∀ j : Fin n, (X - C (t j)).eval (-(t i)) = -(t i + t j) := by
        intro j; simp; ring
      rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_neg,
        Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_prod_erase Finset.univ (fun j => t i + t j) (Finset.mem_univ i)]
      ring
    rw [hfN0, zero_mul, zero_sub, hfR_ev, hfN_neg] at hev
    have hneg_pow : -((-1 : ℤ) ^ n) = (-1 : ℤ) ^ (n + 1) := by
      rw [pow_succ]; ring
    have hcoeff_ne : (-1 : ℤ) ^ (n + 1) * (2 * t i) ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      obtain ⟨c, hc⟩ := ht_odd i
      omega
    apply mul_left_cancel₀ hcoeff_ne
    have hev' : (-1 : ℤ) ^ (n + 1) * (2 * t i) *
        ((∏ j ∈ Finset.univ.erase i, (t i + t j)) * (∏ k : Fin (n + 1), (t i - s k))) =
        (-1 : ℤ) ^ (n + 1) * (2 * t i) * ((t i) ^ 2 - 1) ^ n := by
      rw [← hneg_pow] at hev ⊢
      linarith [hev]
    exact hev'
  let r : Fin (n + 1) → ℤ := fun k => (s k - 1) / 2
  let a : Fin n → ℤ := fun i => (t i - 1) / 2
  have hr_eq : ∀ k, 2 * r k + 1 = s k := by
    intro k; obtain ⟨c, hc⟩ := hs_odd k; dsimp [r]; omega
  have ha_eq : ∀ i, 2 * a i + 1 = t i := by
    intro i; obtain ⟨c, hc⟩ := ht_odd i; dsimp [a]; omega
  have hr_ne : ∀ k : Fin (n + 1), r k ≠ 0 ∧ r k ≠ -1 := by
    intro k; have := hs_ne k; have := hr_eq k; omega
  have ha_ne : ∀ i : Fin n, a i ≠ 0 ∧ a i ≠ -1 := by
    intro i; have := ht_ne i; have := ha_eq i; omega
  have hr_inj : Function.Injective (fun k => r k * (r k + 1)) := by
    intro k l hkl
    by_contra hne
    have hsq : (s k) ^ 2 = (s l) ^ 2 := by
      have hk := hr_eq k; have hl := hr_eq l
      dsimp only at hkl
      rw [← hk, ← hl]
      linear_combination 4 * hkl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hsame | hneg
    · have hdvd1 : s k + s l ∣ ((s k) ^ 2 - 1) ^ n := by
        rw [← hs_anch k]
        exact dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ l⟩)) _
      have hdvd2 : s k ∣ ((s k) ^ 2 - 1) ^ n := by
        have h2 : s k ∣ s k + s l := ⟨2, by omega⟩
        exact h2.trans hdvd1
      exact not_dvd_sq_sub_one_pow (hs_ne k).1 (hs_ne k).2 hdvd2
    · have hz : ((s k) ^ 2 - 1) ^ n = 0 := by
        rw [← hs_anch k]
        have hp0 : (∏ m ∈ Finset.univ.erase k, (s k + s m)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ l⟩) (by omega)
        rw [hp0, mul_zero]
      have hbase : (s k) ^ 2 - 1 = 0 := by
        by_contra h0
        exact pow_ne_zero n h0 hz
      have := hs_ne k
      have hfac : (s k - 1) * (s k + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hsame : t i = t j := by
      have hi := ha_eq i; have hj := ha_eq j; omega
    have hdvd1 : t i + t j ∣ ((t i) ^ 2 - 1) ^ n := by
      rw [← ht_anch i]
      exact dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)) _
    have hdvd2 : t i ∣ ((t i) ^ 2 - 1) ^ n := by
      have h2 : t i ∣ t i + t j := ⟨2, by omega⟩
      exact h2.trans hdvd1
    exact not_dvd_sq_sub_one_pow (ht_ne i).1 (ht_ne i).2 hdvd2
  have hdisj : ∀ (i : Fin n) (k : Fin (n + 1)), a i ≠ r k := by
    intro i k heq
    have hst : s k = t i := by
      have hk := hr_eq k; have hi := ha_eq i; omega
    have hz : ((s k) ^ 2 - 1) ^ n = 0 := by
      rw [← hs_anch k]
      have hp0 : (∏ j : Fin n, (s k - t j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by omega)
      rw [hp0, zero_mul]
    have hbase : (s k) ^ 2 - 1 = 0 := by
      by_contra h0
      exact pow_ne_zero n h0 hz
    have := hs_ne k
    have hfac : (s k - 1) * (s k + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
  refine ⟨r, a, hr_ne, hr_inj, ha_ne, ha_inj, hdisj, ?_⟩
  intro k
  have h1 := hs_anch k
  have hleft : (∏ i : Fin n, (s k - t i)) = 2 ^ n * ∏ i : Fin n, (r k - a i) := by
    have hterm : ∀ i : Fin n, s k - t i = 2 * (r k - a i) := by
      intro i; have hk := hr_eq k; have hi := ha_eq i; omega
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmid : (∏ l ∈ Finset.univ.erase k, (s k + s l)) =
      2 ^ n * ∏ l ∈ Finset.univ.erase k, (r k + r l + 1) := by
    have hterm : ∀ l ∈ Finset.univ.erase k, s k + s l = 2 * (r k + r l + 1) := by
      intro l _; have hk := hr_eq k; have hl := hr_eq l; omega
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
    simp
  have hright : ((s k) ^ 2 - 1) ^ n = (2 ^ n * 2 ^ n) * (r k * (r k + 1)) ^ n := by
    have hsq : (s k) ^ 2 - 1 = 4 * (r k * (r k + 1)) := by
      rw [← hr_eq k]; ring
    rw [hsq, mul_pow, show (4 : ℤ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  rw [hleft, hmid, hright] at h1
  have h2ne : (2 : ℤ) ^ n * 2 ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ h2ne
  linarith [h1]
