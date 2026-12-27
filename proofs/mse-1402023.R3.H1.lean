import OMAReductions.R_mse_1402023_R3

/-! Bound the abundancy of a power by separating the square part of each divisor.
Only a finite telescoping sum is needed. -/

-- Step mse-1402023.R3.H1
-- Credit: @qwe75983 with OpenAI Codex

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma reciprocal (n : ℕ) (hn : 0 < n) :
    (σ 1 n : ℚ) / n = ∑ d ∈ n.divisors, 1 / (d : ℚ) := by
  rw [sigma_eq_sum_div, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  rw [pow_one, Nat.cast_div (Nat.mem_divisors.mp hd).1 (by positivity)]
  field_simp

-- The term with t = 0 vanishes. For positive t the bound telescopes from t = 2.
private lemma squares (n : ℕ) :
    ∑ t ∈ range (n+1), 1 / (t : ℚ)^2 ≤ 2 - 1 / (n : ℚ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : n = 0
    · subst n
      norm_num [sum_range_succ]
    have hn : 0 < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero h
    push_cast
    refine (add_le_add_left ih _).trans ?_
    field_simp
    nlinarith

theorem OMA.solution : OMA.R_mse_1402023_R3.H1 := by
  intro a k ha hk
  have hpow := pow_pos ha k
  constructor
  · rw [sigma_one_apply]
    exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _, hpow.ne'⟩)
  let B := range (a^k + 1)
  let g := fun z : ℕ × ℕ => z.2^2 * z.1
  have cover : (a^k).divisors ⊆ (a.divisors ×ˢ B).image g := by
    intro d hd
    obtain ⟨e,t,_,_,rfl,hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_mem_divisors hd)
    have hdiv := (Nat.mem_divisors.mp hd).1
    have he : e ∣ a := (hs.dvd_pow_iff_dvd hk.ne').mp ((dvd_mul_left e _).trans hdiv)
    have ht' : t ≤ a^k := Nat.le_of_dvd hpow
      (((dvd_pow_self t (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)).trans hdiv)
    exact mem_image.mpr ⟨(e,t), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he,ha.ne'⟩,
      mem_range.mpr (Nat.lt_succ_of_le ht')⟩, rfl⟩
  have bound : (σ 1 (a ^ k) : ℚ) / (↑(a^k : ℕ) : ℚ) ≤ 2 * ((σ 1 a : ℚ) / a) := by
    rw [reciprocal _ hpow, reciprocal _ ha]
    calc
      _ ≤ ∑ d ∈ (a.divisors ×ˢ B).image g, 1 / (d : ℚ) :=
        sum_le_sum_of_subset_of_nonneg cover (by intros; positivity)
      _ ≤ ∑ z ∈ a.divisors ×ˢ B, 1 / (g z : ℚ) :=
        sum_image_le_of_nonneg (by intros; positivity)
      _ = (∑ e ∈ a.divisors, 1 / (e : ℚ)) * ∑ t ∈ B, 1 / (t : ℚ)^2 := by
        rw [sum_product, sum_mul]
        refine sum_congr rfl fun e _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by simp [g, mul_comm]
      _ ≤ _ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left ((squares _).trans
          (sub_le_self _ (by positivity))) (by positivity)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at bound
  rw [mul_right_comm] at bound
  exact_mod_cast bound
