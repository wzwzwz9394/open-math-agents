import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R1

-- Reduction wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2.R1.H2.R2 of step wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
Track log x on odd terms and zero on even terms. For an odd source x with
successor y the tangent bound log(2y/x) ≤ 2y/x - 1 separates the arithmetic
ratio from a log 2 allowance. Switching off the potential costs -log y,
switching it on costs log y. The parity law places both corrections on
squares and twice-squares. No estimate on individual even-to-even steps is
needed. Both cumulative estimates below remain open.
-/

namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R1_H2_R2

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences
open scoped Classical

private lemma one_step (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (flip : (Even b ↔ Even a) ↔ ¬ (IsSquare a ∨ ∃ u : ℕ, a = 2 * u ^ 2)) :
    (if Even b then 0 else Real.log b) - (if Even a then 0 else Real.log a) ≤
      (if Even a then 0 else 2 * (b : ℝ) / a - 1) +
      ((if IsSquare a ∨ ∃ u : ℕ, a = 2 * u ^ 2 then
          if Even a then Real.log b else - Real.log b
        else 0) - (if Even a then 0 else Real.log 2)) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 2 * (b : ℝ) / a by positivity)
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
  by_cases ea : Even a <;> by_cases eb : Even b <;>
    by_cases s : IsSquare a ∨ ∃ u : ℕ, a = 2 * u ^ 2 <;>
    simp [ea, eb, s] at flip ⊢ <;> linarith

/-- A repeated value lets us reduce every later index to a smaller one. -/
private lemma bounded_of_collision {f : ℕ → ℕ} {n i j : ℕ} (hij : i < j)
    (he : f^[i] n = f^[j] n) : ∃ B : ℕ, ∀ t : ℕ, f^[t] n ≤ B := by
  refine ⟨(Finset.range j).sup (fun t => f^[t] n), ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < j
    · exact Finset.le_sup (f := fun u => f^[u] n) (Finset.mem_range.mpr ht)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
    have hsmall := ih (k + i) (by omega)
    rw [Nat.add_comm j, Function.iterate_add_apply, ← he, ← Function.iterate_add_apply]
    exact hsmall

/-- An injective sequence in ℕ eventually leaves every logarithmic sublevel set. -/
private lemma escape {x : ℕ → ℕ} (hinj : Function.Injective x) (C : ℝ) :
    ∃ T : ℕ, ∀ k ≥ T, C < Real.log (x k) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp C)
  obtain ⟨t, ht⟩ := ((Set.finite_Iic m).preimage hinj.injOn).bddAbove
  refine ⟨t + 1, fun k hk => ?_⟩
  have hmk : m < x k := by
    by_contra! h
    have : k ≤ t := ht (show k ∈ x ⁻¹' Set.Iic m from h)
    omega
  have h : Real.exp C < (x k : ℝ) := hm.trans (by exact_mod_cast hmk)
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h)).mpr h

/-- Along arbitrarily late odd visits, the cumulative excess of the odd successor
ratios above 1/2 is bounded above. Even steps make no contribution. -/
def H1 : Prop :=
  ∀ n : ℕ, let x := fun t : ℕ => aliquot^[t] n
    (∀ t, 6 ≤ x t ∧ ¬ (x t).Prime) →
    (∀ T, ∃ t, T ≤ t ∧ x t < x (t + 1)) →
    (∀ T, ∃ t, T ≤ t ∧ Odd (x t)) →
    Function.Injective x →
    ∃ A : ℝ, ∀ T : ℕ, ∃ k : ℕ, T ≤ k ∧ Odd (x k) ∧
      (∑ t ∈ Finset.range k, if Even (x t) then 0 else
        2 * (x (t + 1) : ℝ) / x t - 1) ≤ A

/-- Only test the boundary sum at an even square or twice-square, just as the
orbit returns to odd parity. Its positive terms log the first odd value after
each even run. For a run entered from the odd side we subtract the log of its
first even value. The allowance is log 2 per odd source plus a constant. -/
def H2 : Prop :=
  ∀ n : ℕ, let x := fun t : ℕ => aliquot^[t] n
    (∀ t, 6 ≤ x t ∧ ¬ (x t).Prime) →
    (∀ T, ∃ t, T ≤ t ∧ x t < x (t + 1)) →
    (∀ T, ∃ t, T ≤ t ∧ Odd (x t)) →
    Function.Injective x →
    ∃ B : ℝ, ∀ j : ℕ, Even (x j) →
      (IsSquare (x j) ∨ ∃ u : ℕ, x j = 2 * u ^ 2) →
      (∑ t ∈ Finset.range (j + 1),
        ((if IsSquare (x t) ∨ ∃ u : ℕ, x t = 2 * u ^ 2 then
            if Even (x t) then Real.log (x (t + 1)) else - Real.log (x (t + 1))
          else 0) - (if Even (x t) then 0 else Real.log 2))) ≤ B

theorem main : H1 → H2 → OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R1.H2 := by
  intro hratio hboundary n hcomp hinc hodd hflip
  let x := fun t : ℕ => aliquot^[t] n
  by_cases hinj : Function.Injective x
  · obtain ⟨A, hA⟩ := hratio n hcomp hinc hodd hinj
    obtain ⟨B, hB⟩ := hboundary n hcomp hinc hodd hinj
    let P := fun t : ℕ => if Even (x t) then 0 else Real.log (x t)
    let d := fun t : ℕ => if Even (x t) then 0 else 2 * (x (t + 1) : ℝ) / x t - 1
    let e := fun t : ℕ =>
      (if IsSquare (x t) ∨ ∃ u : ℕ, x t = 2 * u ^ 2 then
          if Even (x t) then Real.log (x (t + 1)) else - Real.log (x (t + 1))
        else 0) - (if Even (x t) then 0 else Real.log 2)
    have hpos (t : ℕ) : 0 < x t := lt_of_lt_of_le (by decide : 0 < 6) (hcomp t).1
    have hstep (t : ℕ) : P (t + 1) - P t ≤ d t + e t :=
      one_step _ _ (hpos t) (hpos (t + 1)) (hflip t)
    -- Between returns the boundary sum can only decrease.
    have bound (k : ℕ) : (∑ t ∈ Finset.range k, e t) ≤ max B 0 := by
      induction k with
      | zero => simp
      | succ j ih =>
        by_cases hs : IsSquare (x j) ∨ ∃ u : ℕ, x j = 2 * u ^ 2
        · by_cases he : Even (x j)
          · exact (hB j he hs).trans (le_max_left _ _)
          · have hx : (1 : ℝ) ≤ x (j + 1) := by exact_mod_cast hpos (j + 1)
            have hneg : e j ≤ 0 := by
              simp only [e, if_pos hs, if_neg he]
              linarith [Real.log_nonneg hx, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
            rw [Finset.sum_range_succ]
            exact (add_le_of_nonpos_right hneg).trans ih
        · have hneg : e j ≤ 0 := by
            simp only [e, if_neg hs]
            split <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
          rw [Finset.sum_range_succ]
          exact (add_le_of_nonpos_right hneg).trans ih
    obtain ⟨T, hT⟩ := escape hinj (P 0 + A + max B 0)
    obtain ⟨k, hk, hok, hdk⟩ := hA T
    have hsum : P k - P 0 ≤ A + max B 0 := calc
      _ = ∑ t ∈ Finset.range k, (P (t + 1) - P t) := (Finset.sum_range_sub P k).symm
      _ ≤ ∑ t ∈ Finset.range k, (d t + e t) := Finset.sum_le_sum fun t _ => hstep t
      _ ≤ A + max B 0 := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hdk (bound k)
    have hlarge : P 0 + A + max B 0 < P k := by
      rw [show P k = Real.log (x k) from if_neg (Nat.not_even_iff_odd.mpr hok)]
      exact hT k hk
    linarith
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i, j, he, hne⟩ := hinj
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact bounded_of_collision hij he
    · exact bounded_of_collision hji he.symm

end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R1_H2_R2
