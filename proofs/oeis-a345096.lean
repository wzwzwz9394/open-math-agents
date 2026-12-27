import OMAStatements.S_oeis_a345096
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

open Finset Filter Topology
open OMA.S_oeis_a345096

theorem OMA.solution : type_of% @OMA.S_oeis_a345096.main := by
  have htri (n : ℕ) : 2 * ∑ k ∈ Icc 1 n, k = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega)]; linarith
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / 2 + 5 * (Real.sqrt n)⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : ∑ k ∈ Icc 1 n, k ≤ value n :=
      sum_le_sum fun k hk => by
        simpa using sum_le_sum (s := Icc 1 k) (f := fun _ => 1) (g := summand n k) fun i _ =>
          Nat.one_le_pow _ _ (mem_Icc.mp hk).1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hv : (n : ℝ) * (n + 1) ≤ 2 * value n := by
      exact_mod_cast (show n * (n + 1) ≤ 2 * value n by have := htri n; omega)
    rw [le_div_iff₀ (sq_pos_of_pos hn')]; nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hval : value n ≤ (∑ k ∈ Icc 1 n, k) + 2 * (Nat.sqrt n + 1) * n := by
      have hsub : ∀ k ∈ Icc 1 n, ∑ i ∈ Icc 1 k, summand n k i ≤
          k + if k ∈ n.divisors then n else 0 := by
        intro k hk
        have hk0 : 0 < k := (mem_Icc.mp hk).1
        have hstep : ∀ i ∈ Icc 1 k, summand n k i ≤ 1 + if 2 ≤ k ∧ k ^ i ∣ n then k else 0 := by
          intro i _
          dsimp [summand]
          by_cases h : 2 ≤ k ∧ k ^ i ∣ n
          · rw [if_pos h]
            have hle : (1 - ⌈(n : ℚ) / (k ^ i : ℕ)⌉ + ⌊(n : ℚ) / (k ^ i : ℕ)⌋).toNat ≤ 1 := by
              have : ⌊(n : ℚ) / (k ^ i : ℕ)⌋ ≤ ⌈(n : ℚ) / (k ^ i : ℕ)⌉ :=
                Int.cast_le.mp ((Int.floor_le _).trans (Int.le_ceil _))
              omega
            exact (Nat.pow_le_pow_right hk0 hle).trans (by simp)
          · rw [if_neg h, add_zero]
            by_cases hk2 : 2 ≤ k
            · have hnd : ¬k ^ i ∣ n := fun hd => h ⟨hk2, hd⟩
              have hq : (n : ℚ) / (k ^ i : ℕ) ∉ Set.range (Int.cast : ℤ → ℚ) := by
                rintro ⟨z, hz⟩
                have he := (div_eq_iff (by positivity : ((k ^ i : ℕ) : ℚ) ≠ 0)).1 hz.symm
                exact hnd (Int.natCast_dvd_natCast.mp ⟨z, by rw [mul_comm]; exact_mod_cast he⟩)
              rw [(Int.ceil_eq_floor_add_one_iff_notMem _).2 hq]; simp
            · have : k = 1 := by omega
              subst this; simp
        refine (sum_le_sum hstep).trans ?_
        rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one,
          ← sum_filter, sum_const, smul_eq_mul]
        apply Nat.add_le_add_left
        by_cases hd : k ∈ n.divisors
        · rw [if_pos hd]
          have hcard : ((Icc 1 k).filter fun i => 2 ≤ k ∧ k ^ i ∣ n).card ≤ n / k := by
            have hsub' : (Icc 1 k).filter (fun i => 2 ≤ k ∧ k ^ i ∣ n) ⊆ Icc 1 (n / k) := by
              intro i hi
              obtain ⟨hi, hk2, hdiv⟩ := mem_filter.mp hi
              have hi1 := (mem_Icc.mp hi).1
              have hpow : ∀ j, 1 ≤ j → j * k ≤ k ^ j := fun j hj => by
                induction j, hj using Nat.le_induction with
                | base => simp
                | succ j hj ih =>
                  rw [pow_succ]
                  nlinarith [Nat.mul_le_mul_right k ih, Nat.mul_le_mul_right (j * k) hk2, Nat.mul_le_mul_right k hj]
              exact mem_Icc.mpr ⟨hi1, (Nat.le_div_iff_mul_le hk0).2 ((hpow i hi1).trans (Nat.le_of_dvd hn hdiv))⟩
            simpa using card_le_card hsub'
          exact (Nat.mul_le_mul_right k hcard).trans (Nat.div_mul_le_self n k)
        · rw [if_neg hd]
          suffices (Icc 1 k).filter (fun i => 2 ≤ k ∧ k ^ i ∣ n) = ∅ by simp [this]
          rw [filter_eq_empty_iff]
          intro i hi ⟨_, hdiv⟩
          have hi1 := (mem_Icc.mp hi).1
          exact hd (Nat.mem_divisors.mpr ⟨(dvd_pow_self k (by omega)).trans hdiv, hn.ne'⟩)
      have hdiv_card : n.divisors.card ≤ 2 * (Nat.sqrt n + 1) := by
        let s := range (Nat.sqrt n + 1)
        have hcov : n.divisors ⊆ s ∪ s.image (n / ·) := by
          intro d hd
          have hp := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
          by_cases hs : d ≤ Nat.sqrt n
          · exact mem_union_left _ (mem_range.mpr (by omega))
          refine mem_union_right _ (mem_image.mpr ⟨n / d, mem_range.mpr ?_, ?_⟩)
          · by_contra! h
            have hmul := Nat.mul_le_mul h (show Nat.sqrt n + 1 ≤ d by omega)
            rw [hp] at hmul; exact Nat.not_le_of_lt (Nat.lt_succ_sqrt n) hmul
          · have hq : 0 < n / d := Nat.pos_of_ne_zero fun h => hn.ne' (by simp [h] at hp; omega)
            exact (congrArg (· / (n / d)) hp.symm).trans (Nat.mul_div_cancel_left _ hq)
        have := (card_le_card hcov).trans (card_union_le _ _)
        have := card_image_le (s := s) (f := (n / ·))
        simp [s] at *; omega
      calc value n ≤ ∑ k ∈ Icc 1 n, (k + if k ∈ n.divisors then n else 0) := sum_le_sum hsub
        _ = (∑ k ∈ Icc 1 n, k) + ((Icc 1 n).filter (· ∈ n.divisors)).card * n := by
          rw [sum_add_distrib, ← sum_filter]; simp
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right n
          ((card_le_card fun _ h => (mem_filter.mp h).2).trans hdiv_card)) _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
    have h1s : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hv : (2 : ℝ) * value n ≤ n * (n + 1) + 4 * (Nat.sqrt n + 1) * n := by
      exact_mod_cast (show 2 * value n ≤ n * (n + 1) + 4 * (Nat.sqrt n + 1) * n by have := htri n; linarith)
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
    have hsp : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 hn'
    rw [div_le_iff₀ (sq_pos_of_pos hn')]
    field_simp [hsp.ne']
    nlinarith [mul_le_mul_of_nonneg_right hs hn'.le]
