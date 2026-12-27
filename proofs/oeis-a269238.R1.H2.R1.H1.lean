import OMAReductions.R_oeis_a269238_R1_H2_R1


open OMA.S_oeis_a269238 Filter Topology

private lemma primes_7_mod_10_infinite : {p : ℕ | p.Prime ∧ p % 10 = 7}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  have hcop : Nat.Coprime 7 10 := by decide
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B (by decide : 10 ≠ 0) hcop
  change p % 10 = 7 % 10 at hmod
  exact ⟨p, ⟨hp, by omega⟩, hgt⟩

theorem OMA.solution : OMA.R_oeis_a269238_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n
    unfold a gap P
    have hmem0 := Nat.nth_mem_of_infinite primes_7_mod_10_infinite (R n)
    have hmem1 := Nat.nth_mem_of_infinite primes_7_mod_10_infinite (R n + 1)
    have hlt : Nat.nth (fun p => p.Prime ∧ p % 10 = 7) (R n) <
        Nat.nth (fun p => p.Prime ∧ p % 10 = 7) (R n + 1) :=
      Nat.nth_strictMono primes_7_mod_10_infinite (Nat.lt_succ_self _)
    have hm0 : Nat.nth (fun p => p.Prime ∧ p % 10 = 7) (R n) % 10 = 7 := hmem0.2
    have hm1 : Nat.nth (fun p => p.Prime ∧ p % 10 = 7) (R n + 1) % 10 = 7 := hmem1.2
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · intro Q hsq
    unfold AlmostAlways
    have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b * b, fun N hN => Nat.le_sqrt.mpr hN⟩
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hratio : Tendsto (fun m : ℕ => ((m ^ 2 : ℕ) : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun m : ℕ => (1 : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at hsub
      have hb : Tendsto (fun m : ℕ => ((1 : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 (1 ^ 2)) :=
        hsub.pow 2
      norm_num at hb
      refine hb.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      push_cast
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hmul_sq : Tendsto (fun m : ℕ =>
        ((Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ Q n} : ℝ) / ((m ^ 2 : ℕ) : ℝ)) *
          (((m ^ 2 : ℕ) : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
      have hm1 := hsq.mul hratio
      rwa [one_mul] at hm1
    have hlo := hmul_sq.comp hsqrt_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN
      dsimp only [Function.comp_apply]
      set m := Nat.sqrt N
      have hm2 : 2 ≤ m := Nat.le_sqrt.mpr hN
      have hmN : m ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
      have hNm1 : N < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
      have hfinN : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n}.Finite :=
        (Set.finite_Iic N).subset fun n hn => hn.2.1
      have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ Q n} ⊆ {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} :=
        fun n hn => ⟨hn.1, hn.2.1.trans hmN, hn.2.2⟩
      have hcard_le : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ Q n} : ℝ) ≤
          Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} := by
        exact_mod_cast Set.ncard_le_ncard hsub hfinN
      have hmpos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by positivity
      have hm1pos : (0 : ℝ) < (((m + 1) ^ 2 : ℕ) : ℝ) := by positivity
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hNle : (N : ℝ) ≤ (((m + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hNm1.le
      calc
        ((Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ Q n} : ℝ) / ((m ^ 2 : ℕ) : ℝ)) *
            (((m ^ 2 : ℕ) : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ))
            = (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ Q n} : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ) := by
              field_simp [hmpos.ne', hm1pos.ne']
        _ ≤ (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hcard_le hm1pos.le
        _ ≤ (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNpos hNle
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hfin : (Set.Icc 1 N).Finite := Set.finite_Icc 1 N
      have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} ⊆ Set.Icc 1 N := fun n hn => ⟨hn.1, hn.2.1⟩
      have hle : Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} ≤ N := by
        have h1 := Set.ncard_le_ncard hsub hfin
        have h2 : (Set.Icc 1 N).ncard = N := by
          rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
          omega
        omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [div_le_one hNpos]
      exact_mod_cast hle

