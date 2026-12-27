import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1

-- Proof of mo-485458.R1.H3.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1:
-- Strictly lower graph density v_J * e_L < v_L * e_J forces uniformly large
-- copy scale n^(v_L) * p^(e_L) >= B whenever n^(v_J) * p^(e_J) > r and n >= N.
-- Credit: @seionwon

open scoped Classical

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro K r B hr hB
  let r0 : ℝ := min 1 r
  let B0 : ℝ := max 1 B
  have hr0_pos : 0 < r0 := lt_min one_pos hr
  have hr0_le1 : r0 ≤ 1 := min_le_left 1 r
  have hr0_ler : r0 ≤ r := min_le_right 1 r
  have hB0_ge1 : 1 ≤ B0 := le_max_left 1 B
  have hB0_geB : B ≤ B0 := le_max_right 1 B
  have hden_pos : 0 < r0 ^ (K ^ 2) := pow_pos hr0_pos _
  refine ⟨Nat.ceil (B0 ^ (K ^ 2) / r0 ^ (K ^ 2)) + 1, ?_⟩
  intro n hn p P v e s J L hdens hsJ
  have heJ_pos : 0 < e J := by
    by_contra h0
    have hez : e J = 0 := by omega
    rw [hez, mul_zero] at hdens
    exact (Nat.not_lt_zero _ hdens).elim
  have hpow_le_K2 (G : P) : e G ≤ K ^ 2 := by
    have hvG : v G ≤ K := by
      have := G.1.isLt
      change G.1.val ≤ K
      omega
    have heG : e G = G.2.edgeFinset.card := by
      change G.2.edgeSet.ncard = G.2.edgeFinset.card
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [heG]
    calc
      G.2.edgeFinset.card ≤ (Fintype.card (Fin (v G))).choose 2 :=
        SimpleGraph.card_edgeFinset_le_card_choose_two
      _ = (v G).choose 2 := by simp
      _ ≤ (v G) ^ 2 := by
            rw [Nat.choose_two_right]
            exact (Nat.div_le_self _ _).trans
              ((Nat.mul_le_mul_left (v G) (Nat.sub_le (v G) 1)).trans_eq (sq (v G)).symm)
      _ ≤ K ^ 2 := Nat.pow_le_pow_left hvG 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hsL_nn : (0 : ℝ) ≤ s L := by dsimp only [s]; positivity
  have hexp_eq :
      (s L) ^ (e J) = (n : ℝ) ^ (v L * e J - v J * e L) * (s J) ^ (e L) := by
    dsimp only [s]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_comm (e L) (e J), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hdens.le]
  have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (v L * e J - v J * e L) := by
    have hge1 : 1 ≤ v L * e J - v J * e L := by omega
    calc
      (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ (v L * e J - v J * e L) := pow_le_pow_right₀ hn_ge1 hge1
  have hr_pow : r0 ^ (K ^ 2) ≤ (s J) ^ (e L) := by
    calc
      r0 ^ (K ^ 2) ≤ r0 ^ (e L) := pow_le_pow_of_le_one hr0_pos.le hr0_le1 (hpow_le_K2 L)
      _ ≤ r ^ (e L) := pow_le_pow_left₀ hr0_pos.le hr0_ler _
      _ ≤ (s J) ^ (e L) := pow_le_pow_left₀ hr.le hsJ.le _
  have hB_pow : B ^ (e J) ≤ B0 ^ (K ^ 2) := by
    calc
      B ^ (e J) ≤ B0 ^ (e J) := pow_le_pow_left₀ hB.le hB0_geB _
      _ ≤ B0 ^ (K ^ 2) := pow_le_pow_right₀ hB0_ge1 (hpow_le_K2 J)
  have hN_ineq : B0 ^ (K ^ 2) ≤ (n : ℝ) * r0 ^ (K ^ 2) := by
    have h1 : B0 ^ (K ^ 2) / r0 ^ (K ^ 2) ≤ (n : ℝ) := by
      have h2 := Nat.le_ceil (B0 ^ (K ^ 2) / r0 ^ (K ^ 2))
      have h3 : (Nat.ceil (B0 ^ (K ^ 2) / r0 ^ (K ^ 2)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (B0 ^ (K ^ 2) / r0 ^ (K ^ 2)) ≤ n)
      exact h2.trans h3
    exact (div_le_iff₀ hden_pos).mp h1
  have hpow_le : B ^ (e J) ≤ (s L) ^ (e J) := by
    rw [hexp_eq]
    calc
      B ^ (e J) ≤ B0 ^ (K ^ 2) := hB_pow
      _ ≤ (n : ℝ) * r0 ^ (K ^ 2) := hN_ineq
      _ ≤ (n : ℝ) ^ (v L * e J - v J * e L) * (s J) ^ (e L) :=
            mul_le_mul hn_pow hr_pow hden_pos.le (by positivity)
  exact (pow_le_pow_iff_left₀ hB.le hsL_nn heJ_pos.ne').mp hpow_le
