import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H2.R2.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/reductions/Erdos1052.erdos_1052.R1.lean (via LTS Wiki)
open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R2.H3 := by
  intro n hn h4 h3
  rw [← Nat.factorization_def n Nat.prime_two] at h4 ⊢
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  -- The product formula determines the total 2-adic valuation.
  have val := congrArg (fun m : ℕ => m.factorization 2) hprod
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1 (n.factorization 2)] at val
  have bound : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    rw [← val, ← Finset.filter_ne', Finset.card_filter]
    refine Finset.sum_le_sum fun p hp => ?_
    by_cases h : p ≠ 2
    · rw [if_pos h]
      have odd : Odd (p ^ n.factorization p) :=
        ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h).pow
      exact Nat.prime_two.factorization_pos_of_dvd (by omega) (even_iff_two_dvd.mp odd.one_add)
    rw [if_neg h]
    exact Nat.zero_le _
  have hm : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  -- Neither the prime power nor its successor can be a multiple of three.
  have residue (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
    have hu : ¬ 3 ∣ p ^ n.factorization p :=
      fun h => h3 (h.trans (Nat.ordProj_dvd n p))
    have hv : ¬ 3 ∣ 1 + p ^ n.factorization p := by
      intro h
      apply h3
      apply (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left
      rw [← hprod]
      exact h.trans (Finset.dvd_prod_of_mem _ hp)
    omega
  have heven : Even (n.factorization 2) := by
    apply Nat.not_odd_iff_even.mp
    rintro ⟨k, hk⟩
    have h := residue 2 hm
    rw [hk, pow_succ, pow_mul, show 2 ^ 2 = 4 by decide, Nat.mul_mod, Nat.pow_mod] at h
    norm_num at h
  let S := n.primeFactors.erase 2
  suffices many : 12 ≤ S.card by
    change S.card ≤ n.factorization 2 + 1 at bound
    exact ⟨by have := even_iff_two_dvd.mp heven; omega, heven, many⟩
  by_contra! hsmall
  -- Scale by lcm(7, 13, 19, 25). Only the three exceptional prime powers
  -- can improve on the common ratio 26/25 for the remaining factors.
  let A : Finset ℕ := {7, 13, 19}
  let w : ℕ → ℕ := fun p =>
    if p = 7 then 49400 else if p = 13 then 46550 else if p = 19 then 45500 else 44954
  have upper : 17 * (∏ p ∈ S, w p) < 32 * 43225 ^ S.card := by
    have cert : ∀ L ∈ A.powerset, ∀ j ∈ Finset.range 12, L.card + j ≤ 11 →
        17 * ((∏ p ∈ L, w p) * 44954 ^ j) < 32 * 43225 ^ (L.card + j) := by
      dsimp only [A, w]
      decide +kernel
    have rest : (∏ p ∈ S \ A, w p) = 44954 ^ (S \ A).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hnA := (Finset.mem_sdiff.mp hp).2
      simp [A] at hnA
      simp [w, hnA]
    have hc := Finset.card_inter_add_card_sdiff S A
    rw [← Finset.prod_inter_mul_prod_sdiff S A w, rest, ← hc]
    exact cert _ (Finset.mem_powerset.mpr Finset.inter_subset_right)
      _ (Finset.mem_range.mpr (by omega)) (by omega)
  have step : (∏ p ∈ S, 43225 * (1 + p ^ n.factorization p)) ≤
      ∏ p ∈ S, w p * p ^ n.factorization p := by
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    obtain ⟨hp2, hmem⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hpos' := hpr.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hmem)
    let q := p ^ n.factorization p
    have hq : 1 < q := one_lt_pow₀ hpr.one_lt hpos'.ne'
    have hodd : q % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2).pow
    have hr : q % 3 = 1 := residue p hmem
    change 43225 * (1 + q) ≤ w p * q
    by_cases h : q < 25
    · have hcases : q = 7 ∨ q = 13 ∨ q = 19 := by omega
      have hprime : q.Prime := by
        rcases hcases with hq | hq | hq <;> rw [hq] <;> decide
      have hpeq : p = q :=
        ((Nat.dvd_prime hprime).mp (dvd_pow_self p hpos'.ne')).resolve_left hpr.ne_one
      rw [hpeq]
      rcases hcases with hq | hq | hq <;> rw [hq] <;> decide
    have hw : 44954 ≤ w p := by unfold w; split_ifs <;> decide
    exact le_trans (show 43225 * (1 + q) ≤ 44954 * q by omega) (Nat.mul_le_mul_right q hw)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib] at step
  let x := ∏ p ∈ S, (1 + p ^ n.factorization p)
  let y := ∏ p ∈ S, p ^ n.factorization p
  let t := 2 ^ n.factorization 2
  have ht : 16 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) h4
  have hy : 0 < y := Finset.prod_pos fun p hp =>
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_erase hp)) _
  have balance : (1 + t) * x = 2 * (t * y) := by
    have hself := prod_primeFactors_pow_self hpos.ne'
    rw [← Finset.mul_prod_erase _ _ hm] at hprod hself
    exact hprod.trans (congrArg (2 * ·) hself.symm)
  -- The factor at 2 has ratio at most 17/16, so the odd ratio is at least 32/17.
  have lower : 32 * y ≤ 17 * x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
    calc
      t * (32 * y) = 16 * ((1 + t) * x) := by rw [balance]; ring
      _ = 16 * (1 + t) * x := (mul_assoc _ _ _).symm
      _ ≤ 17 * t * x := Nat.mul_le_mul_right _ (by omega)
      _ = t * (17 * x) := by ring
  apply not_le_of_gt (Nat.mul_lt_mul_of_pos_right upper hy)
  calc
    32 * 43225 ^ S.card * y = 43225 ^ S.card * (32 * y) := by ac_rfl
    _ ≤ 43225 ^ S.card * (17 * x) := Nat.mul_le_mul_left _ lower
    _ = 17 * (43225 ^ S.card * x) := by ac_rfl
    _ ≤ 17 * ((∏ p ∈ S, w p) * y) := Nat.mul_le_mul_left 17 step
    _ = 17 * (∏ p ∈ S, w p) * y := (mul_assoc _ _ _).symm
