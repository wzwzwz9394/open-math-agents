import OMAReductions.R_oeis_a218249_R2

-- Step oeis-a218249.R2.H3: hypothesis H3 of reduction oeis-a218249.R2
-- Credit: @ordinarybob

open Finset

namespace A218249H3

-- ============================================================
-- Part 1: Elementary Chebyshev, Mertens-type bound, and smooth factorization
-- ============================================================

private lemma prod_primes_dvd_of_forall {s : Finset ℕ} {n : ℕ}
    (hp : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ n) :
    (∏ p ∈ s, p) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have haP : Nat.Prime a := hp a (mem_insert_self a s)
    have had : a ∣ n := hd a (mem_insert_self a s)
    have hsd : (∏ p ∈ s, p) ∣ n :=
      ih (fun p hp' => hp p (mem_insert_of_mem hp')) (fun p hp' => hd p (mem_insert_of_mem hp'))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp' => ?_
      have hpP : Nat.Prime p := hp p (mem_insert_of_mem hp')
      have hne : a ≠ p := fun h => ha (h ▸ hp')
      exact (Nat.coprime_primes haP hpP).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd had hsd

private lemma choose_le_two_pow_nat (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have hmem : k ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
    calc n.choose k
        ≤ ∑ i ∈ range (n + 1), n.choose i :=
          single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

private lemma chebyshev_dyadic (j : ℕ) :
    j * ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 ^ (j + 1) := by
  let S := (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hprod_dvd : (∏ p ∈ S, p) ∣ (2 ^ (j + 1)).choose (2 ^ j) := by
    refine prod_primes_dvd_of_forall (fun p hp => (mem_filter.mp hp).2) fun p hp => ?_
    have hpP : Nat.Prime p := (mem_filter.mp hp).2
    have hpI : 2 ^ j < p ∧ p ≤ 2 ^ (j + 1) := mem_Ioc.mp (mem_filter.mp hp).1
    have hfac : (2 ^ (j + 1)).choose (2 ^ j) * (2 ^ j).factorial * (2 ^ j).factorial =
        (2 ^ (j + 1)).factorial := by
      have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by
        rw [pow_succ]; omega
      simpa only [hsub] using Nat.choose_mul_factorial_mul_factorial
        (by rw [pow_succ]; omega : 2 ^ j ≤ 2 ^ (j + 1))
    have hdvd_tot : p ∣ (2 ^ (j + 1)).choose (2 ^ j) * (2 ^ j).factorial * (2 ^ j).factorial := by
      rw [hfac]
      exact (hpP.dvd_factorial).mpr hpI.2
    have hndvd : ¬ p ∣ (2 ^ j).factorial := by
      rw [hpP.dvd_factorial]
      omega
    rcases hpP.dvd_mul.mp hdvd_tot with h1 | h2
    · rcases hpP.dvd_mul.mp h1 with h11 | h12
      · exact h11
      · exact absurd h12 hndvd
    · exact absurd h2 hndvd
  have hchoose_pos : 0 < (2 ^ (j + 1)).choose (2 ^ j) :=
    Nat.choose_pos (by rw [pow_succ]; omega)
  have hprod_le : ∏ p ∈ S, p ≤ 2 ^ (2 ^ (j + 1)) :=
    (Nat.le_of_dvd hchoose_pos hprod_dvd).trans (choose_le_two_pow_nat _ _)
  have hlow : (2 ^ j) ^ S.card ≤ ∏ p ∈ S, p := by
    calc (2 ^ j) ^ S.card
        = ∏ _p ∈ S, (2 ^ j) := by simp
      _ ≤ ∏ p ∈ S, p := prod_le_prod' fun p hp => le_of_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hpow : 2 ^ (j * S.card) ≤ 2 ^ (2 ^ (j + 1)) := by
    rw [pow_mul]
    exact hlow.trans hprod_le
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

private lemma harmonic_le_one_add_log (B : ℕ) (hB : 1 ≤ B) :
    ∑ j ∈ Icc (1 : ℕ) B, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (B : ℝ) := by
  induction B, hB using Nat.le_induction with
  | base =>
    simp
  | succ b hb ih =>
    have hsplit : Icc (1 : ℕ) (b + 1) = insert (b + 1) (Icc (1 : ℕ) b) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : b + 1 ∉ Icc (1 : ℕ) b := by simp
    rw [hsplit, sum_insert hnotmem]
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hb1pos : (0 : ℝ) < (b : ℝ) + 1 := by linarith
    have hlog : Real.log ((b : ℝ) / ((b : ℝ) + 1)) ≤ (b : ℝ) / ((b : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hbpos hb1pos)
    rw [Real.log_div (ne_of_gt hbpos) (ne_of_gt hb1pos)] at hlog
    have hstep : (1 : ℝ) / ((b : ℝ) + 1) ≤ Real.log ((b : ℝ) + 1) - Real.log (b : ℝ) := by
      have hdiv : (b : ℝ) / ((b : ℝ) + 1) - 1 = -((1 : ℝ) / ((b : ℝ) + 1)) := by
        field_simp; ring
      linarith
    have hcast : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← sum_union_inter]
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
      linarith
    linarith

private lemma sum_inv_primes_lt (H : ℕ) (hH : 8 ≤ H) :
    ∑ p ∈ (range H).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      1 / 2 + 2 * (1 + Real.log (Nat.log 2 H : ℝ)) := by
  let B := Nat.log 2 H
  have hB1 : 1 ≤ B := by
    have : 2 ^ 1 ≤ H := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  let P := (range H).filter Nat.Prime
  let block : ℕ → Finset ℕ := fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hsub : P ⊆ insert 2 ((Icc (1 : ℕ) B).biUnion block) := by
    intro p hp
    have hpP : Nat.Prime p := (mem_filter.mp hp).2
    have hpH : p < H := mem_range.mp (mem_filter.mp hp).1
    by_cases hp2 : p = 2
    · subst hp2; exact mem_insert_self 2 _
    · apply mem_insert_of_mem
      have hp3 : 3 ≤ p := by have := hpP.two_le; omega
      have hj1 : 1 ≤ Nat.log 2 (p - 1) :=
        Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 1 ≤ p - 1)
      have hjB : Nat.log 2 (p - 1) ≤ B := Nat.log_mono_right (by omega)
      have hpow1 : 2 ^ Nat.log 2 (p - 1) < p := by
        have := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
        omega
      have hpow2 : p ≤ 2 ^ (Nat.log 2 (p - 1) + 1) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
        omega
      exact mem_biUnion.mpr ⟨Nat.log 2 (p - 1), mem_Icc.mpr ⟨hj1, hjB⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpow1, hpow2⟩, hpP⟩⟩
  have hle1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ insert 2 ((Icc (1 : ℕ) B).biUnion block), (1 : ℝ) / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hnot2 : 2 ∉ (Icc (1 : ℕ) B).biUnion block := by
    simp only [mem_biUnion, mem_Icc, block, mem_filter, mem_Ioc, not_exists, not_and]
    intro j hj h2
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
    omega
  rw [sum_insert hnot2] at hle1
  have hbi : ∑ p ∈ (Icc (1 : ℕ) B).biUnion block, (1 : ℝ) / (p : ℝ) ≤
      ∑ j ∈ Icc (1 : ℕ) B, ∑ p ∈ block j, (1 : ℝ) / (p : ℝ) :=
    sum_biUnion_le_nonneg (Icc (1 : ℕ) B) block (fun p => (1 : ℝ) / (p : ℝ)) (fun _ => by positivity)
  have hblock : ∀ j ∈ Icc (1 : ℕ) B,
      ∑ p ∈ block j, (1 : ℝ) / (p : ℝ) ≤ 2 * ((1 : ℝ) / (j : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hch := chebyshev_dyadic j
    have hstep1 : ∑ p ∈ block j, (1 : ℝ) / (p : ℝ) ≤
        ((block j).card : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
      calc ∑ p ∈ block j, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ block j, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hp1 : (2 ^ j : ℕ) < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_of_lt hp1)
        _ = ((block j).card : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
            simp [nsmul_eq_mul]
    have hchR : (j : ℝ) * ((block j).card : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast hch
    have hpowR : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
      push_cast [pow_succ]; ring
    rw [hpowR] at hchR
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have h2pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hstep2 : ((block j).card : ℝ) * ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) ≤
        2 * ((1 : ℝ) / (j : ℝ)) := by
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ h2pos hjpos]
      nlinarith
    exact hstep1.trans hstep2
  have hsum_blk : ∑ j ∈ Icc (1 : ℕ) B, ∑ p ∈ block j, (1 : ℝ) / (p : ℝ) ≤
      2 * (1 + Real.log (B : ℝ)) := by
    calc ∑ j ∈ Icc (1 : ℕ) B, ∑ p ∈ block j, (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ Icc (1 : ℕ) B, 2 * ((1 : ℝ) / (j : ℝ)) := sum_le_sum hblock
      _ = 2 * ∑ j ∈ Icc (1 : ℕ) B, (1 : ℝ) / (j : ℝ) := by rw [← mul_sum]
      _ ≤ 2 * (1 + Real.log (B : ℝ)) := by linarith [harmonic_le_one_add_log B hB1]
  have h2eq : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  linarith

private lemma inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have h1mx : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀' h1mx]
  have hexp : 2 * x + 1 ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)
  have hpoly : 1 ≤ (1 - x) * (2 * x + 1) := by nlinarith
  nlinarith

private lemma prod_inv_one_sub_inv_primes_lt (H : ℕ) (hH : 8 ≤ H) :
    ∏ p ∈ (range H).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
      Real.exp 5 * ((Nat.log 2 H : ℝ) ^ 4) := by
  let P := (range H).filter Nat.Prime
  have h1 : ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
      ∏ p ∈ P, Real.exp (2 * ((1 : ℝ) / (p : ℝ))) := by
    refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have hlt : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
      exact inv_one_sub_le_exp_two_mul (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2)
  rw [← Real.exp_sum, ← mul_sum] at h1
  have hsum := sum_inv_primes_lt H hH
  have hBpos : (0 : ℝ) < (Nat.log 2 H : ℝ) := by
    have : 1 ≤ Nat.log 2 H := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ H)
    exact_mod_cast this
  calc ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹
      ≤ Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := h1
    _ ≤ Real.exp (5 + 4 * Real.log (Nat.log 2 H : ℝ)) := by
        apply Real.exp_le_exp.mpr; linarith
    _ = Real.exp 5 * Real.exp (4 * Real.log (Nat.log 2 H : ℝ)) := Real.exp_add _ _
    _ = Real.exp 5 * ((Nat.log 2 H : ℝ) ^ 4) := by
        congr 1
        rw [show (4 : ℝ) * Real.log (Nat.log 2 H : ℝ) =
            ((4 : ℕ) : ℝ) * Real.log (Nat.log 2 H : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hBpos]

private lemma harmonic_two_pow_ge (L : ℕ) :
    (L : ℝ) / 2 ≤ ∑ n ∈ Icc (1 : ℕ) (2 ^ L), (1 : ℝ) / (n : ℝ) := by
  induction L with
  | zero => simp
  | succ l ih =>
    have hdisj : Disjoint (Icc (1 : ℕ) (2 ^ l)) (Ioc (2 ^ l : ℕ) (2 ^ (l + 1))) := by
      rw [disjoint_left]
      intro x hx1 hx2
      have := (mem_Icc.mp hx1).2
      have := (mem_Ioc.mp hx2).1
      omega
    have hunion : Icc (1 : ℕ) (2 ^ (l + 1)) =
        Icc (1 : ℕ) (2 ^ l) ∪ Ioc (2 ^ l : ℕ) (2 ^ (l + 1)) := by
      ext x; simp only [mem_Icc, mem_union, mem_Ioc]
      have : 2 ^ l ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
      omega
    rw [hunion, sum_union hdisj]
    have hcard : (Ioc (2 ^ l : ℕ) (2 ^ (l + 1))).card = 2 ^ l := by
      rw [Nat.card_Ioc, pow_succ]; omega
    have htail : (1 : ℝ) / 2 ≤ ∑ n ∈ Ioc (2 ^ l : ℕ) (2 ^ (l + 1)), (1 : ℝ) / (n : ℝ) := by
      calc (1 : ℝ) / 2
          = ((2 ^ l : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (l + 1) : ℕ) : ℝ)) := by
            push_cast [pow_succ]
            have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
            field_simp
        _ = ∑ _n ∈ Ioc (2 ^ l : ℕ) (2 ^ (l + 1)), (1 : ℝ) / ((2 ^ (l + 1) : ℕ) : ℝ) := by
            rw [sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Ioc (2 ^ l : ℕ) (2 ^ (l + 1)), (1 : ℝ) / (n : ℝ) := by
            refine sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n := by
              have := (mem_Ioc.mp hn).1
              have : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by norm_num)
              omega
            have hn2 : n ≤ 2 ^ (l + 1) := (mem_Ioc.mp hn).2
            exact one_div_le_one_div_of_le (by exact_mod_cast hn1) (by exact_mod_cast hn2)
    push_cast
    linarith

private lemma nat_eq_prod_primeFactors_of_subset {a : ℕ} {P : Finset ℕ}
    (ha0 : a ≠ 0) (hsub : a.primeFactors ⊆ P) :
    a = ∏ p ∈ P, p ^ (a.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_subset hsub fun p _ hp => ?_
  have h0 : a.factorization p = 0 := by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  simp [h0]

private lemma geom_sum_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ k ∈ range n, x ^ k ≤ (1 - x)⁻¹ := by
  rw [geom_sum_eq (ne_of_lt hx1), ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
  have hden : 0 < 1 - x := by linarith
  have hpow0 : 0 ≤ x ^ n := pow_nonneg hx0 n
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)

private lemma sum_inv_smooth_lt_le (H L : ℕ) :
    ∑ a ∈ (Icc (1 : ℕ) (2 ^ L)).filter (fun a => ∀ p ∈ a.primeFactors, p < H), (1 : ℝ) / (a : ℝ) ≤
      ∏ p ∈ (range H).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  classical
  let P := (range H).filter Nat.Prime
  let A := (Icc (1 : ℕ) (2 ^ L)).filter (fun a => ∀ p ∈ a.primeFactors, p < H)
  let T : Finset (P → ℕ) := Fintype.piFinset fun _ => range (L + 1)
  let phi : ℕ → (P → ℕ) := fun a p => a.factorization p.1
  have hmem : ∀ a ∈ A, phi a ∈ T := by
    intro a ha
    rw [Fintype.mem_piFinset]
    intro p
    rw [mem_range]
    dsimp only [phi]
    have ha1 : 1 ≤ a := (mem_Icc.mp (mem_filter.mp ha).1).1
    have ha2 : a ≤ 2 ^ L := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hpP : Nat.Prime p.1 := (mem_filter.mp p.2).2
    have hpow : 2 ^ (a.factorization p.1) ≤ 2 ^ L := by
      calc 2 ^ (a.factorization p.1)
          ≤ p.1 ^ (a.factorization p.1) := Nat.pow_le_pow_left hpP.two_le _
        _ ≤ a := Nat.ordProj_le p.1 (by omega)
        _ ≤ 2 ^ L := ha2
    have hle : a.factorization p.1 ≤ L :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    omega
  have hprod_eq : ∀ a ∈ A, (a : ℝ) = ∏ p : P, ((p.1 : ℝ) ^ (phi a p)) := by
    intro a ha
    have ha0 : a ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp ha).1).1; omega
    have hsub : a.primeFactors ⊆ P := by
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_filter.mp ha).2 p hp),
        Nat.prime_of_mem_primeFactors hp⟩
    have hnat : a = ∏ p : P, p.1 ^ (a.factorization p.1) := by
      rw [Finset.prod_coe_sort P (fun p => p ^ (a.factorization p))]
      exact nat_eq_prod_primeFactors_of_subset ha0 hsub
    exact_mod_cast hnat
  have hinj : Set.InjOn phi ↑A := by
    intro a ha b hb heq
    have haR := hprod_eq a ha
    have hbR := hprod_eq b hb
    rw [heq] at haR
    have hR : (a : ℝ) = (b : ℝ) := haR.trans hbR.symm
    exact_mod_cast hR
  have hsum1 : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
      ∑ e ∈ T, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) := by
    have hmap : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) =
        ∑ e ∈ A.image phi, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) := by
      rw [sum_image (fun a ha b hb h => hinj ha hb h)]
      refine sum_congr rfl fun a ha => ?_
      rw [hprod_eq a ha, one_div, ← prod_inv_distrib]
      refine prod_congr rfl fun p _ => ?_
      rw [one_div, inv_pow]
    rw [hmap]
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem) fun e _ _ => ?_
    exact prod_nonneg fun p _ => by positivity
  have hprod_sum : ∑ e ∈ T, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) =
      ∏ p : P, ∑ k ∈ range (L + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k := by
    symm
    exact Finset.prod_univ_sum (t := fun _ : P => range (L + 1))
      (f := fun p k => ((1 : ℝ) / (p.1 : ℝ)) ^ k)
  have hgeom : ∏ p : P, ∑ k ∈ range (L + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k ≤
      ∏ p : P, (1 - (1 : ℝ) / (p.1 : ℝ))⁻¹ := by
    refine prod_le_prod (fun p _ => sum_nonneg fun _ _ => by positivity) fun p _ => ?_
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (mem_filter.mp p.2).2.two_le
    have hxlt : (1 : ℝ) / (p.1 : ℝ) < 1 := by
      have : (1 : ℝ) / (p.1 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    exact geom_sum_le_inv (by positivity) hxlt (L + 1)
  have hattach : (∏ p : P, (1 - (1 : ℝ) / (p.1 : ℝ))⁻¹) =
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
    Finset.prod_coe_sort P (fun p => (1 - (1 : ℝ) / (p : ℝ))⁻¹)
  calc ∑ a ∈ A, (1 : ℝ) / (a : ℝ)
      ≤ ∑ e ∈ T, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) := hsum1
    _ = ∏ p : P, ∑ k ∈ range (L + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k := hprod_sum
    _ ≤ ∏ p : P, (1 - (1 : ℝ) / (p.1 : ℝ))⁻¹ := hgeom
    _ = ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := hattach

private lemma sum_inv_smooth_ge (H L : ℕ) :
    (L : ℝ) / 2 ≤
      (∏ p ∈ (range H).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
        (∑ b ∈ (Icc (1 : ℕ) (2 ^ L)).filter (fun b => ∀ p ∈ b.primeFactors, H ≤ p),
          (1 : ℝ) / (b : ℝ)) := by
  classical
  let A := (Icc (1 : ℕ) (2 ^ L)).filter (fun a => ∀ p ∈ a.primeFactors, p < H)
  let B := (Icc (1 : ℕ) (2 ^ L)).filter (fun b => ∀ p ∈ b.primeFactors, H ≤ p)
  have hsplit : ∑ n ∈ Icc (1 : ℕ) (2 ^ L), (1 : ℝ) / (n : ℝ) ≤
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) := by
    rw [sum_mul_sum, ← sum_product']
    let splitA : ℕ → ℕ := fun n =>
      ∏ p ∈ n.primeFactors.filter (· < H), p ^ (n.factorization p)
    let splitB : ℕ → ℕ := fun n =>
      ∏ p ∈ n.primeFactors.filter (H ≤ ·), p ^ (n.factorization p)
    let f : ℕ → ℕ × ℕ := fun n => (splitA n, splitB n)
    have hmul : ∀ n ∈ Icc (1 : ℕ) (2 ^ L), splitA n * splitB n = n := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      have hdisj : Disjoint (n.primeFactors.filter (· < H)) (n.primeFactors.filter (H ≤ ·)) := by
        rw [disjoint_left]; intro p h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hunion : n.primeFactors.filter (· < H) ∪ n.primeFactors.filter (H ≤ ·) = n.primeFactors := by
        ext p; simp only [mem_union, mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hp : p < H
          · left; exact ⟨h, hp⟩
          · right; exact ⟨h, by omega⟩
      dsimp only [splitA, splitB]
      rw [← prod_union hdisj, hunion]
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    have hfmem : ∀ n ∈ Icc (1 : ℕ) (2 ^ L), f n ∈ A ×ˢ B := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hn2 : n ≤ 2 ^ L := (mem_Icc.mp hn).2
      have hmn : splitA n * splitB n = n := hmul n hn
      have ha1 : 1 ≤ splitA n := by
        by_contra! h0; interval_cases splitA n; simp at hmn; omega
      have hb1 : 1 ≤ splitB n := by
        by_contra! h0; interval_cases splitB n; simp at hmn; omega
      have ha2 : splitA n ≤ 2 ^ L := by nlinarith
      have hb2 : splitB n ≤ 2 ^ L := by nlinarith
      rw [mem_product]
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, ha2⟩, fun p hp => ?_⟩,
              mem_filter.mpr ⟨mem_Icc.mpr ⟨hb1, hb2⟩, fun p hp => ?_⟩⟩
      · have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ splitA n := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨q, hq, hpq⟩ := hpP.prime.exists_mem_finset_dvd hpd
        have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
        have hqp : p ∣ q := hpP.dvd_of_dvd_pow hpq
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp hqp
        exact heq ▸ (mem_filter.mp hq).2
      · have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ splitB n := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨q, hq, hpq⟩ := hpP.prime.exists_mem_finset_dvd hpd
        have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
        have hqp : p ∣ q := hpP.dvd_of_dvd_pow hpq
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp hqp
        exact heq ▸ (mem_filter.mp hq).2
    have hfinj : Set.InjOn f ↑(Icc (1 : ℕ) (2 ^ L)) := by
      intro x hx y hy heq
      have h1 : splitA x = splitA y := congrArg Prod.fst heq
      have h2 : splitB x = splitB y := congrArg Prod.snd heq
      rw [← hmul x hx, ← hmul y hy, h1, h2]
    have hmap : ∑ n ∈ Icc (1 : ℕ) (2 ^ L), (1 : ℝ) / (n : ℝ) =
        ∑ ab ∈ (Icc (1 : ℕ) (2 ^ L)).image f, ((1 : ℝ) / (ab.1 : ℝ)) * ((1 : ℝ) / (ab.2 : ℝ)) := by
      rw [sum_image (fun x hx y hy h => hfinj hx hy h)]
      refine sum_congr rfl fun n hn => ?_
      dsimp only [f]
      have hmn := hmul n hn
      conv_lhs => rw [← hmn]
      push_cast
      ring
    rw [hmap]
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hfmem) fun ab _ _ => by positivity
  have hBnn : 0 ≤ ∑ b ∈ B, (1 : ℝ) / (b : ℝ) := sum_nonneg fun _ _ => by positivity
  calc (L : ℝ) / 2
      ≤ ∑ n ∈ Icc (1 : ℕ) (2 ^ L), (1 : ℝ) / (n : ℝ) := harmonic_two_pow_ge L
    _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) := hsplit
    _ ≤ (∏ p ∈ (range H).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
          (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_inv_smooth_lt_le H L) hBnn

-- ============================================================
-- Part 2: Squarefree prime-product helpers, Bernoulli G-lower, and CRT
-- ============================================================

private lemma squarefree_prod_primes {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have haP : Nat.Prime a := hp a (mem_insert_self a s)
    have hsq_s : Squarefree (∏ p ∈ s, p) := ih fun p hp' => hp p (mem_insert_of_mem hp')
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp' => ?_
      exact (Nat.coprime_primes haP (hp p (mem_insert_of_mem hp'))).mpr (fun h => ha (h ▸ hp'))
    exact (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, hsq_s⟩

private lemma primeFactors_prod_primes {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).primeFactors = s := by
  classical
  ext q
  constructor
  · intro hq
    have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ ∏ p ∈ s, p := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hps, hqp⟩ := hqP.prime.exists_mem_finset_dvd hqd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqP (hp p hps)).mp hqp
    exact heq ▸ hps
  · intro hqs
    have hqP : Nat.Prime q := hp q hqs
    have hpos : ∏ p ∈ s, p ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hps; exact (hp p hps).ne_zero
    exact Nat.mem_primeFactors.mpr ⟨hqP, dvd_prod_of_mem _ hqs, hpos⟩

private lemma prod_primeFactors_of_squarefree {d : ℕ} (hd1 : 1 ≤ d) (hsq : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  have hd0 : d ≠ 0 := by omega
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hge1 : 1 ≤ d.factorization p := by
    have : d.factorization p ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    omega
  have hle1 : d.factorization p ≤ 1 := by
    by_contra! hgt
    have h2 : p * p ∣ d := by
      rw [← sq]
      exact (pow_dvd_pow p hgt).trans (Nat.ordProj_dvd d p)
    exact hpP.ne_one (Nat.isUnit_iff.mp (hsq p h2))
  have heq1 : d.factorization p = 1 := by omega
  simp [heq1]

private lemma bernoulli_inv_sub_one_le {k p : ℕ} (hk : 1 ≤ k) (hp : k < p) :
    ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ k - 1 ≤ (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpk : (0 : ℝ) < (p : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (p : ℝ) := by exact_mod_cast hp
    linarith
  have h1p : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hbern : 1 + (k : ℝ) * (-((1 : ℝ) / (p : ℝ))) ≤ (1 + (-((1 : ℝ) / (p : ℝ)))) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((1 : ℝ) / (p : ℝ))) k
  have h1 : 1 - (k : ℝ) / (p : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ k := by
    simpa only [sub_eq_add_neg, mul_neg, mul_one_div] using hbern
  have h1pos : (0 : ℝ) < 1 - (k : ℝ) / (p : ℝ) := by
    rw [show 1 - (k : ℝ) / (p : ℝ) = ((p : ℝ) - (k : ℝ)) / (p : ℝ) by field_simp]
    exact div_pos hpk hppos
  have hinv : ((1 - (1 : ℝ) / (p : ℝ)) ^ k)⁻¹ ≤ (1 - (k : ℝ) / (p : ℝ))⁻¹ :=
    inv_anti₀ h1pos h1
  rw [← inv_pow] at hinv
  have hfrac : (1 - (k : ℝ) / (p : ℝ))⁻¹ - 1 = (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    have hpkne : (p : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt hpk
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hppos
    have h1ne : 1 - (k : ℝ) / (p : ℝ) ≠ 0 := ne_of_gt h1pos
    field_simp
    ring
  linarith

private lemma selberg_G_fiber_le {k H L d : ℕ} (hk : 1 ≤ k) (hHk : k < H)
    (hdH : ∀ p ∈ d.primeFactors, H ≤ p)
    (B : Finset ℕ) (hB : B = (Icc (1 : ℕ) (2 ^ L)).filter (fun n => ∀ p ∈ n.primeFactors, H ≤ p)) :
    ∑ v ∈ (univ : Finset (Fin k → B)).filter
      (fun v => (∏ p ∈ (∏ i : Fin k, (v i).1).primeFactors, p) = d),
      ∏ i : Fin k, (1 : ℝ) / ((v i).1 : ℝ) ≤
    ∏ p ∈ d.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
  classical
  let rad : (Fin k → B) → ℕ := fun v => ∏ p ∈ (∏ i : Fin k, (v i).1).primeFactors, p
  let F_d := (univ : Finset (Fin k → B)).filter (fun v => rad v = d)
  let P_d := d.primeFactors
  let zeroExp : Fin k → Fin (L + 1) := fun _ => ⟨0, by omega⟩
  let E_nz : Finset (Fin k → Fin (L + 1)) := univ.erase zeroExp
  let T_d : Finset (P_d → (Fin k → Fin (L + 1))) := Fintype.piFinset fun _ => E_nz
  have hBmem : ∀ b : B, 1 ≤ b.1 ∧ b.1 ≤ 2 ^ L := by
    intro b
    have hb : b.1 ∈ (Icc (1 : ℕ) (2 ^ L)).filter (fun n => ∀ p ∈ n.primeFactors, H ≤ p) := hB ▸ b.2
    exact (mem_Icc.mp (mem_filter.mp hb).1)
  have hfac_lt : ∀ (v : Fin k → B) (p : P_d) (i : Fin k), ((v i).1).factorization p.1 < L + 1 := by
    intro v p i
    have hv1 := (hBmem (v i)).1
    have hv2 := (hBmem (v i)).2
    have hpP : Nat.Prime p.1 := Nat.prime_of_mem_primeFactors p.2
    have hpow : 2 ^ (((v i).1).factorization p.1) ≤ 2 ^ L := by
      calc 2 ^ (((v i).1).factorization p.1)
          ≤ p.1 ^ (((v i).1).factorization p.1) := Nat.pow_le_pow_left hpP.two_le _
        _ ≤ (v i).1 := Nat.ordProj_le p.1 (by omega)
        _ ≤ 2 ^ L := hv2
    have hle : ((v i).1).factorization p.1 ≤ L :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    omega
  let psi : (Fin k → B) → (P_d → (Fin k → Fin (L + 1))) :=
    fun v p i => ⟨((v i).1).factorization p.1, hfac_lt v p i⟩
  have hpf_eq : ∀ v ∈ F_d, (∏ i : Fin k, (v i).1).primeFactors = P_d := by
    intro v hv
    have hrad : rad v = d := (mem_filter.mp hv).2
    dsimp only [P_d]
    rw [← hrad]
    exact (primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
  have hpsi_mem : ∀ v ∈ F_d, psi v ∈ T_d := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro p
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    intro heq
    have hp_mem : p.1 ∈ (∏ i : Fin k, (v i).1).primeFactors := by
      rw [hpf_eq v hv]; exact p.2
    have hpP : Nat.Prime p.1 := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p.1 ∣ ∏ i : Fin k, (v i).1 := Nat.dvd_of_mem_primeFactors hp_mem
    obtain ⟨i, _, hpi⟩ := hpP.prime.exists_mem_finset_dvd hpd
    have hvi0 : (v i).1 ≠ 0 := by have := (hBmem (v i)).1; omega
    have hnz : ((v i).1).factorization p.1 ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hpP, hpi, hvi0⟩
    have h0 : (psi v p i).1 = (zeroExp i).1 := congrArg (fun f => (f i).1) heq
    exact hnz h0
  have hvi_eq : ∀ v ∈ F_d, ∀ i : Fin k,
      ((v i).1 : ℝ) = ∏ p : P_d, ((p.1 : ℝ) ^ (psi v p i).1) := by
    intro v hv i
    have hvi0 : (v i).1 ≠ 0 := by have := (hBmem (v i)).1; omega
    have hsub : ((v i).1).primeFactors ⊆ P_d := by
      rw [← hpf_eq v hv]
      intro q hq
      have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ (v i).1 := Nat.dvd_of_mem_primeFactors hq
      have hprod0 : ∏ j : Fin k, (v j).1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
        have := (hBmem (v j)).1; omega
      exact Nat.mem_primeFactors.mpr ⟨hqP, hqd.trans (dvd_prod_of_mem _ (mem_univ i)), hprod0⟩
    have hnat : (v i).1 = ∏ p : P_d, p.1 ^ (psi v p i).1 := by
      dsimp only [psi]
      rw [Finset.prod_coe_sort P_d (fun p => p ^ ((v i).1).factorization p)]
      exact nat_eq_prod_primeFactors_of_subset hvi0 hsub
    exact_mod_cast hnat
  have hpsi_inj : Set.InjOn psi ↑F_d := by
    intro u hu v hv heq
    funext i
    apply Subtype.ext
    have huR := hvi_eq u hu i
    have hvR := hvi_eq v hv i
    rw [heq] at huR
    have hR : ((u i).1 : ℝ) = ((v i).1 : ℝ) := huR.trans hvR.symm
    exact_mod_cast hR
  have hterm : ∀ v ∈ F_d,
      ∏ i : Fin k, (1 : ℝ) / ((v i).1 : ℝ) =
        ∏ p : P_d, ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (psi v p i).1 := by
    intro v hv
    have h1 : ∏ i : Fin k, (1 : ℝ) / ((v i).1 : ℝ) =
        ∏ i : Fin k, ∏ p : P_d, ((1 : ℝ) / (p.1 : ℝ)) ^ (psi v p i).1 := by
      refine prod_congr rfl fun i _ => ?_
      rw [hvi_eq v hv i, one_div, ← prod_inv_distrib]
      refine prod_congr rfl fun p _ => ?_
      rw [one_div, inv_pow]
    rw [h1, Finset.prod_comm]
  have hsum_le : ∑ v ∈ F_d, ∏ i : Fin k, (1 : ℝ) / ((v i).1 : ℝ) ≤
      ∑ e ∈ T_d, ∏ p : P_d, ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p i).1 := by
    have hmap : ∑ v ∈ F_d, ∏ i : Fin k, (1 : ℝ) / ((v i).1 : ℝ) =
        ∑ e ∈ F_d.image psi, ∏ p : P_d, ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p i).1 := by
      rw [sum_image (fun u hu v hv h => hpsi_inj hu hv h)]
      exact sum_congr rfl hterm
    rw [hmap]
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hpsi_mem) fun e _ _ => ?_
    exact prod_nonneg fun p _ => prod_nonneg fun i _ => by positivity
  have hprod_sum : ∑ e ∈ T_d, ∏ p : P_d, ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p i).1 =
      ∏ p : P_d, ∑ a ∈ E_nz, ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (a i).1 := by
    symm
    exact Finset.prod_univ_sum (t := fun _ : P_d => E_nz)
      (f := fun p a => ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (a i).1)
  have hfactor : ∀ p : P_d,
      ∑ a ∈ E_nz, ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (a i).1 ≤
        (k : ℝ) / ((p.1 : ℝ) - (k : ℝ)) := by
    intro p
    have hsub1 : ∑ a ∈ E_nz, ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (a i).1 =
        (∑ a : Fin k → Fin (L + 1), ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (a i).1) - 1 := by
      have h0 : ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (zeroExp i).1 = 1 := by simp [zeroExp]
      have hadd := Finset.add_sum_erase (univ : Finset (Fin k → Fin (L + 1)))
        (fun a => ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (a i).1) (mem_univ zeroExp)
      rw [h0] at hadd
      dsimp only [E_nz]
      linarith
    rw [hsub1]
    have hpow : ∑ a : Fin k → Fin (L + 1), ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (a i).1 =
        (∑ e ∈ range (L + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ e) ^ k := by
      have hps := Fintype.prod_sum (fun (_ : Fin k) (e : Fin (L + 1)) => ((1 : ℝ) / (p.1 : ℝ)) ^ e.1)
      rw [← hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun e => ((1 : ℝ) / (p.1 : ℝ)) ^ e) (L + 1)
    rw [hpow]
    have hpH : H ≤ p.1 := hdH p.1 p.2
    have hpk : k < p.1 := lt_of_lt_of_le hHk hpH
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).two_le
    have hxlt : (1 : ℝ) / (p.1 : ℝ) < 1 := by
      have : (1 : ℝ) / (p.1 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hgeom : ∑ e ∈ range (L + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ e ≤ (1 - (1 : ℝ) / (p.1 : ℝ))⁻¹ :=
      geom_sum_le_inv (by positivity) hxlt (L + 1)
    have hpow_le : (∑ e ∈ range (L + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ e) ^ k ≤
        ((1 - (1 : ℝ) / (p.1 : ℝ))⁻¹) ^ k :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hgeom k
    linarith [bernoulli_inv_sub_one_le hk hpk]
  have hprod_le : ∏ p : P_d, ∑ a ∈ E_nz, ∏ i : Fin k, ((1 : ℝ) / (p.1 : ℝ)) ^ (a i).1 ≤
      ∏ p ∈ P_d, (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    rw [← Finset.prod_coe_sort P_d (fun p => (k : ℝ) / ((p : ℝ) - (k : ℝ)))]
    exact prod_le_prod (fun p _ => sum_nonneg fun a _ => prod_nonneg fun i _ => by positivity)
      (fun p _ => hfactor p)
  exact hsum_le.trans (hprod_sum.le.trans hprod_le)

private lemma selberg_G_lower (k H L : ℕ) (hk : 1 ≤ k) (hHk : k < H) :
    (∑ n ∈ (Icc (1 : ℕ) (2 ^ L)).filter (fun n => ∀ p ∈ n.primeFactors, H ≤ p),
      (1 : ℝ) / (n : ℝ)) ^ k ≤
    ∑ d ∈ (Icc (1 : ℕ) ((2 ^ L) ^ k)).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, H ≤ p),
      ∏ p ∈ d.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
  classical
  let B := (Icc (1 : ℕ) (2 ^ L)).filter (fun n => ∀ p ∈ n.primeFactors, H ≤ p)
  let D := (Icc (1 : ℕ) ((2 ^ L) ^ k)).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, H ≤ p)
  have hexpand : (∑ n ∈ B, (1 : ℝ) / (n : ℝ)) ^ k =
      ∑ v : Fin k → B, ∏ i : Fin k, (1 : ℝ) / ((v i).1 : ℝ) := by
    have hcoe : (∑ n ∈ B, (1 : ℝ) / (n : ℝ)) = ∑ n : B, (1 : ℝ) / (n.1 : ℝ) :=
      (Finset.sum_coe_sort B (fun n => (1 : ℝ) / (n : ℝ))).symm
    rw [hcoe]
    calc (∑ n : B, (1 : ℝ) / (n.1 : ℝ)) ^ k
        = ∏ _i : Fin k, ∑ n : B, (1 : ℝ) / (n.1 : ℝ) := by simp
      _ = ∑ v : Fin k → B, ∏ i : Fin k, (1 : ℝ) / ((v i).1 : ℝ) :=
          Fintype.prod_sum fun (_ : Fin k) (n : B) => (1 : ℝ) / (n.1 : ℝ)
  rw [hexpand]
  let rad : (Fin k → B) → ℕ := fun v => ∏ p ∈ (∏ i : Fin k, (v i).1).primeFactors, p
  have hrad_mem : ∀ v : Fin k → B, rad v ∈ D := by
    intro v
    let Nv := ∏ i : Fin k, (v i).1
    have hNv1 : 1 ≤ Nv := by
      change 1 ≤ ∏ i : Fin k, (v i).1
      calc 1 = ∏ _i : Fin k, (1 : ℕ) := by simp
        _ ≤ ∏ i : Fin k, (v i).1 := prod_le_prod' fun i _ => (mem_Icc.mp (mem_filter.mp (v i).2).1).1
    have hNv2 : Nv ≤ (2 ^ L) ^ k := by
      change ∏ i : Fin k, (v i).1 ≤ (2 ^ L) ^ k
      calc ∏ i : Fin k, (v i).1
          ≤ ∏ _i : Fin k, (2 ^ L) := prod_le_prod' fun i _ => (mem_Icc.mp (mem_filter.mp (v i).2).1).2
        _ = (2 ^ L) ^ k := by simp
    have hrad_dvd : rad v ∣ Nv :=
      prod_primes_dvd_of_forall (fun p hp => Nat.prime_of_mem_primeFactors hp)
        (fun p hp => Nat.dvd_of_mem_primeFactors hp)
    have hrad_pos : 1 ≤ rad v := by
      have : 0 < rad v := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).ne_zero)
      omega
    have hrad_le : rad v ≤ (2 ^ L) ^ k :=
      (Nat.le_of_dvd (by omega) hrad_dvd).trans hNv2
    have hrad_sq : Squarefree (rad v) :=
      squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
    have hrad_pf : (rad v).primeFactors = Nv.primeFactors :=
      primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, hrad_sq, fun p hp => ?_⟩
    rw [hrad_pf] at hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ ∏ i : Fin k, (v i).1 := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hpi⟩ := hpP.prime.exists_mem_finset_dvd hpd
    have hvi0 : (v i).1 ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp (v i).2).1).1; omega
    exact (mem_filter.mp (v i).2).2 p (Nat.mem_primeFactors.mpr ⟨hpP, hpi, hvi0⟩)
  rw [← Finset.sum_fiberwise_of_maps_to (g := rad) (t := D) (fun v _ => hrad_mem v)]
  refine sum_le_sum fun d hd => ?_
  exact selberg_G_fiber_le hk hHk (mem_filter.mp hd).2.2 B rfl

-- ============================================================
-- Part 2b: CRT residue count and interval bound
-- ============================================================

private def GoodMod (S : Finset ℕ) (d x : ℕ) : Prop :=
  ∀ p ∈ d.primeFactors, ∃ a ∈ S, p ∣ x + a

private instance (S : Finset ℕ) (d x : ℕ) : Decidable (GoodMod S d x) := by
  unfold GoodMod; infer_instance

private lemma goodMod_mod_iff (S : Finset ℕ) (d x : ℕ) :
    GoodMod S d x ↔ GoodMod S d (x % d) := by
  unfold GoodMod
  refine forall₂_congr fun p hp => exists_congr fun a => and_congr_right fun _ => ?_
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hmod : x ≡ x % d [MOD d] := (Nat.mod_modEq x d).symm
  have hmodp : x + a ≡ x % d + a [MOD p] := (hmod.of_dvd hpd).add_right a
  exact ⟨fun h => Nat.dvd_of_mod_eq_zero (by rw [← hmodp]; exact Nat.mod_eq_zero_of_dvd h),
         fun h => Nat.dvd_of_mod_eq_zero (by rw [hmodp]; exact Nat.mod_eq_zero_of_dvd h)⟩

private lemma card_goodMod_range_prime {S : Finset ℕ} {H p : ℕ}
    (hS : S ⊆ range H) (hpP : Nat.Prime p) (hpH : H ≤ p) :
    ((range p).filter (fun r => ∃ a ∈ S, p ∣ r + a)).card = S.card := by
  let f : ℕ → ℕ := fun a => (p - a) % p
  have hset : (range p).filter (fun r => ∃ a ∈ S, p ∣ r + a) = S.image f := by
    ext r
    simp only [mem_filter, mem_range, mem_image, f]
    constructor
    · rintro ⟨hrp, a, haS, hdvd⟩
      have haH : a < H := mem_range.mp (hS haS)
      have hap : a < p := lt_of_lt_of_le haH hpH
      refine ⟨a, haS, ?_⟩
      obtain ⟨c, hc⟩ := hdvd
      have hc_le : c ≤ 1 := by nlinarith
      interval_cases c
      · have hr0 : r = 0 := by omega
        have ha0 : a = 0 := by omega
        subst hr0; subst ha0; simp
      · have hr_eq : r = p - a := by omega
        have hpa_lt : p - a < p := by omega
        rw [Nat.mod_eq_of_lt hpa_lt, hr_eq]
    · rintro ⟨a, haS, rfl⟩
      have haH : a < H := mem_range.mp (hS haS)
      have hap : a < p := lt_of_lt_of_le haH hpH
      refine ⟨Nat.mod_lt _ hpP.pos, a, haS, ?_⟩
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hpa_lt : p - a < p := by omega
        rw [Nat.mod_eq_of_lt hpa_lt, show p - a + a = p by omega]
  rw [hset, card_image_of_injOn]
  intro a ha b hb heq
  have hap : a < p := lt_of_lt_of_le (mem_range.mp (hS ha)) hpH
  have hbp : b < p := lt_of_lt_of_le (mem_range.mp (hS hb)) hpH
  dsimp only [f] at heq
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · exact hb0.symm
    · have : (p - 0) % p = 0 := by simp
      rw [this, Nat.mod_eq_of_lt (by omega : p - b < p)] at heq
      omega
  · by_cases hb0 : b = 0
    · subst hb0
      have : (p - 0) % p = 0 := by simp
      rw [this, Nat.mod_eq_of_lt (by omega : p - a < p)] at heq
      omega
    · rw [Nat.mod_eq_of_lt (by omega : p - a < p), Nat.mod_eq_of_lt (by omega : p - b < p)] at heq
      omega

private lemma card_goodMod_range {S : Finset ℕ} {H d : ℕ}
    (hS : S ⊆ range H) (hd1 : 1 ≤ d) (hsq : Squarefree d)
    (hdH : ∀ p ∈ d.primeFactors, H ≤ p) :
    ((range d).filter (GoodMod S d)).card = S.card ^ d.primeFactors.card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      have : (range 1).filter (GoodMod S 1) = {0} := by
        ext x; simp [GoodMod]
      rw [this]; simp
    · obtain ⟨p, hpP, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      obtain ⟨m, rfl⟩ := hpd
      have hm1 : 1 ≤ m := by
        by_contra! h0; interval_cases m; simp at hd1
      have hcop : Nat.Coprime p m := (Nat.squarefree_mul_iff.mp hsq).1
      have hsq_m : Squarefree m := (Nat.squarefree_mul_iff.mp hsq).2.2
      have hm_lt : m < p * m := by
        have := hpP.two_le; nlinarith
      have hpf_eq : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hpP.ne_zero (by omega : m ≠ 0), hpP.primeFactors]
        ext q; simp
      have hp_not_m : p ∉ m.primeFactors := by
        intro hmem
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
        have : p ∣ Nat.gcd p m := Nat.dvd_gcd dvd_rfl hpm
        rw [hcop.gcd_eq_one] at this
        exact hpP.ne_one (Nat.isUnit_iff.mp (isUnit_of_dvd_one this))
      have hpH : H ≤ p := hdH p (by rw [hpf_eq]; exact mem_insert_self p _)
      have hmH : ∀ q ∈ m.primeFactors, H ≤ q :=
        fun q hq => hdH q (by rw [hpf_eq]; exact mem_insert_of_mem hq)
      let phi : ℕ → ℕ × ℕ := fun x => (x % p, x % m)
      have hphi_inj : Set.InjOn phi ↑(range (p * m)) := by
        intro x hx y hy heq
        have hxlt : x < p * m := mem_range.mp hx
        have hylt : y < p * m := mem_range.mp hy
        have h1 : x ≡ y [MOD p] := congrArg Prod.fst heq
        have h2 : x ≡ y [MOD m] := congrArg Prod.snd heq
        have hpm : x ≡ y [MOD p * m] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        change x % (p * m) = y % (p * m) at hpm
        rwa [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hpm
      have hphi_img : (range (p * m)).image phi = range p ×ˢ range m := by
        apply eq_of_subset_of_card_le
        · intro uv huv
          obtain ⟨x, _, rfl⟩ := mem_image.mp huv
          exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpP.pos),
            mem_range.mpr (Nat.mod_lt _ (by omega))⟩
        · rw [card_image_of_injOn hphi_inj, card_product, card_range, card_range, card_range]
      have hiff : ∀ x, GoodMod S (p * m) x ↔
          (∃ a ∈ S, p ∣ x % p + a) ∧ GoodMod S m (x % m) := by
        intro x
        unfold GoodMod
        rw [hpf_eq, forall_mem_insert]
        constructor
        · rintro ⟨hp_ex, hm_all⟩
          refine ⟨?_, ?_⟩
          · obtain ⟨a, haS, hdvd⟩ := hp_ex
            refine ⟨a, haS, ?_⟩
            have hmod : x + a ≡ x % p + a [MOD p] := (Nat.mod_modEq x p).symm.add_right a
            exact Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hdvd)
          · exact (goodMod_mod_iff S m x).mp hm_all
        · rintro ⟨hp_ex, hm_all⟩
          refine ⟨?_, (goodMod_mod_iff S m x).mpr hm_all⟩
          obtain ⟨a, haS, hdvd⟩ := hp_ex
          refine ⟨a, haS, ?_⟩
          have hmod : x + a ≡ x % p + a [MOD p] := (Nat.mod_modEq x p).symm.add_right a
          exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; exact Nat.mod_eq_zero_of_dvd hdvd)
      have hfilt_img : ((range (p * m)).filter (GoodMod S (p * m))).image phi =
          ((range p).filter (fun r => ∃ a ∈ S, p ∣ r + a)) ×ˢ ((range m).filter (GoodMod S m)) := by
        ext ⟨r, s⟩
        simp only [mem_image, mem_filter, mem_product]
        constructor
        · rintro ⟨x, ⟨hx, hgx⟩, hpx⟩
          have h1 : x % p = r := congrArg Prod.fst hpx
          have h2 : x % m = s := congrArg Prod.snd hpx
          rw [hiff, h1, h2] at hgx
          exact ⟨⟨mem_range.mpr (h1 ▸ Nat.mod_lt _ hpP.pos), hgx.1⟩,
                 ⟨mem_range.mpr (h2 ▸ Nat.mod_lt _ (by omega)), hgx.2⟩⟩
        · rintro ⟨⟨hr, hgr⟩, ⟨hs, hgs⟩⟩
          have hmem : (r, s) ∈ (range (p * m)).image phi := by
            rw [hphi_img]; exact mem_product.mpr ⟨hr, hs⟩
          obtain ⟨x, hx, hpx⟩ := mem_image.mp hmem
          have h1 : x % p = r := congrArg Prod.fst hpx
          have h2 : x % m = s := congrArg Prod.snd hpx
          refine ⟨x, ⟨hx, (hiff x).mpr ?_⟩, hpx⟩
          rw [h1, h2]; exact ⟨hgr, hgs⟩
      have hcard_eq : ((range (p * m)).filter (GoodMod S (p * m))).card =
          ((range p).filter (fun r => ∃ a ∈ S, p ∣ r + a)).card *
            ((range m).filter (GoodMod S m)).card := by
        have hinj' : Set.InjOn phi ↑((range (p * m)).filter (GoodMod S (p * m))) :=
          hphi_inj.mono (Finset.coe_subset.mpr (filter_subset _ _))
        rw [← card_image_of_injOn hinj', hfilt_img, card_product]
      rw [hcard_eq, card_goodMod_range_prime hS hpP hpH, ih m hm_lt hm1 hsq_m hmH,
          hpf_eq, card_insert_of_notMem hp_not_m, pow_succ']

private lemma card_goodMod_Ico_block (S : Finset ℕ) (d a0 : ℕ) (hd1 : 1 ≤ d) :
    ((Ico a0 (a0 + d)).filter (GoodMod S d)).card = ((range d).filter (GoodMod S d)).card := by
  let f : ℕ → ℕ := fun x => x % d
  have hfinj : Set.InjOn f ↑(Ico a0 (a0 + d)) := by
    intro x hx y hy heq
    have hxI := mem_Ico.mp hx
    have hyI := mem_Ico.mp hy
    dsimp only [f] at heq
    have hxq : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
    have hyq : y = d * (y / d) + y % d := (Nat.div_add_mod y d).symm
    have hqeq : x / d = y / d := by nlinarith
    rw [hxq, hyq, hqeq, heq]
  have hfimg : (Ico a0 (a0 + d)).image f = range d := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨x, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ (by omega))
    · rw [card_image_of_injOn hfinj, Nat.card_Ico, card_range]; omega
  have hfilt : ((Ico a0 (a0 + d)).filter (GoodMod S d)).image f = (range d).filter (GoodMod S d) := by
    ext r
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hgx⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), (goodMod_mod_iff S d x).mp hgx⟩
    · rintro ⟨hr, hgr⟩
      have hmem : r ∈ (Ico a0 (a0 + d)).image f := hfimg ▸ hr
      obtain ⟨x, hx, hfx⟩ := mem_image.mp hmem
      refine ⟨x, ⟨hx, (goodMod_mod_iff S d x).mpr ?_⟩, hfx⟩
      dsimp only [f] at hfx
      rw [hfx]
      exact hgr
  have hinj' : Set.InjOn f ↑((Ico a0 (a0 + d)).filter (GoodMod S d)) :=
    hfinj.mono (Finset.coe_subset.mpr (filter_subset _ _))
  rw [← card_image_of_injOn hinj', hfilt]

private lemma card_goodMod_Ico_mul (S : Finset ℕ) (d N t : ℕ) (hd1 : 1 ≤ d) :
    ((Ico N (N + t * d)).filter (GoodMod S d)).card = t * ((range d).filter (GoodMod S d)).card := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hdisj : Disjoint (Ico N (N + m * d)) (Ico (N + m * d) (N + (m + 1) * d)) := by
      rw [disjoint_left]; intro x hx1 hx2
      have := (mem_Ico.mp hx1).2; have := (mem_Ico.mp hx2).1; omega
    have hunion : Ico N (N + (m + 1) * d) = Ico N (N + m * d) ∪ Ico (N + m * d) (N + (m + 1) * d) := by
      ext x; simp only [mem_Ico, mem_union]
      have : N + m * d ≤ N + (m + 1) * d := by nlinarith
      omega
    rw [hunion, filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
        ih, show N + (m + 1) * d = (N + m * d) + d by ring, card_goodMod_Ico_block S d (N + m * d) hd1]
    ring

private lemma crt_card_bound (S : Finset ℕ) (H N d : ℕ)
    (hS : S ⊆ range H) (hd1 : 1 ≤ d) (hdsq : Squarefree d)
    (hdH : ∀ p ∈ d.primeFactors, H ≤ p) :
    |(((Ico N (2 * N)).filter (GoodMod S d)).card : ℝ) -
      (N : ℝ) * (S.card : ℝ) ^ d.primeFactors.card / (d : ℝ)| ≤
      (S.card : ℝ) ^ d.primeFactors.card := by
  let q := N / d
  let C := ((range d).filter (GoodMod S d)).card
  have hC : C = S.card ^ d.primeFactors.card := card_goodMod_range hS hd1 hdsq hdH
  have hqd1 : q * d ≤ N := Nat.div_mul_le_self N d
  have hqd2 : N < (q + 1) * d := by
    dsimp only [q]
    have hdm := Nat.div_add_mod N d
    have hml := Nat.mod_lt N (by omega : 0 < d)
    nlinarith
  have hsub1 : Ico N (N + q * d) ⊆ Ico N (2 * N) := by
    intro x hx; simp only [mem_Ico] at hx ⊢; omega
  have hsub2 : Ico N (2 * N) ⊆ Ico N (N + (q + 1) * d) := by
    intro x hx; simp only [mem_Ico] at hx ⊢; omega
  have hlo_nat : q * C ≤ ((Ico N (2 * N)).filter (GoodMod S d)).card := by
    rw [← card_goodMod_Ico_mul S d N q hd1]
    exact card_le_card (filter_subset_filter _ hsub1)
  have hhi_nat : ((Ico N (2 * N)).filter (GoodMod S d)).card ≤ (q + 1) * C := by
    rw [← card_goodMod_Ico_mul S d N (q + 1) hd1]
    exact card_le_card (filter_subset_filter _ hsub2)
  have hlo : (q : ℝ) * (C : ℝ) ≤ (((Ico N (2 * N)).filter (GoodMod S d)).card : ℝ) := by
    exact_mod_cast hlo_nat
  have hhi : (((Ico N (2 * N)).filter (GoodMod S d)).card : ℝ) ≤ ((q : ℝ) + 1) * (C : ℝ) := by
    exact_mod_cast hhi_nat
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hqR1 : (q : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdpos]; exact_mod_cast hqd1
  have hqR2 : (N : ℝ) / (d : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hdpos]; exact_mod_cast le_of_lt hqd2
  have hCnn : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hNlo : (q : ℝ) * (C : ℝ) ≤ (N : ℝ) * (C : ℝ) / (d : ℝ) := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hqR1 hCnn
  have hNhi : (N : ℝ) * (C : ℝ) / (d : ℝ) ≤ ((q : ℝ) + 1) * (C : ℝ) := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hqR2 hCnn
  have hCR : (C : ℝ) = (S.card : ℝ) ^ d.primeFactors.card := by exact_mod_cast hC
  rw [← hCR, abs_le]
  constructor <;> linarith

-- ============================================================
-- Part 3: Selberg upper-bound sieve and main theorem
-- ============================================================

private lemma divisors_eq_image_powerset {d : ℕ} (hd1 : 1 ≤ d) (hsq : Squarefree d) :
    d.divisors = d.primeFactors.powerset.image (fun T => ∏ p ∈ T, p) := by
  classical
  ext e
  simp only [Nat.mem_divisors, mem_image, mem_powerset]
  constructor
  · rintro ⟨hed, hd0⟩
    have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hed (by omega)
    have hesq : Squarefree e := hsq.squarefree_of_dvd hed
    refine ⟨e.primeFactors, Nat.primeFactors_mono hed hd0, prod_primeFactors_of_squarefree he1 hesq⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, by omega⟩
    calc ∏ p ∈ T, p
        ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset T d.primeFactors id hT
      _ = d := prod_primeFactors_of_squarefree hd1 hsq

private lemma sum_divisors_prod_primeFactors {d : ℕ} (hd1 : 1 ≤ d) (hsq : Squarefree d)
    (u : ℕ → ℝ) :
    ∑ e ∈ d.divisors, (∏ p ∈ e.primeFactors, u p) = ∏ p ∈ d.primeFactors, (1 + u p) := by
  classical
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) ↑(d.primeFactors.powerset) := by
    intro T1 hT1 T2 hT2 heq
    have hP1 : ∀ p ∈ T1, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hT1 hp)
    have hP2 : ∀ p ∈ T2, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hT2 hp)
    have hpf := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_primes hP1, primeFactors_prod_primes hP2] at hpf
  rw [divisors_eq_image_powerset hd1 hsq, sum_image (fun T1 hT1 T2 hT2 h => hinj hT1 hT2 h)]
  have hcongr : ∑ T ∈ d.primeFactors.powerset, ∏ p ∈ (∏ q ∈ T, q).primeFactors, u p =
      ∑ T ∈ d.primeFactors.powerset, ∏ p ∈ T, u p := by
    refine sum_congr rfl fun T hT => ?_
    have hPT : ∀ p ∈ T, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hT hp)
    rw [primeFactors_prod_primes hPT]
  rw [hcongr]
  symm
  simpa only [prod_const_one, mul_one, add_comm] using
    (Finset.prod_add u (fun _ => (1 : ℝ)) d.primeFactors)

private lemma sum_divisors_mu_eq {d : ℕ} (hd1 : 1 ≤ d) (hsq : Squarefree d) :
    ∑ e ∈ d.divisors, (-1 : ℝ) ^ e.primeFactors.card = if d = 1 then 1 else 0 := by
  have h1 : ∀ e : ℕ, (-1 : ℝ) ^ e.primeFactors.card = ∏ _p ∈ e.primeFactors, (-1 : ℝ) := by
    intro e; simp
  simp_rw [h1]
  rw [sum_divisors_prod_primeFactors hd1 hsq (fun _ => (-1 : ℝ))]
  by_cases hd : d = 1
  · subst hd; simp
  · rw [if_neg hd]
    obtain ⟨p, hpP, hpd⟩ := Nat.exists_prime_and_dvd hd
    have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpd, by omega⟩
    exact Finset.prod_eq_zero hmem (by ring)

private lemma primeFactors_lcm_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, mem_union, ne_eq]
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  constructor
  · rintro ⟨hpP, hpl, _⟩
    have hmul : p ∣ a * b := hpl.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    rcases hpP.dvd_mul.mp hmul with hpa | hpb
    · left; exact ⟨hpP, hpa, ha⟩
    · right; exact ⟨hpP, hpb, hb⟩
  · rintro (⟨hpP, hpa, _⟩ | ⟨hpP, hpb, _⟩)
    · exact ⟨hpP, hpa.trans (Nat.dvd_lcm_left a b), hlcm0⟩
    · exact ⟨hpP, hpb.trans (Nat.dvd_lcm_right a b), hlcm0⟩

private lemma primeFactors_gcd_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, mem_inter, ne_eq]
  have hgcd0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  constructor
  · rintro ⟨hpP, hpg, _⟩
    exact ⟨⟨hpP, hpg.trans (Nat.gcd_dvd_left a b), ha⟩,
           ⟨hpP, hpg.trans (Nat.gcd_dvd_right a b), hb⟩⟩
  · rintro ⟨⟨hpP, hpa, _⟩, ⟨_, hpb, _⟩⟩
    exact ⟨hpP, Nat.dvd_gcd hpa hpb, hgcd0⟩

private lemma squarefree_lcm_of_squarefree {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hsa : Squarefree a) (hsb : Squarefree b) : Squarefree (Nat.lcm a b) := by
  have hlcm_eq : Nat.lcm a b = ∏ p ∈ a.primeFactors ∪ b.primeFactors, p := by
    have h1 : Nat.lcm a b ∣ ∏ p ∈ a.primeFactors ∪ b.primeFactors, p := by
      refine Nat.lcm_dvd ?_ ?_
      · conv_lhs => rw [← prod_primeFactors_of_squarefree ha1 hsa]
        exact Finset.prod_dvd_prod_of_subset _ _ id subset_union_left
      · conv_lhs => rw [← prod_primeFactors_of_squarefree hb1 hsb]
        exact Finset.prod_dvd_prod_of_subset _ _ id subset_union_right
    have h2 : (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) ∣ Nat.lcm a b := by
      refine prod_primes_dvd_of_forall (fun p hp => ?_) (fun p hp => ?_)
      · rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
      · rcases mem_union.mp hp with h | h
        · exact (Nat.dvd_of_mem_primeFactors h).trans (Nat.dvd_lcm_left a b)
        · exact (Nat.dvd_of_mem_primeFactors h).trans (Nat.dvd_lcm_right a b)
    exact Nat.dvd_antisymm h1 h2
  rw [hlcm_eq]
  refine squarefree_prod_primes fun p hp => ?_
  rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h

private lemma selberg_sieve_upper (k H N z : ℕ) (S : Finset ℕ)
    (hk : 1 ≤ k) (hHk : k < H) (hz1 : 1 ≤ z) (hzN : z < N)
    (hS : S ⊆ range H) (hSk : S.card = k) :
    (((Ico N (2 * N)).filter (fun x => ∀ a ∈ S, Nat.Prime (x + a))).card : ℝ) ≤
      (N : ℝ) / (∑ d ∈ (Icc (1 : ℕ) z).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, H ≤ p),
        ∏ p ∈ d.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ))) + (z : ℝ) ^ 4 := by
  classical
  let D := (Icc (1 : ℕ) z).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, H ≤ p)
  have h1D : 1 ∈ D := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hz1⟩, squarefree_one, by simp⟩
  have hD_dvd : ∀ {d e : ℕ}, d ∈ D → e ∣ d → e ∈ D := by
    intro d e hd hed
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hdz : d ≤ z := (mem_Icc.mp (mem_filter.mp hd).1).2
    have hdsq : Squarefree d := (mem_filter.mp hd).2.1
    have hdH : ∀ p ∈ d.primeFactors, H ≤ p := (mem_filter.mp hd).2.2
    have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hed (by omega)
    have hez : e ≤ z := (Nat.le_of_dvd (by omega) hed).trans hdz
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨he1, hez⟩, hdsq.squarefree_of_dvd hed, fun p hp => ?_⟩
    exact hdH p (Nat.primeFactors_mono hed (by omega) hp)
  let mu : ℕ → ℝ := fun d => (-1 : ℝ) ^ d.primeFactors.card
  let h : ℕ → ℝ := fun d => (k : ℝ) ^ d.primeFactors.card / (d : ℝ)
  let f : ℕ → ℝ := fun d => (d : ℝ) / (k : ℝ) ^ d.primeFactors.card
  let g : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ))
  let F : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, ((p : ℝ) - (k : ℝ)) / (k : ℝ)
  let G : ℝ := ∑ d ∈ D, g d
  have hg_pos : ∀ d ∈ D, 0 < g d := by
    intro d hd
    refine prod_pos fun p hp => ?_
    have hpH : H ≤ p := (mem_filter.mp hd).2.2 p hp
    have hpk : (k : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le hHk hpH)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact div_pos hkpos (by linarith)
  have hG_pos : 0 < G := by
    have h1g : g 1 = 1 := by simp [g]
    have hle : g 1 ≤ G := single_le_sum (fun d hd => le_of_lt (hg_pos d hd)) h1D
    linarith
  have hF_mul_g : ∀ d ∈ D, F d * g d = 1 := by
    intro d hd
    dsimp only [F, g]
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have hpH : H ≤ p := (mem_filter.mp hd).2.2 p hp
    have hpk : (k : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le hHk hpH)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hpkne : (p : ℝ) - (k : ℝ) ≠ 0 := by linarith
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    field_simp
  have hf_mul_h : ∀ d ∈ D, f d * h d = 1 := by
    intro d hd
    dsimp only [f, h]
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hkne : (k : ℝ) ^ d.primeFactors.card ≠ 0 := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      positivity
    field_simp
  have hsum_F : ∀ d ∈ D, ∑ e ∈ d.divisors, F e = f d := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hdsq : Squarefree d := (mem_filter.mp hd).2.1
    rw [sum_divisors_prod_primeFactors hd1 hdsq (fun p => ((p : ℝ) - (k : ℝ)) / (k : ℝ))]
    have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hd1 hdsq]
    have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    dsimp only [f]
    rw [hprod_d, show (k : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (k : ℝ) by simp,
        ← prod_div_distrib]
    refine prod_congr rfl fun p _ => ?_
    field_simp; ring
  have hsum_g : ∀ d ∈ D, ∑ e ∈ d.divisors, g e = f d * g d := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hdsq : Squarefree d := (mem_filter.mp hd).2.1
    rw [sum_divisors_prod_primeFactors hd1 hdsq (fun p => (k : ℝ) / ((p : ℝ) - (k : ℝ)))]
    have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hd1 hdsq]
    dsimp only [f, g]
    rw [hprod_d, show (k : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (k : ℝ) by simp,
        ← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hpH : H ≤ p := (mem_filter.mp hd).2.2 p hp
    have hpk : (k : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le hHk hpH)
    have hpkne : (p : ℝ) - (k : ℝ) ≠ 0 := by linarith
    have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp; ring
  have hcop_mu : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → mu (a * b) = mu a * mu b := by
    intro a b ha hb hcop
    dsimp only [mu]
    rw [Nat.primeFactors_mul (by omega) (by omega),
        card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]
  have hcop_g : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b ha hb hcop
    dsimp only [g]
    rw [Nat.primeFactors_mul (by omega) (by omega),
        prod_union hcop.disjoint_primeFactors]
  let y : ℕ → ℝ := fun e => mu e * g e / G
  let lam : ℕ → ℝ := fun d => f d * ∑ e ∈ D.filter (d ∣ ·), mu (e / d) * y e
  have hlam1 : lam 1 = 1 := by
    dsimp only [lam, y, f]
    have hfilt : D.filter (1 ∣ ·) = D := by
      ext e; simp
    rw [hfilt]
    have hmu_sq : ∀ e, mu e * (mu e * g e / G) = g e / G := by
      intro e
      have hsq1 : mu e * mu e = 1 := by
        dsimp only [mu]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc mu e * (mu e * g e / G) = (mu e * mu e) * g e / G := by ring
        _ = g e / G := by rw [hsq1, one_mul]
    simp only [Nat.div_one, Nat.primeFactors_one, card_empty, pow_zero, Nat.cast_one, div_one, one_mul]
    simp_rw [hmu_sq]
    rw [← sum_div]
    exact div_self (ne_of_gt hG_pos)
  have hmobius_inv : ∀ e ∈ D, ∑ d ∈ D.filter (e ∣ ·), lam d * h d = y e := by
    intro e he
    have hterm : ∀ d ∈ D.filter (e ∣ ·),
        lam d * h d = ∑ t ∈ D.filter (d ∣ ·), mu (t / d) * y t := by
      intro d hd
      have hdD : d ∈ D := (mem_filter.mp hd).1
      dsimp only [lam]
      rw [mul_right_comm, hf_mul_h d hdD, one_mul]
    rw [sum_congr rfl hterm]
    -- Swap double sum over d in D (e | d) and t in D (d | t)
    have hswap : ∑ d ∈ D.filter (e ∣ ·), ∑ t ∈ D.filter (d ∣ ·), mu (t / d) * y t =
        ∑ t ∈ D.filter (e ∣ ·), y t * ∑ d ∈ (D.filter (e ∣ ·)).filter (· ∣ t), mu (t / d) := by
      have h1 : ∀ d ∈ D.filter (e ∣ ·),
          ∑ t ∈ D.filter (d ∣ ·), mu (t / d) * y t =
            ∑ t ∈ D.filter (e ∣ ·), if d ∣ t then mu (t / d) * y t else 0 := by
        intro d hd
        rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext t
        simp only [mem_filter]
        have hed : e ∣ d := (mem_filter.mp hd).2
        constructor
        · rintro ⟨htD, hdt⟩; exact ⟨⟨htD, hed.trans hdt⟩, hdt⟩
        · rintro ⟨⟨htD, _⟩, hdt⟩; exact ⟨htD, hdt⟩
      rw [sum_congr rfl h1, Finset.sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, mul_sum]
      refine sum_congr rfl fun d _ => by ring
    rw [hswap]
    have hinner : ∀ t ∈ D.filter (e ∣ ·),
        y t * ∑ d ∈ (D.filter (e ∣ ·)).filter (· ∣ t), mu (t / d) =
          if t = e then y e else 0 := by
      intro t ht
      have htD : t ∈ D := (mem_filter.mp ht).1
      have het : e ∣ t := (mem_filter.mp ht).2
      have ht1 : 1 ≤ t := (mem_Icc.mp (mem_filter.mp htD).1).1
      have he1 : 1 ≤ e := (mem_Icc.mp (mem_filter.mp he).1).1
      have htsq : Squarefree t := (mem_filter.mp htD).2.1
      let q := t / e
      have hqt : e * q = t := Nat.mul_div_cancel' het
      have hq1 : 1 ≤ q := by
        by_contra! h0; interval_cases q; simp at hqt; omega
      have hqsq : Squarefree q := htsq.squarefree_of_dvd ⟨e, by linarith⟩
      -- Bijection d -> t / d from (D.filter (e | .) | . | t) onto q.divisors
      have hbij : ∑ d ∈ (D.filter (e ∣ ·)).filter (· ∣ t), mu (t / d) =
          ∑ v ∈ q.divisors, mu v := by
        refine sum_nbij (fun d => t / d) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro d hd
          have hed : e ∣ d := (mem_filter.mp (mem_filter.mp hd).1).2
          have hdt : d ∣ t := (mem_filter.mp hd).2
          rw [Nat.mem_divisors]
          refine ⟨?_, by omega⟩
          obtain ⟨r, hr⟩ := hed
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdt (by omega)
          have hmul : e * (r * (t / d)) = e * q := by
            calc e * (r * (t / d)) = (e * r) * (t / d) := by ring
              _ = d * (t / d) := by rw [← hr]
              _ = t := Nat.mul_div_cancel' hdt
              _ = e * q := hqt.symm
          exact ⟨r, (Nat.mul_left_cancel (by omega : 0 < e) hmul).symm.trans (mul_comm _ _)⟩
        · intro d1 hd1 d2 hd2 heq
          dsimp only at heq
          have hd1t : d1 ∣ t := (mem_filter.mp hd1).2
          have hd2t : d2 ∣ t := (mem_filter.mp hd2).2
          have h1 := Nat.mul_div_cancel' hd1t
          have h2 := Nat.mul_div_cancel' hd2t
          have hq0 : 0 < t / d1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd1t)
            (Nat.pos_of_dvd_of_pos hd1t (by omega))
          have : d1 * (t / d1) = d2 * (t / d1) := by rw [h1, heq, h2]
          exact Nat.mul_right_cancel hq0 this
        · intro v hv
          rw [mem_coe, Nat.mem_divisors] at hv
          obtain ⟨u, hu⟩ := hv.1
          have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hv.1 (by omega)
          have hu1 : 1 ≤ u := by
            by_contra! h0; interval_cases u; simp at hu; omega
          refine ⟨e * u, ?_, ?_⟩
          · rw [mem_coe, mem_filter, mem_filter]
            have heut : e * u ∣ t := ⟨v, by calc t = e * q := hqt.symm
              _ = e * (v * u) := by rw [hu]
              _ = (e * u) * v := by ring⟩
            exact ⟨⟨hD_dvd htD heut, dvd_mul_right e u⟩, heut⟩
          · dsimp only
            have : t = (e * u) * v := by calc t = e * q := hqt.symm
              _ = e * (v * u) := by rw [hu]
              _ = (e * u) * v := by ring
            rw [this, Nat.mul_div_cancel_left v (by nlinarith : 0 < e * u)]
      rw [hbij]
      have hmu_sum := sum_divisors_mu_eq hq1 hqsq
      change ∑ v ∈ q.divisors, mu v = if q = 1 then 1 else 0 at hmu_sum
      rw [hmu_sum]
      have hq_iff : q = 1 ↔ t = e := by
        constructor
        · intro hqeq; rw [← hqt, hqeq, mul_one]
        · intro hteq; subst hteq; dsimp only [q]; exact Nat.div_self (by omega)
      by_cases hteq : t = e
      · subst hteq
        rw [if_pos (hq_iff.mpr rfl), if_pos rfl, mul_one]
      · rw [if_neg (mt hq_iff.mp hteq), if_neg hteq, mul_zero]
    rw [sum_congr rfl hinner]
    simp only [sum_ite_eq', mem_filter, he, dvd_rfl, and_self, ite_true]
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hdsq : Squarefree d := (mem_filter.mp hd).2.1
    let R_d := (D.filter (d ∣ ·)).image (· / d)
    have hlam_eq : lam d = (mu d / G) * ((f d * g d) * ∑ r ∈ R_d, g r) := by
      dsimp only [lam, y]
      have hinj_div : Set.InjOn (· / d) ↑(D.filter (d ∣ ·)) := by
        intro e1 he1 e2 he2 heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (mem_filter.mp he1).2
        have h2 := Nat.mul_div_cancel' (mem_filter.mp he2).2
        rw [← h1, ← h2, heq]
      have hsum_r : ∑ r ∈ R_d, g r = ∑ e ∈ D.filter (d ∣ ·), g (e / d) :=
        sum_image (fun e1 he1 e2 he2 h => hinj_div he1 he2 h)
      rw [hsum_r, mul_sum, mul_sum]
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      have heD : e ∈ D := (mem_filter.mp he).1
      have hde : d ∣ e := (mem_filter.mp he).2
      have he1 : 1 ≤ e := (mem_Icc.mp (mem_filter.mp heD).1).1
      have hesq : Squarefree e := (mem_filter.mp heD).2.1
      let r := e / d
      have hdr : d * r = e := Nat.mul_div_cancel' hde
      have hr1 : 1 ≤ r := by
        by_contra! h0; interval_cases r; simp at hdr; omega
      have hcop : Nat.Coprime d r := (Nat.squarefree_mul_iff.mp (hdr.symm ▸ hesq)).1
      have hmu_e : mu e = mu d * mu r := by rw [← hdr]; exact hcop_mu hd1 hr1 hcop
      have hg_e : g e = g d * g r := by rw [← hdr]; exact hcop_g hd1 hr1 hcop
      have hmur_sq : mu r * mu r = 1 := by
        dsimp only [mu]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      change f d * (mu r * (mu e * g e / G)) = mu d / G * (f d * g d * g r)
      rw [hmu_e, hg_e]
      calc f d * (mu r * (mu d * mu r * (g d * g r) / G))
          = (mu r * mu r) * (mu d / G * (f d * g d * g r)) := by ring
        _ = mu d / G * (f d * g d * g r) := by rw [hmur_sq, one_mul]
    rw [hlam_eq, ← hsum_g d hd, sum_mul_sum, ← sum_product']
    have hmul_sub : (d.divisors ×ˢ R_d).image (fun p => p.1 * p.2) ⊆ D := by
      intro u hu
      obtain ⟨⟨s, r⟩, hsr, rfl⟩ := mem_image.mp hu
      rw [mem_product, Nat.mem_divisors] at hsr
      obtain ⟨e, he, rfl⟩ := mem_image.mp hsr.2
      have heD : e ∈ D := (mem_filter.mp he).1
      have hde : d ∣ e := (mem_filter.mp he).2
      have hs_dvd : s * (e / d) ∣ e := by
        obtain ⟨c, hc⟩ := hsr.1.1
        refine ⟨c, ?_⟩
        calc e = d * (e / d) := (Nat.mul_div_cancel' hde).symm
          _ = (s * c) * (e / d) := by rw [hc]
          _ = s * (e / d) * c := by ring
      exact hD_dvd heD hs_dvd
    have hmul_inj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(d.divisors ×ˢ R_d) := by
      intro ⟨s1, r1⟩ h1 ⟨s2, r2⟩ h2 heq
      rw [mem_coe, mem_product, Nat.mem_divisors] at h1 h2
      obtain ⟨e1, he1, rfl⟩ := mem_image.mp h1.2
      obtain ⟨e2, he2, rfl⟩ := mem_image.mp h2.2
      have hcop1 : Nat.Coprime d (e1 / d) := by
        have hsq1 : Squarefree e1 := (mem_filter.mp (mem_filter.mp he1).1).2.1
        rw [← Nat.mul_div_cancel' (mem_filter.mp he1).2] at hsq1
        exact (Nat.squarefree_mul_iff.mp hsq1).1
      have hcop2 : Nat.Coprime d (e2 / d) := by
        have hsq2 : Squarefree e2 := (mem_filter.mp (mem_filter.mp he2).1).2.1
        rw [← Nat.mul_div_cancel' (mem_filter.mp he2).2] at hsq2
        exact (Nat.squarefree_mul_iff.mp hsq2).1
      have hgcd1 : Nat.gcd (s1 * (e1 / d)) d = s1 := by
        have hcs : Nat.Coprime (e1 / d) d := hcop1.symm
        rw [mul_comm, hcs.gcd_mul_left_cancel s1, Nat.gcd_eq_left h1.1.1]
      have hgcd2 : Nat.gcd (s2 * (e2 / d)) d = s2 := by
        have hcs : Nat.Coprime (e2 / d) d := hcop2.symm
        rw [mul_comm, hcs.gcd_mul_left_cancel s2, Nat.gcd_eq_left h2.1.1]
      have hs_eq : s1 = s2 := by
        dsimp only at heq
        rw [← hgcd1, heq, hgcd2]
      have hs1_pos : 0 < s1 := Nat.pos_of_dvd_of_pos h1.1.1 (by omega)
      have hr_eq : e1 / d = e2 / d := by
        dsimp only at heq
        exact Nat.mul_left_cancel hs1_pos (hs_eq ▸ heq)
      exact Prod.ext hs_eq hr_eq
    have hprod_le : ∑ sr ∈ d.divisors ×ˢ R_d, g sr.1 * g sr.2 ≤ G := by
      have hmap : ∑ sr ∈ d.divisors ×ˢ R_d, g sr.1 * g sr.2 =
          ∑ u ∈ (d.divisors ×ˢ R_d).image (fun p => p.1 * p.2), g u := by
        rw [sum_image (fun p1 h1 p2 h2 h => hmul_inj h1 h2 h)]
        refine sum_congr rfl fun ⟨s, r⟩ hsr => ?_
        rw [mem_product, Nat.mem_divisors] at hsr
        obtain ⟨e, he, rfl⟩ := mem_image.mp hsr.2
        have heD : e ∈ D := (mem_filter.mp he).1
        have hde : d ∣ e := (mem_filter.mp he).2
        have hs1 : 1 ≤ s := Nat.pos_of_dvd_of_pos hsr.1.1 (by omega)
        have he1 : 1 ≤ e := (mem_Icc.mp (mem_filter.mp heD).1).1
        have hr1 : 1 ≤ e / d := Nat.div_pos (Nat.le_of_dvd (by omega) hde) (by omega)
        have hcop_dr : Nat.Coprime d (e / d) := by
          have hsqe : Squarefree e := (mem_filter.mp heD).2.1
          rw [← Nat.mul_div_cancel' hde] at hsqe
          exact (Nat.squarefree_mul_iff.mp hsqe).1
        have hcop_sr : Nat.Coprime s (e / d) := hcop_dr.coprime_dvd_left hsr.1.1
        exact (hcop_g hs1 hr1 hcop_sr).symm
      rw [hmap]
      exact sum_le_sum_of_subset_of_nonneg hmul_sub fun u hu _ => le_of_lt (hg_pos u hu)
    have hsum_nn : 0 ≤ ∑ sr ∈ d.divisors ×ˢ R_d, g sr.1 * g sr.2 := by
      refine sum_nonneg fun ⟨s, r⟩ hsr => ?_
      rw [mem_product, Nat.mem_divisors] at hsr
      obtain ⟨e, he, rfl⟩ := mem_image.mp hsr.2
      have hsD : s ∈ D := hD_dvd hd hsr.1.1
      have hrD : e / d ∈ D := hD_dvd (mem_filter.mp he).1 (Nat.div_dvd_of_dvd (mem_filter.mp he).2)
      exact mul_nonneg (le_of_lt (hg_pos s hsD)) (le_of_lt (hg_pos (e / d) hrD))
    have hmu_abs : |mu d| = 1 := by
      dsimp only [mu]; rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_mul, abs_div, hmu_abs, abs_of_pos hG_pos, abs_of_nonneg hsum_nn,
        one_div, inv_mul_le_iff₀ hG_pos, mul_one]
    exact hprod_le
  -- Diagonalize the quadratic form
  have hquad : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * h (Nat.lcm d1 d2) = 1 / G := by
    have hlcm_h : ∀ d1 ∈ D, ∀ d2 ∈ D,
        h (Nat.lcm d1 d2) = h d1 * h d2 * f (Nat.gcd d1 d2) := by
      intro d1 hd1 d2 hd2
      have h1 : 1 ≤ d1 := (mem_Icc.mp (mem_filter.mp hd1).1).1
      have h2 : 1 ≤ d2 := (mem_Icc.mp (mem_filter.mp hd2).1).1
      have hgl : Nat.gcd d1 d2 * Nat.lcm d1 d2 = d1 * d2 := Nat.gcd_mul_lcm d1 d2
      have hglR : ((Nat.gcd d1 d2 : ℕ) : ℝ) * ((Nat.lcm d1 d2 : ℕ) : ℝ) =
          (d1 : ℝ) * (d2 : ℝ) := by exact_mod_cast hgl
      have hcard : (Nat.lcm d1 d2).primeFactors.card + (Nat.gcd d1 d2).primeFactors.card =
          d1.primeFactors.card + d2.primeFactors.card := by
        rw [primeFactors_lcm_eq (by omega) (by omega), primeFactors_gcd_eq (by omega) (by omega)]
        exact card_union_add_card_inter _ _
      have hpow : (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card *
          (k : ℝ) ^ (Nat.gcd d1 d2).primeFactors.card =
          (k : ℝ) ^ d1.primeFactors.card * (k : ℝ) ^ d2.primeFactors.card := by
        rw [← pow_add, ← pow_add, hcard]
      dsimp only [h, f]
      have hd1ne : (d1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d1 ≠ 0)
      have hd2ne : (d2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d2 ≠ 0)
      have hlne : ((Nat.lcm d1 d2 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.lcm_ne_zero (by omega : d1 ≠ 0) (by omega : d2 ≠ 0)
      have hgne : ((Nat.gcd d1 d2 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.gcd_ne_zero_left (by omega : d1 ≠ 0)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkne : (k : ℝ) ^ (Nat.gcd d1 d2).primeFactors.card ≠ 0 := by positivity
      field_simp
      calc (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card * (d1 : ℝ) * (d2 : ℝ) *
            (k : ℝ) ^ (Nat.gcd d1 d2).primeFactors.card
          = ((k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card *
              (k : ℝ) ^ (Nat.gcd d1 d2).primeFactors.card) * ((d1 : ℝ) * (d2 : ℝ)) := by ring
        _ = ((k : ℝ) ^ d1.primeFactors.card * (k : ℝ) ^ d2.primeFactors.card) *
              (((Nat.gcd d1 d2 : ℕ) : ℝ) * ((Nat.lcm d1 d2 : ℕ) : ℝ)) := by rw [hpow, hglR]
        _ = ((Nat.lcm d1 d2 : ℕ) : ℝ) * (k : ℝ) ^ d1.primeFactors.card *
              (k : ℝ) ^ d2.primeFactors.card * ((Nat.gcd d1 d2 : ℕ) : ℝ) := by ring
    have hstep1 : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * h (Nat.lcm d1 d2) =
        ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ e ∈ D,
          if e ∣ d1 ∧ e ∣ d2 then F e * (lam d1 * h d1) * (lam d2 * h d2) else 0 := by
      refine sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => ?_
      rw [hlcm_h d1 hd1 d2 hd2]
      have hgcdD : Nat.gcd d1 d2 ∈ D := hD_dvd hd1 (Nat.gcd_dvd_left d1 d2)
      have hfilt_eq : (Nat.gcd d1 d2).divisors = D.filter (fun e => e ∣ d1 ∧ e ∣ d2) := by
        ext e
        simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
        have hg0 : Nat.gcd d1 d2 ≠ 0 := by
          have := (mem_Icc.mp (mem_filter.mp hgcdD).1).1; omega
        constructor
        · rintro ⟨⟨he1, he2⟩, _⟩; exact ⟨hD_dvd hd1 he1, he1, he2⟩
        · rintro ⟨_, he1, he2⟩; exact ⟨⟨he1, he2⟩, hg0⟩
      rw [← hsum_F (Nat.gcd d1 d2) hgcdD, hfilt_eq, mul_sum, mul_sum, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [hstep1]
    have hswap : ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ e ∈ D,
          (if e ∣ d1 ∧ e ∣ d2 then F e * (lam d1 * h d1) * (lam d2 * h d2) else 0) =
        ∑ e ∈ D, F e * (∑ d ∈ D.filter (e ∣ ·), lam d * h d) ^ 2 := by
      trans ∑ d1 ∈ D, ∑ e ∈ D, ∑ d2 ∈ D,
          (if e ∣ d1 ∧ e ∣ d2 then F e * (lam d1 * h d1) * (lam d2 * h d2) else 0)
      · refine sum_congr rfl fun d1 _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sq, sum_mul_sum, mul_sum]
      have h1 : ∀ d1 ∈ D,
          ∑ d2 ∈ D, (if e ∣ d1 ∧ e ∣ d2 then F e * (lam d1 * h d1) * (lam d2 * h d2) else 0) =
            if e ∣ d1 then ∑ d2 ∈ D.filter (e ∣ ·), F e * (lam d1 * h d1) * (lam d2 * h d2)
            else 0 := by
        intro d1 _
        by_cases h1d : e ∣ d1
        · rw [if_pos h1d]
          conv_rhs => rw [sum_filter]
          refine sum_congr rfl fun d2 _ => by by_cases h2d : e ∣ d2 <;> simp [h1d, h2d]
        · rw [if_neg h1d]
          exact sum_eq_zero fun d2 _ => by simp [h1d]
      rw [sum_congr rfl h1, ← sum_filter]
      refine sum_congr rfl fun d1 _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d2 _ => by ring
    rw [hswap]
    have hdiag : ∑ e ∈ D, F e * (∑ d ∈ D.filter (e ∣ ·), lam d * h d) ^ 2 =
        ∑ e ∈ D, g e / G ^ 2 := by
      refine sum_congr rfl fun e he => ?_
      rw [hmobius_inv e he]
      dsimp only [y]
      have hmu2 : mu e ^ 2 = 1 := by
        dsimp only [mu]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc F e * (mu e * g e / G) ^ 2
          = (F e * g e) * (mu e ^ 2) * g e / G ^ 2 := by ring
        _ = g e / G ^ 2 := by rw [hF_mul_g e he, hmu2]; ring
    rw [hdiag, ← sum_div]
    have hGne : G ≠ 0 := ne_of_gt hG_pos
    field_simp
    rfl
  -- Main sieve inequality
  let A := (Ico N (2 * N)).filter (fun x => ∀ a ∈ S, Nat.Prime (x + a))
  have hsieve_pt : ∀ x ∈ A,
      (1 : ℝ) ≤ (∑ d ∈ D, if GoodMod S d x then lam d else 0) ^ 2 := by
    intro x hx
    have hxI : N ≤ x := (mem_Ico.mp (mem_filter.mp hx).1).1
    have hxP : ∀ a ∈ S, Nat.Prime (x + a) := (mem_filter.mp hx).2
    have honly1 : ∀ d ∈ D, d ≠ 1 → ¬ GoodMod S d x := by
      intro d hd hd1 hgood
      obtain ⟨p, hpP, hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hdpos : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
      have hdz : d ≤ z := (mem_Icc.mp (mem_filter.mp hd).1).2
      have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpd, by omega⟩
      obtain ⟨a, haS, hp_dvd⟩ := hgood p hpmem
      have hp_le : p ≤ z := (Nat.le_of_dvd (by omega) hpd).trans hdz
      have hxa_P : Nat.Prime (x + a) := hxP a haS
      have hp_eq : p = x + a := (Nat.prime_dvd_prime_iff_eq hpP hxa_P).mp hp_dvd
      omega
    have hsum1 : ∑ d ∈ D, (if GoodMod S d x then lam d else 0) = lam 1 := by
      rw [Finset.sum_eq_single 1]
      · have hg1 : GoodMod S 1 x := by simp [GoodMod]
        rw [if_pos hg1]
      · intro d hd hd1
        rw [if_neg (honly1 d hd hd1)]
      · intro hnot; exact absurd h1D hnot
    rw [hsum1, hlam1]
    norm_num
  have hcard_le : (A.card : ℝ) ≤
      ∑ x ∈ Ico N (2 * N), (∑ d ∈ D, if GoodMod S d x then lam d else 0) ^ 2 := by
    calc (A.card : ℝ)
        = ∑ _x ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ A, (∑ d ∈ D, if GoodMod S d x then lam d else 0) ^ 2 :=
          sum_le_sum hsieve_pt
      _ ≤ ∑ x ∈ Ico N (2 * N), (∑ d ∈ D, if GoodMod S d x then lam d else 0) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hexp_x : ∑ x ∈ Ico N (2 * N), (∑ d ∈ D, if GoodMod S d x then lam d else 0) ^ 2 =
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        (((Ico N (2 * N)).filter (GoodMod S (Nat.lcm d1 d2))).card : ℝ) := by
    have hsq_x : ∀ x ∈ Ico N (2 * N),
        (∑ d ∈ D, if GoodMod S d x then lam d else 0) ^ 2 =
          ∑ d1 ∈ D, ∑ d2 ∈ D, if GoodMod S (Nat.lcm d1 d2) x then lam d1 * lam d2 else 0 := by
      intro x _
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => ?_
      have h1 : d1 ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hd1).1).1; omega
      have h2 : d2 ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hd2).1).1; omega
      have hiff : GoodMod S (Nat.lcm d1 d2) x ↔ GoodMod S d1 x ∧ GoodMod S d2 x := by
        unfold GoodMod
        rw [primeFactors_lcm_eq h1 h2]
        exact ⟨fun h => ⟨fun p hp => h p (mem_union_left _ hp), fun p hp => h p (mem_union_right _ hp)⟩,
               fun ⟨h1', h2'⟩ p hp => by rcases mem_union.mp hp with hp1 | hp2; exact h1' p hp1; exact h2' p hp2⟩
      by_cases h1x : GoodMod S d1 x <;> by_cases h2x : GoodMod S d2 x <;> simp [hiff, h1x, h2x]
    rw [sum_congr rfl hsq_x, Finset.sum_comm]
    refine sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun d2 _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  -- Split into main term + error term
  have hmain_err :
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        (((Ico N (2 * N)).filter (GoodMod S (Nat.lcm d1 d2))).card : ℝ) ≤
      (N : ℝ) * (∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * h (Nat.lcm d1 d2)) +
      ∑ d1 ∈ D, ∑ d2 ∈ D, |lam d1| * |lam d2| * (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d1 hd1 => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d2 hd2 => ?_
    have h1 : 1 ≤ d1 := (mem_Icc.mp (mem_filter.mp hd1).1).1
    have h2 : 1 ≤ d2 := (mem_Icc.mp (mem_filter.mp hd2).1).1
    have hl1 : 1 ≤ Nat.lcm d1 d2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlsq : Squarefree (Nat.lcm d1 d2) :=
      squarefree_lcm_of_squarefree h1 h2 (mem_filter.mp hd1).2.1 (mem_filter.mp hd2).2.1
    have hlH : ∀ p ∈ (Nat.lcm d1 d2).primeFactors, H ≤ p := by
      intro p hp
      rw [primeFactors_lcm_eq (by omega) (by omega), mem_union] at hp
      rcases hp with h | h
      · exact (mem_filter.mp hd1).2.2 p h
      · exact (mem_filter.mp hd2).2.2 p h
    have hcrt := crt_card_bound S H N (Nat.lcm d1 d2) hS hl1 hlsq hlH
    rw [hSk] at hcrt
    have hdiff : |lam d1 * lam d2 *
        ((((Ico N (2 * N)).filter (GoodMod S (Nat.lcm d1 d2))).card : ℝ) -
          (N : ℝ) * h (Nat.lcm d1 d2))| ≤
        |lam d1| * |lam d2| * (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card := by
      rw [abs_mul, abs_mul]
      have hnn : 0 ≤ |lam d1| * |lam d2| := by positivity
      have heq : (N : ℝ) * h (Nat.lcm d1 d2) =
          (N : ℝ) * (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card / ((Nat.lcm d1 d2 : ℕ) : ℝ) := by
        dsimp only [h]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hcrt hnn
    have hle := (le_abs_self _).trans hdiff
    linarith
  have herr_le :
      ∑ d1 ∈ D, ∑ d2 ∈ D, |lam d1| * |lam d2| * (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card ≤
      (z : ℝ) ^ 4 := by
    have hDcard : (D.card : ℝ) ≤ (z : ℝ) := by
      have : D.card ≤ (Icc (1 : ℕ) z).card := card_le_card (filter_subset _ _)
      rw [Nat.card_Icc] at this
      exact_mod_cast (by omega : D.card ≤ z)
    have hterm : ∀ d1 ∈ D, ∀ d2 ∈ D,
        |lam d1| * |lam d2| * (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card ≤ (z : ℝ) ^ 2 := by
      intro d1 hd1 d2 hd2
      have h1 : 1 ≤ d1 := (mem_Icc.mp (mem_filter.mp hd1).1).1
      have h2 : 1 ≤ d2 := (mem_Icc.mp (mem_filter.mp hd2).1).1
      have hz_d1 : d1 ≤ z := (mem_Icc.mp (mem_filter.mp hd1).1).2
      have hz_d2 : d2 ≤ z := (mem_Icc.mp (mem_filter.mp hd2).1).2
      have hl1 : 1 ≤ Nat.lcm d1 d2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hlsq : Squarefree (Nat.lcm d1 d2) :=
        squarefree_lcm_of_squarefree h1 h2 (mem_filter.mp hd1).2.1 (mem_filter.mp hd2).2.1
      have hk_pow : k ^ (Nat.lcm d1 d2).primeFactors.card ≤ z ^ 2 := by
        calc k ^ (Nat.lcm d1 d2).primeFactors.card
            = ∏ _p ∈ (Nat.lcm d1 d2).primeFactors, k := by simp
          _ ≤ ∏ p ∈ (Nat.lcm d1 d2).primeFactors, p := by
              refine prod_le_prod' fun p hp => ?_
              rw [primeFactors_lcm_eq (by omega) (by omega), mem_union] at hp
              rcases hp with h | h
              · exact le_of_lt (lt_of_lt_of_le hHk ((mem_filter.mp hd1).2.2 p h))
              · exact le_of_lt (lt_of_lt_of_le hHk ((mem_filter.mp hd2).2.2 p h))
          _ = Nat.lcm d1 d2 := prod_primeFactors_of_squarefree hl1 hlsq
          _ ≤ d1 * d2 := Nat.le_of_dvd (by nlinarith) (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
          _ ≤ z * z := Nat.mul_le_mul hz_d1 hz_d2
          _ = z ^ 2 := by ring
      have hk_powR : (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card ≤ (z : ℝ) ^ 2 := by
        exact_mod_cast hk_pow
      have hlam_prod : |lam d1| * |lam d2| ≤ 1 := by
        calc |lam d1| * |lam d2| ≤ 1 * 1 :=
              mul_le_mul (hlam_abs d1 hd1) (hlam_abs d2 hd2) (abs_nonneg _) (by norm_num)
          _ = 1 := by ring
      calc |lam d1| * |lam d2| * (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card
          ≤ 1 * (z : ℝ) ^ 2 :=
            mul_le_mul hlam_prod hk_powR (by positivity) (by norm_num)
        _ = (z : ℝ) ^ 2 := one_mul _
    calc ∑ d1 ∈ D, ∑ d2 ∈ D, |lam d1| * |lam d2| * (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card
        ≤ ∑ _d1 ∈ D, ∑ _d2 ∈ D, (z : ℝ) ^ 2 :=
          sum_le_sum fun d1 hd1 => sum_le_sum fun d2 hd2 => hterm d1 hd1 d2 hd2
      _ = (D.card : ℝ) * ((D.card : ℝ) * (z : ℝ) ^ 2) := by simp [nsmul_eq_mul]
      _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) := by
          have hznn : (0 : ℝ) ≤ (z : ℝ) := by positivity
          have h1 : (D.card : ℝ) * (z : ℝ) ^ 2 ≤ (z : ℝ) * (z : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hDcard (by positivity)
          exact mul_le_mul hDcard h1 (by positivity) hznn
      _ = (z : ℝ) ^ 4 := by ring
  calc (A.card : ℝ)
      ≤ (N : ℝ) * (∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * h (Nat.lcm d1 d2)) +
        ∑ d1 ∈ D, ∑ d2 ∈ D, |lam d1| * |lam d2| * (k : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card :=
          hcard_le.trans (hexp_x.le.trans hmain_err)
    _ ≤ (N : ℝ) * (1 / G) + (z : ℝ) ^ 4 := by rw [hquad]; linarith
    _ = (N : ℝ) / G + (z : ℝ) ^ 4 := by ring

private lemma exists_pow_le_two_pow (r C : ℕ) :
    ∃ B0 : ℕ, ∀ b ≥ B0, (C : ℝ) * (b : ℝ) ^ r ≤ (2 : ℝ) ^ b := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt r (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((C : ℝ) + 1) := by positivity
  obtain ⟨B0, hB0⟩ := Metric.tendsto_atTop.mp ht (1 / ((C : ℝ) + 1)) hpos
  refine ⟨B0, fun b hb => ?_⟩
  have hlt := hB0 b hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hC1pos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have h1 : (b : ℝ) ^ r / (2 : ℝ) ^ b ≤ 1 / ((C : ℝ) + 1) := le_of_lt hlt
  rw [div_le_div_iff₀ h2pos hC1pos] at h1
  have h2 : (C : ℝ) * (b : ℝ) ^ r ≤ ((C : ℝ) + 1) * (b : ℝ) ^ r := by
    have : (0 : ℝ) ≤ (b : ℝ) ^ r := by positivity
    nlinarith
  linarith

end A218249H3

theorem OMA.solution : OMA.R_oeis_a218249_R2.H3 := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, fun m hm S _ _ => ?_⟩
    have hcard : ((Ico (2 ^ m ^ 6) (2 * 2 ^ m ^ 6)).filter
        (fun x => ∀ a ∈ S, Nat.Prime (x + a))).card ≤ 2 ^ m ^ 6 := by
      calc ((Ico (2 ^ m ^ 6) (2 * 2 ^ m ^ 6)).filter _).card
          ≤ (Ico (2 ^ m ^ 6) (2 * 2 ^ m ^ 6)).card := card_le_card (filter_subset _ _)
        _ = 2 ^ m ^ 6 := by rw [Nat.card_Ico]; omega
    simp only [mul_zero, pow_zero, mul_one]
    exact hcard.trans (Nat.le_mul_of_pos_right _ (by omega))
  · have hk : 1 ≤ k := by omega
    let C1 : ℕ := Nat.ceil ((2 * (12 * (k : ℝ)) ^ k * (Real.exp 5) ^ k) ^ 3) + 1
    obtain ⟨B0, hB0⟩ := A218249H3.exists_pow_le_two_pow (12 * k) C1
    obtain ⟨M1, hM1⟩ := A218249H3.exists_pow_le_two_pow (6 * k) 2
    let M : ℕ := max (max (max k 3) (max (30 * k) M1)) (2 ^ B0)
    refine ⟨M, fun m hm S hS hSk => ?_⟩
    have hmk : k < m := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hm
    have hm3 : 3 < m := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hm
    have hm30 : 30 * k < m := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hm
    have hmM1 : M1 ≤ m := le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hm)
    have hmB0 : 2 ^ B0 ≤ m := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hm)
    let N : ℕ := 2 ^ (m ^ 6)
    let H : ℕ := m ^ 3
    let L : ℕ := m ^ 6 / (5 * k)
    let z : ℕ := (2 ^ L) ^ k
    have hH8 : 8 ≤ H := by
      dsimp only [H]
      have : 2 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hHk : k < H := by
      dsimp only [H]
      have : m ≤ m ^ 3 := Nat.le_self_pow (by omega) m
      omega
    have hm6_ge : 5 * m ≤ m ^ 6 := by
      have h5 : 5 ≤ m ^ 5 := by
        have : 3 ^ 5 ≤ m ^ 5 := Nat.pow_le_pow_left (by omega) 5
        omega
      calc 5 * m ≤ m ^ 5 * m := Nat.mul_le_mul_right m h5
        _ = m ^ 6 := by ring
    have h5kL : 5 * k * L ≤ m ^ 6 := Nat.mul_div_le (m ^ 6) (5 * k)
    have h4kL : 4 * (k * L) + m ≤ m ^ 6 := by nlinarith
    have hkL_lt : k * L < m ^ 6 := by omega
    have hz_eq : z = 2 ^ (k * L) := by
      dsimp only [z]; rw [← pow_mul, mul_comm]
    have hz1 : 1 ≤ z := by
      rw [hz_eq]; exact Nat.one_le_pow _ _ (by norm_num)
    have hzN : z < N := by
      rw [hz_eq]; exact Nat.pow_lt_pow_right (by norm_num) hkL_lt
    -- Apply Selberg upper bound sieve
    let A := (Ico N (2 * N)).filter (fun x => ∀ a ∈ S, Nat.Prime (x + a))
    let D := (Icc (1 : ℕ) z).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, H ≤ p)
    let G : ℝ := ∑ d ∈ D, ∏ p ∈ d.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ))
    have hsieve : (A.card : ℝ) ≤ (N : ℝ) / G + (z : ℝ) ^ 4 :=
      A218249H3.selberg_sieve_upper k H N z S hk hHk hz1 hzN hS hSk
    -- Error term: z^4 * m^(6*k) ≤ N * m / 2
    have herr : (z : ℝ) ^ 4 * (m : ℝ) ^ (6 * k) ≤ (N : ℝ) * (m : ℝ) / 2 := by
      have h2m := hM1 m hmM1
      have hpow_le : (2 : ℝ) ^ (4 * (k * L)) * (2 : ℝ) ^ m ≤ (N : ℝ) := by
        rw [← pow_add]
        have : 2 ^ (4 * (k * L) + m) ≤ 2 ^ (m ^ 6) := Nat.pow_le_pow_right (by norm_num) h4kL
        exact_mod_cast this
      have hz4 : (z : ℝ) ^ 4 = (2 : ℝ) ^ (4 * (k * L)) := by
        rw [hz_eq]; push_cast; rw [← pow_mul, mul_comm (k * L) 4]
      have h1 : 2 * ((z : ℝ) ^ 4 * (m : ℝ) ^ (6 * k)) ≤ (N : ℝ) := by
        calc 2 * ((z : ℝ) ^ 4 * (m : ℝ) ^ (6 * k))
            = (2 : ℝ) ^ (4 * (k * L)) * ((2 : ℕ) * (m : ℝ) ^ (6 * k)) := by rw [hz4]; push_cast; ring
          _ ≤ (2 : ℝ) ^ (4 * (k * L)) * (2 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left h2m (by positivity)
          _ ≤ (N : ℝ) := hpow_le
      have hN1 : (N : ℝ) ≤ (N : ℝ) * (m : ℝ) := by
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith
      linarith
    -- Main term: (N / G) * m^(6*k) ≤ N * m / 2, i.e., 2 * m^(6*k) ≤ m * G
    have hL5 : 5 ≤ L := by
      dsimp only [L]
      have h25 : 25 * k ≤ m ^ 6 := by
        have : m ≤ m ^ 6 := Nat.le_self_pow (by omega) m
        omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 5 * k)).mpr (by nlinarith)
    have h6kL : m ^ 6 ≤ 6 * k * L := by
      have hlt : m ^ 6 < 5 * k * L + 5 * k := by
        dsimp only [L]
        have h1 := Nat.div_add_mod (m ^ 6) (5 * k)
        have h2 := Nat.mod_lt (m ^ 6) (by omega : 0 < 5 * k)
        nlinarith
      nlinarith
    have hL_real : (m : ℝ) ^ 6 / (12 * (k : ℝ)) ≤ (L : ℝ) / 2 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h6R : (m : ℝ) ^ 6 ≤ 6 * (k : ℝ) * (L : ℝ) := by exact_mod_cast h6kL
      linarith
    let Pi : ℝ := ∏ p ∈ (range H).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹
    let By : ℝ := ∑ b ∈ (Icc (1 : ℕ) (2 ^ L)).filter (fun b => ∀ p ∈ b.primeFactors, H ≤ p),
      (1 : ℝ) / (b : ℝ)
    have hPi_le : Pi ≤ Real.exp 5 * ((Nat.log 2 H : ℝ) ^ 4) :=
      A218249H3.prod_inv_one_sub_inv_primes_lt H hH8
    have hPi_pos : 0 < Pi := by
      refine prod_pos fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_pos.mpr (by linarith)
    have hB_ge : (L : ℝ) / 2 ≤ Pi * By := A218249H3.sum_inv_smooth_ge H L
    have hG_ge : By ^ k ≤ G := A218249H3.selberg_G_lower k H L hk hHk
    have hBy_nn : 0 ≤ By := sum_nonneg fun _ _ => by positivity
    have hG_pos : 0 < G := by
      have hBy_pos : 0 < By := by
        have hLpos : (0 : ℝ) < (L : ℝ) / 2 := by
          have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          linarith
        by_contra! hle
        have : Pi * By ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hPi_pos) hle
        linarith
      exact lt_of_lt_of_le (pow_pos hBy_pos k) hG_ge
    let B := Nat.log 2 H
    have hB_ge_B0 : B0 ≤ B := by
      have hH_ge : 2 ^ B0 ≤ H := by
        dsimp only [H]
        have : m ≤ m ^ 3 := Nat.le_self_pow (by omega) m
        exact hmB0.trans this
      exact Nat.le_log_of_pow_le (by norm_num) hH_ge
    have h2B_le_H : (2 : ℝ) ^ B ≤ (m : ℝ) ^ 3 := by
      have : 2 ^ B ≤ H := Nat.pow_log_le_self 2 (by omega : H ≠ 0)
      exact_mod_cast this
    have hB_bound : 2 * (12 * (k : ℝ)) ^ k * (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k) ≤ (m : ℝ) := by
      have h3 : (2 * (12 * (k : ℝ)) ^ k * (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k)) ^ 3 ≤ (m : ℝ) ^ 3 := by
        have hC1_ge : (2 * (12 * (k : ℝ)) ^ k * (Real.exp 5) ^ k) ^ 3 ≤ (C1 : ℝ) := by
          dsimp only [C1]
          push_cast
          linarith [Nat.le_ceil ((2 * (12 * (k : ℝ)) ^ k * (Real.exp 5) ^ k) ^ 3)]
        have hpow_eq : (2 * (12 * (k : ℝ)) ^ k * (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k)) ^ 3 =
            (2 * (12 * (k : ℝ)) ^ k * (Real.exp 5) ^ k) ^ 3 * (B : ℝ) ^ (12 * k) := by
          rw [mul_pow, ← pow_mul]
          ring_nf
        rw [hpow_eq]
        calc (2 * (12 * (k : ℝ)) ^ k * (Real.exp 5) ^ k) ^ 3 * (B : ℝ) ^ (12 * k)
            ≤ (C1 : ℝ) * (B : ℝ) ^ (12 * k) :=
              mul_le_mul_of_nonneg_right hC1_ge (by positivity)
          _ ≤ (2 : ℝ) ^ B := hB0 B hB_ge_B0
          _ ≤ (m : ℝ) ^ 3 := h2B_le_H
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) h3
    have hmain_G : 2 * (m : ℝ) ^ (6 * k) ≤ (m : ℝ) * G := by
      have h1 : (m : ℝ) ^ 6 / (12 * (k : ℝ)) ≤ (Real.exp 5 * (B : ℝ) ^ 4) * By :=
        hL_real.trans (hB_ge.trans (mul_le_mul_of_nonneg_right hPi_le hBy_nn))
      have h1_pow : ((m : ℝ) ^ 6 / (12 * (k : ℝ))) ^ k ≤
          ((Real.exp 5 * (B : ℝ) ^ 4) * By) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
      have h1_pow' : (m : ℝ) ^ (6 * k) / (12 * (k : ℝ)) ^ k ≤
          (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k) * By ^ k := by
        calc (m : ℝ) ^ (6 * k) / (12 * (k : ℝ)) ^ k
            = ((m : ℝ) ^ 6 / (12 * (k : ℝ))) ^ k := by rw [div_pow, pow_mul]
          _ ≤ ((Real.exp 5 * (B : ℝ) ^ 4) * By) ^ k := h1_pow
          _ = (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k) * By ^ k := by rw [mul_pow, mul_pow, ← pow_mul]
      have h12k_pos : (0 : ℝ) < (12 * (k : ℝ)) ^ k := by positivity
      have h2 : (m : ℝ) ^ (6 * k) ≤
          (12 * (k : ℝ)) ^ k * ((Real.exp 5) ^ k * (B : ℝ) ^ (4 * k)) * G := by
        have hmul := (div_le_iff₀ h12k_pos).mp h1_pow'
        have hstep : (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k) * By ^ k ≤
            (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k) * G :=
          mul_le_mul_of_nonneg_left hG_ge (by positivity)
        calc (m : ℝ) ^ (6 * k)
            ≤ (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k) * By ^ k * (12 * (k : ℝ)) ^ k := hmul
          _ ≤ (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k) * G * (12 * (k : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = (12 * (k : ℝ)) ^ k * ((Real.exp 5) ^ k * (B : ℝ) ^ (4 * k)) * G := by ring
      calc 2 * (m : ℝ) ^ (6 * k)
          ≤ 2 * ((12 * (k : ℝ)) ^ k * ((Real.exp 5) ^ k * (B : ℝ) ^ (4 * k)) * G) := by linarith
        _ = (2 * (12 * (k : ℝ)) ^ k * (Real.exp 5) ^ k * (B : ℝ) ^ (4 * k)) * G := by ring
        _ ≤ (m : ℝ) * G := mul_le_mul_of_nonneg_right hB_bound (le_of_lt hG_pos)
    have hmain : (N : ℝ) / G * (m : ℝ) ^ (6 * k) ≤ (N : ℝ) * (m : ℝ) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hG_pos (by norm_num)]
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      nlinarith
    have htotR : (A.card : ℝ) * (m : ℝ) ^ (6 * k) ≤ (N : ℝ) * (m : ℝ) := by
      calc (A.card : ℝ) * (m : ℝ) ^ (6 * k)
          ≤ ((N : ℝ) / G + (z : ℝ) ^ 4) * (m : ℝ) ^ (6 * k) :=
            mul_le_mul_of_nonneg_right hsieve (by positivity)
        _ = (N : ℝ) / G * (m : ℝ) ^ (6 * k) + (z : ℝ) ^ 4 * (m : ℝ) ^ (6 * k) := by ring
        _ ≤ (N : ℝ) * (m : ℝ) / 2 + (N : ℝ) * (m : ℝ) / 2 := by linarith
        _ = (N : ℝ) * (m : ℝ) := by ring
    exact_mod_cast htotR
