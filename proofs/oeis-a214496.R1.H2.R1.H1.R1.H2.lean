import OMAReductions.R_oeis_a214496_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.P_oeis_a214496_R1_H2_R1_H1_R1_H2

open Finset
open scoped BigOperators

private noncomputable def fTerm (n : ℕ) : ℝ :=
  (1 + Real.log n) / n * ∏ p ∈ n.primeFactors, if p ≤ 3 then (1 : ℝ) else 1 / ((p : ℝ) - 1)

private noncomputable def gTerm (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (Real.sqrt n)⁻¹ * ∏ p ∈ n.primeFactors, if p ≤ 3 then (1 : ℝ) else 1 / ((p : ℝ) - 1)

private noncomputable def localWeight (p k : ℕ) : ℝ :=
  if k = 0 then 1
  else (Real.sqrt p)⁻¹ ^ k * (if p ≤ 3 then (1 : ℝ) else 1 / ((p : ℝ) - 1))

private lemma prod_factor_nonneg (n : ℕ) :
    0 ≤ ∏ p ∈ n.primeFactors, if p ≤ 3 then (1 : ℝ) else 1 / ((p : ℝ) - 1) := by
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  split_ifs
  · norm_num
  · have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    positivity

private lemma fTerm_nonneg (n : ℕ) : 0 ≤ fTerm n := by
  unfold fTerm
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
    have hprod := prod_factor_nonneg n
    positivity

private lemma fTerm_le_two_gTerm (n : ℕ) : fTerm n ≤ 2 * gTerm n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fTerm, gTerm]
  · unfold fTerm gTerm
    rw [if_neg hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_le : 1 + Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      rw [Real.log_sqrt hn_pos.le] at h1
      linarith
    have hdiv_le : (1 + Real.log (n : ℝ)) / (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      rw [div_le_iff₀ hn_pos]
      have : 2 * (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) = 2 * Real.sqrt (n : ℝ) := by
        calc 2 * (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)
            = 2 * ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
              rw [hsq, mul_assoc]
          _ = 2 * Real.sqrt (n : ℝ) := by
              rw [inv_mul_cancel_left₀ hsq_pos.ne']
      linarith
    have hprod := prod_factor_nonneg n
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv_le hprod

private lemma localWeight_nonneg (p k : ℕ) (hp : p.Prime) : 0 ≤ localWeight p k := by
  unfold localWeight
  split_ifs
  · norm_num
  · positivity
  · have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    positivity

private lemma gTerm_eq_prod (n : ℕ) (hn : n ≠ 0) (P : Finset ℕ) (hsub : n.primeFactors ⊆ P) :
    gTerm n = ∏ p ∈ P, localWeight p (n.factorization p) := by
  unfold gTerm
  rw [if_neg hn]
  have hzero : ∀ p ∈ P, p ∉ n.primeFactors → localWeight p (n.factorization p) = 1 := by
    intro p _ hp
    have hfp : n.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff]
      simpa [Nat.support_factorization] using hp
    simp [localWeight, hfp]
  rw [← Finset.prod_subset hsub hzero]
  have hne : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := by
    intro p hp
    rw [← Finsupp.mem_support_iff]
    simpa [Nat.support_factorization] using hp
  have hcongr :
      ∏ p ∈ n.primeFactors, localWeight p (n.factorization p) =
        (∏ p ∈ n.primeFactors, (Real.sqrt p)⁻¹ ^ (n.factorization p)) *
          ∏ p ∈ n.primeFactors, if p ≤ 3 then (1 : ℝ) else 1 / ((p : ℝ) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp [localWeight, hne p hp]
  rw [hcongr]
  congr 1
  have hprod_sqrt :
      ∏ p ∈ n.primeFactors, (Real.sqrt (p : ℝ)) ^ (n.factorization p) = Real.sqrt (n : ℝ) := by
    have hsq_eq :
        (∏ p ∈ n.primeFactors, (Real.sqrt (p : ℝ)) ^ (n.factorization p)) ^ 2 = (n : ℝ) := by
      rw [← Finset.prod_pow]
      have hterm : ∀ p ∈ n.primeFactors,
          ((Real.sqrt (p : ℝ)) ^ (n.factorization p)) ^ 2 = (p : ℝ) ^ (n.factorization p) := by
        intro p _
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
      rw [Finset.prod_congr rfl hterm]
      have hfac := Nat.prod_factorization_pow_eq_self hn
      have hfac_cast : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hfac
      simpa [Nat.cast_prod] using hfac_cast
    have hnonneg : 0 ≤ ∏ p ∈ n.primeFactors, (Real.sqrt (p : ℝ)) ^ (n.factorization p) :=
      Finset.prod_nonneg fun p _ => pow_nonneg (Real.sqrt_nonneg _) _
    rw [← Real.sqrt_sq hnonneg, hsq_eq]
  rw [← hprod_sqrt, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ => (inv_pow _ _).symm

private lemma geom_sum_le_inv (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
  have hne : r ≠ 1 := hr1.ne
  rw [geom_sum_eq hne]
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  have heq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    rw [← neg_div_neg_eq]; ring
  rw [heq, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

private lemma local_sum_le_four (p N : ℕ) (hp : p.Prime) (hp3 : p ≤ 3) :
    ∑ k ∈ Finset.range N, localWeight p k ≤ 4 := by
  have hr_eq : ∀ k ∈ Finset.range N, localWeight p k = (Real.sqrt (p : ℝ))⁻¹ ^ k := by
    intro k _
    unfold localWeight
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, hp3]
  rw [Finset.sum_congr rfl hr_eq]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hsq_ge : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hsq_pos : 0 < Real.sqrt (p : ℝ) := by linarith
  have hr_le : (Real.sqrt (p : ℝ))⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ hsq_pos (by norm_num)]
    linarith
  have h1 := geom_sum_le_inv (Real.sqrt (p : ℝ))⁻¹ (by positivity) (by linarith) N
  have h2 : (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact h1.trans h2

private lemma local_sum_le_exp (p N : ℕ) (hp : p.Prime) (hp4 : ¬ p ≤ 3) :
    ∑ k ∈ Finset.range N, localWeight p k ≤ Real.exp (4 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
    have : 5 ≤ p := by
      have := hp.two_le
      have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    exact_mod_cast this
  rcases N with _ | N
  · simp [Real.exp_nonneg]
  · rw [Finset.sum_range_succ']
    have h0 : localWeight p 0 = 1 := by simp [localWeight]
    rw [h0]
    have htail :
        ∑ k ∈ Finset.range N, localWeight p (k + 1) =
          (1 / ((p : ℝ) - 1)) * (Real.sqrt (p : ℝ))⁻¹ *
            ∑ k ∈ Finset.range N, (Real.sqrt (p : ℝ))⁻¹ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [localWeight, hp4, pow_succ']
      ring
    rw [htail]
    have hsq_ge : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hsq_pos : 0 < Real.sqrt (p : ℝ) := by linarith
    have hr_le : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hsq_pos (by norm_num)]
      linarith
    have hgeom : ∑ k ∈ Finset.range N, (Real.sqrt (p : ℝ))⁻¹ ^ k ≤ 2 := by
      have h1 := geom_sum_le_inv (Real.sqrt (p : ℝ))⁻¹ (by positivity) (by linarith) N
      have h2 : (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      exact h1.trans h2
    have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hinv_p : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hprod_le :
        (1 / ((p : ℝ) - 1)) * (Real.sqrt (p : ℝ))⁻¹ *
          ∑ k ∈ Finset.range N, (Real.sqrt (p : ℝ))⁻¹ ^ k ≤
          4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      calc (1 / ((p : ℝ) - 1)) * (Real.sqrt (p : ℝ))⁻¹ *
            ∑ k ∈ Finset.range N, (Real.sqrt (p : ℝ))⁻¹ ^ k
          ≤ (2 / (p : ℝ)) * (Real.sqrt (p : ℝ))⁻¹ * 2 := by
            have h1 : (1 / ((p : ℝ) - 1)) * (Real.sqrt (p : ℝ))⁻¹ ≤
                (2 / (p : ℝ)) * (Real.sqrt (p : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hinv_p (by positivity)
            exact mul_le_mul h1 hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
            field_simp [hsq_pos.ne', (by linarith : (p : ℝ) ≠ 0)]
            norm_num
    have hadd :
        (1 / ((p : ℝ) - 1)) * (Real.sqrt (p : ℝ))⁻¹ *
          (∑ k ∈ Finset.range N, (Real.sqrt (p : ℝ))⁻¹ ^ k) + 1 ≤
          4 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 1 := by linarith
    exact hadd.trans (Real.add_one_le_exp _)

private lemma inv_mul_sqrt_le_telescope (k : ℕ) (hk : 2 ≤ k) :
    1 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hs0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
  have hs1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1
  have hle : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt (by rw [hcast]; linarith)
  have hdiff : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
    have h1 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk0.le
    have h2 : Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) - 1 := by
      rw [Real.sq_sqrt hk1.le, hcast]
    nlinarith
  have hmain : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤
      2 * (k : ℝ) * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
    have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      linarith
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk0.le
    have hstep1 :
        Real.sqrt ((k - 1 : ℕ) : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
          2 * (k : ℝ) := by
      calc Real.sqrt ((k - 1 : ℕ) : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))
          ≤ Real.sqrt (k : ℝ) * (2 * Real.sqrt (k : ℝ)) := by nlinarith
        _ = 2 * (k : ℝ) := by linarith
    have hstep2 :
        Real.sqrt ((k - 1 : ℕ) : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
          2 * (k : ℝ) * ((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
      rw [hdiff, mul_one]; exact hstep1
    nlinarith [add_pos hs0 hs1]
  have hden : 0 < (k : ℝ) * Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
  rw [div_sub_div _ _ hs1.ne' hs0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma sum_inv_mul_sqrt_le_two (N : ℕ) :
    ∑ k ∈ Finset.Ico 2 (N + 2), 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
  have htele :
      ∑ k ∈ Finset.Ico 2 (N + 2),
          (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) =
        2 - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show N + 1 + 2 = (N + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ N + 2),
        ih]
      have hsub : N + 2 - 1 = N + 1 := by omega
      rw [hsub]
      ring
  have h1 :
      ∑ k ∈ Finset.Ico 2 (N + 2), 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        ∑ k ∈ Finset.Ico 2 (N + 2),
          (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) :=
    Finset.sum_le_sum fun k hk => inv_mul_sqrt_le_telescope k (Finset.mem_Ico.mp hk).1
  rw [htele] at h1
  have hpos : 0 ≤ 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma sum_gTerm_range_le (N : ℕ) :
    ∑ n ∈ Finset.range N, gTerm n ≤ 16 * Real.exp 8 := by
  let P : Finset ℕ := (Finset.range N).filter Nat.Prime
  let E : Finset (P → ℕ) := Fintype.piFinset fun _ : P => Finset.range N
  let φ : ℕ → (P → ℕ) := fun n p => n.factorization p.1
  have hsub_pf : ∀ n ∈ Finset.Ico 1 N, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
    have hnN : n < N := (Finset.mem_Ico.mp hn).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
  have hmaps : ∀ n ∈ Finset.Ico 1 N, φ n ∈ E := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
    have hnN : n < N := (Finset.mem_Ico.mp hn).2
    have hpp : p.1.Prime := (Finset.mem_filter.mp p.2).2
    have hle : n.factorization p.1 ≤ n := by
      have hpow : p.1 ^ n.factorization p.1 ≤ n :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p.1)
      have hlt : n.factorization p.1 < p.1 ^ n.factorization p.1 :=
        Nat.lt_pow_self hpp.one_lt
      omega
    change n.factorization p.1 < N
    omega
  have hinj : Set.InjOn φ (Finset.Ico 1 N : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 : n₁ ≠ 0 := by have := (Finset.mem_Ico.mp hn₁).1; omega
    have h2 : n₂ ≠ 0 := by have := (Finset.mem_Ico.mp hn₂).1; omega
    have hpf1 : n₁.primeFactors ⊆ P := hsub_pf n₁ hn₁
    have hpf2 : n₂.primeFactors ⊆ P := hsub_pf n₂ hn₂
    have hprod1 : ∏ p ∈ P, p ^ n₁.factorization p = n₁ := by
      rw [← Finset.prod_subset hpf1 (fun p _ hp => by
        have : n₁.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff]; simpa [Nat.support_factorization] using hp
        simp [this])]
      exact Nat.prod_factorization_pow_eq_self h1
    have hprod2 : ∏ p ∈ P, p ^ n₂.factorization p = n₂ := by
      rw [← Finset.prod_subset hpf2 (fun p _ hp => by
        have : n₂.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff]; simpa [Nat.support_factorization] using hp
        simp [this])]
      exact Nat.prod_factorization_pow_eq_self h2
    rw [← hprod1, ← hprod2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpeq : n₁.factorization p = n₂.factorization p := congrFun heq ⟨p, hp⟩
    rw [hpeq]
  have hsum_range : ∑ n ∈ Finset.range N, gTerm n = ∑ n ∈ Finset.Ico 1 N, gTerm n := by
    rcases N with _ | N
    · simp
    · rw [Finset.sum_range_succ', show gTerm 0 = 0 by simp [gTerm], add_zero]
      have hico : Finset.Ico 1 (N + 1) = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩; omega
      rw [hico, Finset.sum_map]
      rfl
  have hle_euler :
      ∑ n ∈ Finset.Ico 1 N, gTerm n ≤ ∏ p ∈ P, ∑ k ∈ Finset.range N, localWeight p k := by
    calc ∑ n ∈ Finset.Ico 1 N, gTerm n
        = ∑ n ∈ Finset.Ico 1 N, ∏ p : P, localWeight p.1 (φ n p) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
          rw [gTerm_eq_prod n hn0 P (hsub_pf n hn), ← Finset.prod_coe_sort P]
      _ = ∑ e ∈ (Finset.Ico 1 N).image φ, ∏ p : P, localWeight p.1 (e p) :=
          (Finset.sum_image (f := fun e : P → ℕ => ∏ p : P, localWeight p.1 (e p))
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ e ∈ E, ∏ p : P, localWeight p.1 (e p) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e he
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
            exact hmaps n hn
          · intro e _ _
            exact Finset.prod_nonneg fun p _ =>
              localWeight_nonneg p.1 (e p) (Finset.mem_filter.mp p.2).2
      _ = ∏ p : P, ∑ k ∈ Finset.range N, localWeight p.1 k :=
          (Finset.prod_univ_sum (t := fun _ : P => Finset.range N)
            (f := fun p k => localWeight p.1 k)).symm
      _ = ∏ p ∈ P, ∑ k ∈ Finset.range N, localWeight p k :=
          Finset.prod_coe_sort P (fun p => ∑ k ∈ Finset.range N, localWeight p k)
  rw [hsum_range]
  refine hle_euler.trans ?_
  let Ps : Finset ℕ := P.filter (fun p => p ≤ 3)
  let Pb : Finset ℕ := P.filter (fun p => ¬ p ≤ 3)
  have hsplit :
      (∏ p ∈ P, ∑ k ∈ Finset.range N, localWeight p k) =
        (∏ p ∈ Ps, ∑ k ∈ Finset.range N, localWeight p k) *
          (∏ p ∈ Pb, ∑ k ∈ Finset.range N, localWeight p k) := by
    exact (Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ 3) _).symm
  rw [hsplit]
  have hPs_le : ∏ p ∈ Ps, ∑ k ∈ Finset.range N, localWeight p k ≤ 16 := by
    have hcard : Ps.card ≤ 2 := by
      have hsub : Ps ⊆ {2, 3} := by
        intro p hp
        have h1 := (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_filter.mp hp).2
        have hpr := (Finset.mem_filter.mp h1).2
        have hp2 := hpr.two_le
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans (by decide)
    calc ∏ p ∈ Ps, ∑ k ∈ Finset.range N, localWeight p k
        ≤ ∏ _p ∈ Ps, (4 : ℝ) := by
          apply Finset.prod_le_prod
          · intro p hp
            exact Finset.sum_nonneg fun k _ =>
              localWeight_nonneg p k (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          · intro p hp
            exact local_sum_le_four p N
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2
      _ = (4 : ℝ) ^ Ps.card := by simp
      _ ≤ (4 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard
      _ = 16 := by norm_num
  have hPb_le : ∏ p ∈ Pb, ∑ k ∈ Finset.range N, localWeight p k ≤ Real.exp 8 := by
    calc ∏ p ∈ Pb, ∑ k ∈ Finset.range N, localWeight p k
        ≤ ∏ p ∈ Pb, Real.exp (4 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
          apply Finset.prod_le_prod
          · intro p hp
            exact Finset.sum_nonneg fun k _ =>
              localWeight_nonneg p k (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          · intro p hp
            exact local_sum_le_exp p N
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2
      _ = Real.exp (∑ p ∈ Pb, 4 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
          (Real.exp_sum Pb _).symm
      _ ≤ Real.exp 8 := by
          apply Real.exp_le_exp.mpr
          have hsub_ico : Pb ⊆ Finset.Ico 2 (N + 2) := by
            intro p hp
            have h1 := (Finset.mem_filter.mp hp).1
            have hpN := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
            have hp2 := (Finset.mem_filter.mp h1).2.two_le
            exact Finset.mem_Ico.mpr ⟨hp2, by omega⟩
          have hsum_le :
              ∑ p ∈ Pb, 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
                4 * ∑ k ∈ Finset.Ico 2 (N + 2), 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
            rw [Finset.mul_sum]
            have hrew : ∀ k ∈ Finset.Ico 2 (N + 2),
                4 * (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) = 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
              intro k _; ring
            rw [Finset.sum_congr rfl hrew]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun _ _ _ => by positivity)
          have htwo := sum_inv_mul_sqrt_le_two N
          linarith
  have hPs_nonneg : 0 ≤ ∏ p ∈ Ps, ∑ k ∈ Finset.range N, localWeight p k :=
    Finset.prod_nonneg fun p hp => Finset.sum_nonneg fun k _ =>
      localWeight_nonneg p k (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hPb_nonneg : 0 ≤ ∏ p ∈ Pb, ∑ k ∈ Finset.range N, localWeight p k :=
    Finset.prod_nonneg fun p hp => Finset.sum_nonneg fun k _ =>
      localWeight_nonneg p k (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  exact mul_le_mul hPs_le hPb_le hPb_nonneg (by norm_num)

private theorem main_proof : OMA.R_oeis_a214496_R1_H2_R1_H1_R1.H2 := by
  change Summable fTerm
  apply summable_of_sum_range_le (c := 32 * Real.exp 8) fTerm_nonneg
  intro N
  calc ∑ n ∈ Finset.range N, fTerm n
      ≤ ∑ n ∈ Finset.range N, 2 * gTerm n :=
        Finset.sum_le_sum fun n _ => fTerm_le_two_gTerm n
    _ = 2 * ∑ n ∈ Finset.range N, gTerm n := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (16 * Real.exp 8) :=
        mul_le_mul_of_nonneg_left (sum_gTerm_range_le N) (by norm_num)
    _ = 32 * Real.exp 8 := by ring

end OMA.P_oeis_a214496_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a214496_R1_H2_R1_H1_R1.H2 :=
  OMA.P_oeis_a214496_R1_H2_R1_H1_R1_H2.main_proof
