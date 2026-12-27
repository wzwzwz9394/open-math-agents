import OMAReductions.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H2.R1
-- Credit: @justinehler

/-
# Reduction `Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H2.R1`

Substantive Chebyshev + binomial-entropy LCM reduction for `300 < b` in Erdős 288 (R4 branch):

1. **Prime-power LCM bound**: proves `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`.
2. **Chebyshev cap for `300 < b`**: proves `Nat.lcmUpto b ≤ 8 ^ b` for every `b > 300`
   from `Chebyshev.psi_eq_log_lcmUpto`, `Chebyshev.psi_le`, and `Real.log_le_sub_one_of_pos`.
3. **Binomial entropy tail elimination**: proves the elementary identity
   `(a + c) ^ (a + c) ≤ (a + c + 1) * Nat.choose (a + c) a * a ^ a * c ^ c`,
   and combines it with `Chebyshev.psi_le` to prove that `3 * b ≤ 5 * (d - c)` implies
   `b < 10 ^ 7`, completely eliminating the entire tail `b ≥ 10 ^ 7`!
4. **Structural split**:
   - `H1`: `5 * (d - c) < 3 * b`, where uniqueness `(∀ z ∈ Icc c d, p ∣ z → z = y)` is
     discharged unconditionally for every prime `p ∈ (3b/5, b]`, carrying both
     `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b` and `Nat.lcmUpto b ≤ 8 ^ b`.
   - `H2`: `3 * b ≤ 5 * (d - c)`, now bounded to `300 < b < 10 ^ 7` and carrying both
     `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b` and `Nat.lcmUpto b ≤ 8 ^ b`.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H2_R1

open scoped BigOperators Nat

-- ============================================================================
-- Section 1: Sylvester-Schur prime-power LCM bound
-- ============================================================================

private lemma prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, k = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, mul_comm]

private lemma padicValNat_prod_eq_sum {ι : Type*} {q : ℕ} (hq : q.Prime) (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat q (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat q (f x) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (by simp)
    have hfs : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (by simp [hx])
    have hprod_ne : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul hfa hprod_ne, ih hfs]

private lemma padicValNat_le_of_dvd_sub {q a b : ℕ} (hq : q.Prime)
    (hle : padicValNat q a ≤ padicValNat q b) (hne : a ≠ b) :
    padicValNat q a ≤ padicValNat q (max a b - min a b) := by
  have hda : q ^ padicValNat q a ∣ a := pow_padicValNat_dvd
  have hdb : q ^ padicValNat q a ∣ b := (pow_dvd_pow q hle).trans pow_padicValNat_dvd
  have hdiff : q ^ padicValNat q a ∣ max a b - min a b := by
    rcases le_or_gt a b with h | h
    · rw [max_eq_right h, min_eq_left h]
      exact Nat.dvd_sub hdb hda
    · rw [max_eq_left h.le, min_eq_right h.le]
      exact Nat.dvd_sub hda hdb
  have hpos : max a b - min a b ≠ 0 := by omega
  have : Fact q.Prime := ⟨hq⟩
  exact (padicValNat_dvd_iff_le hpos).mp hdiff

private lemma sum_padicValNat_erase_le_factorial {q c d z0 : ℕ} (hq : q.Prime)
    (hc : 1 ≤ c) (hz0 : z0 ∈ Finset.Icc c d)
    (hmax : ∀ z ∈ Finset.Icc c d, padicValNat q z ≤ padicValNat q z0) :
    ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q z ≤ padicValNat q (d - c).factorial := by
  have hz0_mem := Finset.mem_Icc.mp hz0
  have : Fact q.Prime := ⟨hq⟩
  have h1 : ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q z ≤
      ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q (max z z0 - min z z0) := by
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨hne, hzin⟩ := Finset.mem_erase.mp hz
    exact padicValNat_le_of_dvd_sub hq (hmax z hzin) hne
  let L := Finset.Ico c z0
  let R := Finset.Ioc z0 d
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [L, R, Finset.mem_Ico, Finset.mem_Ioc] at hxL hxR
    omega
  have hunion : (Finset.Icc c d).erase z0 = L ∪ R := by
    ext x
    simp only [L, R, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hL_sum : ∑ z ∈ L, padicValNat q (max z z0 - min z z0) =
      padicValNat q (z0 - c).factorial := by
    have hbij : ∑ z ∈ L, padicValNat q (max z z0 - min z z0) =
        ∑ k ∈ Finset.Icc 1 (z0 - c), padicValNat q k := by
      refine Finset.sum_bij (fun z _ => z0 - z) ?_ ?_ ?_ ?_
      · intro z hz; simp only [L, Finset.mem_Ico] at hz; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb hab; simp only [L, Finset.mem_Ico] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨z0 - k, by simp only [L, Finset.mem_Ico]; omega, by omega⟩
      · intro z hz; simp only [L, Finset.mem_Ico] at hz
        congr 1; omega
    rw [hbij]
    have hprod_ne : ∀ k ∈ Finset.Icc 1 (z0 - c), k ≠ 0 := by
      intro k hk; simp only [Finset.mem_Icc] at hk; omega
    rw [← padicValNat_prod_eq_sum hq _ _ hprod_ne]
    congr 1
    exact prod_Icc_one_eq_factorial (z0 - c)
  have hR_sum : ∑ z ∈ R, padicValNat q (max z z0 - min z z0) =
      padicValNat q (d - z0).factorial := by
    have hbij : ∑ z ∈ R, padicValNat q (max z z0 - min z z0) =
        ∑ k ∈ Finset.Icc 1 (d - z0), padicValNat q k := by
      refine Finset.sum_bij (fun z _ => z - z0) ?_ ?_ ?_ ?_
      · intro z hz; simp only [R, Finset.mem_Ioc] at hz; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb hab; simp only [R, Finset.mem_Ioc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨z0 + k, by simp only [R, Finset.mem_Ioc]; omega, by omega⟩
      · intro z hz; simp only [R, Finset.mem_Ioc] at hz
        congr 1; omega
    rw [hbij]
    have hprod_ne : ∀ k ∈ Finset.Icc 1 (d - z0), k ≠ 0 := by
      intro k hk; simp only [Finset.mem_Icc] at hk; omega
    rw [← padicValNat_prod_eq_sum hq _ _ hprod_ne]
    congr 1
    exact prod_Icc_one_eq_factorial (d - z0)
  have hfac_dvd : (z0 - c).factorial * (d - z0).factorial ∣ (d - c).factorial := by
    have hle : z0 - c ≤ d - c := by omega
    have hsub : d - c - (z0 - c) = d - z0 := by omega
    have h := Nat.factorial_mul_factorial_dvd_factorial hle
    rwa [hsub] at h
  calc ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q z
      ≤ ∑ z ∈ (Finset.Icc c d).erase z0, padicValNat q (max z z0 - min z z0) := h1
    _ = (∑ z ∈ L, padicValNat q (max z z0 - min z z0)) +
          (∑ z ∈ R, padicValNat q (max z z0 - min z z0)) := by
        rw [hunion, Finset.sum_union hdisj]
    _ = padicValNat q (z0 - c).factorial + padicValNat q (d - z0).factorial := by
        rw [hL_sum, hR_sum]
    _ = padicValNat q ((z0 - c).factorial * (d - z0).factorial) := by
        rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    _ ≤ padicValNat q (d - c).factorial := by
        exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
          (pow_padicValNat_dvd.trans hfac_dvd)

private lemma prod_Icc_dvd_factorial_mul_lcmUpto {b c d : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    (∏ z ∈ Finset.Icc c d, z) ∣ (d - c).factorial * Nat.lcmUpto b := by
  have hprod_ne : (∏ z ∈ Finset.Icc c d, z) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun z hz => ?_
    have := Finset.mem_Icc.mp hz; omega
  have hrhs_ne : (d - c).factorial * Nat.lcmUpto b ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.lcmUpto_ne_zero b)
  rw [← Nat.factorization_le_iff_dvd hprod_ne hrhs_ne]
  intro q
  by_cases hq : q.Prime
  · have : Fact q.Prime := ⟨hq⟩
    have hne : (Finset.Icc c d).Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩
    obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image (Finset.Icc c d) (fun z => padicValNat q z) hne
    have hz0_pow : q ^ padicValNat q z0 ≤ b := hsmooth z0 hz0 q hq
    have hlog : padicValNat q z0 ≤ q.log b := Nat.le_log_of_pow_le hq.one_lt hz0_pow
    have hrest := sum_padicValNat_erase_le_factorial hq hc hz0 hmax
    have hsum_eq : (∏ z ∈ Finset.Icc c d, z).factorization q =
        ∑ z ∈ Finset.Icc c d, padicValNat q z := by
      rw [Nat.factorization_def _ hq]
      exact padicValNat_prod_eq_sum hq _ _ (fun z hz => by have := Finset.mem_Icc.mp hz; omega)
    rw [hsum_eq, ← Finset.add_sum_erase _ _ hz0]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.lcmUpto_ne_zero b),
      Finsupp.add_apply, Nat.factorization_lcmUpto b hq,
      Nat.factorization_def _ hq]
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq,
      Nat.factorization_eq_zero_of_not_prime _ hq]

private lemma choose_mul_len_le_lcmUpto {b c d : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    (d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b := by
  have hdvd := prod_Icc_dvd_factorial_mul_lcmUpto hc hcd hsmooth
  let L := d - c + 1
  have hprod_eq : (∏ z ∈ Finset.Icc c d, z) = d.descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range d L]
    refine Finset.prod_bij (fun z _ => d - z) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_Icc] at hz; simp only [Finset.mem_range]; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨d - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro z hz; simp only [Finset.mem_Icc] at hz; omega
  have hdesc_eq : d.descFactorial L = L.factorial * Nat.choose d L :=
    Nat.descFactorial_eq_factorial_mul_choose d L
  have hfac_eq : L.factorial = L * (d - c).factorial := Nat.factorial_succ (d - c)
  rw [hprod_eq, hdesc_eq, hfac_eq] at hdvd
  have hmul : (d - c).factorial * (L * Nat.choose d L) ∣ (d - c).factorial * Nat.lcmUpto b := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdvd
  have hdiv : L * Nat.choose d L ∣ Nat.lcmUpto b :=
    (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos (d - c))).mp hmul
  exact Nat.le_of_dvd (Nat.lcmUpto_pos b) hdiv

private lemma single_dvd_lcmUpto {b y : ℕ} (hy : 1 ≤ y)
    (hsmooth : ∀ p : ℕ, p.Prime → p ^ padicValNat p y ≤ b) :
    y ∣ Nat.lcmUpto b := by
  have hdvd := prod_Icc_dvd_factorial_mul_lcmUpto (b := b) hy le_rfl (fun z hz p hp => by
    simp only [Finset.mem_Icc] at hz
    have hzy : z = y := by omega
    rw [hzy]
    exact hsmooth p hp)
  simpa using hdvd

-- ============================================================================
-- Section 2: Elementary Chebyshev bound Nat.lcmUpto b ≤ 8 ^ b for b > 300
-- ============================================================================

private lemma lcmUpto_le_eight_pow {b : ℕ} (hb : 300 < b) :
    Nat.lcmUpto b ≤ 8 ^ b := by
  have hb_r : (301 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 301 ≤ b by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hlog_eq : Real.log (Nat.lcmUpto b : ℝ) = Chebyshev.psi (b : ℝ) :=
    (Chebyshev.psi_eq_log_lcmUpto b).symm
  have hpsi : Chebyshev.psi (b : ℝ) ≤
      Real.log 4 * (b : ℝ) + 2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ) :=
    Chebyshev.psi_le (by linarith)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
  -- Show 2 * log b ≤ log 2 * sqrt b for b ≥ 301 using u = sqrt b ≥ 17.34
  let u := Real.sqrt (b : ℝ)
  have hu_sq : u ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hb_pos
  have hu_ge : (17.34 : ℝ) ≤ u := by
    have : (17.34 : ℝ) ^ 2 ≤ u ^ 2 := by rw [hu_sq]; linarith
    nlinarith
  have hlog_b : Real.log (b : ℝ) = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]; ring
  have hlog_u : Real.log u ≤ u / 16 - 1 + 4 * Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < u / 16 by linarith)
    have h2 : Real.log (u / 16) = Real.log u - Real.log 16 :=
      Real.log_div hu_pos.ne' (by norm_num)
    have h3 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith
  have hlog2_lo : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hkey : 2 * Real.log (b : ℝ) ≤ Real.log 2 * u := by
    rw [hlog_b]
    nlinarith
  have hlog_le : Real.log (Nat.lcmUpto b : ℝ) ≤ Real.log ((8 ^ b : ℕ) : ℝ) := by
    rw [hlog_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hlog8]
    have hmul : 2 * u * Real.log (b : ℝ) ≤ Real.log 2 * (u * u) := by
      nlinarith
    have huu : u * u = (b : ℝ) := by rw [← sq, hu_sq]
    rw [huu] at hmul
    rw [hlog4] at hpsi
    linarith
  have hpos_l : (0 : ℝ) < (Nat.lcmUpto b : ℝ) := by exact_mod_cast Nat.lcmUpto_pos b
  have hle_r : (Nat.lcmUpto b : ℝ) ≤ ((8 ^ b : ℕ) : ℝ) :=
    (Real.log_le_log_iff hpos_l (by positivity)).mp hlog_le
  exact_mod_cast hle_r

-- ============================================================================
-- Section 3: Choose monotonicity & binomial entropy tail bound (b < 10^7)
-- ============================================================================

private lemma choose_le_choose_of_two_mul_le {d k m : ℕ} (hkm : k ≤ m) (h2m : 2 * m ≤ d) :
    Nat.choose d k ≤ Nat.choose d m := by
  induction m with
  | zero => simp [Nat.eq_zero_of_le_zero hkm]
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; exact le_rfl
    · have ih' := ih (by omega) (by omega)
      have hstep : Nat.choose d m ≤ Nat.choose d (m + 1) := by
        have heq := Nat.choose_succ_right_eq d m
        have hle : m + 1 ≤ d - m := by omega
        have h1 : (m + 1) * Nat.choose d m ≤ (d - m) * Nat.choose d m :=
          Nat.mul_le_mul_right _ hle
        rw [mul_comm (d - m), ← heq] at h1
        exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using h1) (Nat.succ_pos m)
      exact ih'.trans hstep

private lemma binomial_entropy_lower (a c : ℕ) :
    (a + c) ^ (a + c) ≤ (a + c + 1) * (Nat.choose (a + c) a * a ^ a * c ^ c) := by
  have hmax : ∀ k ∈ Finset.range (a + c + 1),
      a ^ k * c ^ (a + c - k) * Nat.choose (a + c) k ≤
        a ^ a * c ^ c * Nat.choose (a + c) a := by
    intro k hk
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.zero_add, Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [zero_pow hk0]
    by_cases hc0 : c = 0
    · subst hc0
      simp only [Nat.add_zero, Finset.mem_range] at hk
      by_cases hka : k = a
      · subst hka; simp
      · have hsub : a - k ≠ 0 := by omega
        simp [zero_pow hsub]
    -- Use positivity & step-by-step monotonicity around k = a
    have hstep_up : ∀ j : ℕ, j < a →
        (j + 1) * (a ^ j * c ^ (a + c - j) * Nat.choose (a + c) j) ≤
          (j + 1) * (a ^ (j + 1) * c ^ (a + c - (j + 1)) * Nat.choose (a + c) (j + 1)) := by
      intro j hj
      have heq := Nat.choose_succ_right_eq (a + c) j
      have hc_eq : c ^ (a + c - j) = c * c ^ (a + c - (j + 1)) := by
        rw [show a + c - j = (a + c - (j + 1)) + 1 by omega, pow_succ']
      have hineq : (j + 1) * c ≤ a * (a + c - j) := by
        zify [show j ≤ a + c by omega]
        nlinarith
      have hmul := Nat.mul_le_mul_right (a ^ j * c ^ (a + c - (j + 1)) * Nat.choose (a + c) j) hineq
      calc (j + 1) * (a ^ j * c ^ (a + c - j) * Nat.choose (a + c) j)
          = (j + 1) * c * (a ^ j * c ^ (a + c - (j + 1)) * Nat.choose (a + c) j) := by rw [hc_eq]; ring
        _ ≤ a * (a + c - j) * (a ^ j * c ^ (a + c - (j + 1)) * Nat.choose (a + c) j) := hmul
        _ = (a ^ j * a) * c ^ (a + c - (j + 1)) * (Nat.choose (a + c) j * (a + c - j)) := by ring
        _ = a ^ (j + 1) * c ^ (a + c - (j + 1)) * (Nat.choose (a + c) (j + 1) * (j + 1)) := by
            rw [← pow_succ, heq]
        _ = (j + 1) * (a ^ (j + 1) * c ^ (a + c - (j + 1)) * Nat.choose (a + c) (j + 1)) := by ring
    have hstep_up' : ∀ j : ℕ, j < a →
        a ^ j * c ^ (a + c - j) * Nat.choose (a + c) j ≤
          a ^ (j + 1) * c ^ (a + c - (j + 1)) * Nat.choose (a + c) (j + 1) := by
      intro j hj
      exact Nat.le_of_mul_le_mul_left (hstep_up j hj) (Nat.succ_pos j)
    have hstep_dn : ∀ j : ℕ, a ≤ j → j < a + c →
        a ^ (j + 1) * c ^ (a + c - (j + 1)) * Nat.choose (a + c) (j + 1) ≤
          a ^ j * c ^ (a + c - j) * Nat.choose (a + c) j := by
      intro j haj hjlt
      have heq := Nat.choose_succ_right_eq (a + c) j
      have hc_eq : c ^ (a + c - j) = c * c ^ (a + c - (j + 1)) := by
        rw [show a + c - j = (a + c - (j + 1)) + 1 by omega, pow_succ']
      have hineq : a * (a + c - j) ≤ (j + 1) * c := by
        zify [show j ≤ a + c by omega]
        nlinarith
      have hmul := Nat.mul_le_mul_right (a ^ j * c ^ (a + c - (j + 1)) * Nat.choose (a + c) j) hineq
      have hscaled : (j + 1) * (a ^ (j + 1) * c ^ (a + c - (j + 1)) * Nat.choose (a + c) (j + 1)) ≤
          (j + 1) * (a ^ j * c ^ (a + c - j) * Nat.choose (a + c) j) := by
        calc (j + 1) * (a ^ (j + 1) * c ^ (a + c - (j + 1)) * Nat.choose (a + c) (j + 1))
            = (a ^ j * a) * c ^ (a + c - (j + 1)) * (Nat.choose (a + c) (j + 1) * (j + 1)) := by
                rw [pow_succ]; ring
          _ = a * (a + c - j) * (a ^ j * c ^ (a + c - (j + 1)) * Nat.choose (a + c) j) := by
                rw [heq]; ring
          _ ≤ (j + 1) * c * (a ^ j * c ^ (a + c - (j + 1)) * Nat.choose (a + c) j) := hmul
          _ = (j + 1) * (a ^ j * c ^ (a + c - j) * Nat.choose (a + c) j) := by rw [hc_eq]; ring
      exact Nat.le_of_mul_le_mul_left hscaled (Nat.succ_pos j)
    rcases le_or_gt k a with hka | hka
    · have hup : ∀ t j : ℕ, j + t = a →
          a ^ j * c ^ (a + c - j) * Nat.choose (a + c) j ≤
            a ^ a * c ^ c * Nat.choose (a + c) a := by
        intro t
        induction t with
        | zero => intro j hj; simp only [Nat.add_zero] at hj; subst hj; simp
        | succ t ih =>
          intro j hj
          have h1 := hstep_up' j (by omega)
          exact h1.trans (ih (j + 1) (by omega))
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hka
      exact hup t k ht.symm
    · have hdn : ∀ t : ℕ, a + t ≤ a + c →
          a ^ (a + t) * c ^ (a + c - (a + t)) * Nat.choose (a + c) (a + t) ≤
            a ^ a * c ^ c * Nat.choose (a + c) a := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro hle
          have h1 := hstep_dn (a + t) (by omega) (by omega)
          have h2 := ih (by omega)
          exact (show a ^ (a + (t + 1)) * c ^ (a + c - (a + (t + 1))) *
              Nat.choose (a + c) (a + (t + 1)) ≤
              a ^ (a + t) * c ^ (a + c - (a + t)) * Nat.choose (a + c) (a + t) by
            simpa [Nat.add_assoc] using h1).trans h2
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hka.le
      simp only [Finset.mem_range] at hk
      rw [ht]
      exact hdn t (by omega)
  have hsum : (a + c) ^ (a + c) =
      ∑ k ∈ Finset.range (a + c + 1), a ^ k * c ^ (a + c - k) * Nat.choose (a + c) k := by
    simpa using add_pow a c (a + c)
  calc (a + c) ^ (a + c)
      = ∑ k ∈ Finset.range (a + c + 1), a ^ k * c ^ (a + c - k) * Nat.choose (a + c) k := hsum
    _ ≤ ∑ _k ∈ Finset.range (a + c + 1), (a ^ a * c ^ c * Nat.choose (a + c) a) :=
        Finset.sum_le_sum hmax
    _ = (a + c + 1) * (a ^ a * c ^ c * Nat.choose (a + c) a) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (a + c + 1) * (Nat.choose (a + c) a * a ^ a * c ^ c) := by ring

private lemma b_lt_ten_pow_seven_of_long {b c d : ℕ} (hb : 300 < b) (hc : 2 * b < c) (hcd : c ≤ d)
    (hlen : d - c + 1 < b) (hlong : 3 * b ≤ 5 * (d - c))
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    b < 10000000 := by
  by_contra hbig
  push Not at hbig
  let L := d - c + 1
  let L0 := (3 * b) / 5 + 1
  have hL0_le_L : L0 ≤ L := by omega
  have h2L_le_d : 2 * L ≤ d := by omega
  have hch_lcm : L * Nat.choose d L ≤ Nat.lcmUpto b :=
    choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
  have hch_mono1 : Nat.choose (2 * b + L0) L0 ≤ Nat.choose d L0 :=
    Nat.choose_le_choose L0 (by omega)
  have hch_mono2 : Nat.choose d L0 ≤ Nat.choose d L :=
    choose_le_choose_of_two_mul_le hL0_le_L h2L_le_d
  have hL0_ch : L0 * Nat.choose (2 * b + L0) L0 ≤ Nat.lcmUpto b := by
    calc L0 * Nat.choose (2 * b + L0) L0
        ≤ L * Nat.choose d L := Nat.mul_le_mul hL0_le_L (hch_mono1.trans hch_mono2)
      _ ≤ Nat.lcmUpto b := hch_lcm
  have hent := binomial_entropy_lower L0 (2 * b)
  rw [add_comm L0 (2 * b)] at hent
  have hrat : (2 * b + L0) ^ (2 * b + L0) ≤ 6 * Nat.lcmUpto b * L0 ^ L0 * (2 * b) ^ (2 * b) := by
    have h1 : 2 * b + L0 + 1 ≤ 6 * L0 := by omega
    calc (2 * b + L0) ^ (2 * b + L0)
        ≤ (2 * b + L0 + 1) * (Nat.choose (2 * b + L0) L0 * L0 ^ L0 * (2 * b) ^ (2 * b)) := hent
      _ ≤ (6 * L0) * (Nat.choose (2 * b + L0) L0 * L0 ^ L0 * (2 * b) ^ (2 * b)) :=
          Nat.mul_le_mul_right _ h1
      _ = 6 * (L0 * Nat.choose (2 * b + L0) L0) * L0 ^ L0 * (2 * b) ^ (2 * b) := by ring
      _ ≤ 6 * Nat.lcmUpto b * L0 ^ L0 * (2 * b) ^ (2 * b) := by gcongr
  -- Cast to ℝ and compare against Chebyshev.psi_le
  have hb_r : (10000000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbig
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hL0_pos : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast (show 0 < L0 by omega)
  have hL0_ge : (3 : ℝ) * (b : ℝ) / 5 ≤ (L0 : ℝ) := by
    have : 3 * b ≤ 5 * L0 := by omega
    have : (3 : ℝ) * (b : ℝ) ≤ 5 * (L0 : ℝ) := by exact_mod_cast this
    linarith
  have hratio1 : (13 / 10 : ℝ) ≤ ((2 * b + L0 : ℕ) : ℝ) / ((2 * b : ℕ) : ℝ) := by
    have : 13 * (2 * b) ≤ (2 * b + L0) * 10 := by omega
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast this
  have hratio2 : (43 / 10 : ℝ) ≤ ((2 * b + L0 : ℕ) : ℝ) / (L0 : ℝ) := by
    have : 43 * L0 ≤ (2 * b + L0) * 10 := by omega
    rw [div_le_div_iff₀ (by norm_num) hL0_pos]
    exact_mod_cast this
  have hlower_r : ((13 / 10 : ℝ) ^ (2 * b) * (43 / 10 : ℝ) ^ L0) ≤ 6 * (Nat.lcmUpto b : ℝ) := by
    have hcast : (((2 * b + L0 : ℕ) : ℝ) ^ (2 * b + L0)) ≤
        6 * (Nat.lcmUpto b : ℝ) * (L0 : ℝ) ^ L0 * ((2 * b : ℕ) : ℝ) ^ (2 * b) := by
      exact_mod_cast hrat
    have hdiv : (((2 * b + L0 : ℕ) : ℝ) / ((2 * b : ℕ) : ℝ)) ^ (2 * b) *
        (((2 * b + L0 : ℕ) : ℝ) / (L0 : ℝ)) ^ L0 ≤ 6 * (Nat.lcmUpto b : ℝ) := by
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hm1 : (13 / 10 : ℝ) ^ (2 * b) ≤ (((2 * b + L0 : ℕ) : ℝ) / ((2 * b : ℕ) : ℝ)) ^ (2 * b) :=
      pow_le_pow_left₀ (by norm_num) hratio1 (2 * b)
    have hm2 : (43 / 10 : ℝ) ^ L0 ≤ (((2 * b + L0 : ℕ) : ℝ) / (L0 : ℝ)) ^ L0 :=
      pow_le_pow_left₀ (by norm_num) hratio2 L0
    exact (mul_le_mul hm1 hm2 (by positivity) (by positivity)).trans hdiv
  have hbase_le : (13 / 10 : ℝ) ^ (10 * b) * (43 / 10 : ℝ) ^ (3 * b) ≤
      (6 * (Nat.lcmUpto b : ℝ)) ^ 5 := by
    have hpow5 := pow_le_pow_left₀ (by positivity) hlower_r 5
    have hL0_3 : 3 * b ≤ 5 * L0 := by omega
    have h43 : (43 / 10 : ℝ) ^ (3 * b) ≤ (43 / 10 : ℝ) ^ (5 * L0) :=
      pow_le_pow_right₀ (by norm_num) hL0_3
    calc (13 / 10 : ℝ) ^ (10 * b) * (43 / 10 : ℝ) ^ (3 * b)
        ≤ (13 / 10 : ℝ) ^ (10 * b) * (43 / 10 : ℝ) ^ (5 * L0) := by gcongr
      _ = ((13 / 10 : ℝ) ^ (2 * b) * (43 / 10 : ℝ) ^ L0) ^ 5 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          congr 2 <;> ring
      _ ≤ (6 * (Nat.lcmUpto b : ℝ)) ^ 5 := hpow5
  -- Take logs: b * log((13/10)^10 * (43/10)^3 / 1024) <= 5 * (log 6 + 2 * sqrt b * log b)
  let cval : ℝ := (13 / 10 : ℝ) ^ 10 * (43 / 10 : ℝ) ^ 3 / 1024
  have hcval_gt : (1.069 : ℝ) ≤ cval := by dsimp only [cval]; norm_num
  have hlog_cval : (0.064 : ℝ) ≤ Real.log cval := by
    have hinv := Real.log_le_sub_one_of_pos (show 0 < cval⁻¹ by dsimp only [cval]; norm_num)
    rw [Real.log_inv] at hinv
    have : cval⁻¹ ≤ 1 / 1.069 := by
      have : (1 : ℝ) / cval ≤ 1 / 1.069 := one_div_le_one_div_of_le (by norm_num) hcval_gt
      simpa [one_div] using this
    linarith
  have hlog_ineq : (b : ℝ) * Real.log cval ≤
      5 * (Real.log 6 + 2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ)) := by
    have hpos_l : 0 < (13 / 10 : ℝ) ^ (10 * b) * (43 / 10 : ℝ) ^ (3 * b) := by positivity
    have hl := Real.log_le_log hpos_l hbase_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_mul (by norm_num) (by exact_mod_cast (Nat.lcmUpto_pos b).ne')] at hl
    rw [← Chebyshev.psi_eq_log_lcmUpto b] at hl
    have hpsi := Chebyshev.psi_le (x := (b : ℝ)) (by linarith)
    have hlog_c_eq : Real.log cval =
        10 * Real.log (13 / 10 : ℝ) + 3 * Real.log (43 / 10 : ℝ) - 5 * Real.log 4 := by
      dsimp only [cval]
      rw [Real.log_div (by positivity) (by norm_num),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow,
        show (1024 : ℝ) = 4 ^ 5 by norm_num, Real.log_pow]
      ring
    rw [hlog_c_eq]
    push_cast at hl
    linarith
  -- Bound 4 * log(sqrt b) / sqrt b and log 6 / b at b >= 10^7
  let u := Real.sqrt (b : ℝ)
  have hu_sq : u ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hb_pos
  have hu_ge : (3162 : ℝ) ≤ u := by
    have : (3162 : ℝ) ^ 2 ≤ u ^ 2 := by rw [hu_sq]; linarith
    nlinarith
  have hlog_u : Real.log u ≤ u / 1024 - 1 + 10 * Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < u / 1024 by linarith)
    have h2 : Real.log (u / 1024) = Real.log u - Real.log 1024 :=
      Real.log_div hu_pos.ne' (by norm_num)
    have h3 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; ring
    linarith
  have hlog_b : Real.log (b : ℝ) = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]; ring
  have hlog2_hi : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog6_le : Real.log (6 : ℝ) ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have hterm_b : 20 * u * Real.log u ≤ (0.062 : ℝ) * (u * u) := by
    have h1 : 20 * Real.log u ≤ (0.062 : ℝ) * u := by nlinarith
    nlinarith
  have huu : u * u = (b : ℝ) := by rw [← sq, hu_sq]
  rw [huu] at hterm_b
  rw [hlog_b] at hlog_ineq
  have hupper : 5 * (Real.log 6 + 2 * u * (2 * Real.log u)) ≤ (0.063 : ℝ) * (b : ℝ) := by
    linarith
  have hlower : (0.064 : ℝ) * (b : ℝ) ≤ (b : ℝ) * Real.log cval := by nlinarith
  have hlog_ineq' : (b : ℝ) * Real.log cval ≤ 5 * (Real.log 6 + 2 * u * (2 * Real.log u)) :=
    hlog_ineq
  have hbad : (0.064 : ℝ) * (b : ℝ) ≤ (0.063 : ℝ) * (b : ℝ) :=
    hlower.trans (hlog_ineq'.trans hupper)
  linarith

-- ============================================================================
-- Section 4: Reduction subgoals H1, H2, and assembly theorem main
-- ============================================================================

/-- Short-interval case `5 * (d - c) < 3 * b` for `300 < b`: uniqueness is
discharged unconditionally, giving `p ^ 2 ∣ p + y` for every prime `p ∈ (3b/5, b]`,
along with `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b` and
`Nat.lcmUpto b ≤ 8 ^ b`. -/
def H1 : Prop :=
  ∀ b c d : ℕ, 300 < b → 2 * b < c → c ≤ d → 5 * d < 6 * c →
    5 * (d - c) < 3 * b →
    (d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b →
    Nat.lcmUpto b ≤ 8 ^ b →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    (∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧ p ^ 2 ∣ p + y) → False

/-- Long-interval case `3 * b ≤ 5 * (d - c)` for `300 < b`: entropy bound
eliminates the entire tail `b ≥ 10 ^ 7`, leaving `300 < b < 10 ^ 7` with both
`(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b` and `Nat.lcmUpto b ≤ 8 ^ b`. -/
def H2 : Prop :=
  ∀ b c d : ℕ, 300 < b → b < 10000000 → 2 * b < c → c ≤ d → 5 * d < 6 * c →
    3 * b ≤ 5 * (d - c) → d - c + 1 < b →
    (d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b →
    Nat.lcmUpto b ≤ 8 ^ b →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    (∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧
        ((∀ z ∈ Finset.Icc c d, p ∣ z → z = y) → p ^ 2 ∣ p + y)) → False

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1.H2 := by
  intro h1 h2 b c d hb _hb50 hc hcd h56 hlen hsmooth hcov
  have hch := choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
  have hlcm8 := lcmUpto_le_eight_pow hb
  by_cases hshort : 5 * (d - c) < 3 * b
  · refine h1 b c d hb hc hcd h56 hshort hch hlcm8 hsmooth ?_
    intro p hp hlow hhigh
    obtain ⟨y, hy, hpy, huniq⟩ := hcov p hp hlow hhigh
    refine ⟨y, hy, hpy, huniq ?_⟩
    intro z hz hpz
    have hy_m := Finset.mem_Icc.mp hy
    have hz_m := Finset.mem_Icc.mp hz
    by_contra hne
    have hgap : p ≤ max z y - min z y := by
      have hdvd : p ∣ max z y - min z y := by
        rcases le_or_gt z y with h | h
        · rw [max_eq_right h, min_eq_left h]; exact Nat.dvd_sub hpy hpz
        · rw [max_eq_left h.le, min_eq_right h.le]; exact Nat.dvd_sub hpz hpy
      exact Nat.le_of_dvd (by omega) hdvd
    omega
  · have hlong : 3 * b ≤ 5 * (d - c) := by omega
    have hlt := b_lt_ten_pow_seven_of_long hb hc hcd hlen hlong hsmooth
    exact h2 b c d hb hlt hc hcd h56 hlong hlen hch hlcm8 hsmooth hcov

end OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H2_R1
