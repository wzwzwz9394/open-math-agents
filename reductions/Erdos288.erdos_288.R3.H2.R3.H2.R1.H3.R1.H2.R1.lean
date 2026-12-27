import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos288.erdos_288.R3.H2.R3.H2.R1.H3.R1.H2.R1
-- Credit: @justinehler

/-
# Reduction `Erdos288.erdos_288.R3.H2.R3.H2.R1.H3.R1.H2.R1`

Substantive Chebyshev + Sylvester-Schur LCM reduction for `300 < b` in Erdős 288:

1. **Prime-power LCM bound**: from `∀ z ∈ Finset.Icc c d, ∀ p, p.Prime → p ^ padicValNat p z ≤ b`,
   picking for each prime `q` an element `z0 ∈ [c, d]` maximizing `padicValNat q z0` yields
   `(∏ z ∈ Finset.Icc c d, z) ∣ (d - c).factorial * Nat.lcmUpto b`,
   and cancelling `(d - c).factorial` gives
   `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`.
2. **Chebyshev cap for `300 < b`**: from `Chebyshev.psi_eq_log_lcmUpto`, `Chebyshev.psi_le`,
   and `Real.log_le_sub_one_of_pos`, proves `Nat.lcmUpto b ≤ 8 ^ b` for every `b > 300`.
3. **Interval length halving**: combining `(1)` and `(2)` with `2 ^ L * L! ≤ L ^ L` (`L ≥ 6`)
   and `2 * b * (2 * b - 3) ≤ 9 * d` cuts `3 * (d - c) < 2 * b` in half to
   `3 * (d - c + 1) ≤ b` for all `b > 300`.
4. **Structural split**: separates the singleton divisor case `c = d` (`H1`, carrying
   `y ∣ Nat.lcmUpto b`) from the multi-element case `c < d` (`H2`, carrying
   `3 * (d - c + 1) ≤ b`, `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`,
   and `Nat.lcmUpto b ≤ 8 ^ b`).
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1_H2_R1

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
-- Section 3: Elementary factorial lower bound and length halving 3 * L ≤ b
-- ============================================================================

private lemma two_mul_pow_le_succ_pow {k : ℕ} (hk : 1 ≤ k) :
    2 * k ^ k ≤ (k + 1) ^ k := by
  have h : (k + 1) ^ k = ∑ m ∈ Finset.range (k + 1), k ^ m * 1 ^ (k - m) * Nat.choose k m := by
    simpa using add_pow k 1 k
  have hsub : ({k, k - 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]; omega
  have hne : k ≠ k - 1 := by omega
  have hsum_le : ∑ m ∈ ({k, k - 1} : Finset ℕ), k ^ m * 1 ^ (k - m) * Nat.choose k m ≤
      ∑ m ∈ Finset.range (k + 1), k ^ m * 1 ^ (k - m) * Nat.choose k m :=
    Finset.sum_le_sum_of_subset hsub
  rw [← h, Finset.sum_pair hne] at hsum_le
  have hterm1 : k ^ k * 1 ^ (k - k) * Nat.choose k k = k ^ k := by simp
  have hterm2 : k ^ (k - 1) * 1 ^ (k - (k - 1)) * Nat.choose k (k - 1) = k ^ k := by
    have h1 : k - (k - 1) = 1 := by omega
    rw [h1, one_pow, mul_one, Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1),
      Nat.choose_one_right]
    rw [show k ^ k = k ^ ((k - 1) + 1) by congr 1; omega, pow_succ]
  linarith

private lemma two_pow_mul_factorial_le_pow {L : ℕ} (hL : 6 ≤ L) :
    2 ^ L * L.factorial ≤ L ^ L := by
  induction L with
  | zero => omega
  | succ k ih =>
    by_cases h6 : k = 5
    · subst h6; norm_num
    · have ih' := ih (by omega)
      have hbern := two_mul_pow_le_succ_pow (k := k) (by omega)
      rw [pow_succ 2 k, Nat.factorial_succ, pow_succ (k + 1) k]
      calc 2 ^ k * 2 * ((k + 1) * k.factorial)
          = (k + 1) * (2 * (2 ^ k * k.factorial)) := by ring
        _ ≤ (k + 1) * (2 * k ^ k) := by gcongr
        _ ≤ (k + 1) * (k + 1) ^ k := by gcongr
        _ = (k + 1) ^ k * (k + 1) := by ring

private lemma two_mul_sub_pow_le_choose {d L : ℕ} (hL : 6 ≤ L) (hLd : L ≤ d) :
    (2 * (d - L)) ^ L ≤ L ^ L * Nat.choose d L := by
  have hdesc : (d - L) ^ L ≤ d.descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    have h1 : (d - L) ^ L = ∏ _i ∈ Finset.range L, (d - L) := by simp
    rw [h1]
    exact Finset.prod_le_prod' fun i hi => by simp only [Finset.mem_range] at hi; omega
  have hfac := two_pow_mul_factorial_le_pow hL
  calc (2 * (d - L)) ^ L = 2 ^ L * (d - L) ^ L := mul_pow 2 (d - L) L
    _ ≤ 2 ^ L * d.descFactorial L := Nat.mul_le_mul_left _ hdesc
    _ = (2 ^ L * L.factorial) * Nat.choose d L := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ L ^ L * Nat.choose d L := Nat.mul_le_mul_right _ hfac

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

private lemma len_le_third_b {b c d : ℕ} (hb : 300 < b) (hc : 2 * b < c) (hcd : c ≤ d)
    (hlen : 3 * (d - c) < 2 * b) (hquad : 2 * b * (2 * b - 3) ≤ 9 * d)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    3 * (d - c + 1) ≤ b := by
  by_contra hbig
  push Not at hbig
  let L := d - c + 1
  let L0 := b / 3 + 1
  have hL0_le_L : L0 ≤ L := by omega
  have hL0_ge : 101 ≤ L0 := by omega
  have h2L_le_d : 2 * L ≤ d := by
    have h3L : 3 * L ≤ 2 * b + 3 := by omega
    zify [show 3 ≤ 2 * b by omega] at hquad
    nlinarith
  have hch_lcm : L * Nat.choose d L ≤ Nat.lcmUpto b :=
    choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
  have hch_mono : Nat.choose d L0 ≤ Nat.choose d L :=
    choose_le_choose_of_two_mul_le hL0_le_L h2L_le_d
  have hL0_ch : L0 * Nat.choose d L0 ≤ 8 ^ b := by
    calc L0 * Nat.choose d L0 ≤ L * Nat.choose d L := Nat.mul_le_mul hL0_le_L hch_mono
      _ ≤ Nat.lcmUpto b := hch_lcm
      _ ≤ 8 ^ b := lcmUpto_le_eight_pow hb
  have hpow_le : L0 * (2 * (d - L0)) ^ L0 ≤ L0 ^ L0 * 8 ^ b := by
    have h1 := two_mul_sub_pow_le_choose (d := d) (L := L0) (by omega) (by omega)
    calc L0 * (2 * (d - L0)) ^ L0
        ≤ L0 * (L0 ^ L0 * Nat.choose d L0) := Nat.mul_le_mul_left _ h1
      _ = L0 ^ L0 * (L0 * Nat.choose d L0) := by ring
      _ ≤ L0 ^ L0 * 8 ^ b := Nat.mul_le_mul_left _ hL0_ch
  have h512 : 512 * L0 ≤ 2 * (d - L0) := by
    have h3L0 : 3 * L0 ≤ b + 3 := by omega
    have hL0d : L0 ≤ d := by omega
    zify [show 3 ≤ 2 * b by omega, hL0d] at hquad ⊢
    nlinarith
  have hb_lt_3L0 : b < 3 * L0 := by omega
  have h8_lt : 8 ^ b < 512 ^ L0 := by
    calc 8 ^ b < 8 ^ (3 * L0) := Nat.pow_lt_pow_right (by norm_num) hb_lt_3L0
      _ = (8 ^ 3) ^ L0 := by rw [pow_mul]
      _ = 512 ^ L0 := by norm_num
  have hgt : L0 ^ L0 * 8 ^ b < L0 * (2 * (d - L0)) ^ L0 := by
    have h1 : 8 ^ b * L0 ^ L0 < (512 * L0) ^ L0 := by
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_right h8_lt (pow_pos (by omega) L0)
    calc L0 ^ L0 * 8 ^ b = 8 ^ b * L0 ^ L0 := mul_comm _ _
      _ < (512 * L0) ^ L0 := h1
      _ ≤ (2 * (d - L0)) ^ L0 := Nat.pow_le_pow_left h512 L0
      _ ≤ L0 * (2 * (d - L0)) ^ L0 := Nat.le_mul_of_pos_left _ (by omega)
  exact not_lt.mpr hpow_le hgt

-- ============================================================================
-- Section 4: Reduction subgoals H1, H2, and assembly theorem main
-- ============================================================================

/-- Singleton case `c = d` for `300 < b`: a single `b`-power-smooth integer
`y ∣ Nat.lcmUpto b` with `2 * b < y`, `2 * b * (2 * b - 3) ≤ 9 * y`, and
`Nat.lcmUpto b ≤ 8 ^ b` misses `p ^ 2 ∣ p + y` for some prime `p ∈ (2b/3, b]`. -/
def H1 : Prop :=
  ∀ b y : ℕ, 300 < b → 2 * b < y →
    2 * b * (2 * b - 3) ≤ 9 * y →
    y ∣ Nat.lcmUpto b →
    Nat.lcmUpto b ≤ 8 ^ b →
    (∀ p : ℕ, p.Prime → p ^ padicValNat p y ≤ b) →
    ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p ∧ ¬ p ^ 2 ∣ p + y

/-- Multi-element case `c < d` for `300 < b`: interval length halved from
`3 * (d - c) < 2 * b` to `3 * (d - c + 1) ≤ b`, carrying both
`(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b` and
`Nat.lcmUpto b ≤ 8 ^ b`. -/
def H2 : Prop :=
  ∀ b c d : ℕ, 300 < b → 2 * b < c → c < d →
    3 * (d - c + 1) ≤ b →
    2 * b * (2 * b - 3) ≤ 9 * d →
    (d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b →
    Nat.lcmUpto b ≤ 8 ^ b →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p ∧
      ∀ y ∈ Finset.Icc c d, ¬ p ^ 2 ∣ p + y

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 b c d hb _hb50 hc hcd hlen hquad hsmooth
  have hlcm8 : Nat.lcmUpto b ≤ 8 ^ b := lcmUpto_le_eight_pow hb
  by_cases heq : c = d
  · subst heq
    have hsm_c : ∀ p : ℕ, p.Prime → p ^ padicValNat p c ≤ b :=
      fun p hp => hsmooth c (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) p hp
    have hdvd : c ∣ Nat.lcmUpto b := single_dvd_lcmUpto (by omega) hsm_c
    obtain ⟨p, hp, hpb, htop, hmiss⟩ := h1 b c hb hc hquad hdvd hlcm8 hsm_c
    refine ⟨p, hp, hpb, htop, fun y hy => ?_⟩
    simp only [Finset.mem_Icc] at hy
    have : y = c := by omega
    rw [this]
    exact hmiss
  · have hlt : c < d := lt_of_le_of_ne hcd heq
    have h3 := len_le_third_b hb hc hcd hlen hquad hsmooth
    have hch := choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
    exact h2 b c d hb hc hlt h3 hquad hch hlcm8 hsmooth

end OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1_H2_R1
