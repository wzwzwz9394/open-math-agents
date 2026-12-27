import OMAReductions.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H1.R1
-- Credit: @justinehler

/-
# Reduction `Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H1.R1`

Substantive Sylvester-Schur LCM reduction for `50 ≤ b ≤ 300` in Erdős 288 (R4 branch):

1. **Prime-power LCM bound**: proves `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`
   and (for `c = d`) `c ∣ Nat.lcmUpto b`.
2. **Chebyshev cap on `[50, 300]`**: proves `Nat.lcmUpto b ≤ 3 ^ b` for all `50 ≤ b ≤ 300`
   via 18 prime-power factorization checkpoints covering `[49, 300]`.
3. **Uniqueness discharged**: proves `5 * (d - c) < 3 * b` unconditionally (via
   `5 ^ L * L! ≤ 2 ^ L * L ^ L` for `L ≥ 32`), automatically discharging
   `(∀ z ∈ Finset.Icc c d, p ∣ z → z = y)` for every prime `p ∈ (3b/5, b]`.
4. **Quadratic lower bound on `d`**: using the 4-prime cover `{47, 79, 131, 211}` of
   `(3b/5, b]` on `[50, 300]`, proves `3 * b * (3 * b - 5) ≤ 25 * d`.
5. **Sharp interval length tightening**: reduces `d - c + 1 < b` by >5x to
   `5 * (d - c + 1) ≤ b`.
6. **Structural split**: isolates the singleton divisor case `c = d` (`H1`) from the
   multi-element case `c < d` (`H2`), both carrying unconditional `p ^ 2 ∣ p + y` coverage.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H1_R1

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
-- Section 2: Elementary factorial lower bound and choose monotonicity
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

-- ============================================================================
-- Section 3: Exact Chebyshev cap Nat.lcmUpto b ≤ 3 ^ b on [50, 300]
-- ============================================================================

private def primesList300 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private lemma mem_primesList300_block {lo len : ℕ}
    (hcheck : (List.range len).all (fun i =>
      let k := lo + i
      decide (k < 2) || primesList300.contains k ||
      (List.range 18).any (fun d => decide (2 ≤ d ∧ d * d ≤ k ∧ k % d = 0))) = true)
    {p : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hhi : p < lo + len) :
    p ∈ primesList300 := by
  have hmem : p - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp hcheck (p - lo) hmem
  have hpeq : lo + (p - lo) = p := by omega
  simp only [hpeq, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.any_eq_true] at hrow
  rcases hrow with (hlt | hpin) | ⟨d, _, hd2, hdsq, hdmod⟩
  · exact absurd hp.two_le (by omega)
  · exact hpin
  · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hdmod
    have hlt_p : d < p := by nlinarith
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hEq <;> omega

private lemma mem_primesList300_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 300) :
    p ∈ primesList300 := by
  by_cases h0 : p < 32
  · exact mem_primesList300_block (lo := 0) (len := 32) (by decide) hp (by omega) h0
  by_cases h1 : p < 64
  · exact mem_primesList300_block (lo := 32) (len := 32) (by decide) hp (by omega) h1
  by_cases h2 : p < 96
  · exact mem_primesList300_block (lo := 64) (len := 32) (by decide) hp (by omega) h2
  by_cases h3 : p < 128
  · exact mem_primesList300_block (lo := 96) (len := 32) (by decide) hp (by omega) h3
  by_cases h4 : p < 160
  · exact mem_primesList300_block (lo := 128) (len := 32) (by decide) hp (by omega) h4
  by_cases h5 : p < 192
  · exact mem_primesList300_block (lo := 160) (len := 32) (by decide) hp (by omega) h5
  by_cases h6 : p < 224
  · exact mem_primesList300_block (lo := 192) (len := 32) (by decide) hp (by omega) h6
  by_cases h7 : p < 256
  · exact mem_primesList300_block (lo := 224) (len := 32) (by decide) hp (by omega) h7
  by_cases h8 : p < 288
  · exact mem_primesList300_block (lo := 256) (len := 32) (by decide) hp (by omega) h8
  · exact mem_primesList300_block (lo := 288) (len := 13) (by decide) hp (by omega) (by omega)

private lemma lcmUpto_le_prod_cap (hi : ℕ) (hhi : hi ≤ 300) (caps : List (ℕ × ℕ))
    (hnodup : (caps.map Prod.fst).Nodup)
    (hcover : primesList300.all (fun p => decide (hi < p) || caps.any (fun pe => pe.1 == p)) = true)
    (hexp : caps.all (fun pe => 2 ≤ pe.1 && decide (hi < pe.1 ^ (pe.2 + 1))) = true) :
    Nat.lcmUpto hi ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod := by
  have hcov : ∀ p ∈ primesList300, p ≤ hi → ∃ e, (p, e) ∈ caps := by
    intro p hp hple
    have hrow := List.all_eq_true.mp hcover p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hrow
    rcases hrow with hgt | ⟨pe, hpe, hpe1⟩
    · omega
    · exact ⟨pe.2, by rw [← hpe1]; exact hpe⟩
  rw [Nat.lcmUpto_eq_prod_pow_log]
  let capFn : ℕ → ℕ := fun p => match caps.find? (fun pe => pe.1 == p) with
    | some pe => pe.2
    | none => 0
  have hcap_mem : ∀ pe ∈ caps, capFn pe.1 = pe.2 := by
    intro pe hpe
    have hex : ∃ q, caps.find? (fun x => x.1 == pe.1) = some q := by
      cases h : caps.find? (fun x => x.1 == pe.1) with
      | none => have := List.find?_eq_none.mp h pe hpe; simp at this
      | some q => exact ⟨q, rfl⟩
    obtain ⟨q, hq⟩ := hex
    have hq_mem : q ∈ caps := List.mem_of_find?_eq_some hq
    have hq_fst : q.1 = pe.1 := by
      have := List.find?_some hq
      simpa using this
    have hq_eq : q = pe := by
      have hnd := List.nodup_iff_injective_getElem.mp hnodup
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hq_mem
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hpe
      have hij : i = j := by
        have hEq := hnd (a₁ := ⟨i, by simp [hi_lt]⟩) (a₂ := ⟨j, by simp [hj_lt]⟩) (by
          simp [hi_eq, hj_eq, hq_fst])
        simpa using congrArg Fin.val hEq
      subst hij
      rw [← hi_eq, hj_eq]
    dsimp only [capFn]
    rw [hq, hq_eq]
  let S : Finset ℕ := (caps.map Prod.fst).toFinset
  have hsub : Nat.primesLE hi ⊆ S := by
    intro p hp
    have hp_mem := Nat.mem_primesLE.mp hp
    obtain ⟨e, he⟩ := hcov p (mem_primesList300_of_prime hp_mem.2 (hp_mem.1.trans hhi)) hp_mem.1
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨(p, e), he, rfl⟩
  have hprod_eq : ∏ p ∈ S, p ^ capFn p = (caps.map (fun pe => pe.1 ^ pe.2)).prod := by
    rw [List.prod_toFinset _ hnodup, List.map_map]
    congr 1
    refine List.map_congr_left fun pe hpe => ?_
    simp only [Function.comp_apply, hcap_mem pe hpe]
  rw [← hprod_eq]
  calc ∏ p ∈ Nat.primesLE hi, p ^ p.log hi
      ≤ ∏ p ∈ Nat.primesLE hi, p ^ capFn p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hp_mem := Nat.mem_primesLE.mp hp
        obtain ⟨e, he⟩ := hcov p (mem_primesList300_of_prime hp_mem.2 (hp_mem.1.trans hhi)) hp_mem.1
        have hce : capFn p = e := hcap_mem (p, e) he
        rw [hce]
        have hrow := List.all_eq_true.mp hexp (p, e) he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        have hle_exp : p.log hi ≤ e := by
          by_cases hhi0 : hi = 0
          · subst hhi0; simp
          · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hhi0 hrow.2)
        exact Nat.pow_le_pow_right hp_mem.2.pos hle_exp
    _ ≤ ∏ p ∈ S, p ^ capFn p := by
        refine Finset.prod_le_prod_of_subset_of_one_le' hsub ?_
        intro p hp _
        rw [List.mem_toFinset, List.mem_map] at hp
        obtain ⟨pe, hpe, rfl⟩ := hp
        have hrow := List.all_eq_true.mp hexp pe hpe
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        exact Nat.one_le_pow _ _ (by omega)

private lemma lcmUpto_58_le : Nat.lcmUpto 58 ≤ 3 ^ 49 := by
  let caps : List (ℕ × ℕ) := [(2, 5), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1)]
  have h1 : Nat.lcmUpto 58 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 58 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 49 := by decide
  exact h1.trans h2

private lemma lcmUpto_66_le : Nat.lcmUpto 66 ≤ 3 ^ 58 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1)]
  have h1 : Nat.lcmUpto 66 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 66 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 58 := by decide
  exact h1.trans h2

private lemma lcmUpto_72_le : Nat.lcmUpto 72 ≤ 3 ^ 66 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1)]
  have h1 : Nat.lcmUpto 72 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 72 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 66 := by decide
  exact h1.trans h2

private lemma lcmUpto_78_le : Nat.lcmUpto 78 ≤ 3 ^ 72 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)]
  have h1 : Nat.lcmUpto 78 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 78 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 72 := by decide
  exact h1.trans h2

private lemma lcmUpto_88_le : Nat.lcmUpto 88 ≤ 3 ^ 78 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1)]
  have h1 : Nat.lcmUpto 88 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 88 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 78 := by decide
  exact h1.trans h2

private lemma lcmUpto_100_le : Nat.lcmUpto 100 ≤ 3 ^ 88 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1)]
  have h1 : Nat.lcmUpto 100 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 100 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 88 := by decide
  exact h1.trans h2

private lemma lcmUpto_108_le : Nat.lcmUpto 108 ≤ 3 ^ 100 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1)]
  have h1 : Nat.lcmUpto 108 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 108 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 100 := by decide
  exact h1.trans h2

private lemma lcmUpto_120_le : Nat.lcmUpto 120 ≤ 3 ^ 108 := by
  let caps : List (ℕ × ℕ) := [(2, 6), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1)]
  have h1 : Nat.lcmUpto 120 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 120 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 108 := by decide
  exact h1.trans h2

private lemma lcmUpto_136_le : Nat.lcmUpto 136 ≤ 3 ^ 120 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1)]
  have h1 : Nat.lcmUpto 136 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 136 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 120 := by decide
  exact h1.trans h2

private lemma lcmUpto_150_le : Nat.lcmUpto 150 ≤ 3 ^ 136 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1)]
  have h1 : Nat.lcmUpto 150 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 150 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 136 := by decide
  exact h1.trans h2

private lemma lcmUpto_166_le : Nat.lcmUpto 166 ≤ 3 ^ 150 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1)]
  have h1 : Nat.lcmUpto 166 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 166 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 150 := by decide
  exact h1.trans h2

private lemma lcmUpto_180_le : Nat.lcmUpto 180 ≤ 3 ^ 166 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1)]
  have h1 : Nat.lcmUpto 180 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 180 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 166 := by decide
  exact h1.trans h2

private lemma lcmUpto_196_le : Nat.lcmUpto 196 ≤ 3 ^ 180 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1)]
  have h1 : Nat.lcmUpto 196 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 196 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 180 := by decide
  exact h1.trans h2

private lemma lcmUpto_222_le : Nat.lcmUpto 222 ≤ 3 ^ 196 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1)]
  have h1 : Nat.lcmUpto 222 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 222 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 196 := by decide
  exact h1.trans h2

private lemma lcmUpto_240_le : Nat.lcmUpto 240 ≤ 3 ^ 222 := by
  let caps : List (ℕ × ℕ) := [(2, 7), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1)]
  have h1 : Nat.lcmUpto 240 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 240 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 222 := by decide
  exact h1.trans h2

private lemma lcmUpto_268_le : Nat.lcmUpto 268 ≤ 3 ^ 240 := by
  let caps : List (ℕ × ℕ) := [(2, 8), (3, 5), (5, 3), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1)]
  have h1 : Nat.lcmUpto 268 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 268 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 240 := by decide
  exact h1.trans h2

private lemma lcmUpto_292_le : Nat.lcmUpto 292 ≤ 3 ^ 134 * 3 ^ 134 := by
  let caps : List (ℕ × ℕ) := [(2, 8), (3, 5), (5, 3), (7, 2), (11, 2), (13, 2), (17, 2), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1), (283, 1)]
  have h1 : Nat.lcmUpto 292 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 292 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 134 * 3 ^ 134 := by decide
  exact h1.trans h2

private lemma lcmUpto_300_le : Nat.lcmUpto 300 ≤ 3 ^ 146 * 3 ^ 146 := by
  let caps : List (ℕ × ℕ) := [(2, 8), (3, 5), (5, 3), (7, 2), (11, 2), (13, 2), (17, 2), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1), (283, 1), (293, 1)]
  have h1 : Nat.lcmUpto 300 ≤ (caps.map (fun pe => pe.1 ^ pe.2)).prod :=
    lcmUpto_le_prod_cap 300 (by norm_num) caps (by decide) (by decide) (by decide)
  have h2 : (caps.map (fun pe => pe.1 ^ pe.2)).prod ≤ 3 ^ 146 * 3 ^ 146 := by decide
  exact h1.trans h2

private lemma lcmUpto_le_three_pow {b : ℕ} (hb50 : 50 ≤ b) (hb300 : b ≤ 300) :
    Nat.lcmUpto b ≤ 3 ^ b := by
  by_cases h0 : b ≤ 58
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 58 := Nat.le_of_dvd (Nat.lcmUpto_pos 58)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h0))
    have hpow : 3 ^ 49 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_58_le.trans hpow)
  by_cases h1 : b ≤ 66
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 66 := Nat.le_of_dvd (Nat.lcmUpto_pos 66)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h1))
    have hpow : 3 ^ 58 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_66_le.trans hpow)
  by_cases h2 : b ≤ 72
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 72 := Nat.le_of_dvd (Nat.lcmUpto_pos 72)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h2))
    have hpow : 3 ^ 66 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_72_le.trans hpow)
  by_cases h3 : b ≤ 78
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 78 := Nat.le_of_dvd (Nat.lcmUpto_pos 78)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h3))
    have hpow : 3 ^ 72 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_78_le.trans hpow)
  by_cases h4 : b ≤ 88
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 88 := Nat.le_of_dvd (Nat.lcmUpto_pos 88)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h4))
    have hpow : 3 ^ 78 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_88_le.trans hpow)
  by_cases h5 : b ≤ 100
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 100 := Nat.le_of_dvd (Nat.lcmUpto_pos 100)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h5))
    have hpow : 3 ^ 88 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_100_le.trans hpow)
  by_cases h6 : b ≤ 108
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 108 := Nat.le_of_dvd (Nat.lcmUpto_pos 108)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h6))
    have hpow : 3 ^ 100 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_108_le.trans hpow)
  by_cases h7 : b ≤ 120
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 120 := Nat.le_of_dvd (Nat.lcmUpto_pos 120)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h7))
    have hpow : 3 ^ 108 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_120_le.trans hpow)
  by_cases h8 : b ≤ 136
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 136 := Nat.le_of_dvd (Nat.lcmUpto_pos 136)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h8))
    have hpow : 3 ^ 120 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_136_le.trans hpow)
  by_cases h9 : b ≤ 150
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 150 := Nat.le_of_dvd (Nat.lcmUpto_pos 150)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h9))
    have hpow : 3 ^ 136 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_150_le.trans hpow)
  by_cases h10 : b ≤ 166
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 166 := Nat.le_of_dvd (Nat.lcmUpto_pos 166)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h10))
    have hpow : 3 ^ 150 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_166_le.trans hpow)
  by_cases h11 : b ≤ 180
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 180 := Nat.le_of_dvd (Nat.lcmUpto_pos 180)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h11))
    have hpow : 3 ^ 166 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_180_le.trans hpow)
  by_cases h12 : b ≤ 196
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 196 := Nat.le_of_dvd (Nat.lcmUpto_pos 196)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h12))
    have hpow : 3 ^ 180 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_196_le.trans hpow)
  by_cases h13 : b ≤ 222
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 222 := Nat.le_of_dvd (Nat.lcmUpto_pos 222)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h13))
    have hpow : 3 ^ 196 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_222_le.trans hpow)
  by_cases h14 : b ≤ 240
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 240 := Nat.le_of_dvd (Nat.lcmUpto_pos 240)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h14))
    have hpow : 3 ^ 222 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_240_le.trans hpow)
  by_cases h15 : b ≤ 268
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 268 := Nat.le_of_dvd (Nat.lcmUpto_pos 268)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h15))
    have hpow : 3 ^ 240 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hm.trans (lcmUpto_268_le.trans hpow)
  by_cases h16 : b ≤ 292
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 292 := Nat.le_of_dvd (Nat.lcmUpto_pos 292)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h16))
    have hpow : 3 ^ 134 * 3 ^ 134 ≤ 3 ^ b := by
      have h1 : 134 ≤ b / 2 := by omega
      have h2 : 134 ≤ b - b / 2 := by omega
      calc 3 ^ 134 * 3 ^ 134 ≤ 3 ^ (b / 2) * 3 ^ (b - b / 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_le_pow_right (by norm_num) h2)
        _ = 3 ^ b := by rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self b 2)]
    exact hm.trans (lcmUpto_292_le.trans hpow)
  by_cases h17 : b ≤ 300
  · have hm : Nat.lcmUpto b ≤ Nat.lcmUpto 300 := Nat.le_of_dvd (Nat.lcmUpto_pos 300)
      (Finset.lcm_mono (Finset.Icc_subset_Icc_right h17))
    have hpow : 3 ^ 146 * 3 ^ 146 ≤ 3 ^ b := by
      have h1 : 146 ≤ b / 2 := by omega
      have h2 : 146 ≤ b - b / 2 := by omega
      calc 3 ^ 146 * 3 ^ 146 ≤ 3 ^ (b / 2) * 3 ^ (b - b / 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_le_pow_right (by norm_num) h2)
        _ = 3 ^ b := by rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self b 2)]
    exact hm.trans (lcmUpto_300_le.trans hpow)
  · omega

-- ============================================================================
-- Section 4: Uniqueness discharge, prime cover, and length tightening
-- ============================================================================

private lemma five_mul_pow_le_two_succ_pow {k : ℕ} (hk : 6 ≤ k) :
    5 * k ^ k ≤ 2 * (k + 1) ^ k := by
  have h : (k + 1) ^ k = ∑ m ∈ Finset.range (k + 1), k ^ m * 1 ^ (k - m) * Nat.choose k m := by
    simpa using add_pow k 1 k
  have hsub : ({k, k - 1, k - 2, k - 3} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]; omega
  have hsum_le : ∑ m ∈ ({k, k - 1, k - 2, k - 3} : Finset ℕ), k ^ m * 1 ^ (k - m) * Nat.choose k m ≤
      ∑ m ∈ Finset.range (k + 1), k ^ m * 1 ^ (k - m) * Nat.choose k m :=
    Finset.sum_le_sum_of_subset hsub
  rw [← h, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_pair (by omega)] at hsum_le
  have ht0 : k ^ k * 1 ^ (k - k) * Nat.choose k k = k ^ k := by simp
  have ht1 : k ^ (k - 1) * 1 ^ (k - (k - 1)) * Nat.choose k (k - 1) = k ^ k := by
    rw [show k - (k - 1) = 1 by omega, one_pow, mul_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right]
    rw [show k ^ k = k ^ ((k - 1) + 1) by congr 1; omega, pow_succ]
  have ht2 : 2 * (k ^ (k - 2) * 1 ^ (k - (k - 2)) * Nat.choose k (k - 2)) = (k - 1) * k ^ (k - 1) := by
    rw [show k - (k - 2) = 2 by omega, one_pow, mul_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 2) + 2)]
    have hc2 : 2 * Nat.choose k 2 = k * (k - 1) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose k 2
      simpa [Nat.descFactorial_succ, Nat.factorial, mul_comm] using hdesc.symm
    have hkp : k ^ (k - 2) * k = k ^ (k - 1) := by
      rw [show k ^ (k - 1) = k ^ ((k - 2) + 1) by congr 1; omega, pow_succ]
    calc 2 * (k ^ (k - 2) * Nat.choose k 2)
        = k ^ (k - 2) * (2 * Nat.choose k 2) := by ring
      _ = k ^ (k - 2) * (k * (k - 1)) := by rw [hc2]
      _ = (k - 1) * (k ^ (k - 2) * k) := by ring
      _ = (k - 1) * k ^ (k - 1) := by rw [hkp]
  have ht3 : 6 * (k ^ (k - 3) * 1 ^ (k - (k - 3)) * Nat.choose k (k - 3)) =
      (k - 1) * (k - 2) * k ^ (k - 2) := by
    rw [show k - (k - 3) = 3 by omega, one_pow, mul_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 3) + 3)]
    have hc3 : 6 * Nat.choose k 3 = k * (k - 1) * (k - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose k 3
      simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc, mul_left_comm, mul_comm] using hdesc.symm
    have hkp : k ^ (k - 3) * k = k ^ (k - 2) := by
      rw [show k ^ (k - 2) = k ^ ((k - 3) + 1) by congr 1; omega, pow_succ]
    calc 6 * (k ^ (k - 3) * Nat.choose k 3)
        = k ^ (k - 3) * (6 * Nat.choose k 3) := by ring
      _ = k ^ (k - 3) * (k * (k - 1) * (k - 2)) := by rw [hc3]
      _ = (k - 1) * (k - 2) * (k ^ (k - 3) * k) := by ring
      _ = (k - 1) * (k - 2) * k ^ (k - 2) := by rw [hkp]
  have hpow1 : k * k ^ (k - 1) = k ^ k := by
    rw [show k ^ k = k ^ ((k - 1) + 1) by congr 1; omega, pow_succ']
  have hpow2 : k * (k * k ^ (k - 2)) = k ^ k := by
    rw [← mul_assoc]
    have h1 : k * k ^ (k - 2) = k ^ (k - 1) := by
      rw [show k ^ (k - 1) = k ^ ((k - 2) + 1) by congr 1; omega, pow_succ']
    calc k * k * k ^ (k - 2) = k * (k * k ^ (k - 2)) := by ring
      _ = k * k ^ (k - 1) := by rw [h1]
      _ = k ^ k := hpow1
  have hmul6 : 15 * k ^ k ≤ 6 * (k + 1) ^ k := by
    have h6 : 6 * (k ^ k + (k ^ k + k ^ (k - 2) * 1 ^ (k - (k - 2)) * Nat.choose k (k - 2) +
        k ^ (k - 3) * 1 ^ (k - (k - 3)) * Nat.choose k (k - 3))) ≤ 6 * (k + 1) ^ k := by
      linarith
    have hpoly : 3 * k ^ k ≤ 3 * (k - 1) * k ^ (k - 1) + (k - 1) * (k - 2) * k ^ (k - 2) := by
      have hcoef : 3 * k * k ≤ 3 * (k - 1) * k + (k - 1) * (k - 2) := by
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega]; nlinarith
      calc 3 * k ^ k = 3 * k * k * k ^ (k - 2) := by rw [← hpow2]; ring
        _ ≤ (3 * (k - 1) * k + (k - 1) * (k - 2)) * k ^ (k - 2) := Nat.mul_le_mul_right _ hcoef
        _ = 3 * (k - 1) * (k * k ^ (k - 2)) + (k - 1) * (k - 2) * k ^ (k - 2) := by ring
        _ = 3 * (k - 1) * k ^ (k - 1) + (k - 1) * (k - 2) * k ^ (k - 2) := by
            have h1 : k * k ^ (k - 2) = k ^ (k - 1) := by
              rw [show k ^ (k - 1) = k ^ ((k - 2) + 1) by congr 1; omega, pow_succ']
            rw [h1]
    linarith
  omega

private lemma five_pow_mul_factorial_le {L : ℕ} (hL : 32 ≤ L) :
    5 ^ L * L.factorial ≤ 2 ^ L * L ^ L := by
  induction L with
  | zero => omega
  | succ k ih =>
    by_cases h32 : k = 31
    · subst h32; norm_num
    · have ih' := ih (by omega)
      have hbern := five_mul_pow_le_two_succ_pow (k := k) (by omega)
      rw [pow_succ 5 k, Nat.factorial_succ, pow_succ 2 k, pow_succ (k + 1) k]
      calc 5 ^ k * 5 * ((k + 1) * k.factorial)
          = (k + 1) * (5 * (5 ^ k * k.factorial)) := by ring
        _ ≤ (k + 1) * (5 * (2 ^ k * k ^ k)) := by gcongr
        _ = (k + 1) * 2 ^ k * (5 * k ^ k) := by ring
        _ ≤ (k + 1) * 2 ^ k * (2 * (k + 1) ^ k) := by gcongr
        _ = 2 ^ k * 2 * ((k + 1) ^ k * (k + 1)) := by ring

private lemma five_mul_sub_pow_le_two_choose {d L : ℕ} (hL : 32 ≤ L) (hLd : L ≤ d) :
    (5 * (d - L)) ^ L ≤ (2 * L) ^ L * Nat.choose d L := by
  have hdesc : (d - L) ^ L ≤ d.descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    have h1 : (d - L) ^ L = ∏ _i ∈ Finset.range L, (d - L) := by simp
    rw [h1]
    exact Finset.prod_le_prod' fun i hi => by simp only [Finset.mem_range] at hi; omega
  have hfac := five_pow_mul_factorial_le hL
  calc (5 * (d - L)) ^ L = 5 ^ L * (d - L) ^ L := mul_pow 5 (d - L) L
    _ ≤ 5 ^ L * d.descFactorial L := Nat.mul_le_mul_left _ hdesc
    _ = (5 ^ L * L.factorial) * Nat.choose d L := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ (2 ^ L * L ^ L) * Nat.choose d L := Nat.mul_le_mul_right _ hfac
    _ = (2 * L) ^ L * Nat.choose d L := by rw [mul_pow]

private lemma unique_len_lt_three_fifths {b c d : ℕ} (hb50 : 50 ≤ b) (hb300 : b ≤ 300)
    (hc : 2 * b < c) (hcd : c ≤ d) (hlen : d - c + 1 < b)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    5 * (d - c) < 3 * b := by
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
  have hL0_ch : L0 * Nat.choose (2 * b + L0) L0 ≤ 3 ^ b := by
    calc L0 * Nat.choose (2 * b + L0) L0
        ≤ L * Nat.choose d L := Nat.mul_le_mul hL0_le_L (hch_mono1.trans hch_mono2)
      _ ≤ Nat.lcmUpto b := hch_lcm
      _ ≤ 3 ^ b := lcmUpto_le_three_pow hb50 hb300
  by_cases hb52 : b < 52
  · have hb_cases : b = 50 ∨ b = 51 := by omega
    rcases hb_cases with rfl | rfl
    · have h50 : 31 * Nat.choose 131 31 ≤ 3 ^ 50 := by simpa [L0] using hL0_ch
      have hdesc : Nat.factorial 31 * Nat.choose 131 31 = Nat.descFactorial 131 31 :=
        (Nat.descFactorial_eq_factorial_mul_choose 131 31).symm
      have hprod : (∏ i ∈ Finset.range 31, (131 - i)) = Nat.descFactorial 131 31 :=
        (Nat.descFactorial_eq_prod_range 131 31).symm
      have hgt : Nat.factorial 31 * 3 ^ 50 < 31 * Nat.descFactorial 131 31 := by
        have hlo : 101 ^ 31 ≤ Nat.descFactorial 131 31 := by
          rw [← hprod]
          have : 101 ^ 31 = ∏ _i ∈ Finset.range 31, 101 := by simp
          rw [this]
          exact Finset.prod_le_prod' fun i hi => by simp only [Finset.mem_range] at hi; omega
        have hval : Nat.factorial 31 * 3 ^ 50 < 31 * 101 ^ 31 := by
          have hf : Nat.factorial 31 < 83 * 10 ^ 32 := by decide
          have h3 : 3 ^ 50 < 72 * 10 ^ 22 := by norm_num
          have h101 : 136 * 10 ^ 60 < 101 ^ 31 := by norm_num
          calc Nat.factorial 31 * 3 ^ 50 < (83 * 10 ^ 32) * (72 * 10 ^ 22) := Nat.mul_lt_mul'' hf h3
            _ < 31 * (136 * 10 ^ 60) := by norm_num
            _ < 31 * 101 ^ 31 := Nat.mul_lt_mul_of_pos_left h101 (by norm_num)
        exact lt_of_lt_of_le hval (Nat.mul_le_mul_left 31 hlo)
      have hle : 31 * Nat.descFactorial 131 31 ≤ Nat.factorial 31 * 3 ^ 50 := by
        calc 31 * Nat.descFactorial 131 31 = Nat.factorial 31 * (31 * Nat.choose 131 31) := by
              rw [← hdesc]; ring
          _ ≤ Nat.factorial 31 * 3 ^ 50 := Nat.mul_le_mul_left _ h50
      omega
    · have h51 : 31 * Nat.choose 133 31 ≤ 3 ^ 51 := by simpa [L0] using hL0_ch
      have hdesc : Nat.factorial 31 * Nat.choose 133 31 = Nat.descFactorial 133 31 :=
        (Nat.descFactorial_eq_factorial_mul_choose 133 31).symm
      have hprod : (∏ i ∈ Finset.range 31, (133 - i)) = Nat.descFactorial 133 31 :=
        (Nat.descFactorial_eq_prod_range 133 31).symm
      have hgt : Nat.factorial 31 * 3 ^ 51 < 31 * Nat.descFactorial 133 31 := by
        have hlo : 103 ^ 31 ≤ Nat.descFactorial 133 31 := by
          rw [← hprod]
          have : 103 ^ 31 = ∏ _i ∈ Finset.range 31, 103 := by simp
          rw [this]
          exact Finset.prod_le_prod' fun i hi => by simp only [Finset.mem_range] at hi; omega
        have hval : Nat.factorial 31 * 3 ^ 51 < 31 * 103 ^ 31 := by
          have hf : Nat.factorial 31 < 83 * 10 ^ 32 := by decide
          have h3 : 3 ^ 51 < 22 * 10 ^ 23 := by norm_num
          have h103 : 24 * 10 ^ 61 < 103 ^ 31 := by norm_num
          calc Nat.factorial 31 * 3 ^ 51 < (83 * 10 ^ 32) * (22 * 10 ^ 23) := Nat.mul_lt_mul'' hf h3
            _ < 31 * (24 * 10 ^ 61) := by norm_num
            _ < 31 * 103 ^ 31 := Nat.mul_lt_mul_of_pos_left h103 (by norm_num)
        exact lt_of_lt_of_le hval (Nat.mul_le_mul_left 31 hlo)
      have hle : 31 * Nat.descFactorial 133 31 ≤ Nat.factorial 31 * 3 ^ 51 := by
        calc 31 * Nat.descFactorial 133 31 = Nat.factorial 31 * (31 * Nat.choose 133 31) := by
              rw [← hdesc]; ring
          _ ≤ Nat.factorial 31 * 3 ^ 51 := Nat.mul_le_mul_left _ h51
      omega
  · have hL0_ge32 : 32 ≤ L0 := by omega
    have hpow_le : (5 * b) ^ L0 ≤ L0 ^ L0 * 3 ^ b := by
      have h1 := five_mul_sub_pow_le_two_choose (d := 2 * b + L0) (L := L0) hL0_ge32 (by omega)
      have hsub : 2 * b + L0 - L0 = 2 * b := by omega
      rw [hsub] at h1
      have h2L : (5 * (2 * b)) ^ L0 = 2 ^ L0 * (5 * b) ^ L0 := by
        rw [show 5 * (2 * b) = 2 * (5 * b) by ring, mul_pow]
      rw [h2L, mul_pow 2 L0 L0] at h1
      have hcancel : (5 * b) ^ L0 ≤ L0 ^ L0 * Nat.choose (2 * b + L0) L0 :=
        Nat.le_of_mul_le_mul_left (by simpa [mul_assoc] using h1) (pow_pos (by norm_num : 0 < 2) L0)
      calc (5 * b) ^ L0 ≤ L0 ^ L0 * Nat.choose (2 * b + L0) L0 := hcancel
        _ ≤ L0 ^ L0 * (L0 * Nat.choose (2 * b + L0) L0) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ L0 ^ L0 * 3 ^ b := Nat.mul_le_mul_left _ hL0_ch
    have hcube : 243 * L0 ^ 3 ≤ (5 * b) ^ 3 := by
      have h5L0 : 5 * L0 ≤ 3 * b + 5 := by omega
      have hb52' : 52 ≤ b := by omega
      have h1 : (5 * L0) ^ 3 ≤ (3 * b + 5) ^ 3 := Nat.pow_le_pow_left h5L0 3
      have h2 : 243 * (3 * b + 5) ^ 3 ≤ 125 * (5 * b) ^ 3 := by
        zify at hb52' ⊢
        nlinarith [sq_nonneg ((b : ℤ) - 52)]
      have h3 : 125 * (243 * L0 ^ 3) ≤ 125 * (5 * b) ^ 3 := by
        calc 125 * (243 * L0 ^ 3) = 243 * (5 * L0) ^ 3 := by ring
          _ ≤ 243 * (3 * b + 5) ^ 3 := Nat.mul_le_mul_left 243 h1
          _ ≤ 125 * (5 * b) ^ 3 := h2
      exact Nat.le_of_mul_le_mul_left h3 (by norm_num)
    have h3b_le : 3 * b < 5 * L0 := by omega
    have h3pow_lt : 3 ^ (3 * b) < 243 ^ L0 := by
      calc 3 ^ (3 * b) < 3 ^ (5 * L0) := Nat.pow_lt_pow_right (by norm_num) h3b_le
        _ = (3 ^ 5) ^ L0 := by rw [pow_mul]
        _ = 243 ^ L0 := by norm_num
    have hgt : (L0 ^ L0 * 3 ^ b) ^ 3 < ((5 * b) ^ L0) ^ 3 := by
      calc (L0 ^ L0 * 3 ^ b) ^ 3
          = (L0 ^ 3) ^ L0 * 3 ^ (3 * b) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show L0 * 3 = 3 * L0 by ring,
              show b * 3 = 3 * b by ring]
        _ < (L0 ^ 3) ^ L0 * 243 ^ L0 :=
            Nat.mul_lt_mul_of_pos_left h3pow_lt (pow_pos (pow_pos (by omega) 3) L0)
        _ = (243 * L0 ^ 3) ^ L0 := by rw [mul_comm, mul_pow]
        _ ≤ ((5 * b) ^ 3) ^ L0 := Nat.pow_le_pow_left hcube L0
        _ = ((5 * b) ^ L0) ^ 3 := by rw [← pow_mul, ← pow_mul, show 3 * L0 = L0 * 3 by ring]
    have hle3 : ((5 * b) ^ L0) ^ 3 ≤ (L0 ^ L0 * 3 ^ b) ^ 3 := Nat.pow_le_pow_left hpow_le 3
    exact not_lt.mpr hle3 hgt

private lemma exists_prime_three_fifths {b : ℕ} (hb50 : 50 ≤ b) (hb300 : b ≤ 300) :
    ∃ q : ℕ, q.Prime ∧ 3 * b < 5 * q ∧ q ≤ b := by
  by_cases h1 : b ≤ 78
  · exact ⟨47, by norm_num, by omega, by omega⟩
  by_cases h2 : b ≤ 131
  · exact ⟨79, by norm_num, by omega, by omega⟩
  by_cases h3 : b ≤ 218
  · exact ⟨131, by norm_num, by omega, by omega⟩
  · exact ⟨211, by norm_num, by omega, by omega⟩

private lemma d_ge_of_sq_dvd_local {q y d : ℕ} (hq : q.Prime) (hyd : y ≤ d)
    (hqy : q ∣ y) (hy_pos : 0 < y) (hsq : q ^ 2 ∣ q + y) :
    q * (q - 1) ≤ d := by
  obtain ⟨m, rfl⟩ := hqy
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hy_pos
    exact Nat.lt_irrefl 0 hy_pos
  have hq2 : q * q ∣ q * (1 + m) := by
    simpa [pow_two, mul_add] using hsq
  have hqm : q ∣ 1 + m := (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2
  have hq_le : q ≤ 1 + m := Nat.le_of_dvd (by omega) hqm
  have hm_ge : q - 1 ≤ m := by omega
  calc q * (q - 1) ≤ q * m := Nat.mul_le_mul_left q hm_ge
    _ ≤ d := hyd

private lemma len_bound_r4_small :
    (List.range 30).all (fun i =>
      let b := i + 50
      let L0 := b / 5 + 1
      let dmin := (3 * b * (3 * b - 5) + 24) / 25
      decide (L0 ^ L0 * 3 ^ b < L0 * (2 * (dmin - L0)) ^ L0)) = true := by
  decide

private lemma len_le_fifth_b_r4 {b c d : ℕ} (hb50 : 50 ≤ b) (hb300 : b ≤ 300)
    (hc : 2 * b < c) (hcd : c ≤ d) (hlen : 5 * (d - c) < 3 * b)
    (hquad : 3 * b * (3 * b - 5) ≤ 25 * d)
    (hsmooth : ∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    5 * (d - c + 1) ≤ b := by
  by_contra hbig
  push Not at hbig
  let L := d - c + 1
  let L0 := b / 5 + 1
  let dmin := (3 * b * (3 * b - 5) + 24) / 25
  have hL0_le_L : L0 ≤ L := by omega
  have hL0_ge11 : 11 ≤ L0 := by omega
  have hdmin_le_d : dmin ≤ d := by omega
  have h25dmin : 3 * b * (3 * b - 5) ≤ 25 * dmin := by omega
  have h2L_le_dmin : 2 * L ≤ dmin := by
    have h5L : 5 * L ≤ 3 * b + 5 := by omega
    zify [show 5 ≤ 3 * b by omega] at h25dmin
    nlinarith
  have hch_lcm : L * Nat.choose d L ≤ Nat.lcmUpto b :=
    choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
  have hch_mono1 : Nat.choose dmin L ≤ Nat.choose d L :=
    Nat.choose_le_choose L hdmin_le_d
  have hch_mono2 : Nat.choose dmin L0 ≤ Nat.choose dmin L :=
    choose_le_choose_of_two_mul_le hL0_le_L h2L_le_dmin
  have hL0_ch : L0 * Nat.choose dmin L0 ≤ 3 ^ b := by
    calc L0 * Nat.choose dmin L0 ≤ L * Nat.choose d L := Nat.mul_le_mul hL0_le_L (hch_mono2.trans hch_mono1)
      _ ≤ Nat.lcmUpto b := hch_lcm
      _ ≤ 3 ^ b := lcmUpto_le_three_pow hb50 hb300
  have hpow_le : L0 * (2 * (dmin - L0)) ^ L0 ≤ L0 ^ L0 * 3 ^ b := by
    have h1 := two_mul_sub_pow_le_choose (d := dmin) (L := L0) (by omega) (by omega)
    calc L0 * (2 * (dmin - L0)) ^ L0
        ≤ L0 * (L0 ^ L0 * Nat.choose dmin L0) := Nat.mul_le_mul_left _ h1
      _ = L0 ^ L0 * (L0 * Nat.choose dmin L0) := by ring
      _ ≤ L0 ^ L0 * 3 ^ b := Nat.mul_le_mul_left _ hL0_ch
  by_cases h80 : b < 80
  · have hmem : b - 50 ∈ List.range 30 := List.mem_range.mpr (by omega)
    have hrow := List.all_eq_true.mp len_bound_r4_small (b - 50) hmem
    have hb_eq : b - 50 + 50 = b := by omega
    simp only [hb_eq, decide_eq_true_eq] at hrow
    exact not_lt.mpr hpow_le hrow
  · have hge243 : 243 * L0 ≤ 2 * (dmin - L0) := by
      have h5L0 : 5 * L0 ≤ b + 5 := by omega
      have hb80 : 80 ≤ b := by omega
      have hL0d : L0 ≤ dmin := by omega
      zify [show 5 ≤ 3 * b by omega, hL0d] at h25dmin h5L0 hb80 ⊢
      nlinarith
    have hb_lt_5L0 : b < 5 * L0 := by omega
    have h3_le : 3 ^ b < 243 ^ L0 := by
      calc 3 ^ b < 3 ^ (5 * L0) := Nat.pow_lt_pow_right (by norm_num) hb_lt_5L0
        _ = (3 ^ 5) ^ L0 := by rw [pow_mul]
        _ = 243 ^ L0 := by norm_num
    have hgt : L0 ^ L0 * 3 ^ b < L0 * (2 * (dmin - L0)) ^ L0 := by
      have hpow_gt : 3 ^ b * L0 ^ L0 < (243 * L0) ^ L0 := by
        rw [mul_pow]
        exact Nat.mul_lt_mul_of_pos_right h3_le (pow_pos (by omega) L0)
      calc L0 ^ L0 * 3 ^ b = 3 ^ b * L0 ^ L0 := mul_comm _ _
        _ < (243 * L0) ^ L0 := hpow_gt
        _ ≤ (2 * (dmin - L0)) ^ L0 := Nat.pow_le_pow_left hge243 L0
        _ ≤ L0 * (2 * (dmin - L0)) ^ L0 := Nat.le_mul_of_pos_left _ (by omega)
    exact not_lt.mpr hpow_le hgt

-- ============================================================================
-- Section 5: Reduction subgoals H1, H2, and assembly theorem main
-- ============================================================================

/-- Singleton case `c = d` for `50 ≤ b ≤ 300` (R4 branch): a single `b`-power-smooth
integer `y ∣ Nat.lcmUpto b` with `3 * b * (3 * b - 5) ≤ 25 * y` cannot satisfy
`p ^ 2 ∣ p + y` for every prime `p ∈ (3b/5, b]`. -/
def H1 : Prop :=
  ∀ b y : ℕ, b ≤ 300 → 50 ≤ b → 2 * b < y →
    3 * b * (3 * b - 5) ≤ 25 * y →
    y ∣ Nat.lcmUpto b →
    (∀ p : ℕ, p.Prime → p ^ padicValNat p y ≤ b) →
    (∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b → p ∣ y ∧ p ^ 2 ∣ p + y) → False

/-- Multi-element case `c < d` for `50 ≤ b ≤ 300` (R4 branch): uniqueness discharged
unconditionally, interval tightened >5x to `5 * (d - c + 1) ≤ b`, and carrying both
`3 * b * (3 * b - 5) ≤ 25 * d` and `(d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b`. -/
def H2 : Prop :=
  ∀ b c d : ℕ, b ≤ 300 → 50 ≤ b → 2 * b < c → c < d → 5 * d < 6 * c →
    5 * (d - c + 1) ≤ b →
    3 * b * (3 * b - 5) ≤ 25 * d →
    (d - c + 1) * Nat.choose d (d - c + 1) ≤ Nat.lcmUpto b →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    (∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧ p ^ 2 ∣ p + y) → False

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1.H1 := by
  intro h1 h2 b c d hb300 hb50 hc hcd h56 hlen hsmooth hcov
  have huniq_len : 5 * (d - c) < 3 * b :=
    unique_len_lt_three_fifths hb50 hb300 hc hcd hlen hsmooth
  have hcov_sq : ∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧ p ^ 2 ∣ p + y := by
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
  obtain ⟨q, hq, hqlow, hqhigh⟩ := exists_prime_three_fifths hb50 hb300
  obtain ⟨yq, hyq, hqyq, hqsq⟩ := hcov_sq q hq hqlow hqhigh
  have hyq_m := Finset.mem_Icc.mp hyq
  have hqbound : q * (q - 1) ≤ d :=
    d_ge_of_sq_dvd_local hq hyq_m.2 hqyq (by omega) hqsq
  have hquad : 3 * b * (3 * b - 5) ≤ 25 * d := by
    have h1q : 3 * b ≤ 5 * q := by omega
    have h2q : 3 * b - 5 ≤ 5 * (q - 1) := by omega
    calc 3 * b * (3 * b - 5) ≤ 5 * q * (5 * (q - 1)) := Nat.mul_le_mul h1q h2q
      _ = 25 * (q * (q - 1)) := by ring
      _ ≤ 25 * d := Nat.mul_le_mul_left 25 hqbound
  by_cases heq : c = d
  · subst heq
    have hsm_c : ∀ p : ℕ, p.Prime → p ^ padicValNat p c ≤ b :=
      fun p hp => hsmooth c (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) p hp
    have hdvd : c ∣ Nat.lcmUpto b := single_dvd_lcmUpto (by omega) hsm_c
    refine h1 b c hb300 hb50 hc hquad hdvd hsm_c ?_
    intro p hp hlow hhigh
    obtain ⟨y, hy, hpy, hpsq⟩ := hcov_sq p hp hlow hhigh
    simp only [Finset.mem_Icc] at hy
    have : y = c := by omega
    rw [← this]
    exact ⟨hpy, hpsq⟩
  · have hlt : c < d := lt_of_le_of_ne hcd heq
    have h5 := len_le_fifth_b_r4 hb50 hb300 hc hcd huniq_len hquad hsmooth
    have hch := choose_mul_len_le_lcmUpto (by omega) hcd hsmooth
    exact h2 b c d hb300 hb50 hc hlt h56 h5 hquad hch hsmooth hcov_sq

end OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H1_R1
