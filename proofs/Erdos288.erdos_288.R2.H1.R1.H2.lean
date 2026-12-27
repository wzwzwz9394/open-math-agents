import OMAReductions.R_Erdos288_erdos_288_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Erdős 288 https://www.erdosproblems.com/288 and Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/288.lean
-- Reduction @Genovia35 https://lefttosolve.com/p/Erdos288.erdos_288.R2.H1.R1.H2
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos288.erdos_288.R2.H1.R1.lean
-- The p-adic argument adapts sep_contra there, using the ultrametric lemmas of
-- @Jianxiang21's parent reduction (Kürschák team, @ppleskov, Naitik Gupta)
-- incorporating @MBimrose's bridge https://github.com/lefttosolve2/open-math-agents/pull/133603
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos288.erdos_288.R2.lean
-- The binomial divisibility argument below is from @justinehler, section 1 of
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H2.R1.lean
-- For my Kummer proof of the 4^n bound and the Vandermonde method see
-- https://lefttosolve.com/p/Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H2.R1.H2
-- (classical lcm estimate, see Nair and Chan & Norrish, theorem 3
-- https://trustworthy.systems/publications/full_text/Chan_Norrish_19.pdf).
-- The weighted factorial estimates reuse my earlier proofs
-- https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R2.H2.R2.H1 and
-- https://lefttosolve.com/p/OeisA38098.conjecture2.R1.H1.R1.H1.R1.H1
-- adapting @meishijin10086's log factorial estimates
-- https://github.com/lefttosolve2/open-math-agents/pull/344810

/-!
Let k be the length of the second block and B = max(b, k−1). If the sum
is integral, the valuation obstruction applies to every prime power above B.
Consequently k times the binomial coefficient C(d,k) is at most lcm(1,…,B).
If d ≥ 10k a bound on the reciprocal sum puts 8(B+1) ≤ 17k, and Vandermonde
in groups of 80 gives a contradiction. In the remaining range the second block
contains the top tenth of [1,d]. The weighted factorial estimates force ψ to
increase in that tenth for d ≥ 100000. We check a sparse cover by prime powers
below this cutoff, with a small separate check through 36.
-/

namespace TwoBlocks
open Finset
open OMA.R_Erdos288_erdos_288_R2.Bridge.Erdos288NL2

private lemma bounded (a b c d n x p : ℕ) (hp : p.Prime)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c)
    (hsum : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (∑ x ∈ Icc c d, (x : ℚ)⁻¹) = (n : ℚ))
    (hX : x ∈ Icc c d) :
    p ^ padicValNat p x ≤ max b (d-c) := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! hg
  have hx : x ∈ Icc a b ∪ Icc c d := mem_union_right _ hX
  have hvx : 0 < padicValNat p x := by
    by_contra! h
    rw [show padicValNat p x = 0 by omega, pow_zero] at hg
    have hx' := mem_Icc.mp hX
    -- The application has b positive.
    omega
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc c d) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega
  rw [← Finset.sum_union hdisj] at hsum
  have hpos : ∀ y ∈ Finset.Icc a b ∪ Finset.Icc c d, 0 < ((y : ℚ))⁻¹ := by
    intro y hy
    have : 0 < y := by
      rcases Finset.mem_union.mp hy with h | h <;> rw [Finset.mem_Icc] at h <;> omega
    positivity
  have hv : ∀ y : ℕ, padicValRat p (((y : ℚ))⁻¹) = -(padicValNat p y : ℤ) := by
    intro y
    rw [padicValRat.inv, padicValRat.of_nat]
  have hval : padicValRat p (∑ y ∈ Finset.Icc a b ∪ Finset.Icc c d, ((y : ℚ))⁻¹)
      = padicValRat p (((x : ℚ))⁻¹) := padicValRat_sum_of_unique_min (p := p) (F := fun y : ℕ => ((y : ℚ))⁻¹) hx hpos
    (by
      intro y hy hyx
      have hlt : padicValNat p y < padicValNat p x := by
        by_contra! hle
        have hy₀ : 0 < y := by
          rcases mem_union.mp hy with h|h <;> rw [mem_Icc] at h <;> omega
        have hy' := (padicValNat_dvd_iff_le hy₀.ne').mpr hle
        rcases mem_union.mp hy with h|h
        · have := Nat.le_of_dvd hy₀ hy'
          rw [mem_Icc] at h
          omega
        exact hyx (eq_of_dvd_of_mem_Icc (D:=p^padicValNat p x) h hX (by omega) (by omega)
          hy' (pow_padicValNat_dvd))
      rw [hv,hv]
      omega)
  rw [hsum,hv,padicValRat.of_nat] at hval
  omega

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


section Elementary
open Nat Finset

-- A prime power above the midpoint generates a carry in base p.
private lemma half_dvd (m k : ℕ) (hm : 2 ≤ m) (hk : k = (m+1)/2) :
    lcmUpto m ∣ lcmUpto k * m.choose k := by
  have hkm : k ≤ m := by omega
  rw [← factorization_prime_le_iff_dvd (lcmUpto_ne_zero m)
    (mul_ne_zero (lcmUpto_ne_zero k) (choose_ne_zero hkm))]
  intro p hp
  rw [factorization_lcmUpto m hp, Nat.factorization_mul (lcmUpto_ne_zero k) (choose_ne_zero hkm),
    Finsupp.add_apply, factorization_lcmUpto k hp]
  by_cases hl : p.log m ≤ p.log k
  · omega
  have hlo : k < p ^ p.log m := lt_of_not_ge fun h => hl (le_log_of_pow_le hp.one_lt h)
  have hup := Nat.pow_log_le_self p (x:=m) (by omega)
  have hs : p.log m - 1 ≤ p.log k := by
    apply le_log_of_pow_le hp.one_lt
    have ht : p ^ (p.log m - 1) * 2 ≤ m := calc
      _ ≤ p ^ (p.log m - 1) * p := Nat.mul_le_mul_left _ hp.two_le
      _ = p ^ p.log m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ m := hup
    omega
  have hc : 0 < (m.choose k).factorization p := by
    rw [factorization_choose hp hkm (Nat.lt_succ_self _)]
    refine Finset.card_pos.mpr ⟨p.log m, Finset.mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
    rw [Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt (show m-k < p ^ p.log m by omega)]
    omega
  omega

private lemma cap (m : ℕ) : lcmUpto m ≤ 2^(2*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 2
    · interval_cases m <;> norm_num [lcmUpto]
    let k := (m+1)/2
    have hk : k < m := by dsimp [k]; omega
    have h₁ := Nat.le_of_dvd (Nat.mul_pos (lcmUpto_pos k) (choose_pos hk.le))
      (half_dvd m k (by omega) rfl)
    have h₂ : m.choose k ≤ 2^(m-1) := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using choose_succ_le_two_pow (m-1) k
    refine h₁.trans ((Nat.mul_le_mul (ih k hk) h₂).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)

-- Take one term of Vandermonde's sum.
private lemma block (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f:=fun t : ℕ × ℕ => a.choose t.1 * b.choose t.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ antidiagonal (i+j) from mem_antidiagonal.mpr rfl)


-- The eight-term block contributes more than 34 binary digits.
private lemma block80 (k : ℕ) :
    2^(34*k) ≤ (80*k).choose (8*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ,pow_add]
    exact (Nat.mul_le_mul ih (show 2^34 ≤ Nat.choose 80 8 by decide +kernel)).trans
      (block _ _ _ _)

private lemma short80 (j : ℕ) (hj : j < 8) :
    2^(17*j/4) < 4 * (10*j).choose j := by
  interval_cases j <;> decide +kernel

private lemma ten (k B : ℕ) (hB : 8*(B+1) ≤ 17*k) :
    2^(2*B) < (10*k).choose k := by
  let t := k/8
  let j := k%8
  have he : k = 8*t+j := by unfold j t; omega
  have hu : 2*B + 2 ≤ 34*t + 17*j/4 := by omega
  apply lt_of_mul_lt_mul_right _ (by decide : 0 ≤ (4:ℕ))
  calc
    2^(2*B) * 4 = 2^(2*B+2) := by rw [pow_add];norm_num
    _ ≤ 2^(34*t + 17*j/4) := Nat.pow_le_pow_right (by decide) hu
    _ = 2^(34*t) * 2^(17*j/4) := pow_add _ _ _
    _ < (80*t).choose (8*t) * (4 * (10*j).choose j) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (short80 j (by unfold j;omega)) (by positivity))
        (Nat.mul_le_mul_right _ (block80 t))
    _ = ((80*t).choose (8*t) * (10*j).choose j) * 4 := by ring
    _ ≤ (10*k).choose k * 4 := by
      have hh := block (80*t) (10*j) (8*t) j
      rw [← he, show 80*t+10*j = 10*k by omega] at hh
      exact Nat.mul_le_mul_right _ hh

private lemma recipBound {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hk : b-a+1 ≤ k) : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) ≤ (k : ℚ) / a := by
  calc
    _ ≤ ∑ _x ∈ Icc a b, (a : ℚ)⁻¹ := by
      apply sum_le_sum
      intro x hx
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℚ) < a)
        (by exact_mod_cast (mem_Icc.mp hx).1 : (a:ℚ) ≤ x)
    _ = (#(Icc a b) : ℚ) * (a:ℚ)⁻¹ := by simp
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show #(Icc a b) ≤ k by rw [Nat.card_Icc];omega)

private lemma first_bound {a b c d n k t : ℕ} (ha : 1 ≤ a) (hb : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hk : k = d-c+1) (hlen : b-a ≤ d-c)
    (_ht : 1 ≤ t) (hr : (t+2)*k ≤ d)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (∑ x ∈ Icc c d, (x : ℚ)⁻¹) = (n : ℚ)) :
    t*a ≤ (t+1)*k := by
  have hc : 0 < c := by omega
  have hp : 0 < (∑ x ∈ Icc a b, (x : ℚ)⁻¹) := by
    apply sum_pos
    · intro x hx
      have := (mem_Icc.mp hx).1
      have : 0 < x := by omega
      positivity
    exact ⟨a,mem_Icc.mpr ⟨le_rfl,hb⟩⟩
  have hp' : 0 ≤ (∑ x ∈ Icc c d, (x : ℚ)⁻¹) := sum_nonneg (fun i _ => by positivity)
  have hn : 1 ≤ n := by
    have hn : (0:ℚ) < n := by rw [← hs]; exact add_pos_of_pos_of_nonneg hp hp'
    show 0 < n
    exact_mod_cast hn
  have h₀ := recipBound (k:=k) ha hb (by omega)
  have h₁ := recipBound (k:=k) hc hcd (by omega)
  have h₂ : (k:ℚ) / c ≤ 1 / ((t:ℚ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [Nat.add_mul] at hr
    exact_mod_cast (show k*(t+1) ≤ c by rw [Nat.mul_add,mul_one,mul_comm k t];omega)
  have h₃ : (t:ℚ) / ((t:ℚ)+1) ≤ (k:ℚ)/a := by
    rw [show (t:ℚ) / ((t:ℚ)+1) = 1 - 1/((t:ℚ)+1) by field_simp;ring]
    linarith only [hs,h₀,h₁,h₂,(show (1:ℚ) ≤ n by exact_mod_cast hn)]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (k:ℚ)] at h₃
  exact_mod_cast h₃

end Elementary
section Estimates
open Finset Real Chebyshev ArithmeticFunction

private noncomputable def F (n : ℕ) := Real.log (n.factorial : ℝ)
private noncomputable def chunks (n k : ℕ) := F (n+k) - F n - F k

private lemma factor_sum (N n : ℕ) (hn : n ≤ N) :
    F n = ∑ d ∈ Icc 0 N, (Λ d) * (↑(n / d) : ℝ) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have h : F (n+1) = F n + Real.log (n+1 : ℕ) := by
      unfold F
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),add_comm]
    rw [h, ih (by omega), ← ArithmeticFunction.vonMangoldt_sum]
    have hd : (n+1).divisors = (Icc 0 N).filter (· ∣ n+1) := by
      ext d
      simp only [Nat.mem_divisors, ne_eq, Nat.succ_ne_zero, not_false_eq_true, and_true,
        mem_filter, mem_Icc, zero_le, true_and]
      exact ⟨fun h => ⟨(Nat.le_of_dvd (by omega) h).trans hn,h⟩,And.right⟩
    rw [hd, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split <;> simp [mul_add]

private lemma chunks_sum (n k : ℕ) :
    chunks n k = ∑ d ∈ Icc 0 (n+k), (Λ d) *
      ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) := by
  unfold chunks
  rw [factor_sum _ _ (le_refl (n+k)),factor_sum (n+k) n (by omega),factor_sum (n+k) k (by omega),
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by ring

private lemma carry (n k d : ℕ) :
    0 ≤ ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ∧
    ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ≤ 1 := by
  by_cases hd : d = 0
  · simp [hd]
  have h := Nat.pos_of_ne_zero hd
  have hl : n/d + k/d ≤ (n+k)/d := Nat.div_add_div_le_add_div
  have hu : (n+k)/d < n/d + k/d + 2 := by
    rw [Nat.div_lt_iff_lt_mul h]
    have h₁ := Nat.mod_lt n h
    have h₂ := Nat.mod_lt k h
    nlinarith [Nat.div_add_mod n d, Nat.div_add_mod k d]
  constructor
  · have : (↑(n/d) : ℝ) + ↑(k/d) ≤ ↑((n+k)/d) := by exact_mod_cast hl
    linarith
  · have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) + ↑(k/d) + 1 := by
      exact_mod_cast (show (n+k)/d ≤ n/d+k/d+1 by omega)
    linarith

private lemma chunks_le (n k y : ℕ)
    (hy : ∀ d : ℕ, IsPrimePow d → y < d → d ≤ n+k → (n+k)/d ≤ n/d) :
    chunks n k ≤ ψ y := by
  rw [chunks_sum,psi_eq_sum_Icc,Nat.floor_natCast]
  let S := (Icc 0 (n+k)).filter (· ≤ y)
  calc
    _ ≤ ∑ d ∈ S, Λ d := by
      rw [show S = _ from rfl, sum_filter]
      refine sum_le_sum fun d hd => ?_
      split
      · exact mul_le_of_le_one_right vonMangoldt_nonneg (carry n k d).2
      next h =>
        by_cases hh : IsPrimePow d
        · have hle := hy d hh (by omega) (mem_Icc.mp hd).2
          refine mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg ?_
          have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) := by exact_mod_cast hle
          linarith [(show (0 : ℝ) ≤ ↑(k/d) by positivity)]
        · simp [vonMangoldt_eq_zero_iff.mpr hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp h).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg)

private lemma chunks_eq (n k : ℕ) :
    chunks n k = log ((n+k).choose k : ℝ) := by
  unfold chunks F
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul]
  have h : 0 < ((n+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n + k)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  ring

private lemma psi_gap (n k : ℕ) (h : k ≤ n) :
    ψ ↑(n+k) ≤ ψ n + chunks n k := by
  rw [psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,chunks_sum]
  have hi : Icc 0 n = (Icc 0 (n+k)).filter (· ≤ n) := by ext; simp; omega
  rw [hi, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg vonMangoldt_nonneg (carry n k d).1)
  next hn =>
    have hd' := (mem_Icc.mp hd).2
    have hp : (1:ℝ) ≤ ↑((n+k)/d) := by
      exact_mod_cast (show 1 ≤ (n+k)/d from (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa))
    rw [Nat.div_eq_of_lt (show n < d by omega),Nat.div_eq_of_lt (show k < d by omega)]
    simp only [Nat.cast_zero, sub_zero, zero_add]
    exact le_mul_of_one_le_right vonMangoldt_nonneg hp

private lemma odd_row (k : ℕ) :
    (k+1+k).choose k ≤ 2^(k+k) := by
  have h : ({k,k+1} : Finset ℕ) ⊆ range (k+1+k+1) := by
    intro i hi
    simp at hi ⊢
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := (k+1+k).choose) h (fun _ _ _ => Nat.zero_le _)
  have he := Nat.choose_symm (show k ≤ k+1+k by omega)
  rw [show k+1+k-k = k+1 by omega] at he
  rw [sum_insert (by simp), sum_singleton, he,Nat.sum_range_choose,
    show k+1+k = k+k+1 by omega, pow_succ] at ht
  rw [show k+1+k = k+k+1 by omega]
  omega

private lemma rough (n : ℕ) : ψ n ≤ (1.39 : ℝ) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 1
    · rw [psi_eq_zero_of_lt_two (by exact_mod_cast (show n < 2 by omega))]
      positivity
    let k := n / 2
    have hk : k + k ≤ n ∧ n ≤ k + k + 1 := by unfold k; omega
    have help (m : ℕ) (hm : k ≤ m) (he : n = m+k)
        (hc : (m+k).choose k ≤ 2^(k+k)) :
        ψ n ≤ (1.39 : ℝ) * n := by
      have hl := ih m (by omega)
      have hg := psi_gap m k hm
      rw [chunks_eq] at hg
      have ht : log ((m+k).choose k : ℝ) ≤ log ((2:ℝ)^(k+k)) :=
        Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : k ≤ m+k)) (by exact_mod_cast hc)
      rw [Real.log_pow] at ht
      have hlog := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (show (0 : ℝ) ≤ k by positivity)
      rw [he]
      push_cast at *
      linarith
    by_cases eq : n = k+k
    · exact help k le_rfl eq (Nat.choose_le_two_pow _ _)
    · exact help (k+1) (by omega) (by omega) (odd_row k)
private noncomputable def T (x : ℝ) : ℝ := Real.log (Nat.factorial ⌊x⌋₊ : ℝ)

private lemma g_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have hb : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
  rw [Real.log_div ha0.ne' hb.ne'] at h1
  have h2 : b * (Real.log a - Real.log b) ≤ a - b := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    have hmul : b * (a / b - 1) = a - b := by field_simp
    linarith
  have h3 : 0 ≤ (b - a) * Real.log a :=
    mul_nonneg (by linarith) (Real.log_nonneg ha)
  nlinarith

private lemma stirling_nat_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · simp
    · obtain ⟨hlo, hhi⟩ := ih hpos
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hup : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hn0.ne'] at hup
      have hup' : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hup hn0.le
        have hmul : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by field_simp; ring
        linarith
      have hdn : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at hdn
      have hdn' : ((n : ℝ) + 1) * (Real.log n - Real.log ((n : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hdn (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        have hmul : ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      constructor <;> linarith

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x ≤ T x ∧
    T x ≤ x * Real.log x - x + Real.log x + 1 := by
  unfold T
  set n := ⌊x⌋₊ with hn_def
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨hlo, hhi⟩ := stirling_nat_bounds n hn1
  have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  constructor
  · by_cases hx2 : x < 2
    · have hn_eq : n = 1 := by
        have : n < 2 := (Nat.floor_lt (by linarith)).mpr hx2
        omega
      rw [hn_eq]
      simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
      have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hlog2 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2.le
      have h2 := Real.log_two_lt_d9
      nlinarith
    · push Not at hx2
      have hxm1 : 1 ≤ x - 1 := by linarith
      have hxm1_le_n : x - 1 ≤ (n : ℝ) := by linarith
      have hg := g_mono hxm1 hxm1_le_n
      have hlog_step : Real.log (x / (x - 1)) ≤ x / (x - 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by linarith) (by linarith)] at hlog_step
      have hmul : (x - 1) * (Real.log x - Real.log (x - 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_step (by linarith : 0 ≤ x - 1)
        have hsim : (x - 1) * (x / (x - 1) - 1) = 1 := by field_simp; ring
        linarith
      linarith
  · have hg := g_mono hn1R hn_le_x
    have hlog := Real.log_le_log (by linarith) hn_le_x
    linarith

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) (c : ℕ) : ⌊x / (c : ℝ)⌋₊ = ⌊x⌋₊ / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hc]
    have h1 : (⌊x / (c : ℝ)⌋₊ : ℝ) ≤ x / (c : ℝ) := Nat.floor_le (by positivity)
    have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have h2 : ((⌊x / (c : ℝ)⌋₊ * c : ℕ) : ℝ) ≤ x := by
      push_cast; exact (le_div_iff₀ hcR).mp h1
    exact (Nat.le_floor_iff hx).mpr h2
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hc)]
    calc ((⌊x⌋₊ / c : ℕ) : ℝ) * c = (((⌊x⌋₊ / c) * c : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ c
      _ ≤ x := Nat.floor_le hx


/-- An entry (i,a) contributes a*i copies of log(⌊n/i⌋!). -/
private abbrev Blocks := List (ℕ × ℕ)
private def remSum (u : ℕ) : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => u%i*a + remSum u xs
private def weight : Blocks → ℕ
  | [] => 0
  | (_,a)::xs => a + weight xs
private def mass : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => i*a + mass xs
private def good (xs : Blocks) := xs.all (fun t => decide (1 ≤ t.1 ∧ t.1 ≤ 260))
private def binaryExponents : List ℕ := [0, 0, 65536, 103872, 131072, 152169, 169408, 183982, 196608, 207744, 217705, 226717, 234944, 242512, 249518, 256041, 262144, 267875, 273280, 278392, 283241, 287854, 292253, 296456, 300480, 304339, 308048, 311616, 315054, 318372, 321577, 324678, 327680, 330589, 333411, 336152, 338816, 341406, 343928, 346384, 348777, 351112, 353390, 355615, 357789, 359914, 361992, 364025, 366016, 367965, 369875, 371748, 373584, 375384, 377152, 378887, 380590, 382264, 383908, 385524, 387113, 388676, 390214, 391727, 393216, 394681, 396125, 397547, 398947, 400328, 401688, 403029, 404352, 405656, 406942, 408211, 409464, 410700, 411920, 413124, 414313, 415488, 416648, 417794, 418926, 420045, 421151, 422244, 423325, 424393, 425450, 426494, 427528, 428550, 429561, 430562, 431552, 432531, 433501, 434461, 435411, 436352, 437284, 438206, 439120, 440024, 440920, 441808, 442688, 443559, 444423, 445278, 446126, 446967, 447800, 448626, 449444, 450256, 451060, 451858, 452649, 453434, 454212, 454984, 455750, 456509, 457263, 458010, 458752, 459487, 460217, 460942, 461661, 462374, 463083, 463786, 464483, 465176, 465864, 466546, 467224, 467897, 468565, 469229, 469888, 470542, 471192, 471837, 472478, 473115, 473747, 474376, 475000, 475620, 476236, 476848, 477456, 478060, 478660, 479257, 479849, 480438, 481024, 481606, 482184, 482759, 483330, 483898, 484462, 485024, 485581, 486136, 486687, 487235, 487780, 488322, 488861, 489396, 489929, 490459, 490986, 491509, 492030, 492548, 493064, 493576, 494086, 494593, 495097, 495599, 496098, 496594, 497088, 497579, 498067, 498553, 499037, 499518, 499997, 500473, 500947, 501419, 501888, 502355, 502820, 503282, 503742, 504200, 504656, 505109, 505560, 506009, 506456, 506901, 507344, 507785, 508224, 508661, 509095, 509528, 509959, 510387, 510814, 511239, 511662, 512083, 512503, 512920, 513336, 513750, 514162, 514572, 514980, 515387, 515792, 516195, 516596, 516996, 517394, 517791, 518185, 518579, 518970, 519360, 519748, 520135, 520520, 520904, 521286, 521666, 522045, 522423, 522799, 523173, 523546, 523917, 524288, 524656, 525023, 525389, 525753]
private def lg (i : ℕ) := binaryExponents[i]?.getD 0
private def encloses (i : ℕ) := decide (2^lg i ≤ i^65536 ∧ i^65536 < 2^(lg i + 1))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
private lemma enclosed : (List.range 260).all (fun j => encloses (j+1)) = true := by
  decide +kernel
private def tally : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => lg i * a + tally xs
private noncomputable def logs (n : ℕ) : Blocks → ℝ
  | [] => 0
  | (i,a)::xs => (i:ℝ) * a * F (n/i) + logs n xs

private lemma remBound (u : ℕ) (xs : Blocks) (h : good xs = true) : remSum u xs ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Nat.add_le_add (Nat.mul_le_mul_right a (Nat.mod_lt _ h.1.1).le) (ih h.2)

private lemma logs_eq (n : ℕ) (xs : Blocks) (h : good xs = true) :
    logs n xs = ∑ d ∈ Icc 0 n, Λ d * ((↑(n/d):ℝ) * weight xs - remSum (n/d) xs) := by
  induction xs with
  | nil => simp [logs,weight,remSum]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [logs,ih h.2,factor_sum n _ (Nat.div_le_self n i),mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul,mul_comm i d,← Nat.div_div_eq_div_mul,weight,remSum]
    push_cast
    have he : (i:ℝ) * ↑(n/d/i) + ↑(n/d%i) = ↑(n/d) := by exact_mod_cast Nat.div_add_mod _ _
    linear_combination (Λ d * a) * he

private lemma weighted_upper (n : ℕ) (xs ys : Blocks) (hx : good xs = true) (hy : good ys = true)
    (he : weight xs = weight ys) (A B R : ℕ)
    (chk : ((List.range 3200).all fun i =>
      decide (remSum (i+1) ys + A ≤ remSum (i+1) xs + B)) = true)
    (hr : mass ys + A ≤ B + R) :
    logs n xs - logs n ys ≤ (B - (A:ℝ)) * ψ n + R * (1.39 * (n:ℝ) / 3200) := by
  have hsub : Icc 0 (n/3200) = (Icc 0 n).filter (· ≤ n/3200) := by
    ext d
    simp
    omega
  have tail : ψ (↑(n/3200) : ℝ) ≤ 1.39 * (n:ℝ) / 3200 := by
    have h : (↑(n/3200) : ℝ) * 3200 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 3200
    linarith [rough (n/3200)]
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg R)))
  rw [logs_eq n xs hx,logs_eq n ys hy,he,← sum_sub_distrib,
      psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,hsub,
      sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  by_cases hd' : d = 0
  · simp [hd']
  have hl : 1 ≤ n/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using (mem_Icc.mp hd).2)
  split
  · have h : remSum (n/d) ys + A ≤ remSum (n/d) xs + B + R := by
      have := remBound (n/d) ys hy
      omega
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) + R := by exact_mod_cast h
    linear_combination Λ d * ht
  next h =>
    have hm : n/d < 3200 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [mul_comm]
      exact lt_of_not_ge (fun h' => h ((Nat.le_div_iff_mul_le (by decide)).mpr h'))
    have hc := of_decide_eq_true (List.all_eq_true.mp chk (n/d-1) (List.mem_range.mpr (by omega)))
    rw [Nat.sub_add_cancel hl] at hc
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) := by exact_mod_cast hc
    rw [mul_zero]
    linear_combination Λ d * ht

private lemma lg_bound {i : ℕ} (hi : 0 < i) (hit : i ≤ 260) :
    lg i * Real.log 2 ≤ 65536 * Real.log (i:ℝ) ∧
    65536 * Real.log (i:ℝ) ≤ (lg i + (1:ℝ)) * Real.log 2 := by
  have h := List.all_eq_true.mp enclosed (i-1) (List.mem_range.mpr (by omega))
  change encloses (i-1+1) = true at h
  rw [Nat.sub_add_cancel hi, encloses, decide_eq_true_eq] at h
  have hl : (2:ℝ)^(lg i) ≤ (i:ℝ)^65536 := by exact_mod_cast h.1
  have hu : (i:ℝ)^65536 < (2:ℝ)^(lg i + 1) := by exact_mod_cast h.2
  have hlo := Real.log_le_log (by positivity) hl
  have hhi := Real.log_le_log (by positivity) hu.le
  rw [Real.log_pow,Real.log_pow] at hlo hhi
  push_cast at hlo hhi
  exact ⟨hlo,hhi⟩

private lemma piece {n i : ℕ} (hi : 0 < i) (hit : i ≤ 260) (hin : i ≤ n) :
    n * (Real.log n - 1) - n * (lg i + (1:ℝ)) * Real.log 2 / 65536 - i * (Real.log n + 1) ≤
      i * F (n/i) ∧
    i * F (n/i) ≤ n * (Real.log n - 1) - n * (lg i:ℝ) * Real.log 2 / 65536 + i * (Real.log n + 1) := by
  have h : (0:ℝ) < i := by positivity
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hi hin
  have h1 : 1 ≤ (n:ℝ) / i := by rw [le_div_iff₀ h,one_mul]; exact_mod_cast hin
  have h2 : (n:ℝ) / i ≤ n :=
    div_le_self hn.le (by exact_mod_cast hi)
  obtain ⟨l,u⟩ := T_bounds h1
  have lt := Real.log_le_log (by positivity) h2
  have hT : T ((n:ℝ)/i) = F (n/i) := by
    unfold T F
    rw [floor_div_nat hn.le, Nat.floor_natCast]
  rw [hT] at l u
  obtain ⟨hl,hu⟩ := lg_bound hi hit
  have he : (i:ℝ) * ((n:ℝ)/i * Real.log ((n:ℝ)/i) - (n:ℝ)/i) = n*(Real.log n - 1) - n*Real.log i := by
    rw [Real.log_div hn.ne' h.ne']
    field_simp
    ring
  constructor
  · linear_combination (i:ℝ) * l + (i:ℝ) * lt + (n:ℝ)/65536 * hu - he + h.le
  · linear_combination (i:ℝ) * u + (i:ℝ) * lt + (n:ℝ)/65536 * hl + he

private theorem logs_bounds {n : ℕ} (hn : 260 ≤ n) (xs : Blocks) (hx : good xs = true) :
    n*(Real.log n - 1) * weight xs - n * ((tally xs:ℝ) + weight xs) * Real.log 2 / 65536 -
      mass xs * (Real.log n + 1) ≤ logs n xs ∧
    logs n xs ≤ n*(Real.log n - 1) * weight xs - n * (tally xs:ℝ) * Real.log 2 / 65536 +
      mass xs * (Real.log n + 1) := by
  induction xs with
  | nil => simp [weight,logs,mass,tally]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨l,u⟩ := piece hx.1.1 hx.1.2 (hx.1.2.trans hn)
    obtain ⟨l',u'⟩ := ih hx.2
    rw [weight,logs,mass,tally]
    push_cast
    constructor
    · linear_combination (a:ℝ) * l + l'
    · linear_combination (a:ℝ) * u + u'
private def posL : List (ℕ × ℕ) := [(1, 9999999999), (6, 1666666667), (10, 1000000000), (14, 714285714), (15, 666666667), (21, 476190476), (22, 376392832), (25, 4631724), (26, 384615385), (32, 40532561), (33, 303030303), (34, 255969354), (35, 105342997), (38, 209828220), (39, 78072190), (44, 39076311), (46, 167619480), (48, 79491), (49, 28755500), (51, 60357125), (55, 104890956), (56, 3067472), (57, 133270388), (58, 45444647), (60, 51695019), (62, 59948827), (63, 6523492), (64, 6440729), (69, 12673563), (74, 47503802), (84, 70289390), (85, 27389736), (86, 36814310), (91, 4361385), (95, 9828435), (97, 1918308), (100, 4601455), (101, 17307174), (106, 26730809), (111, 27634437), (115, 60726960), (119, 36515305), (126, 5013886), (129, 3864152), (131, 5854346), (132, 2243332), (133, 13523783), (136, 9537073), (139, 2655922), (142, 12974024), (144, 598950), (146, 19800684), (150, 6458425), (151, 3974411), (155, 5906454), (160, 26517009), (161, 7427054), (166, 16209412), (167, 1837348), (173, 7198957), (180, 26925416), (194, 2018362), (197, 1363922), (203, 9502437), (209, 11500421), (210, 30260580), (218, 6356079), (219, 12420139), (223, 9390390), (225, 18244525), (235, 24912691), (236, 9772715), (242, 7104784), (245, 17017037), (247, 8992739), (252, 1646112), (258, 12961686), (259, 1589399)]
private def negL : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 769230769), (16, 81065122), (17, 511938709), (19, 526315789), (23, 360027926), (24, 4824713), (28, 162014318), (29, 188399968), (30, 513544697), (31, 148182551), (37, 99648781), (40, 25457195), (42, 270664473), (43, 200746329), (45, 102081313), (47, 102897760), (50, 2315862), (52, 29649801), (53, 53461617), (59, 54626790), (61, 10579710), (66, 112962852), (67, 11514163), (70, 85592839), (71, 25948048), (72, 46953827), (73, 67815885), (76, 3322836), (78, 44342499), (79, 1055540), (81, 11718906), (82, 14785314), (83, 32418823), (89, 5714940), (93, 23623546), (98, 61871890), (104, 13928603), (105, 36217124), (109, 12186854), (110, 48730968), (114, 48858636), (127, 5009416), (130, 15493859), (141, 4863492), (154, 10388017), (177, 5370948), (192, 1563693), (193, 1374949), (199, 15390524), (202, 2071452), (206, 21946836), (213, 8346087), (230, 1487654), (231, 12984780), (238, 10879446), (241, 21859141)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testL : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negL + 0 ≤ remSum (n+1) posL + 10000000177)) = true := by
  decide +kernel
private def posU : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 572286819), (17, 588235294), (19, 431018546), (20, 18135652), (23, 259915473), (24, 167581005), (29, 299735499), (30, 376922351), (31, 115548960), (37, 27450550), (41, 213609594), (42, 172233350), (43, 51441050), (44, 34046911), (45, 98530157), (47, 15600328), (50, 511848), (53, 18715337), (56, 5078736), (59, 75116798), (61, 30373600), (63, 4661202), (66, 50322343), (67, 27227133), (68, 32319503), (70, 106281838), (72, 19515677), (73, 17646747), (76, 27485115), (78, 14815088), (79, 10896920), (81, 26738732), (97, 8933529), (99, 3025610), (100, 6916669), (102, 33001272), (104, 1864241), (105, 40191704), (110, 17161529), (112, 10720068), (113, 95218), (114, 29234653), (116, 9318615), (117, 15249200), (118, 9703699), (119, 5474521), (138, 7810457), (142, 131278), (144, 9572036), (147, 14670754), (149, 14043798), (151, 10295515), (154, 11138811), (160, 6327283), (165, 10155817), (166, 9977584), (167, 1637365), (170, 8778805), (174, 22820696), (175, 10771713), (178, 31043988), (179, 15376529), (188, 3774998), (189, 20266368), (190, 28060656), (192, 2476226), (206, 14260067), (207, 5483395), (213, 20711180), (223, 15430427), (227, 10043297), (229, 8673651), (230, 3583557), (238, 6679602), (245, 16029495), (250, 1774739), (254, 5332761), (256, 1018528), (257, 3301272), (258, 4019049), (260, 1001690)]
private def negU : List (ℕ × ℕ) := [(1, 9999999992), (6, 1666666667), (10, 1000000000), (14, 531409189), (15, 666666667), (21, 407241211), (22, 454545455), (26, 286143409), (28, 91438263), (32, 8148223), (33, 100644685), (34, 294117647), (35, 285714286), (38, 144451960), (39, 29630177), (40, 9067826), (46, 89607439), (48, 29471296), (51, 66002544), (55, 67068889), (57, 101348869), (58, 149867750), (65, 7040890), (77, 32727304), (80, 9353559), (82, 58063344), (83, 5653942), (85, 34609864), (87, 45641392), (88, 4707986), (89, 17329751), (90, 54627867), (93, 18533492), (94, 31287012), (95, 65017259), (96, 22411749), (98, 15153641), (106, 7803828), (108, 10997524), (109, 16544466), (115, 1950287), (123, 23916157), (133, 12330358), (140, 1187909), (155, 11232208), (163, 2858331), (164, 6561760), (177, 49314052), (194, 2145270), (199, 925699), (203, 14390278), (210, 32860241), (217, 2702793), (221, 24649993), (222, 4575092)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testU : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negU + 9999999128 ≤ remSum (n+1) posU + 0)) = true := by
  decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
private lemma sharpL (n : ℕ) (hn : 260 ≤ n) :
    0.959 * n - 51 * (Real.log n + 1) ≤ ψ n := by
  have gposL : good posL = true := by decide +kernel
  have wposL : weight posL = 17737264251 := by decide +kernel
  have mposL : mass posL = 257163710511 := by decide +kernel
  have tposL : tally posL = 2159858774807986 := by decide +kernel
  have gnegL : good negL = true := by decide +kernel
  have wnegL : weight negL = 17737264251 := by decide +kernel
  have mnegL : mass negL = 247640213277 := by decide +kernel
  have tnegL : tally negL = 3077262547984958 := by decide +kernel
  have he : weight posL = weight negL := wposL.trans wnegL.symm
  have l := (logs_bounds hn posL gposL).1
  have r := (logs_bounds hn negL gnegL).2
  have hh := weighted_upper n posL negL gposL gnegL he
    0 10000000177 237640213100 testL (by rw [mnegL])
  rw [wposL, mposL, tposL] at l
  rw [wnegL, mnegL, tnegL] at r
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'
  push_cast at hh l r
  linarith only [l,r,hh,hl,hn',hu,hd]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
private lemma sharpU (n : ℕ) (hn : 260 ≤ n) :
    ψ n ≤ 1.039 * n + 51 * (Real.log n + 1) := by
  have gposU : good posU = true := by decide +kernel
  have wposU : weight posU = 17128357742 := by decide +kernel
  have mposU : mass posU = 255139872568 := by decide +kernel
  have tposU : tally posU = 2913950601578971 := by decide +kernel
  have gnegU : good negU = true := by decide +kernel
  have wnegU : weight negU = 17128357742 := by decide +kernel
  have mnegU : mass negU = 209136221958 := by decide +kernel
  have tnegU : tally negU = 1940990931108779 := by decide +kernel
  have he : weight posU = weight negU := wposU.trans wnegU.symm
  have l := (logs_bounds hn posU gposU).1
  have r := (logs_bounds hn negU gnegU).2
  have hh := weighted_upper n posU negU gposU gnegU he
    9999999128 0 219136221086 testU (by rw [mnegU])
  rw [wposU, mposU, tposU] at l
  rw [wnegU, mnegU, tnegU] at r
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'
  push_cast at hh l r
  linarith only [l,r,hh,hl,hn',hu,hd]


private lemma weakening {x : ℕ} (hx : 0 < x) :
    Real.log x ≤ 0.00002 * x + 16 := by
  have hpos : 0 < (x : ℝ) := by exact_mod_cast hx
  have he := Real.log_le_sub_one_of_pos (show 0 < (x:ℝ)/2^16 by positivity)
  rw [Real.log_div hpos.ne' (by positivity),Real.log_pow] at he
  norm_num at he
  linarith [Real.log_two_lt_d9]


private lemma increase {m d : ℕ} (hd : 100000 ≤ d) (hm : 260 ≤ m)
    (h : 10*m ≤ 9*d) : ψ m < ψ d := by
  have u := sharpU m hm
  have l := sharpL d (by omega)
  have h₁ := weakening (x:=d) (by omega)
  have h₂ := weakening (x:=m) (by omega)
  have h₃ : 10*(m:ℝ) ≤ 9*d := by exact_mod_cast h
  have h₄ : (100000:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [u,l,h₁,h₂,h₃,h₄]

private lemma far {c d B : ℕ} (hc : 1 ≤ c) (hd : 100000 ≤ d)
    (hc' : 3*(d-c+1) ≤ d) (hh : d < 10*(d-c+1)) (hB : B < c)
    (ht : ∀ z ∈ Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ B) : False := by
  have hi := increase (m:=c-1) hd (by omega) (by omega)
  rw [psi_eq_log_lcmUpto,psi_eq_log_lcmUpto] at hi
  have hdiv : Nat.lcmUpto d ∣ Nat.lcmUpto (c-1) := by
    rw [Nat.lcmUpto]
    apply Finset.lcm_dvd
    intro x hx
    obtain ⟨hx',hxd⟩ := mem_Icc.mp hx
    by_cases ht' : x < c
    · exact Finset.dvd_lcm (s:=Icc 1 (c-1)) (f:=id) (mem_Icc.mpr ⟨hx',by omega⟩)
    exact single_dvd_lcmUpto hx' (fun p hp =>
      (ht _ (mem_Icc.mpr ⟨by omega,hxd⟩) p hp).trans (by omega))
  have hu : (Nat.lcmUpto d : ℝ) ≤ Nat.lcmUpto (c-1) :=
    by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos _) hdiv
  exact hi.not_ge (Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos d) hu)

end Estimates

private def table : List (ℕ × ℕ) := [
  (90001, 1), (81001, 1), (72901, 1), (65617, 1), (59063, 1), (53161, 1), (47857, 1), (43093, 1),
  (38783, 1), (34913, 1), (31469, 1), (28349, 1), (25523, 1), (22973, 1), (20681, 1), (18617, 1),
  (16759, 1), (15083, 1), (13577, 1), (12227, 1), (11027, 1), (9929, 1), (8941, 1), (8053, 1),
  (7247, 1), (6529, 1), (5879, 1), (5297, 1), (4783, 1), (4327, 1), (3907, 1), (3517, 1),
  (3167, 1), (2851, 1), (2579, 1), (2333, 1), (2099, 1), (1889, 1), (1709, 1), (1543, 1),
  (1399, 1), (1259, 1), (1151, 1), (1039, 1), (937, 1), (853, 1), (769, 1), (701, 1),
  (631, 1), (569, 1), (2, 9), (461, 1), (419, 1), (379, 1), (7, 3), (311, 1),
  (281, 1), (2, 8), (233, 1), (211, 1), (191, 1), (173, 1), (157, 1), (149, 1),
  (137, 1), (5, 3), (113, 1), (101, 1), (97, 1), (89, 1), (3, 4), (73, 1),
  (67, 1), (61, 1), (59, 1), (53, 1), (47, 1), (43, 1), (41, 1), (37, 1)]

private def few : List (ℕ × ℕ) := [
  (2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2), (11, 1),
  (13, 1), (2, 4), (17, 1), (19, 1), (23, 1), (5, 2), (3, 3), (29, 1),
  (31, 1), (2, 5)]

-- For the sparse list we can certify all larger primes with a single gcd each.
private def testPrime (p : ℕ) :=
  if p ≤ 317 then decide p.Prime
  else decide (p ≤ 100000 ∧ Nat.gcd p (Nat.factorial 317) = 1)

private lemma testPrime_sound {p : ℕ} (hp : testPrime p = true) : p.Prime := by
  unfold testPrime at hp
  split at hp
  · exact of_decide_eq_true hp
  next hg =>
    obtain ⟨hu,he⟩ := of_decide_eq_true hp
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega,?_⟩
    intro r h₁ h₂ hd
    have hr : Nat.sqrt p < 318 := Nat.sqrt_lt.mpr (by omega)
    have h : r ∣ 1 := he ▸ Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (by omega))
    have := Nat.le_of_dvd (by omega : 0 < 1) h
    omega

private def covers : ℕ → List (ℕ × ℕ) → Bool
  | i,[] => decide (i < 37)
  | i,(p,e)::l => testPrime p && decide (9*i < 10*p^e) && covers (p^e-1) l

private lemma covered {i d : ℕ} {l : List (ℕ × ℕ)} (h : covers i l = true)
    (h₁ : 37 ≤ d) (h₂ : d ≤ i) : ∃ p e : ℕ, p.Prime ∧ 9*d < 10*p^e ∧ p^e ≤ d := by
  induction l generalizing i with
  | nil => simp only [covers,decide_eq_true_eq] at h;omega
  | cons a l ih =>
    rcases a with ⟨p,e⟩
    rw [covers,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases ht : p^e ≤ d
    · exact ⟨p,e,testPrime_sound h.1.1,by omega,ht⟩
    exact ih h.2 (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private lemma table_ok : covers 100000 table = true := by decide +kernel

private def witness (d k : ℕ) : Bool :=
  few.any fun t =>
    let q := t.1^t.2
    decide (t.1.Prime ∧ min (d-k) (3*k-1) < q ∧ d-k < d/q*q ∧ d/q*q ≤ d)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
private lemma tiny_ok : ∀ d k : Fin 37, 0 < k.val → 3*k.val ≤ d.val →
    d.val < 10*k.val → witness d.val k.val = true := by decide +kernel

private lemma small {k d : ℕ} (hk : 0 < k) (hd : d ≤ 100000)
    (hc : 3*k ≤ d) (hh : d < 10*k) :
    ∃ z p e : ℕ, d-k < z ∧ z ≤ d ∧ p.Prime ∧ p^e ∣ z ∧ min (d-k) (3*k-1) < p^e := by
  by_cases h₁ : 37 ≤ d
  · obtain ⟨p,e,hp,hl,hu⟩ := covered table_ok h₁ hd
    exact ⟨p^e,p,e,by omega,hu,hp,dvd_refl _,by omega⟩
  have hz : witness d k = true := tiny_ok ⟨d,by omega⟩ ⟨k,by omega⟩ hk hc hh
  rw [witness,List.any_eq_true] at hz
  obtain ⟨⟨p,e⟩,_,ht⟩ := hz
  obtain ⟨hp,hq,hl,hu⟩ := of_decide_eq_true ht
  exact ⟨d/(p^e)*p^e,p,e,hl,hu,hp,dvd_mul_left _ _,hq⟩

private theorem impossible {a b c d n : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c)
    (hcd : c ≤ d) (hlen : b-a ≤ d-c) (hshort : 3*(d-c+1) ≤ d)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (∑ x ∈ Icc c d, (x : ℚ)⁻¹) = (n : ℚ)) : False := by
  let k := d-c+1
  let B := max b (d-c)
  have hk : k = d-c+1 := rfl
  have hB : B = max b (d-c) := rfl
  have h₀ := first_bound (t:=1) ha hab hbc hcd hk hlen (by decide) (by omega) hs
  have h₁ : B < c := by omega
  have ht : ∀ z ∈ Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ B :=
    fun z hz p hp => bounded a b c d n z p hp ha hab hbc hs hz
  have hh : d < 10*k := by
    by_contra! h
    have hx := first_bound (t:=8) ha hab hbc hcd hk hlen (by decide) (by omega) hs
    have hl := ten k B (by omega)
    have hu : k * d.choose k ≤ Nat.lcmUpto B :=
      choose_mul_len_le_lcmUpto (by omega) hcd ht
    apply hl.not_ge
    calc
      _ ≤ d.choose k := Nat.choose_le_choose k h
      _ ≤ k * d.choose k := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ Nat.lcmUpto B := hu
      _ ≤ _ := cap B
  by_cases hd : 100000 ≤ d
  · exact far (by omega) hd hshort hh h₁ ht
  obtain ⟨z,p,e,hz,hzd,hp,hpe,hg⟩ := small (by omega) (by omega : d ≤ 100000) hshort hh
  let : Fact p.Prime := ⟨hp⟩
  have he : e ≤ padicValNat p z := (padicValNat_dvd_iff_le (by omega : z ≠ 0)).mp hpe
  have hi := (Nat.pow_le_pow_right hp.pos he).trans (ht z (mem_Icc.mpr ⟨by omega,hzd⟩) p hp)
  omega

end TwoBlocks

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R2_H1_R1.H2 := by
  intro a b c d n ha hab hbc hcd hlen hshort hs
  exact TwoBlocks.impossible ha hab hbc hcd hlen hshort hs
