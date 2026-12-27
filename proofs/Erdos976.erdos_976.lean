import FormalConjectures.ErdosProblems.«976»

/-!
# Erdős 976 的算术估计

用模平方自由整数的乘法过程给出显式双边估计。估计依赖多项式值的根基，
不涉及求最大素因子。这里不讨论另两个关于幂次下界的猜想。
-/

open Polynomial Finset Filter Asymptotics UniqueFactorizationMonoid

/- 对模 R 的每一对剩余类 (a,x)，依次用 a+1, a+2, ... 乘 x。
   第 k 步后仍非零的 x 有 R - gcd(R,(a+1)...(a+k)) 个。
   对 a 和 k 求和，再除以 R²，得到首次变为零的平均步数。 -/
private def survivors (R a k : ℕ) : ℕ :=
  R - Nat.gcd R ((a + 1).ascFactorial k)

private def mass (R : ℕ) : ℕ :=
  ∑ a ∈ range R, ∑ k ∈ range R, survivors R a k

private noncomputable def meanTime (R : ℕ) : ℝ :=
  1 + (mass R : ℝ) / (R : ℝ)^2

noncomputable def OMA.answer : ℤ[X] → ℕ → ℝ := fun f n =>
  meanTime (radical (∏ m ∈ Icc 1 n, f.eval (m : ℤ)).natAbs)

private lemma mass_upper {N : ℕ} (hN : N ≠ 0) :
    mass (radical N) ≤ N.maxPrimeFac * (radical N)^2 := by
  let R := radical N
  let p := N.maxPrimeFac
  have hz (a k : ℕ) (hk : p ≤ k) : survivors R a k = 0 := by
    have hfac : R ∣ k.factorial := by
      apply (Nat.radical_dvd_iff (Nat.factorial_pos k).ne').mpr
      intro q hq
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
      exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_factorial.mpr
        ((Nat.le_maxPrimeFac hN hp hd).trans hk), (Nat.factorial_pos k).ne'⟩
    unfold survivors
    rw [Nat.gcd_eq_left (hfac.trans (Nat.factorial_dvd_ascFactorial _ _)), Nat.sub_self]
  have hrow (a : ℕ) : ∑ k ∈ range R, survivors R a k ≤ p * R := by
    calc
      _ ≤ ∑ k ∈ range (R+p), survivors R a k :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
      _ = ∑ k ∈ range p, survivors R a k := by
        apply Eq.symm
        apply sum_subset (range_mono (by omega))
        intro k _ hk
        exact hz a k (by simpa using hk)
      _ ≤ ∑ _k ∈ range p, R := sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = _ := by simp
  calc
    _ ≤ ∑ _a ∈ range R, p * R := sum_le_sum fun a _ => hrow a
    _ = p * R^2 := by simp; ring

private lemma short_interval {R p : ℕ} (hr : 0 < R) (hp : p.Prime) (hd : p ∣ R)
    (b i k : ℕ) (hi : i < (p+1)/2) (hk : k < (p+1)/2) :
    R ≤ 2 * survivors R (b*p+i) k := by
  have hn : ¬p ∣ (b*p+i+1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_prod_range]
    apply (Nat.prime_iff.mp hp).not_dvd_finsetProd
    intro j hj
    have hj' := mem_range.mp hj
    rw [show b*p+i+1+j = b*p+(i+1+j) by omega, Nat.dvd_add_right (Nat.dvd_mul_left p b)]
    intro h
    have := Nat.le_of_dvd (by omega : 0 < i+1+j) h
    omega
  unfold survivors
  generalize he : (b*p+i+1).ascFactorial k = t at *
  have hle : 2 * Nat.gcd R t ≤ R := by
    by_contra! h
    have heq := Nat.eq_of_dvd_of_lt_two_mul hr.ne' (Nat.gcd_dvd_left R t) h
    exact hn (hd.trans (Nat.gcd_eq_left_iff_dvd.mp (by omega)))
  omega

-- 在每一段 p 个起点中，取前半段起点和前半段步数形成的矩形。
private lemma mass_lower {R p : ℕ} (hr : 0 < R) (hp : p.Prime) (hd : p ∣ R) :
    p * R^2 ≤ 8 * mass R := by
  let w := (p+1)/2
  have hw : w ≤ p := by unfold w; omega
  have hwR := hw.trans (Nat.le_of_dvd hr hd)
  let row := fun a => ∑ k ∈ range R, survivors R a k
  have block (b : ℕ) : p*p*R ≤ 8 * ∑ i ∈ range p, row (b*p+i) := by
    have rect : w*w*R ≤ 2 * ∑ i ∈ range p, row (b*p+i) := by
      calc
        _ = ∑ _i ∈ range w, ∑ _k ∈ range w, R := by simp [mul_assoc]
        _ ≤ ∑ i ∈ range w, ∑ k ∈ range w, 2 * survivors R (b*p+i) k := by
          exact sum_le_sum fun i hi => sum_le_sum fun k hk =>
            short_interval hr hp hd b i k (mem_range.mp hi) (mem_range.mp hk)
        _ = 2 * ∑ i ∈ range w, ∑ k ∈ range w, survivors R (b*p+i) k := by
          simp only [Finset.mul_sum]
        _ ≤ _ := by
          apply Nat.mul_le_mul_left
          refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i => row (b*p+i))
            (range_mono hw) (by intros; omega))
          exact sum_le_sum fun i _ =>
            sum_le_sum_of_subset_of_nonneg (range_mono hwR) (by intros; omega)
    have hpw : p ≤ 2*w := by unfold w; omega
    calc
      _ ≤ (2*w)*(2*w)*R := Nat.mul_le_mul_right _ (Nat.mul_le_mul hpw hpw)
      _ = 4*(w*w*R) := by ring
      _ ≤ _ := by omega
  have blocks (b : ℕ) : b*(p*p*R) ≤ 8 * ∑ a ∈ range (b*p), row a := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul b, Nat.succ_mul b p, sum_range_add]
      have := block b
      omega
  obtain ⟨b, hb⟩ := hd
  calc
    p * R^2 = p * R * R := by ring
    _ = b*(p*p*R) := by
      rw [hb]
      ring
    _ ≤ _ := by
      have h := blocks b
      rw [mul_comm b p, ← hb] at h
      exact h

private lemma time_bounds {N : ℕ} (hN : N ≠ 0) :
    (N.maxPrimeFac : ℝ) ≤ 8 * meanTime (radical N) ∧
    meanTime (radical N) ≤ 2 * N.maxPrimeFac := by
  let R := radical N
  have hr : 0 < R := Nat.radical_pos N
  have hrr : 0 < (R : ℝ)^2 := by positivity
  have hu : (mass R : ℝ) ≤ N.maxPrimeFac * (R : ℝ)^2 := by
    exact_mod_cast mass_upper hN
  have hu' := (div_le_iff₀ hrr).mpr hu
  have hz : 0 ≤ (mass R : ℝ) / (R : ℝ)^2 := by positivity
  change (N.maxPrimeFac : ℝ) ≤ 8 * (1 + (mass R : ℝ) / (R : ℝ)^2) ∧
    1 + (mass R : ℝ) / (R : ℝ)^2 ≤ 2 * N.maxPrimeFac
  by_cases h : N = 1
  · subst N
    simp only [Nat.maxPrimeFac_one, Nat.cast_one] at hu' ⊢
    constructor <;> linarith
  have hgt : 1 < N := by omega
  have hp := Nat.prime_maxPrimeFac_of_one_lt N hgt
  have hd : N.maxPrimeFac ∣ R := by
    have hm : N.maxPrimeFac ∈ R.primeFactors := by
      rw [Nat.primeFactors_radical]
      exact Nat.mem_primeFactors.mpr ⟨hp, Nat.maxPrimeFac_dvd, hN⟩
    exact (Nat.mem_primeFactors.mp hm).2.1
  have hl : (N.maxPrimeFac : ℝ) * (R : ℝ)^2 ≤ 8 * (mass R : ℝ) := by
    exact_mod_cast mass_lower hr hp hd
  have hl' := (le_div_iff₀ hrr).mpr hl
  rw [mul_div_assoc] at hl'
  have hp' : (1 : ℝ) < N.maxPrimeFac := by exact_mod_cast hp.one_lt
  constructor <;> linarith

theorem OMA.solution : Erdos976.erdos_976.answer = OMA.answer → type_of% @Erdos976.erdos_976 := by
  intro h
  rw [h]
  intro f hf hd
  have bounds (n : ℕ) : (Erdos976.F f n : ℝ) ≤ 8 * OMA.answer f n ∧
      OMA.answer f n ≤ 2 * Erdos976.F f n := by
    apply time_bounds
    apply Int.natAbs_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro m _
    exact hf.not_isRoot_of_natDegree_ne_one (by omega)
  have nonneg (n : ℕ) : 0 ≤ OMA.answer f n := by
    have := (bounds n).1
    linarith [Nat.cast_nonneg (α := ℝ) (Erdos976.F f n)]
  constructor
  · refine isBigO_iff.mpr ⟨8, Eventually.of_forall fun n => ?_⟩
    simpa only [Real.norm_of_nonneg (nonneg n), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      using (bounds n).1
  · refine isBigO_iff.mpr ⟨2, Eventually.of_forall fun n => ?_⟩
    simpa only [Real.norm_of_nonneg (nonneg n), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      using (bounds n).2
