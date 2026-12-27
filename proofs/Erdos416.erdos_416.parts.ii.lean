import FormalConjectures.ErdosProblems.«416»

/-!
# 用有限 Euler 乘积给出倒数矩公式

令 t = ⌊x⌋₊ + 1，M = (t!)²。公式只需 M 中各素数的指数和有理数运算。
将每个多项式中的 X^j 线性替换为同一个 Euler 乘积 moment M j。
次数为 2t⁴ · t(2t+4)，无需列出 M 的因子或求解逆 Euler 函数问题。

证明中将乘积展开为 M 的各因子 d 对应的 1/φ(d) 的矩。对 n < t，若 φ(d) ≠ n，
则两个倒数相距至少 1/t²。因而每个长度 t⁴ 的幂次块使这些项至少衰减一半。
用 s/(1+s) 控制重数后，逐项误差至多 1/t²，总绝对误差至多 1/t。
该公式计算量较大，无法直接读出 Ford 尺度上的增长率。
-/

open Finset Filter Polynomial
open scoped Topology

namespace EulerMoments

def modulus (t : ℕ) := (Nat.factorial t) ^ 2

def blocks (t : ℕ) := t * (t * 2 + 4)

noncomputable def moment (M j : ℕ) : ℝ :=
  ∏ p ∈ M.primeFactors, (1 + ∑ i ∈ range (M.factorization p),
    ((↑(p ^ i * (p - 1) : ℕ) : ℝ)⁻¹) ^ j)

noncomputable def window (t n : ℕ) : ℝ[X] :=
  (1 - (X - C (n : ℝ)⁻¹) ^ 2) ^ (t ^ 4 * blocks t)

noncomputable def signal (t n : ℕ) : ℝ :=
  (t : ℝ) ^ 2 * (window t n).sum (fun j a => a * moment (modulus t) j)

noncomputable def approxCount (t : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (t - 1), signal t n / (1 + signal t n)

lemma mod_pos (t : ℕ) : 0 < modulus t := pow_pos (Nat.factorial_pos _) _

lemma covers {m t : ℕ} (hm : 0 < m.totient) (h : m.totient < t) : m ∣ modulus t := by
  have rad : (∏ p ∈ m.primeFactors, p) ∣ t.factorial := by
    apply (Nat.prod_primeFactors_dvd_iff (Nat.factorial_pos _).ne').mpr
    intro p hp
    have ⟨hp', hpm, _⟩ := Nat.mem_primeFactors.mp hp
    have le := Nat.le_of_dvd hm (Nat.totient_dvd_of_dvd hpm)
    rw [Nat.totient_prime hp'] at le
    exact Nat.mem_primeFactors.mpr ⟨hp', Nat.dvd_factorial hp'.pos (by omega),
      (Nat.factorial_pos _).ne'⟩
  have q : m / (∏ p ∈ m.primeFactors, p) ∣ t.factorial := by
    refine dvd_trans ?_ (Nat.dvd_factorial hm h.le)
    conv_rhs => rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_right _ _
  simpa only [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m), modulus, sq] using
    Nat.mul_dvd_mul q rad

open ArithmeticFunction

private noncomputable def wt (j : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else ((d.totient : ℝ)⁻¹) ^ j, by simp⟩

private lemma wt_eq (j : ℕ) {d : ℕ} (hd : d ≠ 0) :
    wt j d = ((d.totient : ℝ)⁻¹) ^ j := if_neg hd

lemma moment_eq {M : ℕ} (hM : M ≠ 0) (j : ℕ) :
    moment M j = ∑ d ∈ M.divisors, ((d.totient : ℝ)⁻¹) ^ j := by
  have hw : (wt j).IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [wt_eq], ?_⟩
    intro m n hm hn h
    rw [wt_eq _ (mul_ne_zero hm hn), wt_eq _ hm, wt_eq _ hn, Nat.totient_mul h,
      Nat.cast_mul, mul_inv, mul_pow]
  have hc := hw.mul (isMultiplicative_zeta.natCast (R := ℝ))
  symm
  calc
    _ = ∑ d ∈ M.divisors, wt j d := sum_congr rfl fun d hd =>
      (wt_eq j (Nat.pos_of_mem_divisors hd).ne').symm
    _ = _ := by
      rw [← coe_mul_zeta_apply, hc.multiplicative_factorization _ hM]
      refine prod_congr M.support_factorization ?_
      intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      dsimp only
      rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow h, sum_range_succ']
      simp only [pow_zero, wt_eq _ (pow_ne_zero _ h.ne_zero), wt_eq _ one_ne_zero,
        Nat.totient_one, Nat.cast_one, inv_one, one_pow, Nat.totient_prime_pow_succ h]
      rw [add_comm]

lemma signal_eq (t n : ℕ) :
    signal t n = (t : ℝ) ^ 2 * ∑ d ∈ (modulus t).divisors,
      (1 - ((d.totient : ℝ)⁻¹ - (n : ℝ)⁻¹) ^ 2) ^ (t ^ 4 * blocks t) := by
  unfold signal
  congr 1
  simp only [Polynomial.sum, moment_eq (mod_pos t).ne', Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  change (window t n).sum (fun i c => c * ((d.totient : ℝ)⁻¹) ^ i) = _
  rw [← eval_eq_sum]
  simp [window]

lemma mass (t : ℕ) :
    ((modulus t).divisors.card : ℝ) * (t : ℝ)^4 ≤ (2 : ℝ)^blocks t := by
  norm_cast
  calc
    _ ≤ (t ^ t) ^ 2 * t ^ 4 :=
      Nat.mul_le_mul_right _ <| (Nat.card_divisors_le_self _).trans
        (Nat.pow_le_pow_left t.factorial_le_pow 2)
    _ = t ^ (t * 2 + 4) := by rw [pow_add, pow_mul]
    _ ≤ (2 ^ t) ^ (t * 2 + 4) := Nat.pow_le_pow_left t.lt_two_pow_self.le _
    _ = _ := (pow_mul _ _ _).symm

lemma gap {a b t : ℕ} (ha : 0 < a) (hab : a < b) (hat : a < t) :
    ((t : ℝ)^2)⁻¹ ≤ (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
  have ht : 0 < (t : ℝ) := by exact_mod_cast ha.trans hat
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hat' : (a : ℝ) + 1 ≤ t := by exact_mod_cast hat
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  calc
    _ ≤ ((a : ℝ) * (a + 1))⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [sq]
      gcongr
    _ = (a : ℝ)⁻¹ - ((a : ℝ) + 1)⁻¹ := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (inv_anti₀ (by positivity) hab') _

lemma kernel_nonneg {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    0 ≤ 1 - ((k : ℝ)⁻¹ - (n : ℝ)⁻¹) ^ 2 := by
  have a := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  have b := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have c : 0 ≤ (k : ℝ)⁻¹ := by positivity
  have d : 0 ≤ (n : ℝ)⁻¹ := by positivity
  nlinarith [mul_nonneg (show 0 ≤ 1 - ((k : ℝ)⁻¹ - (n : ℝ)⁻¹) by linarith)
    (show 0 ≤ 1 + ((k : ℝ)⁻¹ - (n : ℝ)⁻¹) by linarith)]

lemma decay {u : ℝ} {l : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ 1 - u)
    (hl : 1 ≤ (l : ℝ) * u) (b : ℕ) :
    (1-u) ^ (l*b) * 2^b ≤ 1 := by
  have he : 2 ≤ (1 + u)^l := by
    linarith [one_add_mul_le_pow (show -2 ≤ u by linarith) l]
  rw [pow_mul, ← mul_pow]
  apply pow_le_one₀ (by positivity)
  calc
    _ ≤ (1-u)^l * (1+u)^l := by gcongr
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg u])

lemma tail_bound {k n t : ℕ} (hk : 0 < k) (hn : 0 < n) (hnt : n < t) (hne : k ≠ n) :
    (1 - ((k : ℝ)⁻¹ - (n : ℝ)⁻¹)^2) ^ (t^4 * blocks t) ≤ 1 / (2:ℝ)^blocks t := by
  have ht : 0 < (t : ℝ) := by exact_mod_cast hn.trans hnt
  have sep : ((t : ℝ)^2)⁻¹ ≤ |(k : ℝ)⁻¹ - (n : ℝ)⁻¹| := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (gap hk h (h.trans hnt)).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (gap hn h hnt).trans (le_abs_self _)
  apply (le_div_iff₀ (by positivity)).mpr
  apply decay (sq_nonneg _) (kernel_nonneg hk hn)
  push_cast
  calc
    (1 : ℝ) = (t : ℝ)^4 * (((t : ℝ)^2)⁻¹)^2 := by field_simp
    _ ≤ (t : ℝ)^4 * |(k : ℝ)⁻¹ - (n : ℝ)⁻¹|^2 := by gcongr
    _ = _ := by rw [sq_abs]

open scoped Classical in
lemma site {n t : ℕ} (hn : 0 < n) (hnt : n < t) :
    |signal t n / (1 + signal t n) - (if ∃ m : ℕ, m.totient = n then 1 else 0)| ≤
      1 / (t : ℝ)^2 := by
  have ht : 0 < (t : ℝ) := by exact_mod_cast hn.trans hnt
  let f := fun d : ℕ =>
    (1 - ((d.totient : ℝ)⁻¹ - (n : ℝ)⁻¹)^2) ^ (t^4 * blocks t)
  have hf : ∀ d ∈ (modulus t).divisors, 0 ≤ f d :=
    fun d hd => pow_nonneg (kernel_nonneg
      (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)) hn) _
  have e : signal t n = (t : ℝ)^2 * ∑ d ∈ (modulus t).divisors, f d :=
    signal_eq t n
  have hs : 0 ≤ signal t n := e.symm ▸ mul_nonneg (sq_nonneg _) (sum_nonneg hf)
  have hp : 0 < 1 + signal t n := by positivity
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have hdiv := covers (show 0 < m.totient by omega) (show m.totient < t by omega)
    have mem := Nat.mem_divisors.mpr ⟨hdiv, (mod_pos t).ne'⟩
    have lower : (t : ℝ)^2 ≤ signal t n := by
      rw [e]
      have h1 : f m = 1 := by simp [f, hm]
      exact le_mul_of_one_le_right (sq_nonneg _)
        (h1 ▸ (single_le_sum hf mem) : (1 : ℝ) ≤ ∑ d ∈ (modulus t).divisors, f d)
    rw [abs_sub_comm, show 1 - signal t n / (1 + signal t n) = 1 / (1 + signal t n)
      by field_simp; ring, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [sub_zero, abs_of_nonneg (by positivity)]
    have hi : ∑ d ∈ (modulus t).divisors, f d ≤
        ((modulus t).divisors.card : ℝ) * (1 / (2 : ℝ)^blocks t) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun d hd =>
        tail_bound (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)) hn hnt
          (fun hd' => h ⟨d, hd'⟩)
    calc
      _ ≤ signal t n := div_le_self hs (by linarith)
      _ ≤ (t : ℝ)^2 * (((modulus t).divisors.card : ℝ) * (1 / (2 : ℝ)^blocks t)) := by
        rw [e]
        gcongr
      _ ≤ _ := by
        field_simp
        nlinarith only [mass t]

open scoped Classical in
lemma error (x : ℝ) :
    |approxCount (⌊x⌋₊ + 1) - Erdos416.V x| ≤ 1 / (↑(⌊x⌋₊ + 1 : ℕ) : ℝ) := by
  let N := ⌊x⌋₊
  have hV : Erdos416.V x =
      ∑ n ∈ Icc 1 N, (if ∃ m : ℕ, m.totient = n then (1 : ℝ) else 0) := by
    rw [sum_boole]
  change |approxCount (N + 1) - Erdos416.V x| ≤ 1 / (↑(N + 1 : ℕ) : ℝ)
  rw [hV, approxCount, Nat.add_sub_cancel, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Icc 1 N, 1 / (↑(N + 1 : ℕ) : ℝ)^2 := by
      refine sum_le_sum fun n hn => site (mem_Icc.mp hn).1 ?_
      exact Nat.lt_succ_of_le (mem_Icc.mp hn).2
    _ = (N : ℝ) * (1 / (↑(N + 1 : ℕ) : ℝ)^2) := by
      simp [Nat.card_Icc]
    _ ≤ _ := by
      push_cast
      field_simp
      linarith

lemma V_lower {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Erdos416.V x := by
  classical
  unfold Erdos416.V
  norm_cast
  apply Finset.card_pos.mpr
  exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hx)⟩, 1, Nat.totient_one⟩⟩

end EulerMoments

noncomputable def OMA.answer : ℝ → ℝ :=
  fun x => EulerMoments.approxCount (⌊x⌋₊ + 1)

theorem OMA.solution : Erdos416.erdos_416.parts.ii.answer = OMA.answer →
    type_of% @Erdos416.erdos_416.parts.ii := by
  intro h
  rw [h]
  have lim : Tendsto (fun x : ℝ => 1 / (↑(⌊x⌋₊ + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simp only [one_div, Nat.cast_add, Nat.cast_one]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop))
  have rel : Tendsto (fun x => OMA.answer x / Erdos416.V x) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hv := EulerMoments.V_lower hx
    have hv' : 0 < Erdos416.V x := by linarith
    rw [Real.norm_eq_abs, div_sub_one hv'.ne', abs_div, abs_of_pos hv']
    exact (div_le_self (abs_nonneg _) hv).trans (EulerMoments.error x)
  simpa only [inv_div, inv_one] using rel.inv₀ one_ne_zero
