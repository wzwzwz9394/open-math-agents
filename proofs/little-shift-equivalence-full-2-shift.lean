import OMAStatements.S_little_shift_equivalence_full_2_shift
import Mathlib

/- 强移位等价的代数判据取自 Anthropic, Note 181, ShiftConjugacy (CC0 1.0)
https://github.com/anthropics/crypto-notes/tree/main/notes/000181-shift-conjugacy-decidable/lean
另用同一仓库 shared/Shared/LinearAlgebra 中的矩阵引理（CC0 1.0）。
下面把所需的引理按依赖顺序排在同一个文件中，展开原有记号和局部策略。
阅读时可从末尾的 toRose 和 encodeSteps 开始。

1. 对幂迹使用 Newton 恒等式，得到 det(I − tA) = 1 − 2t。伴随矩阵的系数递推
   给出某个正整数 l 使 A^(l+1) = 2 A^l。再用迹为一的幂等矩阵得到秩一分解。
2. cutRow 和 reduceSize 删去零行或零列。对剩余矩阵，秩一分解的两个因子
   给出了到双环图的移位等价。双环图的每个正整数都可作最小周期。
3. realizable_of_all_periods 将这一移位等价实现为非负矩形矩阵分解链。
   其证明用多项式矩阵表示带长度的图。借助所有周期上的旋转，消去闭路的障碍。
4. 把链的中间有限类型依次编号，用 submatrix_mul_equiv 保证相邻分解相容，
   再借助 sumFin 识别题目用 List.finRange 定义的乘积和迹。
-/

-- Background/PowerSeries
namespace SC16
open PowerSeries Finset Filter
noncomputable section
abbrev Series := PowerSeries ℤ
section ring
variable {R : Type} [CommRing R] {x y c : R⟦X⟧} {n k : ℕ}

theorem coeff_mul_range (x y : R⟦X⟧) (k : ℕ) :
    coeff k (x * y) = ∑ i ∈ range (k + 1), coeff i x * coeff (k - i) y := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i x * coeff j y)]

theorem const_of_dvd (h : X ^ n ∣ x) (hn : 1 ≤ n) : constantCoeff x = 0 := by
  simpa using X_pow_dvd_iff.1 h 0 hn

theorem coeff_congr (h : X ^ n ∣ x - y) (hk : k < n) : coeff k x = coeff k y := by
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 h k hk

theorem coeff_mul_of_dvd (h : X ^ n ∣ x) (y : R⟦X⟧) : coeff n (x * y) = coeff n x * constantCoeff y := by
  obtain ⟨z, rfl⟩ := h
  simp [mul_assoc, coeff_X_pow_mul']

def truncate (K : ℕ) (x : R⟦X⟧) : R⟦X⟧ := trunc K x

theorem coeff_truncate (K k : ℕ) (x : R⟦X⟧) : coeff k (truncate K x) = if k < K then coeff k x else 0 := by
  rw [truncate, Polynomial.coeff_coe, coeff_trunc]

theorem coeff_sub_truncate (K k : ℕ) (x : R⟦X⟧) : coeff k (x - truncate K x) = if k < K then 0 else coeff k x := by
  rw [map_sub, coeff_truncate]; split_ifs <;> simp

theorem dvd_sub_truncate (K : ℕ) (x : R⟦X⟧) : X ^ K ∣ x - truncate K x :=
  X_pow_dvd_iff.2 fun k hk => by rw [coeff_sub_truncate, if_pos hk]

theorem const_truncate (K : ℕ) (h : constantCoeff x = 0) : constantCoeff (truncate K x) = 0 := by
  simpa [h] using coeff_truncate K 0 x

def geomSeries (c : R⟦X⟧) : R⟦X⟧ := invOfUnit (1 - c) 1

theorem mul_geomSeries (hc : constantCoeff c = 0) : (1 - c) * geomSeries c = 1 := mul_invOfUnit _ _ (by simp [hc])

theorem dvd_geomSeries_sub (hc : constantCoeff c = 0) (n : ℕ) : X ^ n ∣ geomSeries c - ∑ i ∈ range n, c ^ i :=
  (pow_dvd_pow_of_dvd (X_dvd_iff.2 hc) n).trans ⟨geomSeries c, by
    linear_combination (∑ i ∈ range n, c ^ i) * mul_geomSeries hc - geomSeries c * mul_neg_geom_sum c n⟩

theorem geomSeries_eq (hc : constantCoeff c = 0) : geomSeries c = 1 + c * geomSeries c := by
  linear_combination mul_geomSeries hc

theorem eq_geomSeries (hc : constantCoeff c = 0) (h : (1 - c) * x = 1) : x = geomSeries c := by
  linear_combination geomSeries c * h - x * mul_geomSeries hc

@[simp] theorem geomSeries_zero : geomSeries (0 : R⟦X⟧) = 1 := by simpa using geomSeries_eq (c := (0 : R⟦X⟧)) (by simp)

@[simp] theorem const_geomSeries (c : R⟦X⟧) : constantCoeff (geomSeries c) = 1 := by simp [geomSeries]

theorem coeff_succ_geomSeries (c : R⟦X⟧) (k : ℕ) :
    coeff (k + 1) (geomSeries c) = ∑ i ∈ range (k + 1), coeff (i + 1) c * coeff (k - i) (geomSeries c) := by
  rw [geomSeries, coeff_invOfUnit, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp
end ring
variable {x y c : Series} {n k : ℕ}
instance : PartialOrder Series where
  le x y := ∀ k, coeff k x ≤ coeff k y
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' k := (h k).trans (h' k)
  le_antisymm _ _ h h' := PowerSeries.ext fun k => le_antisymm (h k) (h' k)

theorem le_iff_coeff : x ≤ y ↔ ∀ k, coeff k x ≤ coeff k y := Iff.rfl

theorem nonneg_iff_coeff : 0 ≤ x ↔ ∀ k, 0 ≤ coeff k x := by simp [le_iff_coeff]

theorem coeff_nonneg (h : 0 ≤ x) (k : ℕ) : 0 ≤ coeff k x := nonneg_iff_coeff.1 h k
instance : IsOrderedAddMonoid Series where
  add_le_add_left a b h c k := by simpa using h k
instance : ZeroLEOneClass Series := ⟨nonneg_iff_coeff.2 fun k => by rw [coeff_one]; split_ifs <;> simp⟩
instance : IsOrderedRing Series := IsOrderedRing.of_mul_nonneg fun a b ha hb => nonneg_iff_coeff.2 fun k => by
  rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (coeff_nonneg ha _) (coeff_nonneg hb _)

@[simp] theorem X_pow_nonneg (n : ℕ) : (0 : Series) ≤ X ^ n :=
  nonneg_iff_coeff.2 fun k => by rw [coeff_X_pow]; split_ifs <;> simp

@[simp] theorem X_nonneg : (0 : Series) ≤ X := pow_one (X : Series) ▸ X_pow_nonneg 1

theorem C_nonneg {a : ℤ} (h : 0 ≤ a) : (0 : Series) ≤ C a :=
  nonneg_iff_coeff.2 fun k => by rw [coeff_C]; split_ifs <;> simp [h]

theorem X_pow_le (hx : 0 ≤ x) (h : 0 < coeff k x) : X ^ k ≤ x := fun j => by
  rw [coeff_X_pow]; split_ifs with hj
  · subst hj; omega
  · exact coeff_nonneg hx j

theorem exists_coeff_pos (hx : 0 ≤ x) (h : x ≠ 0) : ∃ k, 0 < coeff k x := by
  by_contra! hn
  exact h (le_antisymm (fun k => by simpa using hn k) hx)

theorem exists_X_pow_le (hx : 0 ≤ x) (h : x ≠ 0) : ∃ k, X ^ k ≤ x :=
  (exists_coeff_pos hx h).imp fun _ => X_pow_le hx

theorem ne_zero_of_coeff_pos (h : 0 < coeff k x) : x ≠ 0 := by rintro rfl; simp at h

theorem le_coeff_mul (hx : 0 ≤ x) (hy : 0 ≤ y) (i j : ℕ) : coeff i x * coeff j y ≤ coeff (i + j) (x * y) := by
  rw [coeff_mul]
  exact single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 x * coeff p.2 y) (a := (i, j))
    (fun p _ => mul_nonneg (coeff_nonneg hx _) (coeff_nonneg hy _)) (by simp)
instance : IsStrictOrderedRing Series := IsOrderedRing.toIsStrictOrderedRing _

theorem X_pow_pos (n : ℕ) : (0 : Series) < X ^ n := (X_pow_nonneg n).lt_of_ne' (pow_ne_zero n X_ne_zero)

theorem truncate_nonneg (h : 0 ≤ x) (K : ℕ) : 0 ≤ truncate K x :=
  nonneg_iff_coeff.2 fun k => by rw [coeff_truncate]; split_ifs <;> simp [coeff_nonneg h]

theorem geomSeries_nonneg (h : 0 ≤ c) : 0 ≤ geomSeries c := nonneg_iff_coeff.2 fun k => by
  induction k using Nat.case_strong_induction_on with
  | hz => simp
  | hi k ih =>
    rw [coeff_succ_geomSeries]
    exact sum_nonneg fun i _ => mul_nonneg (coeff_nonneg h _) (ih _ (k.sub_le i))

theorem geomSeries_mono (hx : 0 ≤ x) (h : x ≤ y) : geomSeries x ≤ geomSeries y := fun k => by
  induction k using Nat.case_strong_induction_on with
  | hz => simp
  | hi k ih =>
    rw [coeff_succ_geomSeries, coeff_succ_geomSeries]
    exact sum_le_sum fun i _ =>
      mul_le_mul (h _) (ih _ (k.sub_le i)) (coeff_nonneg (geomSeries_nonneg hx) _) (coeff_nonneg (hx.trans h) _)

theorem one_le_geomSeries (h : 0 ≤ c) : 1 ≤ geomSeries c := by simpa using geomSeries_mono le_rfl h

theorem le_geomSeries (h : 0 ≤ c) (hc : constantCoeff c = 0) : c ≤ geomSeries c := by
  rw [geomSeries_eq hc]
  exact (le_mul_of_one_le_right h (one_le_geomSeries h)).trans (le_add_of_nonneg_left zero_le_one)

def polys : Subring Series := Polynomial.coeToPowerSeries.ringHom.range

theorem X_mem_polys : X ∈ polys := ⟨.X, Polynomial.coe_X⟩

theorem C_mem_polys (a : ℤ) : C a ∈ polys := ⟨.C a, Polynomial.coe_C a⟩

theorem truncate_mem_polys (K : ℕ) (x : Series) : truncate K x ∈ polys := ⟨trunc K x, rfl⟩

theorem truncate_eq_self (h : x ∈ polys) : ∀ᶠ K in atTop, truncate K x = x := by
  obtain ⟨p, rfl⟩ := h
  exact (eventually_gt_atTop p.natDegree).mono fun K hK => congrArg Polynomial.toPowerSeries (trunc_coe_eq_self hK)

theorem mem_polys : x ∈ polys ↔ ∀ᶠ k in atTop, coeff k x = 0 := by
  refine ⟨fun h => (truncate_eq_self h).mono fun k hk => by rw [← hk, coeff_truncate, if_neg k.lt_irrefl], fun h => ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  convert truncate_mem_polys K x
  ext k
  rw [coeff_truncate, left_eq_ite_iff]
  exact fun hk => hK k (not_lt.1 hk)

theorem truncate_succ {R : Type} [CommRing R] (K : ℕ) (x : R⟦X⟧) :
    truncate (K + 1) x = truncate K x + C (coeff K x) * X ^ K := by
  simp [truncate, trunc_succ, monomial_eq_C_mul_X_pow]

theorem polys_induction {p : Series → Prop} (zero : p 0) (step : ∀ x a k, x ∈ polys → p x → p (x + C a * X ^ k))
    (h : x ∈ polys) : p x := by
  have : ∀ K, p (truncate K x) := fun K => by
    induction K with
    | zero => simpa [truncate] using zero
    | succ K ih => rw [truncate_succ]; exact step _ _ _ (truncate_mem_polys _ _) ih
  obtain ⟨K, hK⟩ := (truncate_eq_self h).exists
  exact hK ▸ this K

def Grows (x : Series) : Prop := Tendsto (coeff · x) atTop atTop

theorem grows_iff : Grows x ↔ ∀ B : ℤ, ∀ᶠ k in atTop, B ≤ coeff k x := tendsto_atTop

theorem Grows.mono (h : Grows x) (hxy : x ≤ y) : Grows y := tendsto_atTop_mono hxy h

theorem Grows.ne_zero (h : Grows x) : x ≠ 0 :=
  let ⟨_, hk⟩ := (h.eventually_gt_atTop 0).exists; ne_zero_of_coeff_pos hk

theorem Grows.shift (h : Grows x) (n : ℕ) : Grows (X ^ n * x) :=
  (tendsto_add_atTop_iff_nat n).1 (h.congr fun k => (coeff_X_pow_mul x n k).symm)

theorem Grows.mul_left (h : Grows x) (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : y ≠ 0) : Grows (y * x) := by
  obtain ⟨n, hn⟩ := exists_X_pow_le hy h0
  exact (h.shift n).mono (mul_le_mul_of_nonneg_right hn hx)
end
end SC16

-- Background/Norm
namespace SC16
open PowerSeries Finset Filter
noncomputable section

class Radius where
  r : ℝ
  pos : 0 < r
  lt_one : r < 1
export Radius (r)
variable [Radius]

theorem r_pow_pos (k : ℕ) : 0 < r ^ k := pow_pos Radius.pos k

theorem r_pow_anti {a b : ℕ} (h : a ≤ b) : r ^ b ≤ r ^ a := pow_le_pow_of_le_one Radius.pos.le Radius.lt_one.le h

theorem r_pow_le_one (k : ℕ) : r ^ k ≤ 1 := by simpa using r_pow_anti (Nat.zero_le k)

theorem le_of_r_pow_le {a b : ℕ} (h : r ^ b ≤ r ^ a) : a ≤ b :=
  (pow_le_pow_iff_right_of_lt_one₀ Radius.pos Radius.lt_one).1 h

theorem r_pow_small {ε : ℝ} (h : 0 < ε) : ∀ᶠ k : ℕ in atTop, r ^ k < ε :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one Radius.pos.le Radius.lt_one).eventually_lt_const h
section normed
variable {R : Type} [NormedCommRing R] {x y : R⟦X⟧} {a b ε : ℝ}

def NormLE (x : R⟦X⟧) (a : ℝ) : Prop := ∀ K, ∑ k ∈ range K, ‖coeff k x‖ * r ^ k ≤ a

theorem term_nonneg (z : R) (k : ℕ) : 0 ≤ ‖z‖ * r ^ k := mul_nonneg (norm_nonneg _) (r_pow_pos k).le

theorem partial_mono (x : R⟦X⟧) {K K' : ℕ} (h : K ≤ K') :
    ∑ k ∈ range K, ‖coeff k x‖ * r ^ k ≤ ∑ k ∈ range K', ‖coeff k x‖ * r ^ k :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => term_nonneg _ _

theorem NormLE.nonneg (h : NormLE x a) : 0 ≤ a := by simpa using h 0

theorem NormLE.mono (h : NormLE x a) (hab : a ≤ b) : NormLE x b := fun K => (h K).trans hab

theorem NormLE.cast (h : NormLE x a) (hxy : y = x) (hab : a ≤ b) : NormLE y b := hxy ▸ h.mono hab

theorem NormLE.term (h : NormLE x a) (k : ℕ) : ‖coeff k x‖ * r ^ k ≤ a :=
  (single_le_sum (f := fun k => ‖coeff k x‖ * r ^ k) (fun _ _ => term_nonneg _ _) (self_mem_range_succ k)).trans (h _)

theorem NormLE.of_norm_le {R' : Type} [NormedCommRing R'] {y : R'⟦X⟧} (h : NormLE x a)
    (hy : ∀ k, ‖coeff k y‖ ≤ ‖coeff k x‖) : NormLE y a :=
  fun K => (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hy k) (r_pow_pos k).le).trans (h K)

theorem normLE_zero (h : 0 ≤ a) : NormLE (0 : R⟦X⟧) a := fun K => by simpa using h

theorem NormLE.neg (h : NormLE x a) : NormLE (-x) a := h.of_norm_le fun k => by simp

theorem NormLE.add (hx : NormLE x a) (hy : NormLE y b) : NormLE (x + y) (a + b) := fun K => by
  refine le_trans ?_ (add_le_add (hx K) (hy K))
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← add_mul, map_add]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (r_pow_pos k).le

theorem NormLE.sub (hx : NormLE x a) (hy : NormLE y b) : NormLE (x - y) (a + b) := sub_eq_add_neg x y ▸ hx.add hy.neg

theorem NormLE.mul (hx : NormLE x a) (hy : NormLE y b) : NormLE (x * y) (a * b) := fun K => calc
  _ ≤ ∑ k ∈ range K, ∑ i ∈ range (k + 1), (‖coeff i x‖ * r ^ i) * (‖coeff (k - i) y‖ * r ^ (k - i)) := by
    refine sum_le_sum fun k _ => ?_
    rw [coeff_mul_range]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (r_pow_pos k).le).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (by rw [Finset.mem_range] at hi; omega)]
    exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (r_pow_pos k).le
  _ ≤ ∑ i ∈ range K, (‖coeff i x‖ * r ^ i) * b := by
    rw [sum_range_diag_flip K fun i j => (‖coeff i x‖ * r ^ i) * (‖coeff j y‖ * r ^ j)]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hy _) (term_nonneg _ _)
  _ ≤ a * b := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hx K) hy.nonneg

theorem normLE_sum {α : Type} {s : Finset α} {f : α → R⟦X⟧} {w : α → ℝ} (h : ∀ i ∈ s, NormLE (f i) (w i)) :
    NormLE (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact normLE_zero le_rfl
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem normLE_monomial (z : R) (n : ℕ) : NormLE (C z * X ^ n) (‖z‖ * r ^ n) := fun K => by
  refine (partial_mono _ (Nat.le_add_right K (n + 1))).trans ?_
  rw [sum_eq_single_of_mem n (by rw [Finset.mem_range]; omega) fun k _ hk => by
    rw [coeff_C_mul_X_pow, if_neg hk]; simp]
  rw [coeff_C_mul_X_pow, if_pos rfl]

theorem normLE_C (z : R) : NormLE (C z) ‖z‖ := by simpa using normLE_monomial z 0

theorem normLE_of_approx (h : ∀ n, ∃ y, X ^ n ∣ x - y ∧ NormLE y a) : NormLE x a := fun K => by
  obtain ⟨y, hy, hb⟩ := h K
  exact (sum_congr rfl fun k hk => by rw [coeff_congr hy (Finset.mem_range.1 hk)]).trans_le (hb K)

theorem NormLE.unshift {n : ℕ} (h : NormLE (X ^ n * x) a) : NormLE x (a / r ^ n) := fun K => by
  rw [le_div_iff₀ (r_pow_pos n), sum_mul]
  refine le_trans ?_ (h (n + K))
  rw [sum_range_add]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => term_nonneg _ _) (sum_le_sum fun k _ => ?_)
  rw [add_comm n k, coeff_X_pow_mul, pow_add, mul_assoc]

theorem NormLE.tail (h : NormLE x a) (hε : 0 < ε) : ∀ᶠ K in atTop, NormLE (x - truncate K x) ε := by
  obtain ⟨s, small⟩ := (summable_of_sum_range_le (fun _ => term_nonneg _ _) h).vanishing (Iic_mem_nhds hε)
  filter_upwards [s.eventually_all.2 fun k _ => eventually_gt_atTop k] with K beyond K'
  refine le_of_eq_of_le ?_ (small {k ∈ range K' | ¬ k < K} (disjoint_right.2 fun k hk => by simp [beyond k hk]))
  rw [sum_filter]
  exact sum_congr rfl fun k _ => by rw [coeff_sub_truncate]; split_ifs <;> simp
variable [NormOneClass R]

theorem normLE_X_pow (n : ℕ) : NormLE (X ^ n : R⟦X⟧) (r ^ n) := by simpa using normLE_monomial (1 : R) n

theorem normLE_one : NormLE (1 : R⟦X⟧) 1 := by simpa using normLE_X_pow (R := R) 0

theorem normLE_X : NormLE (X : R⟦X⟧) r := by simpa using normLE_X_pow (R := R) 1

theorem NormLE.pow (h : NormLE x a) (n : ℕ) : NormLE (x ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using normLE_one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem NormLE.geomSeries (h : NormLE x a) (hx : constantCoeff x = 0) (ha : a < 1) :
    NormLE (geomSeries x) (1 / (1 - a)) :=
  normLE_of_approx fun n => ⟨_, dvd_geomSeries_sub hx n, (normLE_sum fun i _ => h.pow i).mono (by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg h.nonneg n])⟩

def 𝒪 : Subring R⟦X⟧ where
  carrier := {x | ∃ a, NormLE x a}
  zero_mem' := ⟨0, normLE_zero le_rfl⟩
  one_mem' := ⟨1, normLE_one⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩

theorem NormLE.mem (h : NormLE x a) : x ∈ 𝒪 := ⟨a, h⟩

theorem X_mem_𝒪 : (X : R⟦X⟧) ∈ 𝒪 := normLE_X.mem

theorem C_mem_𝒪 (z : R) : C z ∈ 𝒪 := (normLE_C z).mem

theorem eventually_normLE (h : x ∈ 𝒪) : ∀ᶠ a in atTop, NormLE x a := by
  obtain ⟨a, ha⟩ := h
  exact (eventually_ge_atTop a).mono fun _ => ha.mono

structure Converges {α : Type} (l : Filter α) (f : α → R⟦X⟧) (x : R⟦X⟧) : Prop where
  mem : x ∈ 𝒪
  near : ∀ ε, 0 < ε → ∀ᶠ n in l, NormLE (f n - x) ε
variable {α : Type} {l : Filter α} {f g : α → R⟦X⟧}

theorem converges_const (h : x ∈ 𝒪) : Converges l (fun _ => x) x :=
  ⟨h, fun ε hε => Eventually.of_forall fun _ => by rw [sub_self]; exact normLE_zero hε.le⟩

theorem Converges.normLE (hf : Converges l f x) (hx : NormLE x a) (hab : a < b) : ∀ᶠ n in l, NormLE (f n) b :=
  (hf.near (b - a) (by linarith)).mono fun n h => (h.add hx).cast (by ring) (by linarith)

theorem Converges.neg (hf : Converges l f x) : Converges l (fun n => -f n) (-x) :=
  ⟨neg_mem hf.mem, fun ε hε => (hf.near ε hε).mono fun n h => h.neg.cast (by ring) le_rfl⟩

theorem Converges.add (hf : Converges l f x) (hg : Converges l g y) : Converges l (fun n => f n + g n) (x + y) :=
  ⟨add_mem hf.mem hg.mem, fun ε hε => ((hf.near _ (half_pos hε)).and (hg.near _ (half_pos hε))).mono
    fun n h => (h.1.add h.2).cast (by ring) (by linarith)⟩

theorem Converges.sub (hf : Converges l f x) (hg : Converges l g y) : Converges l (fun n => f n - g n) (x - y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Converges.mul (hf : Converges l f x) (hg : Converges l g y) : Converges l (fun n => f n * g n) (x * y) := by
  refine ⟨mul_mem hf.mem hg.mem, fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := hf.mem
  obtain ⟨b, hb⟩ := hg.mem
  have hp : 0 < a + 1 + b := by linarith [ha.nonneg, hb.nonneg]
  filter_upwards [hf.near _ (div_pos hε hp), hg.near _ (div_pos hε hp), hf.normLE ha (lt_add_one a)] with n h1 h2 h3
  exact ((h3.mul h2).add (hb.mul h1)).cast (by ring) (by rw [← add_mul, mul_div_cancel₀ _ hp.ne'])

theorem converges_sum {β : Type} {s : Finset β} {f : α → β → R⟦X⟧} {x : β → R⟦X⟧}
    (h : ∀ i ∈ s, Converges l (f · i) (x i)) : Converges l (fun n => ∑ i ∈ s, f n i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact converges_const (zero_mem _)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem converges_prod {β : Type} {s : Finset β} {f : α → β → R⟦X⟧} {x : β → R⟦X⟧}
    (h : ∀ i ∈ s, Converges l (f · i) (x i)) : Converges l (fun n => ∏ i ∈ s, f n i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact converges_const (one_mem _)
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Converges.comp {β : Type} {l' : Filter β} {u : β → α} (hf : Converges l f x) (hu : Tendsto u l' l) :
    Converges l' (fun n => f (u n)) x := ⟨hf.mem, fun ε hε => hu.eventually (hf.near ε hε)⟩

theorem converges_truncate (h : x ∈ 𝒪) : Converges atTop (fun K => truncate K x) x :=
  ⟨h, fun _ hε => (h.choose_spec.tail hε).mono fun _ h => h.neg.cast (by ring) le_rfl⟩

theorem converges_X_pow : Converges atTop (fun n : ℕ => (X ^ n : R⟦X⟧)) 0 :=
  ⟨zero_mem _, fun _ hε => (r_pow_small hε).mono fun n h => (normLE_X_pow n).cast (sub_zero _) h.le⟩
end normed
variable {x y : Series} {a b : ℝ}
omit [Radius] in

theorem norm_coeff (h : 0 ≤ x) (k : ℕ) : ‖coeff k x‖ = ((coeff k x : ℤ) : ℝ) := by
  rw [Int.norm_eq_abs, abs_of_nonneg (by exact_mod_cast coeff_nonneg h k)]

theorem NormLE.of_le (h : NormLE y a) (hx : 0 ≤ x) (hxy : x ≤ y) : NormLE x a :=
  h.of_norm_le fun k => by rw [norm_coeff hx, norm_coeff (hx.trans hxy)]; exact_mod_cast hxy k

theorem mem_𝒪_of_le (h : y ∈ 𝒪) (hx : 0 ≤ x) (hxy : x ≤ y) : x ∈ 𝒪 := (h.choose_spec.of_le hx hxy).mem

theorem mem_𝒪_of_polys (h : x ∈ polys) : x ∈ 𝒪 :=
  polys_induction (p := (· ∈ 𝒪)) (zero_mem _) (fun _ a k _ h => add_mem h (normLE_monomial a k).mem) h

theorem NormLE.dvd {n : ℕ} (h : NormLE x a) (ha : a < r ^ n) : X ^ (n + 1) ∣ x := X_pow_dvd_iff.2 fun k hk => by
  by_contra hne
  have h1 : (1 : ℝ) ≤ ‖coeff k x‖ := by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hne
  nlinarith [h.term k, r_pow_anti (Nat.le_of_lt_succ hk), r_pow_pos k]

theorem NormLE.const (h : NormLE x a) (ha : a < 1) : constantCoeff x = 0 :=
  const_of_dvd (h.dvd (n := 0) (by simpa using ha)) le_rfl

theorem Converges.dvd {α : Type} {l : Filter α} {f : α → Series} (h : Converges l f x) (k : ℕ) :
    ∀ᶠ n in l, X ^ k ∣ f n - x :=
  (h.near _ (half_pos (r_pow_pos k))).mono fun _ h =>
    (pow_dvd_pow X k.le_succ).trans (h.dvd (half_lt_self (r_pow_pos k)))

def PositivePartLE (x : Series) (a : ℝ) : Prop := ∀ k, ((coeff k x : ℤ) : ℝ) * r ^ k ≤ a

theorem PositivePartLE.mono (h : PositivePartLE x a) (hab : a ≤ b) : PositivePartLE x b := fun k => (h k).trans hab

theorem PositivePartLE.of_le (h : PositivePartLE y a) (hxy : x ≤ y) : PositivePartLE x a := fun k =>
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy k) (r_pow_pos k).le).trans (h k)

theorem PositivePartLE.add (hx : PositivePartLE x a) (hy : PositivePartLE y b) :
    PositivePartLE (x + y) (a + b) := fun k => by
  rw [map_add, Int.cast_add, add_mul]; exact add_le_add (hx k) (hy k)

theorem NormLE.positivePart (h : NormLE x a) : PositivePartLE x a := fun k =>
  (mul_le_mul_of_nonneg_right (by rw [Int.norm_eq_abs]; exact le_abs_self _) (r_pow_pos k).le).trans (h.term k)

theorem positivePart_of_nonpos (h : x ≤ 0) (ha : 0 ≤ a) : PositivePartLE x a := (normLE_zero ha).positivePart.of_le h
end
end SC16

-- Background/Letters
namespace SC16
open Matrix Finset
noncomputable section
variable {R R' : Type} [CommRing R] [CommRing R'] {ι κ μ ν : Type} {T T' : Subring R}

def VectorIn (T : Subring R) (a : ι → R) : Prop := ∀ i, a i ∈ T

def MatrixIn (T : Subring R) (A : Matrix ι κ R) : Prop := ∀ i j, A i j ∈ T
section closure
variable {a b : ι → R} {A B : Matrix ι κ R} {z : R}

theorem ite_mem' {p : Prop} [Decidable p] {x y : R} (hx : x ∈ T) (hy : y ∈ T) : (if p then x else y) ∈ T :=
  ite_mem.2 ⟨fun _ => hx, fun _ => hy⟩

theorem VectorIn.entry (h : VectorIn T a) (i) : a i ∈ T := h i

theorem VectorIn.zero : VectorIn T (0 : ι → R) := fun _ => zero_mem _

theorem VectorIn.add (h : VectorIn T a) (h' : VectorIn T b) : VectorIn T (a + b) := fun i => add_mem (h i) (h' i)

theorem VectorIn.sub (h : VectorIn T a) (h' : VectorIn T b) : VectorIn T (a - b) := fun i => sub_mem (h i) (h' i)

theorem VectorIn.neg (h : VectorIn T a) : VectorIn T (-a) := fun i => neg_mem (h i)

theorem VectorIn.smul (hz : z ∈ T) (h : VectorIn T a) : VectorIn T (z • a) := fun i => mul_mem hz (h i)

theorem VectorIn.single [DecidableEq ι] {i : ι} (hz : z ∈ T) : VectorIn T (Pi.single i z) := fun j => by
  rw [Pi.single_apply]; exact ite_mem' hz (zero_mem _)

theorem VectorIn.dot [Fintype ι] (h : VectorIn T a) (h' : VectorIn T b) : a ⬝ᵥ b ∈ T :=
  sum_mem fun i _ => mul_mem (h i) (h' i)

theorem VectorIn.vecMul [Fintype ι] (h : VectorIn T a) (h' : MatrixIn T A) : VectorIn T (a ᵥ* A) :=
  fun j => h.dot fun i => h' i j

theorem MatrixIn.mulVec [Fintype κ] {b : κ → R} (h : MatrixIn T A) (h' : VectorIn T b) : VectorIn T (A *ᵥ b) :=
  fun i => VectorIn.dot (h i) h'

theorem MatrixIn.entry (h : MatrixIn T A) (i j) : A i j ∈ T := h i j

theorem MatrixIn.zero : MatrixIn T (0 : Matrix ι κ R) := fun _ _ => zero_mem _

theorem MatrixIn.diagonal [DecidableEq ι] (h : VectorIn T a) : MatrixIn T (diagonal a) :=
  fun i _ => ite_mem' (h i) (zero_mem _)

theorem MatrixIn.one [DecidableEq ι] : MatrixIn T (1 : Matrix ι ι R) := MatrixIn.diagonal fun _ => one_mem _

theorem MatrixIn.add (h : MatrixIn T A) (h' : MatrixIn T B) : MatrixIn T (A + B) := fun i j => add_mem (h i j) (h' i j)

theorem MatrixIn.sub (h : MatrixIn T A) (h' : MatrixIn T B) : MatrixIn T (A - B) := fun i j => sub_mem (h i j) (h' i j)

theorem MatrixIn.neg (h : MatrixIn T A) : MatrixIn T (-A) := fun i j => neg_mem (h i j)

theorem MatrixIn.smul (hz : z ∈ T) (h : MatrixIn T A) : MatrixIn T (z • A) := fun i j => mul_mem hz (h i j)

theorem MatrixIn.transpose (h : MatrixIn T A) : MatrixIn T Aᵀ := fun i j => h j i

theorem MatrixIn.mul [Fintype κ] {B : Matrix κ μ R} (h : MatrixIn T A) (h' : MatrixIn T B) : MatrixIn T (A * B) :=
  fun i j => VectorIn.dot (h i) fun k => h' k j

theorem MatrixIn.single [DecidableEq ι] [DecidableEq κ] {i : ι} {j : κ} (hz : z ∈ T) : MatrixIn T (single i j z) :=
  fun _ _ => ite_mem' hz (zero_mem _)

theorem MatrixIn.vecMulVec {b : κ → R} (h : VectorIn T a) (h' : VectorIn T b) : MatrixIn T (vecMulVec a b) :=
  fun i j => mul_mem (h i) (h' j)

theorem matrixIn_blocks {B : Matrix ι ν R} {C : Matrix μ κ R} {D : Matrix μ ν R} :
    MatrixIn T (fromBlocks A B C D) ↔ MatrixIn T A ∧ MatrixIn T B ∧ MatrixIn T C ∧ MatrixIn T D := by
  simp [MatrixIn, forall_and]; tauto

theorem MatrixIn.blocks {B : Matrix ι ν R} {C : Matrix μ κ R} {D : Matrix μ ν R}
    (hA : MatrixIn T A) (hB : MatrixIn T B) (hC : MatrixIn T C) (hD : MatrixIn T D) : MatrixIn T (fromBlocks A B C D) :=
  matrixIn_blocks.2 ⟨hA, hB, hC, hD⟩

theorem VectorIn.to𝒪 [Radius] {a : ι → Series} (h : VectorIn polys a) : VectorIn 𝒪 a := fun i => mem_𝒪_of_polys (h i)

theorem MatrixIn.to𝒪 [Radius] {A : Matrix ι κ Series} (h : MatrixIn polys A) : MatrixIn 𝒪 A :=
  fun i j => mem_𝒪_of_polys (h i j)
end closure
variable [DecidableEq ι] {i j : ι} {a b : R}

theorem MatrixIn.letter (h : a ∈ T) : MatrixIn T (transvection i j a) := MatrixIn.one.add (MatrixIn.single h)

theorem letter_apply (k l : ι) : transvection i j a k l = (if k = l then 1 else 0) + if i = k ∧ j = l then a else 0 := rfl

theorem letter_transpose : (transvection i j a)ᵀ = transvection j i a := by simp [transvection]

theorem letter_map (f : R →+* R') : (transvection i j a).map f = transvection i j (f a) := by
  ext k l; simp [letter_apply, apply_ite f]

theorem map_one_matrix (f : R →+* R') : (1 : Matrix ι ι R).map f = 1 := Matrix.map_one f (map_zero f) (map_one f)
variable [Fintype ι]

theorem letter_mulVec (v : ι → R) (k : ι) : (transvection i j a *ᵥ v) k = v k + if k = i then a * v j else 0 := by
  simp [transvection, add_mulVec, single_mulVec, Function.update_apply]

theorem vecMul_letter (v : ι → R) (l : ι) : (v ᵥ* transvection i j a) l = v l + if l = j then a * v i else 0 := by
  rw [← mulVec_transpose, letter_transpose, letter_mulVec]

theorem letter_mul_apply (M : Matrix ι κ R) (k : ι) (l : κ) :
    (transvection i j a * M) k l = M k l + if k = i then a * M j l else 0 := letter_mulVec (fun k => M k l) k

theorem mul_letter_apply (M : Matrix κ ι R) (k : κ) (l : ι) :
    (M * transvection i j a) k l = M k l + if l = j then a * M k i else 0 := vecMul_letter (M k) l

theorem letter_inv (h : i ≠ j) : (transvection i j a)⁻¹ = transvection i j (-a) :=
  inv_eq_right_inv (by simp [transvection_mul_transvection_same _ _ h])

inductive WordWith (p : R → Prop) : Matrix ι ι R → Prop
  | one : WordWith p 1
  | step {i j : ι} {a : R} {P : Matrix ι ι R} : i ≠ j → p a → WordWith p P → WordWith p (transvection i j a * P)
abbrev Word (T : Subring R) (P : Matrix ι ι R) : Prop := WordWith (· ∈ T) P
variable {p q : R → Prop} {P Q x : Matrix ι ι R}

theorem WordWith.letter (h : i ≠ j) (ha : p a) : WordWith p (transvection i j a) :=
  mul_one (transvection i j a) ▸ WordWith.one.step h ha

theorem WordWith.mul (hP : WordWith p P) (hQ : WordWith p Q) : WordWith p (P * Q) := by
  induction hP with
  | one => rwa [one_mul]
  | step h ha _ ih => rw [mul_assoc]; exact ih.step h ha

theorem WordWith.map {q : R' → Prop} (hP : WordWith p P) (f : R →+* R') (h : ∀ a, p a → q (f a)) :
    WordWith q (P.map f) := by
  induction hP with
  | one => rw [Matrix.map_one f (map_zero f) (map_one f)]; exact .one
  | step hij ha _ ih => rw [Matrix.map_mul, letter_map]; exact ih.step hij (h _ ha)

theorem WordWith.mono (hP : WordWith p P) (h : ∀ a, p a → q a) : WordWith q P := hP.map (RingHom.id R) h

theorem WordWith.transpose (hP : WordWith p P) : WordWith p Pᵀ := by
  induction hP with
  | one => rw [transpose_one]; exact .one
  | step h ha _ ih => rw [transpose_mul, letter_transpose]; exact ih.mul (.letter h.symm ha)

theorem WordWith.det (hP : WordWith p P) : P.det = 1 := by
  induction hP with
  | one => exact det_one
  | step h _ _ ih => rw [det_mul, ih, det_transvection_of_ne _ _ h, mul_one]

theorem WordWith.unit (hP : WordWith p P) : IsUnit P.det := hP.det ▸ isUnit_one

theorem WordWith.mul_inv (hP : WordWith p P) : P * P⁻¹ = 1 := mul_nonsing_inv _ hP.unit

theorem WordWith.inv_mul (hP : WordWith p P) : P⁻¹ * P = 1 := nonsing_inv_mul _ hP.unit

theorem WordWith.inv' (hP : WordWith p P) (hp : ∀ a, p a → p (-a)) : WordWith p P⁻¹ := by
  induction hP with
  | one => rw [inv_one]; exact .one
  | step h ha _ ih => rw [Matrix.mul_inv_rev, letter_inv h]; exact ih.mul (.letter h (hp _ ha))

theorem WordWith.inv (hP : WordWith (· ∈ T) P) : Word T P⁻¹ := hP.inv' fun _ => neg_mem

theorem WordWith.matrixIn (hP : WordWith (· ∈ T) P) : MatrixIn T P := by
  induction hP with
  | one => exact .one
  | step _ ha _ ih => exact (MatrixIn.letter ha).mul ih

def Separated (x : Matrix ι ι R) : Prop := ∃ s : ι → Prop, ∀ i j, x i j ≠ 0 → s i ∧ ¬ s j

theorem Separated.transpose (h : Separated x) : Separated xᵀ := by
  obtain ⟨s, hs⟩ := h
  exact ⟨fun i => ¬ s i, fun i j h => ⟨(hs j i h).2, not_not.2 (hs j i h).1⟩⟩

theorem separated_single (h : i ≠ j) : Separated (single i j a) :=
  ⟨(· = i), fun k l => by rw [single_apply]; grind⟩

theorem separated_upper (B : Matrix κ μ R) : Separated (fromBlocks 0 B 0 0 : Matrix (κ ⊕ μ) (κ ⊕ μ) R) :=
  ⟨fun i => i.isLeft, by rintro (i | i) (j | j) <;> simp⟩

theorem separated_lower (B : Matrix μ κ R) : Separated (fromBlocks 0 0 B 0 : Matrix (κ ⊕ μ) (κ ⊕ μ) R) :=
  ⟨fun i => i.isRight, by rintro (i | i) (j | j) <;> simp⟩

theorem Separated.word (h : Separated x) (hp : ∀ i j, p (x i j)) : WordWith p (1 + x) := by
  obtain ⟨s, hs⟩ := h
  have key : ∀ u : Finset (ι × ι), WordWith p (1 + of fun i j => if (i, j) ∈ u then x i j else 0) := fun u => by
    induction u using Finset.induction_on with
    | empty => convert WordWith.one (p := p) (ι := ι); ext i j; simp
    | insert c u hc ih =>
      obtain ⟨i, j⟩ := c
      by_cases h0 : x i j = 0
      · convert ih using 2; ext k l; simp only [of_apply, Finset.mem_insert]; grind
      · have hj : ∀ l, x j l = 0 := fun l => by_contra fun h => (hs i j h0).2 (hs j l h).1
        convert ih.step (i := i) (j := j) (by rintro rfl; exact h0 (hj _)) (hp i j) using 1
        ext k l
        simp only [letter_mul_apply, Matrix.add_apply, of_apply, Finset.mem_insert, Matrix.one_apply, hj]; grind
  convert key univ using 2; ext i j; simp

theorem word_upper [Fintype κ] [DecidableEq κ] {B : Matrix ι κ R} (h : MatrixIn T B) : Word T (fromBlocks 1 B 0 1) := by
  simpa [← fromBlocks_one, fromBlocks_add] using
    (separated_upper B).word (p := (· ∈ T)) (MatrixIn.blocks .zero h .zero .zero)

theorem word_lower [Fintype κ] [DecidableEq κ] {B : Matrix κ ι R} (h : MatrixIn T B) : Word T (fromBlocks 1 0 B 1) := by
  simpa [fromBlocks_transpose] using (word_upper h.transpose).transpose

theorem blocks_sub {ι : Type} (A A' : Matrix ι κ R) (B B' : Matrix ι ν R) (C C' : Matrix μ κ R) (D D' : Matrix μ ν R) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl
end
end SC16

-- PolynomialGraphs/Presentations
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ μ ν : Type}
abbrev SeriesMatrix (ι : Type) := Matrix ι ι Series

def EntriesNonneg (A : Matrix ι κ Series) : Prop := ∀ i j, 0 ≤ A i j

def Descends (h : ι → ℕ) (h' : κ → ℕ) (A : Matrix ι κ Series) : Prop := ∀ i j, h i ≤ h' j → constantCoeff (A i j) = 0
section
variable {A A' : Matrix ι κ Series} {B : Matrix ι ν Series} {C : Matrix μ κ Series} {D : Matrix μ ν Series}
    {a b : ι → Series}

theorem le_dot [Fintype ι] (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ι) : a i * b i ≤ a ⬝ᵥ b :=
  single_le_sum (f := fun i => a i * b i) (fun i _ => mul_nonneg (ha i) (hb i)) (mem_univ i)

theorem dvd_dot [Fintype ι] {z : Series} (h : ∀ i, z ∣ a i) (b : ι → Series) : z ∣ a ⬝ᵥ b :=
  dvd_sum fun i _ => (h i).mul_right _

theorem EntriesNonneg.zero : EntriesNonneg (0 : Matrix ι κ Series) := fun _ _ => le_rfl

theorem EntriesNonneg.one [DecidableEq ι] : EntriesNonneg (1 : SeriesMatrix ι) := fun i j => zero_le_one_elem i j

theorem EntriesNonneg.add (h : EntriesNonneg A) (h' : EntriesNonneg A') : EntriesNonneg (A + A') :=
  fun i j => add_nonneg (h i j) (h' i j)

theorem EntriesNonneg.smul {z : Series} (hz : 0 ≤ z) (h : EntriesNonneg A) : EntriesNonneg (z • A) :=
  fun i j => mul_nonneg hz (h i j)

theorem EntriesNonneg.transpose (h : EntriesNonneg A) : EntriesNonneg Aᵀ := fun i j => h j i

theorem EntriesNonneg.mul [Fintype κ] {B : Matrix κ μ Series} (h : EntriesNonneg A) (h' : EntriesNonneg B) :
    EntriesNonneg (A * B) :=
  fun i j => dotProduct_nonneg_of_nonneg (h i) fun k => h' k j

theorem EntriesNonneg.vecMul [Fintype ι] (h : EntriesNonneg A) (ha : 0 ≤ a) : 0 ≤ a ᵥ* A :=
  fun j => dotProduct_nonneg_of_nonneg ha fun i => h i j

theorem EntriesNonneg.mulVec [Fintype κ] {b : κ → Series} (h : EntriesNonneg A) (hb : 0 ≤ b) : 0 ≤ A *ᵥ b :=
  fun i => dotProduct_nonneg_of_nonneg (h i) hb

theorem entriesNonneg_blocks : EntriesNonneg (fromBlocks A B C D) ↔ EntriesNonneg A ∧ EntriesNonneg B ∧
    EntriesNonneg C ∧ EntriesNonneg D := by
  simp [EntriesNonneg, forall_and]; tauto
variable {h : ι → ℕ} {h' : κ → ℕ}

theorem Descends.zero : Descends h h' 0 := fun _ _ _ => map_zero _

theorem Descends.add (hA : Descends h h' A) (hB : Descends h h' A') : Descends h h' (A + A') := fun i j hij => by
  simp [hA i j hij, hB i j hij]

theorem Descends.mul [Fintype κ] {h'' : μ → ℕ} {B : Matrix κ μ Series} (hA : Descends h h' A) (hB : Descends h' h'' B) :
    Descends h h'' (A * B) := fun i j hij => by
  rw [Matrix.mul_apply, map_sum]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : h i ≤ h' k
  · simp [hA i k hk]
  · simp [hB k j (by omega)]

theorem descends_blocks {h : ι ⊕ μ → ℕ} {h' : κ ⊕ ν → ℕ} : Descends h h' (fromBlocks A B C D) ↔
    Descends (h ∘ .inl) (h' ∘ .inl) A ∧ Descends (h ∘ .inl) (h' ∘ .inr) B ∧
    Descends (h ∘ .inr) (h' ∘ .inl) C ∧ Descends (h ∘ .inr) (h' ∘ .inr) D := by
  simp [Descends, forall_and]; tauto

theorem grows_dot [Fintype ι] (ha : 0 ≤ a) (h0 : a ≠ 0) (hb : 0 ≤ b) (hg : ∀ i, Grows (b i)) : Grows (a ⬝ᵥ b) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  exact ((hg i).mul_left (hb i) (ha i) hi).mono (le_dot ha hb i)

def truncateVec (K : ℕ) (a : ι → Series) : ι → Series := fun i => truncate K (a i)

theorem truncateVec_polys (K : ℕ) (a : ι → Series) : VectorIn polys (truncateVec K a) := fun _ => truncate_mem_polys _ _
end
variable [Fintype ι] [DecidableEq ι] {N N' : SeriesMatrix ι}

def Acyclic (N : SeriesMatrix ι) : Prop := ∃ h : ι → ℕ, Descends h h (1 - N)

structure Presentation (N : SeriesMatrix ι) : Prop where
  polys : MatrixIn polys N
  nonneg : EntriesNonneg (1 - N)
  acyclic : Acyclic N

structure Plain (N : SeriesMatrix ι) : Prop where
  polys : MatrixIn polys N
  nonneg : EntriesNonneg (1 - N)
  const : ∀ i j, constantCoeff ((1 - N) i j) = 0

structure Rich (N : SeriesMatrix ι) : Prop extends Plain N where
  grows : ∀ i j, Grows (N⁻¹ i j)

theorem acyclic_of_const (h : ∀ i j, constantCoeff ((1 - N) i j) = 0) : Acyclic N := ⟨0, fun i j _ => h i j⟩

theorem Plain.acyclic (h : Plain N) : Acyclic N := acyclic_of_const h.const

theorem Plain.presentation (h : Plain N) : Presentation N := ⟨h.polys, h.nonneg, h.acyclic⟩

theorem Acyclic.congr (h : Acyclic N) (h0 : ∀ i j, constantCoeff (N' i j) = constantCoeff (N i j)) : Acyclic N' :=
  h.imp fun _ h i j hij => by simpa [h0] using h i j hij

theorem one_sub_transpose (N : SeriesMatrix ι) : 1 - Nᵀ = (1 - N)ᵀ := by simp

theorem Acyclic.transpose (hN : Acyclic N) : Acyclic Nᵀ := by
  obtain ⟨h, hh⟩ := hN
  refine ⟨fun i => univ.sup h - h i, fun i j hij => ?_⟩
  have := le_sup (f := h) (mem_univ j)
  rw [one_sub_transpose]
  exact hh j i (by simp only at hij; omega)

theorem Presentation.transpose (h : Presentation N) : Presentation Nᵀ :=
  ⟨h.polys.transpose, one_sub_transpose N ▸ h.nonneg.transpose, h.acyclic.transpose⟩

theorem Plain.transpose (h : Plain N) : Plain Nᵀ :=
  ⟨h.polys.transpose, one_sub_transpose N ▸ h.nonneg.transpose, fun i j => one_sub_transpose N ▸ h.const j i⟩

theorem Rich.transpose (h : Rich N) : Rich Nᵀ :=
  ⟨h.toPlain.transpose, fun i j => transpose_nonsing_inv N ▸ h.grows j i⟩

theorem nilpotent_of_heights {R : Type} [Semiring R] {M : Matrix ι ι R} {height : ι → ℕ}
    (down : ∀ i j, height i ≤ height j → M i j = 0) : IsNilpotent M := by
  have short (n : ℕ) : ∀ i j, height i < n → (M ^ n) i j = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i j hi
      rw [pow_succ', Matrix.mul_apply]
      refine sum_eq_zero fun k _ => ?_
      by_cases hk : height i ≤ height k
      · rw [down i k hk, zero_mul]
      · rw [ih k j (by omega), mul_zero]
  exact ⟨univ.sup height + 1, Matrix.ext fun i j => short _ i j (Nat.lt_succ_of_le (le_sup (mem_univ i)))⟩

theorem Acyclic.unit (hN : Acyclic N) : IsUnit N.det := by
  have nilpotent : IsNilpotent ((constantCoeff : Series →+* ℤ).mapMatrix (1 - N)) :=
    let ⟨_, down⟩ := hN; nilpotent_of_heights down
  have h := nilpotent.isUnit_one_sub
  rwa [map_sub, map_one, sub_sub_cancel, isUnit_iff_isUnit_det, ← RingHom.map_det, ← isUnit_iff_constantCoeff] at h

theorem Acyclic.mul_inv (h : Acyclic N) : N * N⁻¹ = 1 := mul_nonsing_inv _ h.unit

theorem Acyclic.inv_mul (h : Acyclic N) : N⁻¹ * N = 1 := nonsing_inv_mul _ h.unit

theorem Acyclic.inv_eq (h : Acyclic N) : N⁻¹ = 1 + (1 - N) * N⁻¹ := by rw [sub_mul, h.mul_inv]; simp

theorem Acyclic.inv_nonneg (hN : Acyclic N) (hA : EntriesNonneg (1 - N)) : EntriesNonneg N⁻¹ := by
  have he := hN.inv_eq
  obtain ⟨h, hh⟩ := hN
  refine fun i j => nonneg_iff_coeff.2 fun k => ?_
  induction k using Nat.strong_induction_on generalizing i with | _ k ihk => ?_
  induction hn : h i using Nat.strong_induction_on generalizing i with | _ n ihn => ?_
  rw [he, Matrix.add_apply, map_add, Matrix.mul_apply, map_sum]
  refine add_nonneg (coeff_nonneg (EntriesNonneg.one i j) k) (sum_nonneg fun l _ => ?_)
  rw [coeff_mul_range]
  refine sum_nonneg fun d hd => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · by_cases hl : h i ≤ h l
    · rw [coeff_zero_eq_constantCoeff, hh i l hl, zero_mul]
    · exact mul_nonneg (coeff_nonneg (hA i l) _) (ihn (h l) (by omega) l rfl)
  · exact mul_nonneg (coeff_nonneg (hA i l) _) (ihk _ (by rw [Finset.mem_range] at hd; omega) l)

theorem Plain.inv_nonneg (h : Plain N) : EntriesNonneg N⁻¹ := h.acyclic.inv_nonneg h.nonneg

theorem inv_congr {z : Series} {E : SeriesMatrix ι} (hN : IsUnit N.det) (hN' : IsUnit N'.det) (h : N' = N + z • E) :
    ∃ E' : SeriesMatrix ι, N'⁻¹ = N⁻¹ + z • E' := by
  refine ⟨-(N'⁻¹ * E * N⁻¹), ?_⟩
  rw [← sub_eq_iff_eq_add', Matrix.inv_sub_inv (by simp only [isUnit_iff_isUnit_det, hN, hN'])]
  simp [h]

def front (N : SeriesMatrix ι) (K : ℕ) (ξ : ι → Series) : ι → Series := (ξ - truncateVec K ξ) ᵥ* N

theorem dvd_front (N : SeriesMatrix ι) (K : ℕ) (ξ : ι → Series) (j : ι) : X ^ K ∣ front N K ξ j :=
  dvd_dot (fun i => dvd_sub_truncate K (ξ i)) _

theorem Plain.const_apply (h : Plain N) (i j : ι) : constantCoeff (N i j) = if i = j then 1 else 0 := by
  have := h.const i j
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
  rw [← this, Matrix.one_apply]; split_ifs <;> simp

theorem Plain.coeff_front (h : Plain N) (K : ℕ) (ξ : ι → Series) (j : ι) : coeff K (front N K ξ j) = coeff K (ξ j) := by
  change coeff K (∑ i, (ξ i - truncate K (ξ i)) * N i j) = _
  simp [coeff_mul_of_dvd (dvd_sub_truncate _ _), h.const_apply, coeff_truncate]

theorem front_nonneg (h : EntriesNonneg (1 - N)) {K : ℕ} {ξ : ι → Series} (hξ : 0 ≤ truncateVec K ξ)
    (ha : ∀ j k, K ≤ k → 0 ≤ coeff k ((ξ ᵥ* N) j)) : 0 ≤ front N K ξ := fun j => nonneg_iff_coeff.2 fun k => by
  by_cases hk : k < K
  · exact (X_pow_dvd_iff.1 (dvd_front N K ξ j) k hk).ge
  · have h1 := coeff_nonneg (h.vecMul hξ j) k
    have h2 : coeff k (truncateVec K ξ j) = 0 := by rw [truncateVec, coeff_truncate, if_neg hk]
    have h3 := ha j k (by omega)
    simp only [front, sub_vecMul, vecMul_sub, vecMul_one, Pi.sub_apply, map_sub] at h1 ⊢
    omega

theorem Plain.join (h : Plain N) (i l j : ι) (k k' : ℕ) :
    coeff k (N⁻¹ i l) * coeff k' (N⁻¹ l j) ≤ coeff (k + k') (N⁻¹ i j) := by
  have h0 : 0 ≤ truncateVec k (N⁻¹ i) := fun j => truncate_nonneg (h.inv_nonneg i j) k
  have h1 : 0 ≤ front N k (N⁻¹ i) := front_nonneg h.nonneg h0 fun j k _ =>
    coeff_nonneg (by rw [← mul_apply_eq_vecMul, h.acyclic.inv_mul]; exact EntriesNonneg.one i j) k
  have h2 : (front N k (N⁻¹ i) ᵥ* N⁻¹) j ≤ N⁻¹ i j := by
    rw [front, vecMul_vecMul, h.acyclic.mul_inv, vecMul_one]; exact sub_le_self _ (h0 j)
  rw [← h.coeff_front k (N⁻¹ i) l]
  exact (le_coeff_mul (h1 l) (h.inv_nonneg l j) k k').trans
    (le_iff_coeff.1 ((le_dot h1 (fun l => h.inv_nonneg l j) l).trans h2) _)

theorem Plain.dominate (h : Plain N) (h0 : ∀ i j, N⁻¹ i j ≠ 0) (i j i' j' : ι) : ∃ s, X ^ s * N⁻¹ i' j' ≤ N⁻¹ i j := by
  obtain ⟨a, ha⟩ := exists_coeff_pos (h.inv_nonneg i i') (h0 _ _)
  obtain ⟨b, hb⟩ := exists_coeff_pos (h.inv_nonneg j' j) (h0 _ _)
  refine ⟨a + b, fun k => ?_⟩
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · have h1 := (le_mul_of_one_le_left (coeff_nonneg (h.inv_nonneg i' j') _) ha).trans (h.join i i' j' a (k - (a + b)))
    have h2 := (le_mul_of_one_le_right (coeff_nonneg (h.inv_nonneg i j') _) hb).trans
      (h.join i j' j (a + (k - (a + b))) b)
    rw [show a + (k - (a + b)) + b = k by omega] at h2
    exact h1.trans h2
  · exact coeff_nonneg (h.inv_nonneg i j) k
end
end SC16

-- PolynomialGraphs/IsolatedVertices
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

def inclusion (e : ι ↪ κ) : Matrix κ ι Series := of fun k i => if e i = k then 1 else 0

def padVec (e : ι ↪ κ) (a : ι → Series) : κ → Series := inclusion e *ᵥ a

def pad (e : ι ↪ κ) (N : SeriesMatrix ι) : SeriesMatrix κ := 1 + inclusion e * (N - 1) * (inclusion e)ᵀ
section pad
variable (e : ι ↪ κ) (N M : SeriesMatrix ι) (a b : ι → Series)

theorem in_or_out (k : κ) : (∃ i, e i = k) ∨ ∀ i, e i ≠ k := by rw [← not_exists]; exact em _

theorem inclusion_cancel : (inclusion e)ᵀ * inclusion e = 1 := by
  refine Matrix.ext fun i j => ?_
  simp [inclusion, Matrix.mul_apply, Matrix.one_apply]

theorem inclusion_trans (f : κ ↪ μ) : inclusion (e.trans f) = inclusion f * inclusion e := by
  refine Matrix.ext fun i j => ?_
  simp [inclusion, Matrix.mul_apply]

@[simp] theorem padVec_apply (i : ι) : padVec e a (e i) = a i := by simp [padVec, inclusion, mulVec, dotProduct]

theorem padVec_out {k : κ} (h : ∀ i, e i ≠ k) : padVec e a k = 0 := by simp [padVec, inclusion, mulVec, dotProduct, h]

@[simp] theorem pad_apply (i j : ι) : pad e N (e i) (e j) = N i j := by
  simp [pad, inclusion, Matrix.mul_apply, Matrix.one_apply]

theorem pad_out_left {k : κ} (h : ∀ i, e i ≠ k) (l : κ) : pad e N k l = (1 : SeriesMatrix κ) k l := by
  simp [pad, inclusion, Matrix.mul_apply, h]

theorem pad_out_right {l : κ} (h : ∀ i, e i ≠ l) (k : κ) : pad e N k l = (1 : SeriesMatrix κ) k l := by
  simp [pad, inclusion, Matrix.mul_apply, h]

theorem pad_cases (k l : κ) : (∃ i j, e i = k ∧ e j = l) ∨ ∀ N, pad e N k l = (1 : SeriesMatrix κ) k l := by
  rcases in_or_out e k with ⟨i, hi⟩ | h
  · rcases in_or_out e l with ⟨j, hj⟩ | h
    · exact .inl ⟨i, j, hi, hj⟩
    · exact .inr fun N => pad_out_right e N h k
  · exact .inr fun N => pad_out_left e N h l

theorem pad_eq {M : SeriesMatrix κ} (h : ∀ i j, M (e i) (e j) = N i j)
    (h' : ∀ k, (∀ i, e i ≠ k) → ∀ l, M k l = (1 : SeriesMatrix κ) k l ∧ M l k = (1 : SeriesMatrix κ) l k) :
    pad e N = M := by
  refine Matrix.ext fun k l => ?_
  rcases in_or_out e k with ⟨i, rfl⟩ | hk
  · rcases in_or_out e l with ⟨j, rfl⟩ | hl
    · rw [h, pad_apply]
    · rw [pad_out_right e N hl, (h' l hl _).2]
  · rw [pad_out_left e N hk, (h' k hk _).1]

theorem one_sub_pad (i j : ι) : (1 - pad e N) (e i) (e j) = (1 - N) i j := by simp [Matrix.one_apply]

@[simp] theorem pad_one : pad e 1 = 1 := by simp [pad]

theorem pad_mul_inclusion : pad e N * inclusion e = inclusion e * N := by
  rw [pad, Matrix.add_mul, Matrix.mul_assoc, inclusion_cancel]; simp [Matrix.mul_sub]

theorem pad_mul : pad e (N * M) = pad e N * pad e M := by
  conv_rhs => rw [pad.eq_1 e M, mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pad_mul_inclusion]
  simp only [pad, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel

theorem pad_transpose : pad e Nᵀ = (pad e N)ᵀ := by simp [pad, Matrix.mul_assoc]

theorem pad_pad (f : κ ↪ μ) : pad f (pad e N) = pad (e.trans f) N := by simp [pad, inclusion_trans, Matrix.mul_assoc]

theorem pad_equiv (e : ι ≃ κ) : pad e.toEmbedding N = N.submatrix e.symm e.symm :=
  pad_eq _ _ (by simp) fun k h => absurd (by simp) (h (e.symm k))

@[simp] theorem pad_refl : pad (.refl ι) N = N := pad_equiv N (.refl ι)

theorem pad_inl : pad (.inl : ι ↪ ι ⊕ κ) N = fromBlocks N 0 0 1 :=
  pad_eq _ _ (fun _ _ => rfl) (by rintro (k | k) h (l | l) <;> first | exact absurd rfl (h k) | simp [Matrix.one_apply])

theorem pad_inr : pad (.inr : ι ↪ κ ⊕ ι) N = fromBlocks 1 0 0 N :=
  pad_eq _ _ (fun _ _ => rfl) (by rintro (k | k) h (l | l) <;> first | exact absurd rfl (h k) | simp [Matrix.one_apply])

theorem pad_letter (i j : ι) (z : Series) : pad e (transvection i j z) = transvection (e i) (e j) z :=
  pad_eq _ _ (by simp [letter_apply]) fun k h l => by simp [letter_apply, h, Matrix.one_apply]

theorem padVec_padVec (f : κ ↪ μ) : padVec f (padVec e a) = padVec (e.trans f) a := by simp [padVec, inclusion_trans]

theorem padVec_sub : padVec e (a - b) = padVec e a - padVec e b := mulVec_sub _ _ _

theorem padVec_smul (z : Series) : padVec e (z • a) = z • padVec e a := mulVec_smul _ _ _

theorem padVec_single (i : ι) (z : Series) : padVec e (Pi.single i z) = Pi.single (e i) z := funext fun k => by
  rcases in_or_out e k with ⟨j, rfl⟩ | h
  · simp [Pi.single_apply]
  · rw [padVec_out e _ h, Pi.single_eq_of_ne (h i).symm]

theorem pad_mulVec : pad e N *ᵥ padVec e b = padVec e (N *ᵥ b) := by simp [padVec, pad_mul_inclusion]

theorem vecMul_pad : padVec e a ᵥ* pad e N = padVec e (a ᵥ* N) := by
  rw [← mulVec_transpose, ← pad_transpose, pad_mulVec, mulVec_transpose]

theorem padVec_dot : padVec e a ⬝ᵥ padVec e b = a ⬝ᵥ b := by
  rw [padVec, padVec, dotProduct_mulVec, vecMul_mulVec, inclusion_cancel, vecMul_one]

theorem pad_add_vecMulVec : pad e (N + vecMulVec b a) = pad e N + vecMulVec (padVec e b) (padVec e a) :=
  pad_eq _ _ (by simp [vecMulVec_apply]) fun k h l => by
    simp [vecMulVec_apply, padVec_out e _ h, pad_out_left e _ h, pad_out_right e _ h]
end pad
variable {N P : SeriesMatrix ι}

theorem pad_inv (h : IsUnit N.det) (e : ι ↪ κ) : (pad e N)⁻¹ = pad e N⁻¹ :=
  inv_eq_right_inv (by rw [← pad_mul, mul_nonsing_inv _ h, pad_one])

theorem pad_unit (h : IsUnit N.det) (e : ι ↪ κ) : IsUnit (pad e N).det :=
  isUnit_det_of_right_inverse (B := pad e N⁻¹) (by rw [← pad_mul, mul_nonsing_inv _ h, pad_one])

theorem matrixIn_inclusion {T : Subring Series} (e : ι ↪ κ) : MatrixIn T (inclusion e) :=
  fun _ _ => ite_mem' (one_mem _) (zero_mem _)

theorem VectorIn.padVec {T : Subring Series} {a : ι → Series} (h : VectorIn T a) (e : ι ↪ κ) :
    VectorIn T (padVec e a) :=
  (matrixIn_inclusion e).mulVec h

theorem MatrixIn.pad {T : Subring Series} (h : MatrixIn T N) (e : ι ↪ κ) : MatrixIn T (pad e N) := by
  have := matrixIn_inclusion (T := T) e
  unfold SC16.pad; (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.transpose)

theorem WordWith.pad {p : Series → Prop} (h : WordWith p P) (e : ι ↪ κ) : WordWith p (pad e P) := by
  induction h with
  | one => rw [pad_one]; exact .one
  | step hij ha _ ih => rw [pad_mul, pad_letter]; exact ih.step (e.injective.ne hij) ha

theorem one_sub_pad_all {p : Series → Prop} (h0 : p 0) (h : ∀ i j, p ((1 - N) i j)) (e : ι ↪ κ) (k l : κ) :
    p ((1 - pad e N) k l) := by
  rcases pad_cases e k l with ⟨i, j, rfl, rfl⟩ | h1
  · rw [one_sub_pad]; exact h i j
  · rwa [Matrix.sub_apply, h1, sub_self]

theorem Acyclic.pad (hN : Acyclic N) (e : ι ↪ κ) : Acyclic (pad e N) := by
  obtain ⟨h, hh⟩ := hN
  refine ⟨Function.extend e h 0, fun k l hkl => ?_⟩
  rcases pad_cases e k l with ⟨i, j, rfl, rfl⟩ | h1
  · rw [one_sub_pad]; exact hh i j (by simpa [e.injective.extend_apply] using hkl)
  · simp [h1]

theorem Presentation.pad (h : Presentation N) (e : ι ↪ κ) : Presentation (pad e N) :=
  ⟨h.polys.pad e, one_sub_pad_all (p := (0 ≤ ·)) le_rfl h.nonneg e, h.acyclic.pad e⟩

theorem Plain.pad (h : Plain N) (e : ι ↪ κ) : Plain (pad e N) :=
  ⟨h.polys.pad e, one_sub_pad_all (p := (0 ≤ ·)) le_rfl h.nonneg e,
    one_sub_pad_all (p := (constantCoeff · = 0)) (map_zero _) h.const e⟩
end
end SC16

-- Shared/LinearAlgebra/Blocks
namespace Matrix
variable {m m' n n' R R' : Type*}
section Entries
variable (A A₁ : Matrix m n R) (B B₁ : Matrix m' n R) (C C₁ : Matrix m n' R)

@[simp] theorem fromRows_submatrix_inl : (fromRows A B).submatrix .inl id = A := rfl

@[simp] theorem fromRows_submatrix_inr : (fromRows A B).submatrix .inr id = B := rfl

@[simp] theorem fromCols_submatrix_inl : (fromCols A C).submatrix id .inl = A := rfl

@[simp] theorem fromCols_submatrix_inr : (fromCols A C).submatrix id .inr = C := rfl

@[simp] theorem fromRows_submatrix_self (M : Matrix (m ⊕ m') n R) :
    fromRows (M.submatrix .inl id) (M.submatrix .inr id) = M := fromRows_toRows M

@[simp] theorem fromCols_submatrix_self (M : Matrix m (n ⊕ n') R) :
    fromCols (M.submatrix id .inl) (M.submatrix id .inr) = M := fromCols_toCols M

theorem fromRows_add [Add R] : fromRows A B + fromRows A₁ B₁ = fromRows (A + A₁) (B + B₁) := by ext (i | i) j <;> rfl

theorem fromCols_add [Add R] : fromCols A C + fromCols A₁ C₁ = fromCols (A + A₁) (C + C₁) := by ext i (j | j) <;> rfl

theorem fromRows_sub [Sub R] : fromRows A B - fromRows A₁ B₁ = fromRows (A - A₁) (B - B₁) := by ext (i | i) j <;> rfl

theorem fromCols_sub [Sub R] : fromCols A C - fromCols A₁ C₁ = fromCols (A - A₁) (C - C₁) := by ext i (j | j) <;> rfl

theorem fromRows_smul [SMul R' R] (c : R') : c • fromRows A B = fromRows (c • A) (c • B) := by ext (i | i) j <;> rfl

theorem fromCols_smul [SMul R' R] (c : R') : c • fromCols A C = fromCols (c • A) (c • C) := by ext i (j | j) <;> rfl
end Entries
end Matrix

-- PolynomialGraphs/Markings
namespace SC16
open PowerSeries Matrix
noncomputable section
variable {σ τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {N P Q x : SeriesMatrix ι} {m m' m'' n n' : Matrix τ ι Series}

def SameModRows (N : SeriesMatrix ι) (m m' : Matrix τ ι Series) : Prop :=
  ∃ Y : Matrix τ ι Series, MatrixIn polys Y ∧ m' = m + Y * N
namespace SameModRows

theorem refl (m : Matrix τ ι Series) : SameModRows (N) (m) (m) := ⟨0, .zero, by rw [Matrix.zero_mul, add_zero]⟩

theorem of_eq (h : m = m') : SameModRows (N) (m) (m') := h ▸ refl m

theorem symm : SameModRows (N) (m) (m') → SameModRows (N) (m') (m) :=
  fun ⟨Y, hY, h⟩ => ⟨-Y, hY.neg, by rw [h, Matrix.neg_mul, add_neg_cancel_right]⟩

theorem trans : SameModRows (N) (m) (m') → SameModRows (N) (m') (m'') → SameModRows (N) (m) (m'') :=
  fun ⟨Y, hY, h⟩ ⟨Y', hY', h'⟩ => ⟨Y + Y', hY.add hY', by rw [h', h, Matrix.add_mul, add_assoc]⟩

theorem add_left (n : Matrix τ ι Series) : SameModRows (N) (m) (m') → SameModRows (N) (n + m) (n + m') :=
  fun ⟨Y, hY, h⟩ => ⟨Y, hY, by rw [h, add_assoc]⟩

theorem mul_left [Fintype τ] {w : Matrix σ τ Series} (h : SameModRows (N) (m) (m')) (hw : MatrixIn polys w) :
    SameModRows (N) (w * m) (w * m') :=
  let ⟨Y, hY, h⟩ := h; ⟨w * Y, hw.mul hY, by rw [h, Matrix.mul_add, Matrix.mul_assoc]⟩

theorem matrixIn (h : SameModRows (N) (m) (m')) (hN : MatrixIn polys N) (hm : MatrixIn polys m) : MatrixIn polys m' :=
  let ⟨_, hY, h⟩ := h; h ▸ hm.add (hY.mul hN)

theorem map {M : SeriesMatrix κ} {R L : Matrix ι κ Series} (h : SameModRows (N) (m) (m')) (hL : MatrixIn polys L)
    (e : N * R = L * M) : SameModRows (M) (m * R) (m' * R) :=
  let ⟨Y, hY, h⟩ := h; ⟨Y * L, hY.mul hL, by rw [h, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_assoc]⟩

theorem words (h : SameModRows (N) (m) (m')) (hP : Word polys P) (Q : SeriesMatrix ι) : SameModRows (P * N * Q) (m * Q) (m' * Q) :=
  h.map hP.inv.matrixIn (by rw [← mul_assoc, ← mul_assoc, hP.inv_mul, one_mul])
end SameModRows

theorem sameModRows_word_mul (hP : Word polys P) : SameModRows (P * N) (m) (m') ↔ SameModRows (N) (m) (m') :=
  ⟨fun h => by simpa only [Matrix.mul_one] using h.map (R := 1) hP.matrixIn (mul_one _),
    fun h => by simpa only [Matrix.mul_one] using h.words hP 1⟩

theorem WordWith.mul_inv_cancel_right {p : Series → Prop} (hQ : WordWith p Q) (m : Matrix τ ι Series) :
    m * Q * Q⁻¹ = m := by
  rw [Matrix.mul_assoc, hQ.mul_inv, Matrix.mul_one]

theorem WordWith.inv_mul_cancel_right {p : Series → Prop} (hQ : WordWith p Q) (m : Matrix τ ι Series) :
    m * Q⁻¹ * Q = m := by
  rw [Matrix.mul_assoc, hQ.inv_mul, Matrix.mul_one]

theorem Separated.mul_self (h : Separated x) : x * x = 0 :=
  let ⟨_, hs⟩ := h
  Matrix.ext fun i j => Finset.sum_eq_zero fun k _ =>
    by_contra fun h => (hs i k (left_ne_zero_of_mul h)).2 (hs k j (right_ne_zero_of_mul h)).1

def padCols (e : ι ↪ κ) (m : Matrix τ ι Series) : Matrix τ κ Series := m * (inclusion e)ᵀ
section
variable (e : ι ↪ κ) (m)

theorem padCols_row (s : τ) : padCols e m s = padVec e (m s) := vecMul_transpose (inclusion e) (m s)

theorem padCols_eq {n : Matrix τ κ Series} (h : ∀ s i, n s (e i) = m s i) (h' : ∀ s k, (∀ i, e i ≠ k) → n s k = 0) :
    padCols e m = n := by
  refine Matrix.ext fun s k => ?_
  rw [padCols_row]
  rcases in_or_out e k with ⟨i, rfl⟩ | hk
  · rw [padVec_apply, h]
  · rw [padVec_out e _ hk, h' s k hk]

theorem padCols_equiv (e : ι ≃ κ) : padCols e.toEmbedding m = m.submatrix id e.symm :=
  padCols_eq _ _ (by simp) fun _ k h => absurd (by simp) (h (e.symm k))

@[simp] theorem padCols_refl : padCols (.refl ι) m = m := padCols_equiv m (.refl ι)

theorem padCols_inl : padCols (.inl : ι ↪ ι ⊕ κ) m = fromCols m 0 :=
  padCols_eq _ _ (fun _ _ => rfl) (by rintro s (k | k) h; exacts [absurd rfl (h k), rfl])

theorem padCols_inr : padCols (.inr : ι ↪ κ ⊕ ι) m = fromCols 0 m :=
  padCols_eq _ _ (fun _ _ => rfl) (by rintro s (k | k) h; exacts [rfl, absurd rfl (h k)])

theorem padCols_padCols (f : κ ↪ μ) : padCols f (padCols e m) = padCols (e.trans f) m := by
  simp only [padCols, inclusion_trans, transpose_mul, Matrix.mul_assoc]

theorem mul_padCols [Fintype τ] (w : Matrix σ τ Series) : w * padCols e m = padCols e (w * m) :=
  (Matrix.mul_assoc ..).symm

@[simp] theorem padCols_mul_inclusion : padCols e m * inclusion e = m := by
  rw [padCols, Matrix.mul_assoc, inclusion_cancel, Matrix.mul_one]

theorem inclusion_mul_pad (N : SeriesMatrix ι) : (inclusion e)ᵀ * pad e N = N * (inclusion e)ᵀ := by
  simpa only [transpose_mul, pad_transpose, transpose_transpose] using congrArg transpose (pad_mul_inclusion e Nᵀ)

theorem padCols_mul_pad (Q : SeriesMatrix ι) : padCols e m * pad e Q = padCols e (m * Q) := by
  simp only [padCols, Matrix.mul_assoc, inclusion_mul_pad]
end

theorem MatrixIn.padCols (h : MatrixIn polys m) (e : ι ↪ κ) : MatrixIn polys (padCols e m) :=
  h.mul (matrixIn_inclusion e).transpose

theorem SameModRows.pad (h : SameModRows (N) (m) (m')) (e : ι ↪ κ) : SameModRows (SC16.pad e N) (padCols e m) (padCols e m') :=
  h.map (matrixIn_inclusion e).transpose (inclusion_mul_pad e N).symm

theorem sameModRows_padCols (e : ι ↪ κ) {m : Matrix τ κ Series} (hm : MatrixIn polys m) :
    SameModRows (pad e N) (padCols e (m * inclusion e)) (m) := by
  refine ⟨m - padCols e (m * inclusion e), hm.sub ((hm.mul (matrixIn_inclusion e)).padCols e), ?_⟩
  rw [pad, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul _ _ (inclusion e),
    padCols_mul_inclusion, sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, add_sub_cancel]
end
end SC16

-- PolynomialGraphs/Chains
namespace SC16
open PowerSeries Matrix Finset
noncomputable section
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

inductive Chain {τ : Type} : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    SeriesMatrix ι → Matrix τ ι Series → SeriesMatrix κ → Matrix τ κ Series → Prop
  | row {ι : Type} [Fintype ι] [DecidableEq ι] {N x : SeriesMatrix ι} {m : Matrix τ ι Series} :
      Presentation N → Presentation ((1 + x) * N) → MatrixIn polys x → Separated x → Chain N m ((1 + x) * N) m
  | col {ι : Type} [Fintype ι] [DecidableEq ι] {N x : SeriesMatrix ι} {m : Matrix τ ι Series} :
      Presentation N → Presentation (N * (1 + x)) → MatrixIn polys x → Separated x →
        Chain N m (N * (1 + x)) (m * (1 + x))
  | pad {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι}
      {m : Matrix τ ι Series} (e : ι ↪ κ) : Presentation N → Chain N m (pad e N) (padCols e m)
  | congr {ι : Type} [Fintype ι] [DecidableEq ι] {N : SeriesMatrix ι} {m m' : Matrix τ ι Series} :
      Presentation N → SameModRows (N) (m) (m') → Chain N m N m'
  | symm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι}
      {m : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series} : Chain N m M m' → Chain M m' N m
  | trans {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      {N : SeriesMatrix ι} {m : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series} {K : SeriesMatrix μ}
      {m'' : Matrix τ μ Series} : Chain N m M m' → Chain M m' K m'' → Chain N m K m''
variable {N N' Q : SeriesMatrix ι} {M : SeriesMatrix κ} {K : SeriesMatrix μ} {m n : Matrix τ ι Series}
    {m' : Matrix τ κ Series}

theorem chain_row (x : SeriesMatrix ι) (hN : Presentation N) (hN' : Presentation N') (hx : MatrixIn polys x)
    (hs : Separated x) (h : N' = N + x * N) : Chain N m N' m := by
  rw [← one_add_mul] at h; subst h; exact .row hN hN' hx hs

theorem chain_col (x : SeriesMatrix ι) (hN : Presentation N) (hN' : Presentation N') (hx : MatrixIn polys x)
    (hs : Separated x) (h : N' = N + N * x) (hm : n = m + m * x) : Chain N m N' n := by
  rw [← mul_one_add] at h; subst h hm
  simpa only [Matrix.mul_add m, Matrix.mul_one] using Chain.col (m := m) hN hN' hx hs

def DifferByMove (N N' Q : SeriesMatrix ι) : Prop :=
  ∃ x, MatrixIn polys x ∧ Separated x ∧ (N' = N + x * N ∧ Q = 1 ∨ N' = N + N * x ∧ Q = 1 + x)

theorem DifferByMove.chain (h : DifferByMove N N' Q) (hN : Presentation N) (hN' : Presentation N')
    (m : Matrix τ ι Series) : Chain N m N' (m * Q) := by
  obtain ⟨x, hx, hs, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := h
  · rw [Matrix.mul_one]; exact chain_row x hN hN' hx hs h
  · exact chain_col x hN hN' hx hs h (by rw [Matrix.mul_add, Matrix.mul_one])

theorem Chain.matrixIn (h : Chain N m M m') : MatrixIn polys m ↔ MatrixIn polys m' := by
  induction h with
  | row => rfl
  | col _ _ hx hs =>
    have w : Word polys _ := hs.word hx
    exact ⟨fun h => h.mul w.matrixIn, fun h => by simpa only [w.mul_inv_cancel_right] using h.mul w.inv.matrixIn⟩
  | pad e =>
    exact ⟨fun h => h.padCols e, fun h => by simpa only [padCols_mul_inclusion] using h.mul (matrixIn_inclusion e)⟩
  | congr hN h => exact ⟨h.matrixIn hN.polys, h.symm.matrixIn hN.polys⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

structure Marked (τ : Type) where
  {ι : Type}
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  matrix : SeriesMatrix ι
  mark : Matrix τ ι Series

def chainClass (N : SeriesMatrix ι) (m : Matrix τ ι Series) : Set (Marked τ) := {T | letI := T.fintype; letI := T.decEq; Chain N m T.matrix T.mark}

theorem Chain.class_eq (h : Chain N m M m') : chainClass N m = chainClass M m' :=
  Set.ext fun T => letI := T.fintype; letI := T.decEq; ⟨h.symm.trans, h.trans⟩

theorem chain_of_class_eq (hM : Presentation M) (h : chainClass N m = chainClass M m') : Chain N m M m' :=
  (Set.ext_iff.1 h ⟨M, m'⟩).2 (Chain.congr hM (.refl _))

def CarriesMarkings (N : SeriesMatrix ι) (M : SeriesMatrix κ) : Prop :=
  ∀ (τ : Type) (m : Matrix τ ι Series), MatrixIn polys m → ∃ m', Chain N m M m'

theorem CarriesMarkings.trans (h : CarriesMarkings N M) (h' : CarriesMarkings M K) :
    CarriesMarkings N K := fun τ m hm =>
  let ⟨m', c⟩ := h τ m hm; (h' τ m' (c.matrixIn.1 hm)).imp fun _ => c.trans

def JoinedByChain (N : SeriesMatrix ι) (M : SeriesMatrix κ) : Prop := CarriesMarkings N M ∧ CarriesMarkings M N

theorem JoinedByChain.symm (h : JoinedByChain N M) : JoinedByChain M N := ⟨h.2, h.1⟩

theorem JoinedByChain.trans (h : JoinedByChain N M) (h' : JoinedByChain M K) : JoinedByChain N K :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Chain.joined (h : Chain N m M m') : JoinedByChain N M := by
  induction h with
  | row hN hN' hx hs => exact ⟨fun _ m _ => ⟨m, .row hN hN' hx hs⟩, fun _ m _ => ⟨m, (Chain.row hN hN' hx hs).symm⟩⟩
  | @col _ _ _ _ x _ hN hN' hx hs =>
    have w : Word polys _ := hs.word hx
    exact ⟨fun _ m _ => ⟨_, .col hN hN' hx hs⟩, fun _ m _ => ⟨m * (1 + x)⁻¹, by
      simpa only [w.inv_mul_cancel_right] using (Chain.col (m := m * (1 + x)⁻¹) hN hN' hx hs).symm⟩⟩
  | pad e hN =>
    exact ⟨fun _ m _ => ⟨_, .pad e hN⟩,
      fun _ m hm => ⟨_, ((Chain.pad e hN).trans (.congr (hN.pad e) (sameModRows_padCols e hm))).symm⟩⟩
  | congr hN _ => exact ⟨fun _ m _ => ⟨m, .congr hN (.refl m)⟩, fun _ m _ => ⟨m, .congr hN (.refl m)⟩⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem Presentation.submatrix (hN : Presentation N) (e : κ ≃ ι) (m : Matrix τ ι Series) :
    Presentation (N.submatrix e e) ∧ Chain N m (N.submatrix e e) (m.submatrix id e) := by
  simpa only [pad_equiv, padCols_equiv, Equiv.symm_symm] using
    And.intro (hN.pad e.symm.toEmbedding) (Chain.pad (m := m) e.symm.toEmbedding hN)

theorem one_sub_blocks (A : SeriesMatrix ι) (B : Matrix ι κ Series) (C : Matrix κ ι Series) (D : SeriesMatrix κ) :
    1 - fromBlocks A B C D = fromBlocks (1 - A) (-B) (-C) (1 - D) := by
  rw [← fromBlocks_one, blocks_sub, zero_sub, zero_sub]

theorem Presentation.schur {B : Matrix ι κ Series} {C : Matrix κ ι Series} (h : Presentation (fromBlocks N B C 1))
    (m : Matrix τ ι Series) : Presentation (N - B * C) ∧ Chain (fromBlocks N B C 1) (fromCols m 0) (N - B * C) m := by
  obtain ⟨polynomial, nonneg, height, down⟩ := id h
  rw [one_sub_blocks] at nonneg down
  obtain ⟨_, _, _, -⟩ := matrixIn_blocks.1 polynomial
  obtain ⟨nonnegN, nonnegB, nonnegC, nonneg₀⟩ := entriesNonneg_blocks.1 nonneg
  obtain ⟨downN, downB, downC, down₀⟩ := descends_blocks.1 down
  have edges : 1 - (N - B * C) = 1 - N + (-B) * (-C) := by simp only [Matrix.neg_mul, Matrix.mul_neg]; abel
  have result : Presentation (N - B * C) :=
    ⟨by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks), edges ▸ nonnegN.add (nonnegB.mul nonnegC), _, edges ▸ downN.add (downB.mul downC)⟩
  have glued : Presentation (fromBlocks (N - B * C) 0 C 1) := by
    refine ⟨by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks), ?_, height, ?_⟩ <;> rw [one_sub_blocks, neg_zero]
    · exact entriesNonneg_blocks.2 ⟨result.nonneg, .zero, nonnegC, nonneg₀⟩
    · exact descends_blocks.2 ⟨edges ▸ downN.add (downB.mul downC), .zero, downC, down₀⟩
  refine ⟨result, (chain_row _ h glued (by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks)) (separated_upper (-B)) ?_).trans <|
    (chain_col _ glued (result.pad .inl) (by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks)) (separated_lower (-C)) ?_ ?_).trans (Chain.pad _ result).symm⟩
  all_goals simp [pad_inl, padCols_inl, fromCols_mul_fromBlocks, fromCols_add, fromBlocks_multiply, fromBlocks_add,
    sub_eq_add_neg]
end
end SC16

-- NegativeCoefficients/Hubs/Bordered
namespace SC16
open PowerSeries Matrix Finset
noncomputable section
variable {τ ι κ : Type}

def bordered (h : Series) (a b : ι → Series) (W : SeriesMatrix ι) : SeriesMatrix (Option ι) :=
  of fun i j => i.elim (j.elim h a) fun i => j.elim (b i) (W i)
variable {h h' : Series} {a b a' b' : ι → Series} {W W' : SeriesMatrix ι}

@[simp] theorem bordered_none_none : bordered h a b W none none = h := rfl

@[simp] theorem bordered_none_some (j) : bordered h a b W none (some j) = a j := rfl

@[simp] theorem bordered_some_none (i) : bordered h a b W (some i) none = b i := rfl

@[simp] theorem bordered_some_some (i j) : bordered h a b W (some i) (some j) = W i j := rfl

theorem bordered_congr (h1 : h = h') (h2 : a = a') (h3 : b = b') (h4 : W = W') :
    bordered h a b W = bordered h' a' b' W' := by
  rw [h1, h2, h3, h4]

theorem bordered_add : bordered h a b W + bordered h' a' b' W' = bordered (h + h') (a + a') (b + b') (W + W') :=
  Matrix.ext (by rintro (_ | i) (_ | j) <;> rfl)

theorem bordered_sub : bordered h a b W - bordered h' a' b' W' = bordered (h - h') (a - a') (b - b') (W - W') :=
  Matrix.ext (by rintro (_ | i) (_ | j) <;> rfl)

theorem bordered_transpose : (bordered h a b W)ᵀ = bordered h b a Wᵀ := Matrix.ext (by rintro (_ | i) (_ | j) <;> rfl)

theorem forall_bordered (p : Series → Prop) :
    (∀ i j, p (bordered h a b W i j)) ↔ p h ∧ (∀ j, p (a j)) ∧ (∀ i, p (b i)) ∧ ∀ i j, p (W i j) := by
  simp only [Option.forall, bordered_none_none, bordered_none_some, bordered_some_none, bordered_some_some,
    forall_and]; tauto

theorem MatrixIn.bordered {T : Subring Series} (hh : h ∈ T) (ha : VectorIn T a) (hb : VectorIn T b)
    (hW : MatrixIn T W) : MatrixIn T (bordered h a b W) :=
  (forall_bordered (· ∈ T)).2 ⟨hh, ha, hb, hW⟩
variable [Fintype ι] [DecidableEq ι]

theorem bordered_one : bordered 1 0 0 (1 : SeriesMatrix ι) = 1 :=
  Matrix.ext (by rintro (_ | i) (_ | j) <;> simp [Matrix.one_apply])

theorem bordered_mul : bordered h a b W * bordered h' a' b' W' =
    bordered (h * h' + a ⬝ᵥ b') (h • a' + a ᵥ* W') (h' • b + W *ᵥ b') (vecMulVec b a' + W * W') := Matrix.ext (by
  rintro (_ | i) (_ | j) <;> simp [Matrix.mul_apply, Fintype.sum_option, dotProduct, vecMul, mulVec, vecMulVec_apply,
    mul_comm])

theorem separated_row (a : ι → Series) : Separated (bordered 0 a 0 0) :=
  ⟨(· = none), by rintro (_ | i) (_ | j) <;> simp⟩

theorem separated_col (b : ι → Series) : Separated (bordered 0 0 b 0) :=
  ⟨(· ≠ none), by rintro (_ | i) (_ | j) <;> simp⟩

theorem Separated.bordered (h : Separated W) : Separated (bordered 0 0 0 W) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨fun i => i.elim True s, by rintro (_ | i) (_ | j) <;> first | exact hs i j | simp⟩

theorem word_row (ha : VectorIn polys a) : Word polys (bordered 1 a 0 1) := by
  simpa [← bordered_one, bordered_add] using
    (separated_row a).word (p := (· ∈ polys)) (MatrixIn.bordered (zero_mem _) ha .zero .zero)

theorem word_col (hb : VectorIn polys b) : Word polys (bordered 1 0 b 1) := by
  simpa [bordered_transpose] using (word_row hb).transpose

theorem pad_some (W : SeriesMatrix ι) : pad .some W = bordered 1 0 0 W := by
  refine pad_eq _ _ (fun _ _ => rfl) ?_
  rintro (_ | k) h (_ | l) <;> first | exact absurd rfl (h k) | simp

theorem pad_bordered [Fintype κ] [DecidableEq κ] (e : ι ↪ κ) :
    pad e.optionMap (bordered h a b W) = bordered h (padVec e a) (padVec e b) (pad e W) := by
  refine pad_eq _ _ (fun i j => ?_) fun k hk l => ?_
  · change bordered _ _ _ _ (i.map e) (j.map e) = _
    cases i <;> cases j <;> simp
  · rcases k with _ | k
    · exact absurd rfl (hk none)
    have h : ∀ i, e i ≠ k := fun i hi => hk (some i) (congrArg some hi)
    cases l <;> simp [padVec_out e _ h, pad_out_left e _ h, pad_out_right e _ h, Matrix.one_apply]

def onSatellites (Q : SeriesMatrix ι) : SeriesMatrix (Option ι) := bordered 1 0 0 Q

def hubCol (y : ι → Series) : SeriesMatrix (Option ι) := bordered 1 0 y 1

def offHub (m : Matrix τ ι Series) : Matrix τ (Option ι) Series := of fun s i => i.elim 0 (m s)

@[simp] theorem onSatellites_one : onSatellites (1 : SeriesMatrix ι) = 1 := bordered_one

@[simp] theorem hubCol_zero : hubCol (0 : ι → Series) = 1 := bordered_one

theorem onSatellites_mul (P Q : SeriesMatrix ι) : onSatellites P * onSatellites Q = onSatellites (P * Q) := by
  simp [onSatellites, bordered_mul]

theorem hubCol_mul (x y : ι → Series) : hubCol x * hubCol y = hubCol (x + y) := by simp [hubCol, bordered_mul]

theorem onSatellites_mul_hubCol (Q : SeriesMatrix ι) (y : ι → Series) :
    onSatellites Q * hubCol y = hubCol (Q *ᵥ y) * onSatellites Q := by simp [onSatellites, hubCol, bordered_mul]

theorem WordWith.onSatellites {p : Series → Prop} (h : WordWith p W) : WordWith p (onSatellites W) := by
  rw [SC16.onSatellites, ← pad_some]; exact h.pad _

theorem padCols_some (m : Matrix τ ι Series) : padCols .some m = offHub m :=
  padCols_eq _ _ (fun _ _ => rfl) (by rintro s (_ | k) h; exacts [rfl, absurd rfl (h k)])

theorem offHub_mul_onSatellites (m : Matrix τ ι Series) (Q : SeriesMatrix ι) :
    offHub m * onSatellites Q = offHub (m * Q) := by
  simp only [onSatellites, ← pad_some, ← padCols_some, padCols_mul_pad]

theorem padCols_offHub [Fintype κ] [DecidableEq κ] (e : ι ↪ κ) (m : Matrix τ ι Series) :
    padCols e.optionMap (offHub m) = offHub (padCols e m) := by
  simp only [← padCols_some, padCols_padCols]; rfl

theorem padCols_mul_hubCol [Fintype κ] [DecidableEq κ] (e : ι ↪ κ) (m : Matrix τ (Option ι) Series) (y : ι → Series) :
    padCols e.optionMap m * hubCol (padVec e y) = padCols e.optionMap (m * hubCol y) := by
  rw [← padCols_mul_pad, hubCol, hubCol, pad_bordered, pad_one, padVec.eq_1 e 0, mulVec_zero]

theorem Presentation.remove (hG : Presentation (bordered 1 a b W)) (m : Matrix τ ι Series) :
    Presentation (W - vecMulVec b a) ∧ Chain (bordered 1 a b W) (offHub m) (W - vecMulVec b a) m := by
  obtain ⟨g, c⟩ := hG.submatrix (Equiv.optionEquivSumPUnit.{0} ι).symm (offHub m)
  rw [show (offHub m).submatrix id (Equiv.optionEquivSumPUnit.{0} ι).symm = fromCols m 0 from
    Matrix.ext (by rintro s (j | j) <;> rfl)] at c
  rw [show (bordered 1 a b W).submatrix (Equiv.optionEquivSumPUnit.{0} ι).symm (Equiv.optionEquivSumPUnit.{0} ι).symm =
    fromBlocks W (replicateCol Unit b) (replicateRow Unit a) 1 from
    Matrix.ext (by rintro (i | i) (j | j) <;> rfl)] at g c
  rw [vecMulVec_eq Unit]
  exact ⟨(g.schur m).1, c.trans (g.schur m).2⟩
end
end SC16

-- NegativeCoefficients/Hubs/Operations
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

structure Hub (ι : Type) where
  h : Series
  a : ι → Series
  b : ι → Series
  W : SeriesMatrix ι

theorem Hub.ext {ι : Type} {D E : Hub ι} (a : D.h = E.h) (b : D.a = E.a) (c : D.b = E.b) (d : D.W = E.W) : D = E := by
  cases D; cases E; congr
namespace Hub
variable (D : Hub ι) (x y x' y' : ι → Series) (P Q P' Q' : SeriesMatrix ι) (e : ι ↪ κ)

def mat : SeriesMatrix (Option ι) := bordered (1 - D.h) (-D.a) (-D.b) D.W

def firstReturns : Series := D.h + (D.a ᵥ* D.W⁻¹) ⬝ᵥ D.b

def hubMove : Hub ι := ⟨D.h + x ⬝ᵥ D.b + (D.a - x ᵥ* D.W) ⬝ᵥ y, D.a - x ᵥ* D.W, D.b - D.W *ᵥ y, D.W⟩

def act : Hub ι := ⟨D.h, D.a ᵥ* Q, P *ᵥ D.b, P * D.W * Q⟩
protected def pad : Hub κ := ⟨D.h, padVec e D.a, padVec e D.b, pad e D.W⟩

def flip : Hub ι := ⟨D.h, D.b, D.a, D.Wᵀ⟩

structure IsPolynomial : Prop where
  h : D.h ∈ polys
  a : VectorIn polys D.a
  b : VectorIn polys D.b
  W : MatrixIn polys D.W

theorem one_sub_mat : 1 - D.mat = bordered D.h D.a D.b (1 - D.W) := by simp [← bordered_one, mat, bordered_sub]

theorem mat_flip : D.flip.mat = D.matᵀ := bordered_transpose.symm

@[simp] theorem hubMove_zero : D.hubMove 0 0 = D := by apply Hub.ext <;> simp [hubMove]

@[simp] theorem act_one : D.act 1 1 = D := by apply Hub.ext <;> simp [act]

theorem hubMove_hubMove : (D.hubMove x y).hubMove x' y' = D.hubMove (x + x') (y + y') := by
  apply Hub.ext <;> simp only [hubMove, add_vecMul, mulVec_add, sub_sub]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_mulVec]; ring

theorem act_act : (D.act P Q).act P' Q' = D.act (P' * P) (Q * Q') := by apply Hub.ext <;> simp [act, mul_assoc]

theorem hubMove_act : (D.act P Q).hubMove x y = (D.hubMove (x ᵥ* P) (Q *ᵥ y)).act P Q := by
  apply Hub.ext <;> simp [act, hubMove, sub_vecMul, mulVec_sub, dotProduct_mulVec, mul_assoc]

theorem act_hubMove {P Q : SeriesMatrix ι} (hP : Word polys P) (hQ : Word polys Q) :
    (D.hubMove x y).act P Q = (D.act P Q).hubMove (x ᵥ* P⁻¹) (Q⁻¹ *ᵥ y) := by
  simp [hubMove_act, hP.inv_mul, hQ.mul_inv]

theorem pad_hubMove : (D.hubMove x y).pad e = (D.pad e).hubMove (padVec e x) (padVec e y) := by
  apply Hub.ext <;> simp only [hubMove, Hub.pad, vecMul_pad, pad_mulVec, ← padVec_sub, padVec_dot]

theorem pad_act : (D.act P Q).pad e = (D.pad e).act (pad e P) (pad e Q) := by
  apply Hub.ext <;> simp only [act, Hub.pad, vecMul_pad, pad_mulVec, pad_mul]
protected theorem pad_pad (f : κ ↪ μ) : (D.pad e).pad f = D.pad (e.trans f) := by
  apply Hub.ext <;> simp only [Hub.pad, padVec_padVec, pad_pad]

theorem flip_hubMove : (D.hubMove x y).flip = D.flip.hubMove y x := by
  apply Hub.ext <;> simp only [hubMove, flip, vecMul_transpose, mulVec_transpose]
  rw [dotProduct_comm y, dotProduct_comm _ x, dotProduct_sub, sub_dotProduct, dotProduct_mulVec]; ring

theorem flip_act : (D.act P Q).flip = D.flip.act Qᵀ Pᵀ := by
  apply Hub.ext <;> simp only [act, flip, vecMul_transpose, mulVec_transpose, transpose_mul, mul_assoc]

theorem pad_W : (D.pad e).W = pad e D.W := by simp only [Hub.pad]

theorem mat_pad : (D.pad e).mat = pad e.optionMap D.mat := by simp only [mat, Hub.pad, pad_bordered, padVec, mulVec_neg]

theorem mat_act : (D.act P Q).mat = onSatellites P * D.mat * onSatellites Q := by
  simp [mat, act, onSatellites, bordered_mul, neg_vecMul, mulVec_neg]

theorem mat_hubMove : (D.hubMove x y).mat = bordered 1 x 0 1 * D.mat * bordered 1 0 y 1 := by
  simp only [mat, bordered_mul, hubMove]
  apply bordered_congr <;> simp <;> ring
variable {D x y P Q}

theorem firstReturns_hubMove (h : IsUnit D.W.det) (x y) : (D.hubMove x y).firstReturns = D.firstReturns := by
  simp [firstReturns, hubMove, sub_vecMul, dotProduct_mulVec, mul_nonsing_inv _ h, nonsing_inv_mul _ h]

theorem firstReturns_act (hP : Word polys P) (hQ : Word polys Q) : (D.act P Q).firstReturns = D.firstReturns := by
  simp [firstReturns, act, Matrix.mul_inv_rev, dotProduct_mulVec, mul_nonsing_inv_cancel_left _ _ hQ.unit,
    nonsing_inv_mul_cancel_right _ _ hP.unit]

theorem firstReturns_pad (h : IsUnit D.W.det) (e : ι ↪ κ) : (D.pad e).firstReturns = D.firstReturns := by
  simp only [firstReturns, Hub.pad, pad_inv h, vecMul_pad, padVec_dot]

theorem IsPolynomial.mat (h : D.IsPolynomial) : MatrixIn polys D.mat :=
  .bordered (sub_mem (one_mem _) h.h) h.a.neg h.b.neg h.W

theorem IsPolynomial.hubMove (h : D.IsPolynomial) (hx : VectorIn polys x) (hy : VectorIn polys y) :
    (D.hubMove x y).IsPolynomial := by
  obtain ⟨_, _, _, _⟩ := h
  constructor <;> dsimp only [Hub.hubMove] <;> (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem)

theorem IsPolynomial.act (h : D.IsPolynomial) (hP : Word polys P) (hQ : Word polys Q) : (D.act P Q).IsPolynomial :=
  ⟨h.h, h.a.vecMul hQ.matrixIn, hP.matrixIn.mulVec h.b, (hP.matrixIn.mul h.W).mul hQ.matrixIn⟩

theorem IsPolynomial.pad (h : D.IsPolynomial) (e : ι ↪ κ) : (D.pad e).IsPolynomial :=
  ⟨h.h, h.a.padVec e, h.b.padVec e, h.W.pad e⟩

theorem move_row (D : Hub ι) (hx : VectorIn polys x) : DifferByMove D.mat (D.hubMove x 0).mat 1 :=
  ⟨_, by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem), separated_row x,
    .inl ⟨by rw [mat_hubMove, bordered_one, mul_one, ← one_add_mul, ← bordered_one, bordered_add]; simp, rfl⟩⟩

theorem move_col (D : Hub ι) (x : ι → Series) (hy : VectorIn polys y) :
    DifferByMove (D.hubMove x 0).mat (D.hubMove x y).mat (hubCol y) :=
  ⟨_, by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem), separated_col y,
    .inr ⟨by rw [mat_hubMove, mat_hubMove, bordered_one, mul_one, ← mul_one_add, ← bordered_one, bordered_add]; simp,
      by simp [hubCol, ← bordered_one, bordered_add]⟩⟩

theorem move_left {i j : ι} {z : Series} (h : i ≠ j) (hz : z ∈ polys) (D : Hub ι) :
    DifferByMove D.mat (D.act (transvection i j z) 1).mat (onSatellites 1) :=
  ⟨_, by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem), (separated_single (a := z) h).bordered, .inl ⟨by
    simp [mat, act, bordered_mul, bordered_add, transvection, add_mul, add_mulVec, mulVec_neg, -neg_add_rev, neg_add],
      onSatellites_one⟩⟩

theorem move_right {i j : ι} {z : Series} (h : i ≠ j) (hz : z ∈ polys) (D : Hub ι) :
    DifferByMove D.mat (D.act 1 (transvection i j z)).mat (onSatellites (transvection i j z)) :=
  ⟨_, by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem), (separated_single (a := z) h).bordered, .inr ⟨by
    simp [mat, act, bordered_mul, bordered_add, transvection, mul_add, vecMul_add, neg_vecMul, -neg_add_rev, neg_add],
    by simp [onSatellites, transvection, ← bordered_one, bordered_add]⟩⟩
end Hub
variable {D : Hub ι} {m m' : Matrix τ (Option ι) Series}

theorem SameModRows.act {P : SeriesMatrix ι} (h : SameModRows (D.mat) (m) (m')) (hP : Word polys P) (Q : SeriesMatrix ι) :
    SameModRows ((D.act P Q).mat) (m * onSatellites Q) (m' * onSatellites Q) := D.mat_act P Q ▸ h.words hP.onSatellites _

theorem SameModRows.hubMove {x : ι → Series} (h : SameModRows (D.mat) (m) (m')) (hx : VectorIn polys x) (y : ι → Series) :
    SameModRows ((D.hubMove x y).mat) (m * hubCol y) (m' * hubCol y) := D.mat_hubMove x y ▸ h.words (word_row hx) _

theorem mul_hubCol_mul_onSatellites {Q : SeriesMatrix ι} (hQ : Word polys Q) (m : Matrix τ (Option ι) Series)
    (y : ι → Series) : m * hubCol y * onSatellites Q = m * onSatellites Q * hubCol (Q⁻¹ *ᵥ y) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, onSatellites_mul_hubCol, mulVec_mulVec, hQ.mul_inv, one_mulVec]
end
end SC16

-- NegativeCoefficients/Hubs/RichHubs
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section

structure Edges (x : Series) : Prop where
  mem : x ∈ polys
  nonneg : 0 ≤ x
  const : constantCoeff x = 0
section
variable {x y : Series}

theorem Edges.zero : Edges 0 := ⟨zero_mem _, le_rfl, map_zero _⟩

theorem Edges.add (h : Edges x) (h' : Edges y) : Edges (x + y) :=
  ⟨add_mem h.mem h'.mem, add_nonneg h.nonneg h'.nonneg, by simp [h.const, h'.const]⟩

theorem Edges.mul_right (h : Edges x) (hy : y ∈ polys) (h0 : 0 ≤ y) : Edges (x * y) :=
  ⟨mul_mem h.mem hy, mul_nonneg h.nonneg h0, by simp [h.const]⟩

theorem Edges.mul_left (h : Edges x) (hy : y ∈ polys) (h0 : 0 ≤ y) : Edges (y * x) := mul_comm x y ▸ h.mul_right hy h0

theorem Edges.mul (h : Edges x) (h' : Edges y) : Edges (x * y) := h.mul_right h'.mem h'.nonneg

theorem Edges.ite {p : Prop} [Decidable p] (h : Edges x) (h' : Edges y) : Edges (if p then x else y) := by
  split_ifs <;> assumption

theorem edges_X_pow {n : ℕ} (h : 1 ≤ n) : Edges (X ^ n) := ⟨by (focus repeat' with_reducible first | assumption | apply X_mem_polys | apply pow_mem | apply Subring.add_mem | apply Subring.sub_mem | apply Subring.mul_mem | apply Subring.one_mem | apply Subring.zero_mem), X_pow_nonneg n, const_of_dvd dvd_rfl h⟩

theorem edges_sum {α : Type} {s : Finset α} {f : α → Series} (h : ∀ i, Edges (f i)) : Edges (∑ i ∈ s, f i) :=
  sum_induction _ Edges (fun _ _ => Edges.add) .zero fun i _ => h i
end
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι} {D : Hub ι}

theorem Plain.edges (h : Plain N) (i j : ι) : Edges ((1 - N) i j) :=
  ⟨MatrixIn.one.sub h.polys i j, h.nonneg i j, h.const i j⟩

theorem plain_of_edges (h : ∀ i j, Edges ((1 - N) i j)) : Plain N :=
  ⟨sub_sub_cancel 1 N ▸ MatrixIn.one.sub fun i j => (h i j).mem, fun i j => (h i j).nonneg, fun i j => (h i j).const⟩

structure PlainHub (D : Hub ι) : Prop where
  h : Edges D.h
  a : ∀ j, Edges (D.a j)
  b : ∀ i, Edges (D.b i)
  W : Plain D.W

structure RichHub (D : Hub ι) : Prop extends PlainHub D where
  grows : ∀ i j, Grows (D.W⁻¹ i j)
  a_ne : D.a ≠ 0
  b_ne : D.b ≠ 0

theorem Hub.flip_row (D : Hub ι) : D.flip.a ᵥ* D.flip.W⁻¹ = D.W⁻¹ *ᵥ D.b := by
  rw [← vecMul_transpose, transpose_nonsing_inv]; rfl

theorem Hub.firstReturns_eq (D : Hub ι) : D.firstReturns = D.h + D.a ⬝ᵥ (D.W⁻¹ *ᵥ D.b) := by rw [dotProduct_mulVec]; rfl
namespace PlainHub
variable (h : PlainHub D)
include h

theorem plain : Plain D.mat :=
  plain_of_edges (D.one_sub_mat ▸ (forall_bordered Edges).2 ⟨h.h, h.a, h.b, h.W.edges⟩)

theorem presentation : Presentation D.mat := h.plain.presentation

theorem isPolynomial : D.IsPolynomial := ⟨h.h.mem, fun j => (h.a j).mem, fun i => (h.b i).mem, h.W.polys⟩

theorem flip : PlainHub D.flip := ⟨h.h, h.b, h.a, h.W.transpose⟩

theorem a_nonneg : 0 ≤ D.a := fun j => (h.a j).nonneg

theorem b_nonneg : 0 ≤ D.b := fun j => (h.b j).nonneg

theorem row_nonneg : 0 ≤ D.a ᵥ* D.W⁻¹ := h.W.inv_nonneg.vecMul h.a_nonneg

theorem col_nonneg : 0 ≤ D.W⁻¹ *ᵥ D.b := h.W.inv_nonneg.mulVec h.b_nonneg

theorem firstReturns_nonneg : 0 ≤ D.firstReturns :=
  add_nonneg h.h.nonneg (dotProduct_nonneg_of_nonneg h.row_nonneg h.b_nonneg)

theorem le_firstReturns (j : ι) : D.a j * (D.W⁻¹ *ᵥ D.b) j ≤ D.firstReturns :=
  D.firstReturns_eq ▸ (le_dot h.a_nonneg h.col_nonneg j).trans (le_add_of_nonneg_left h.h.nonneg)

theorem firstReturns_const : constantCoeff D.firstReturns = 0 := by
  simp [Hub.firstReturns, dotProduct, h.h.const, fun i => (h.b i).const]

theorem inv : D.mat⁻¹ = bordered (geomSeries D.firstReturns) (geomSeries D.firstReturns • (D.a ᵥ* D.W⁻¹))
    (geomSeries D.firstReturns • (D.W⁻¹ *ᵥ D.b))
    (D.W⁻¹ + geomSeries D.firstReturns • vecMulVec (D.W⁻¹ *ᵥ D.b) (D.a ᵥ* D.W⁻¹)) := by
  have e := mul_geomSeries h.firstReturns_const
  generalize geomSeries D.firstReturns = s at e ⊢
  rw [D.firstReturns_eq] at e
  refine inv_eq_right_inv ?_
  rw [Hub.mat, bordered_mul, ← bordered_one]
  apply bordered_congr
  · simp only [neg_dotProduct, dotProduct_smul, smul_eq_mul]; linear_combination e
  · funext j
    simp only [neg_vecMul, vecMul_add, vecMul_smul, vecMul_vecMulVec, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, Pi.zero_apply, neg_dotProduct]
    linear_combination (D.a ᵥ* D.W⁻¹) j * e
  · simp [mulVec_smul, h.W.acyclic.mul_inv]
  · simp [mul_add, mul_vecMulVec, h.W.acyclic.mul_inv]
end PlainHub
namespace RichHub
variable (h : RichHub D)
include h

theorem flip : RichHub D.flip := ⟨h.toPlainHub.flip, (Rich.transpose ⟨h.W, h.grows⟩).grows, h.b_ne, h.a_ne⟩

theorem row (j : ι) : Grows ((D.a ᵥ* D.W⁻¹) j) :=
  grows_dot h.a_nonneg h.a_ne (fun i => h.W.inv_nonneg i j) fun i => h.grows i j

theorem col (i : ι) : Grows ((D.W⁻¹ *ᵥ D.b) i) := D.flip_row ▸ h.flip.row i

theorem firstReturns : Grows D.firstReturns :=
  D.firstReturns_eq ▸ (grows_dot h.a_nonneg h.a_ne h.col_nonneg h.col).mono (le_add_of_nonneg_left h.h.nonneg)

theorem rich : Rich D.mat := by
  have h1 := one_le_geomSeries h.firstReturns_nonneg
  refine ⟨h.plain, ?_⟩
  rw [h.inv, forall_bordered Grows]
  exact ⟨h.firstReturns.mono (le_geomSeries h.firstReturns_nonneg h.firstReturns_const),
    fun j => (h.row j).mono (le_mul_of_one_le_left (h.row_nonneg j) h1),
    fun j => (h.col j).mono (le_mul_of_one_le_left (h.col_nonneg j) h1), fun i j => (h.grows i j).mono
      (le_add_of_nonneg_right (mul_nonneg (geomSeries_nonneg h.firstReturns_nonneg)
        (mul_nonneg (h.col_nonneg i) (h.row_nonneg j))))⟩
end RichHub

def Hub.push (D : Hub ι) (K : ℕ) : Hub ι := D.hubMove (truncateVec K (D.a ᵥ* D.W⁻¹)) 0

theorem Hub.push_a (hW : Plain D.W) (K : ℕ) : (D.push K).a = front D.W K (D.a ᵥ* D.W⁻¹) := by
  simp [Hub.push, Hub.hubMove, front, sub_vecMul, hW.acyclic.inv_mul]

@[simp] theorem Hub.push_b (D : Hub ι) (K : ℕ) : (D.push K).b = D.b := by simp [Hub.push, Hub.hubMove]

theorem Hub.dvd_firstReturns_sub {z : Series} (h : ∀ j, z ∣ D.a j) : z ∣ D.firstReturns - D.h := by
  rw [D.firstReturns_eq, add_sub_cancel_left]; exact dvd_dot h _

theorem plainHub_push {K : ℕ} (hD : D.IsPolynomial) (hW : Plain D.W) (hb : ∀ i, Edges (D.b i)) (hK : 1 ≤ K)
    (h0 : constantCoeff D.h = 0) (hξ : 0 ≤ truncateVec K (D.a ᵥ* D.W⁻¹)) (hf : ∀ k < K, 0 ≤ coeff k D.firstReturns)
    (ha : ∀ j k, K ≤ k → 0 ≤ coeff k (D.a j)) (hh : ∀ k, K ≤ k → 0 ≤ coeff k D.h) : PlainHub (D.push K) := by
  have hp : (D.push K).IsPolynomial := hD.hubMove (truncateVec_polys _ _) .zero
  have hd : ∀ j, X ^ K ∣ (D.push K).a j := by rw [Hub.push_a hW]; exact dvd_front _ _ _
  have he : (D.push K).h = D.h + truncateVec K (D.a ᵥ* D.W⁻¹) ⬝ᵥ D.b := by simp [Hub.push, Hub.hubMove]
  have hx : Edges (truncateVec K (D.a ᵥ* D.W⁻¹) ⬝ᵥ D.b) :=
    edges_sum fun i => (hb i).mul_left (truncate_mem_polys _ _) (hξ i)
  refine ⟨⟨hp.h, nonneg_iff_coeff.2 fun k => ?_, by rw [he, map_add, h0, hx.const, add_zero]⟩,
    fun j => ⟨hp.a j, ?_, const_of_dvd (hd j) hK⟩, by simpa using hb, hW⟩
  · by_cases hk : k < K
    · rw [← coeff_congr (Hub.dvd_firstReturns_sub hd) hk, Hub.push,
        Hub.firstReturns_hubMove hW.acyclic.unit]; exact hf k hk
    · rw [he, map_add]; exact add_nonneg (hh k (by omega)) (coeff_nonneg hx.nonneg k)
  · rw [Hub.push_a hW]
    exact front_nonneg hW.nonneg hξ (by simpa [hW.acyclic.inv_mul] using ha) j

theorem PlainHub.push (h : PlainHub D) {K : ℕ} (hK : 1 ≤ K) : PlainHub (D.push K) :=
  plainHub_push h.isPolynomial h.W h.b hK h.h.const (fun j => truncate_nonneg (h.row_nonneg j) K)
    (fun k _ => coeff_nonneg h.firstReturns_nonneg k)
    (fun j k _ => coeff_nonneg (h.a j).nonneg k) fun k _ => coeff_nonneg h.h.nonneg k
end
end SC16

-- NegativeCoefficients/Doubling
namespace SC16.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι : Type} [Fintype ι] [DecidableEq ι]
variable {N N' Y Y' Z Z' Q : SeriesMatrix ι} {m m' : Matrix τ ι Series}

def doubling (N Y Z : SeriesMatrix ι) : SeriesMatrix (ι ⊕ ι) := fromBlocks (1 - Z) (-1) (N - (1 - Y) * (1 - Z)) (1 - Y)

structure Suitable (N Y Z : SeriesMatrix ι) : Prop where
  mem : MatrixIn polys N
  acyclic : Acyclic N
  y : ∀ i j, Edges (Y i j)
  z : ∀ i j, Edges (Z i j)
  nonneg : EntriesNonneg ((1 - Y) * (1 - Z) - N)

theorem Suitable.y_polys (h : Suitable N Y Z) : MatrixIn polys Y := fun i j => (h.y i j).mem

theorem Suitable.z_polys (h : Suitable N Y Z) : MatrixIn polys Z := fun i j => (h.z i j).mem

theorem Suitable.presentation (h : Suitable N Y Z) : Presentation (doubling N Y Z) := by
  have := h.y_polys; have := h.z_polys; have := h.mem
  obtain ⟨ht, hd⟩ := h.acyclic
  have e : 1 - doubling N Y Z = fromBlocks Z 1 ((1 - Y) * (1 - Z) - N) Y := by simp [doubling, one_sub_blocks]
  refine ⟨by unfold doubling; (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks),
    e ▸ entriesNonneg_blocks.2 ⟨fun i j => (h.z i j).nonneg, .one, h.nonneg, fun i j => (h.y i j).nonneg⟩,
    Sum.elim (fun i => 2 * ht i + 1) (fun i => 2 * ht i), ?_⟩
  rw [e, show (1 - Y) * (1 - Z) - N = 1 - N + (Y * Z - Y - Z) by noncomm_ring]
  refine descends_blocks.2 ⟨fun i j _ => (h.z i j).const, fun i j hij => ?_,
    Descends.add (fun i j hij => hd i j (by simp at hij; omega)) fun i j _ => ?_, fun i j _ => (h.y i j).const⟩
  · rw [one_apply_ne (by rintro rfl; simp at hij), map_zero]
  · simp [Matrix.mul_apply, fun i j => (h.y i j).const, (h.z i j).const]

theorem Suitable.change_y (h : Suitable N Y Z) (h' : Suitable N Y' Z) (m : Matrix τ ι Series) :
    Chain (doubling N Y Z) (fromCols m 0) (doubling N Y' Z) (fromCols m 0) :=
  chain_row _ h.presentation h'.presentation (.blocks .zero .zero (h'.y_polys.sub h.y_polys) .zero) (separated_lower _)
    (by (simp only [doubling, fromBlocks_multiply, fromBlocks_add, fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring))

theorem Suitable.change_z (h : Suitable N Y Z) (h' : Suitable N Y Z') (m : Matrix τ ι Series) :
    Chain (doubling N Y Z) (fromCols m 0) (doubling N Y Z') (fromCols m 0) :=
  chain_col _ h.presentation h'.presentation (.blocks .zero .zero (h'.z_polys.sub h.z_polys) .zero) (separated_lower _)
    (by (simp only [doubling, fromBlocks_multiply, fromBlocks_add, fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring))
    (by simp [fromCols_mul_fromBlocks, fromCols_add])

theorem Suitable.change_mark (h : Suitable N Y Z) (c : SameModRows (N) (m) (m')) :
    Chain (doubling N Y Z) (fromCols m 0) (doubling N Y Z) (fromCols m' 0) := by
  obtain ⟨w, hw, rfl⟩ := c
  refine .congr h.presentation ⟨fromCols (w * (1 - Y)) w, ?_, ?_⟩
  · rintro s (i | i); exacts [hw.mul (MatrixIn.one.sub h.y_polys) s i, hw s i]
  · simp only [doubling, fromCols_mul_fromBlocks, fromCols_add, Matrix.mul_assoc, ← Matrix.mul_add]; simp

theorem Suitable.move (h : Suitable N Y Z) (h' : Suitable N' Y Z) (hl : DifferByMove N N' Q) (m : Matrix τ ι Series) :
    Chain (doubling N Y Z) (fromCols m 0) (doubling N' Y Z) (fromCols (m * Q) 0) := by
  have := h.y_polys; have := h.z_polys
  obtain ⟨x, hx, ⟨s, hs⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hl
  · rw [Matrix.mul_one]
    refine chain_row (fromBlocks 0 0 (x * (1 - Y)) x) h.presentation h'.presentation (by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks))
      ⟨Sum.elim (fun _ => False) s, ?_⟩ (by (simp only [doubling, fromBlocks_multiply, fromBlocks_add, fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring))
    rintro (i | i) (j | j) hij
    · exact absurd rfl hij
    · exact absurd rfl hij
    · obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hij
      exact ⟨(hs i k (left_ne_zero_of_mul hk)).1, id⟩
    · exact hs i j hij
  · refine chain_col (fromBlocks x 0 ((1 - Z) * x) 0) h.presentation h'.presentation (by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks))
      ⟨Sum.elim s fun _ => True, ?_⟩ (by (simp only [doubling, fromBlocks_multiply, fromBlocks_add, fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring))
      (by simp [fromCols_mul_fromBlocks, fromCols_add, Matrix.mul_add])
    rintro (i | i) (j | j) hij
    · exact hs i j hij
    · exact absurd rfl hij
    · obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hij
      exact ⟨trivial, (hs k j (right_ne_zero_of_mul hk)).2⟩
    · exact absurd rfl hij

theorem Suitable.chain_to_presentation (h : Suitable N Y Z) (h' : Suitable N 0 Z) (hN : Presentation N)
    (m : Matrix τ ι Series) : Chain (doubling N Y Z) (fromCols m 0) N m := by
  have h0 : Suitable N 0 0 := ⟨h.mem, h.acyclic, h'.y, h'.y, by simpa using hN.nonneg⟩
  have e : doubling N 0 0 = fromBlocks 1 (-1) (N - 1) 1 := by simp [doubling]
  refine ((h.change_y h' m).trans (h'.change_z h0 m)).trans ?_
  have z := h0.presentation
  rw [e] at z ⊢
  have c := (z.schur m).2
  rwa [show 1 - -1 * (N - 1) = N by noncomm_ring] at c

theorem Suitable.plain (h : Suitable N Y Z) (h0 : ∀ i j, constantCoeff ((1 - N) i j) = 0) (m : Matrix τ ι Series) :
    Plain (doubling N Y Z * fromBlocks 1 1 0 1) ∧
    Chain (doubling N Y Z) (fromCols m 0) (doubling N Y Z * fromBlocks 1 1 0 1) (fromCols m m) := by
  have := h.y_polys; have := h.z_polys; have := h.mem
  have polynomial : MatrixIn polys ((1 - Y) * (1 - Z) - N) := by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks)
  have hT (i j : ι) : Edges (((1 - Y) * (1 - Z) - N) i j) := ⟨polynomial i j, h.nonneg i j, by
    rw [show (1 - Y) * (1 - Z) - N = 1 - N + (Y * Z - Y - Z) by noncomm_ring, Matrix.add_apply, map_add, h0]
    simp [Matrix.mul_apply, fun i j => (h.y i j).const, (h.z i j).const]⟩
  have plain : Plain (doubling N Y Z * fromBlocks 1 1 0 1) := plain_of_edges (by
    rw [show 1 - doubling N Y Z * fromBlocks 1 1 0 1 =
      fromBlocks Z Z ((1 - Y) * (1 - Z) - N) ((1 - Y) * (1 - Z) - N + Y) by
      rw [doubling, fromBlocks_multiply, one_sub_blocks]; (simp only [doubling, fromBlocks_multiply, fromBlocks_add, fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring)]
    rintro (i | i) (j | j); exacts [h.z i j, h.z i j, hT i j, (hT i j).add (h.y i j)])
  exact ⟨plain, chain_col _ h.presentation plain.presentation (by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks)) (separated_upper (1 : SeriesMatrix ι))
    (by (simp only [doubling, fromBlocks_multiply, fromBlocks_add, fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring))
    (by simp [fromCols_mul_fromBlocks, fromCols_add])⟩

theorem doubling_mul (P : SeriesMatrix ι) :
    doubling (P * N) Y Z = (1 + fromBlocks 0 0 ((P - 1) * (1 - Y)) 0) * pad .inr P * doubling N Y Z := by
  rw [pad_inr, ← fromBlocks_one]; (simp only [doubling, fromBlocks_multiply, fromBlocks_add, fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring)
end
end SC16.Signed

-- NegativeCoefficients/Room
namespace SC16.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {f g : Series} {a k : ℕ}

theorem mul_geomSeries_le (hg : Edges g) : g * geomSeries g ≤ geomSeries g :=
  (le_add_of_nonneg_left zero_le_one).trans (geomSeries_eq hg.const).ge

theorem one_le_coeff_geomSeries (hg : Edges g) (ha : 1 ≤ a) (loops : ∀ k, a ≤ k → k < 2 * a → 1 ≤ coeff k g)
    (hk : a ≤ k) : 1 ≤ coeff k (geomSeries g) := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  by_cases short : k < 2 * a
  · exact (loops k hk short).trans (le_geomSeries hg.nonneg hg.const k)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc 1 ≤ coeff a g * coeff j (geomSeries g) :=
      one_le_mul_of_one_le_of_one_le (loops a le_rfl (by omega)) (ih j (by omega) (by omega))
    _ ≤ coeff (a + j) (g * geomSeries g) := le_coeff_mul hg.nonneg (geomSeries_nonneg hg.nonneg) a j
    _ ≤ coeff (a + j) (geomSeries g) := mul_geomSeries_le hg _
variable [Radius]

theorem weight_geomSeries (hg : Edges g) (paths : ∀ k, a ≤ k → 1 ≤ coeff k (geomSeries g)) {K : ℕ}
    (heavy : 1 ≤ ∑ i ∈ range K, ‖coeff i g‖ * r ^ i) (hk : a ≤ k) :
    r ^ (a + K) ≤ ((coeff k (geomSeries g) : ℤ) : ℝ) * r ^ k := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  by_cases short : k ≤ a + K
  · exact (r_pow_anti short).trans (le_mul_of_one_le_left (r_pow_pos k).le (by exact_mod_cast paths k hk))
  have first_loop : ∑ i ∈ range K, coeff i g * coeff (k - i) (geomSeries g) ≤ coeff k (geomSeries g) := by
    refine le_trans ?_ (mul_geomSeries_le hg k)
    rw [coeff_mul_range]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
      mul_nonneg (coeff_nonneg hg.nonneg _) (coeff_nonneg (geomSeries_nonneg hg.nonneg) _)
  calc r ^ (a + K) ≤ (∑ i ∈ range K, ‖coeff i g‖ * r ^ i) * r ^ (a + K) := le_mul_of_one_le_left (r_pow_pos _).le heavy
    _ ≤ ((∑ i ∈ range K, coeff i g * coeff (k - i) (geomSeries g) : ℤ) : ℝ) * r ^ k := by
      rw [Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | pos
      · simp [hg.const]
      refine (mul_le_mul_of_nonneg_left (ih (k - i) (by omega) (by omega)) (term_nonneg _ _)).trans_eq ?_
      rw [norm_coeff hg.nonneg, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (by omega), Int.cast_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Int.cast_le.2 first_loop) (r_pow_pos k).le

theorem le_of_positivePartLE {s x : Series} {n : ℕ} (hs : 0 ≤ s)
    (large : ∀ k, a ≤ k → r ^ a ≤ ((coeff k s : ℤ) : ℝ) * r ^ k) (small : PositivePartLE x (r ^ a * r ^ n)) :
    x ≤ X ^ n * s := fun k => by
  rcases le_or_gt (coeff k x) 0 with nonpos | pos
  · exact nonpos.trans (coeff_nonneg (mul_nonneg (X_pow_nonneg n) hs) k)
  have long : a + n ≤ k := le_of_r_pow_le <| by
    rw [pow_add]; exact (le_mul_of_one_le_left (r_pow_pos k).le (by exact_mod_cast pos)).trans (small k)
  have weights := (small k).trans (mul_le_mul_of_nonneg_right (large (k - n) (by omega)) (r_pow_pos n).le)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)] at weights
  rw [coeff_X_pow_mul', if_pos (by omega)]
  exact_mod_cast le_of_mul_le_mul_right weights (r_pow_pos k)

structure Room (f : Series) where
  g : Series
  γ : ℝ
  p : ℕ
  edges : Edges g
  pos : 0 < γ
  lt_one : γ < 1
  p_pos : 1 ≤ p
  const : constantCoeff f = 0
  le : g + 2 * X ^ p ≤ f
  absorbs : ∀ x n, PositivePartLE x (γ * r ^ n) → x ≤ X ^ n * geomSeries g

theorem exists_room (hf : 0 ≤ f) (h0 : constantCoeff f = 0) (hg : Grows f) (hb : ¬ NormLE f 1) : Nonempty (Room f) := by
  obtain ⟨a, two⟩ := eventually_atTop.1 (hg.eventually_ge_atTop 2)
  have a_pos : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simpa [h0] using two 0 le_rfl)
  obtain ⟨K, heavy⟩ := not_forall.1 hb
  let p := 2 * a + K
  have edges : Edges (truncate p f) := ⟨truncate_mem_polys _ _, truncate_nonneg hf _, const_truncate _ h0⟩
  have paths (k) : a ≤ k → 1 ≤ coeff k (geomSeries (truncate p f)) :=
    one_le_coeff_geomSeries edges a_pos fun k hk _ => by
      rw [coeff_truncate, if_pos (by omega)]; exact one_le_two.trans (two k hk)
  have heavy : 1 ≤ ∑ i ∈ range K, ‖coeff i (truncate p f)‖ * r ^ i := (not_le.1 heavy).le.trans_eq <|
    sum_congr rfl fun i hi => by rw [coeff_truncate, if_pos (by have := Finset.mem_range.1 hi; omega)]
  have spare : truncate p f + 2 * X ^ p ≤ f := fun k => by
    have := two k; have := coeff_nonneg hf k
    simp only [two_mul, map_add, coeff_truncate, coeff_X_pow]
    split_ifs <;> omega
  exact ⟨{
    g := truncate p f, γ := r ^ (a + K), p, edges, pos := r_pow_pos _, p_pos := by omega, const := h0, le := spare
    lt_one := pow_lt_one₀ Radius.pos.le Radius.lt_one (by omega)
    absorbs := fun _ _ => le_of_positivePartLE (geomSeries_nonneg edges.nonneg) fun _ _ =>
      weight_geomSeries edges paths heavy (by omega) }⟩
namespace Room
variable (P : Room f)

def geomSum (n : ℕ) : Series := ∑ i ∈ range n, P.g ^ i

theorem geomSum_nonneg (n : ℕ) : 0 ≤ P.geomSum n := sum_nonneg fun i _ => pow_nonneg P.edges.nonneg i

theorem absorbs_geomSum {x : Series} {m : ℕ} (hx : x ∈ polys) (h : PositivePartLE x (P.γ * r ^ m)) :
    ∀ᶠ n in atTop, x ≤ X ^ m * P.geomSum n := by
  filter_upwards [truncate_eq_self hx] with n hn k
  by_cases hk : k < n
  · rw [← coeff_congr (x := X ^ m * geomSeries P.g) (y := X ^ m * P.geomSum n)
      (by rw [← mul_sub]; exact (dvd_geomSeries_sub P.edges.const n).mul_left _) hk]
    exact P.absorbs x m h k
  · rw [← hn, coeff_truncate, if_neg hk]; exact coeff_nonneg (mul_nonneg (X_pow_nonneg m) (P.geomSum_nonneg n)) k

def Z (m : ι → ℕ) : SeriesMatrix (Option ι) := bordered (P.g + X ^ P.p) (fun j => X ^ m j) 0 0

def Y (m : ι → ℕ) (n : ℕ) : SeriesMatrix (Option ι) :=
  bordered (X ^ P.p * P.geomSum n) 0 (fun i => X ^ m i * P.geomSum n) 0

theorem Y_zero (m : ι → ℕ) : P.Y m 0 = 0 := Matrix.ext (by rintro (_ | i) (_ | j) <;> simp [Y, geomSum])

theorem suitable {D : Hub ι} {m m' : ι → ℕ} {n : ℕ} (hD : D.IsPolynomial) (hA : Acyclic D.mat)
    (hm : ∀ j, 1 ≤ m j) (hm' : ∀ j, 1 ≤ m' j)
    (loops : P.g + 2 * X ^ P.p - D.h ≤ X ^ (P.p + P.p) * P.geomSum n)
    (exits : ∀ j, X ^ m j - D.a j ≤ X ^ (P.p + m j) * P.geomSum n)
    (entrances : ∀ i, X ^ m' i - D.b i ≤ X ^ (P.p + m' i) * P.geomSum n)
    (satellites : ∀ i j, (D.W - 1) i j ≤ X ^ (m' i + m j) * P.geomSum n) :
    Suitable D.mat (P.Y m' n) (P.Z m) := by
  have entrance {k : ℕ} (hk : 1 ≤ k) : Edges (X ^ k * P.geomSum n) :=
    (edges_X_pow hk).mul_right (sum_mem fun i _ => pow_mem P.edges.mem i) (P.geomSum_nonneg n)
  have y : ∀ i j, Edges (P.Y m' n i j) := (forall_bordered Edges).2
    ⟨entrance P.p_pos, fun _ => .zero, fun i => entrance (hm' i), fun _ _ => .zero⟩
  have z : ∀ i j, Edges (P.Z m i j) := (forall_bordered Edges).2
    ⟨P.edges.add (edges_X_pow P.p_pos), fun j => edges_X_pow (hm j), fun _ => .zero, fun _ _ => .zero⟩
  refine ⟨hD.mat, hA, y, z, ?_⟩
  have e : P.geomSum n * (1 - P.g) = 1 - P.g ^ n := geom_sum_mul_neg _ _
  have long (k) := mul_nonneg (X_pow_nonneg k) (pow_nonneg P.edges.nonneg n)
  simp only [Y, Z, Hub.mat, ← bordered_one, bordered_sub, bordered_mul]
  refine (forall_bordered (0 ≤ ·)).2
    ⟨(add_nonneg (sub_nonneg.2 loops) (long P.p)).trans_eq ?_, fun j => (sub_nonneg.2 (exits j)).trans_eq ?_,
      fun i => (add_nonneg (sub_nonneg.2 (entrances i)) (long (m' i))).trans_eq ?_,
      fun i j => (sub_nonneg.2 (satellites i j)).trans_eq ?_⟩
  · simp; linear_combination X ^ P.p * e
  · simp; ring
  · simp; linear_combination X ^ m' i * e
  · simp [vecMulVec_apply]; ring
end Room
end
end SC16.Signed

-- NegativeCoefficients/Class/WellDefined
namespace SC16.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {f : Series} {τ ι : Type} [Fintype ι] [DecidableEq ι] (P : Room f)

def Room.δ : ℝ := P.γ * r ^ (P.p + P.p)

def Room.c : ℝ := P.δ / 16 * (P.γ * r)

theorem Room.bound_pos (n : ℕ) : 0 < P.γ * r ^ n := mul_pos P.pos (r_pow_pos n)

theorem Room.δ_pos : 0 < P.δ := P.bound_pos _

theorem Room.δ_lt : P.δ < 1 := (mul_le_of_le_one_right P.pos.le (r_pow_le_one _)).trans_lt P.lt_one

theorem Room.c_pos : 0 < P.c := mul_pos (by linarith [P.δ_pos]) (mul_pos P.pos Radius.pos)

structure Side (w : ι → ℝ) (m : ι → ℕ) (a : ι → Series) : Prop where
  normLE : ∀ j, NormLE (a j) (w j)
  le : ∀ j, r ^ m j ≤ w j
  positivePart : ∀ j, PositivePartLE (X ^ m j - a j) (P.γ * r ^ (P.p + m j))

structure Placed (d : ℝ) (w : ι → ℝ) (m' m : ι → ℕ) (D : Hub ι) : Prop where
  mem : D.IsPolynomial
  acyclic : Acyclic D.W
  firstReturns : D.firstReturns = f
  small : ∃ B, 1 ≤ B ∧ B * ∑ j, w j ≤ d ∧ ∀ i j, NormLE (D.W⁻¹ i j) B
  a : Side P w m D.a
  b : Side P w m' D.b
  fits : ∀ i j, PositivePartLE ((D.W - 1) i j) (P.γ * r ^ (m' i + m j))

def doublingClass (m' m : ι → ℕ) (D : Hub ι) (mark : Matrix τ (Option ι) Series) : Set (Marked τ) :=
  {T | ∀ᶠ n in atTop, T ∈ chainClass (doubling D.mat (P.Y m' n) (P.Z m)) (fromCols mark 0)}

def signedClass (D : Hub ι) (mark : Matrix τ (Option ι) Series) : Set (Marked τ) :=
  {T | ∃ x y w m, VectorIn polys x ∧ VectorIn polys y ∧ Placed P (P.δ / 4) w m m (D.hubMove x y) ∧
    T ∈ doublingClass P m m (D.hubMove x y) (mark * hubCol y)}
variable {P} {D E : Hub ι} {w w' : ι → ℝ} {m m' n : ι → ℕ} {a x y : ι → Series}
    {mark mark' : Matrix τ (Option ι) Series}

theorem doublingClass_congr {n' : ι → ℕ} (h : ∀ᶠ k in atTop,
    Chain (doubling D.mat (P.Y m' k) (P.Z m)) (fromCols mark 0)
      (doubling E.mat (P.Y n' k) (P.Z n)) (fromCols mark' 0)) :
    doublingClass P m' m D mark = doublingClass P n' n E mark' :=
  Set.ext fun _ => eventually_congr (h.mono fun _ c => by rw [c.class_eq])

theorem Side.pos (h : Side P w m a) (j : ι) : 0 < w j := (r_pow_pos _).trans_le (h.le j)

theorem Side.mono (h : Side P w m a) (hw : ∀ j, w j ≤ w' j) : Side P w' m a :=
  ⟨fun j => (h.normLE j).mono (hw j), fun j => (h.le j).trans (hw j), h.positivePart⟩

theorem Placed.full (h : Placed P (P.δ / 4) w m' m D) : Placed P P.δ w m' m D :=
  { h with small := h.small.imp fun _ h => ⟨h.1, by linarith [h.2.1, P.δ_pos], h.2.2⟩ }

theorem Placed.sum_lt_one (h : Placed P P.δ w m' m D) : ∑ j, w j < 1 :=
  let ⟨_, one_le, light, _⟩ := h.small
  ((le_mul_of_one_le_left (sum_nonneg fun j _ => (h.a.pos j).le) one_le).trans light).trans_lt P.δ_lt

theorem Placed.weight_lt_one (h : Placed P P.δ w m' m D) (j : ι) : w j < 1 :=
  (single_le_sum (fun j _ => (h.a.pos j).le) (mem_univ j)).trans_lt h.sum_lt_one

theorem Side.length_pos (h : Side P w m a) (light : ∀ j, w j < 1) (j : ι) : 1 ≤ m j :=
  Nat.pos_of_ne_zero fun zero => (light j).not_ge (by simpa only [zero, pow_zero] using h.le j)

theorem Placed.excursions_small (h : Placed P P.δ w m' m D) : NormLE (f - D.h) P.δ := by
  obtain ⟨B, one_le, light, paths⟩ := h.small
  have nonneg : 0 ≤ ∑ j, w j := sum_nonneg fun j _ => (h.a.pos j).le
  have excursions : NormLE (D.a ⬝ᵥ (D.W⁻¹ *ᵥ D.b)) (∑ i, w i * ∑ j, B * w j) :=
    normLE_sum fun i _ => (h.a.normLE i).mul (normLE_sum fun j _ => (paths i j).mul (h.b.normLE j))
  refine excursions.cast (by linear_combination D.firstReturns_eq - h.firstReturns) ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact (mul_le_of_le_one_left (mul_nonneg (by linarith) nonneg) h.sum_lt_one.le).trans light

theorem Placed.const_at_hub (h : Placed P P.δ w m' m D) :
    ∀ i, constantCoeff ((1 - D.mat) none i) = 0 ∧ constantCoeff ((1 - D.mat) i none) = 0 := by
  rw [D.one_sub_mat]
  rintro (_ | i)
  · simpa [P.const] using h.excursions_small.const P.δ_lt
  · exact ⟨(h.a.normLE i).const (h.weight_lt_one i), (h.b.normLE i).const (h.weight_lt_one i)⟩

theorem Placed.acyclic_mat (h : Placed P P.δ w m' m D) : Acyclic D.mat := by
  obtain ⟨ht, hd⟩ := h.acyclic
  refine ⟨fun i => i.elim 0 ht, ?_⟩
  rintro (_ | i) j hij
  · exact (h.const_at_hub j).1
  · cases j; exacts [(h.const_at_hub _).2, by rw [D.one_sub_mat]; exact hd i _ hij]

theorem Placed.suitable (h : Placed P P.δ w m' m D) : ∀ᶠ n in atTop, Suitable D.mat (P.Y m' n) (P.Z m) := by
  obtain ⟨_, _, _, hW⟩ := h.mem
  have := P.edges.mem
  filter_upwards [
    P.absorbs_geomSum (by rw [two_mul]; (focus repeat' with_reducible first | assumption | (refine VectorIn.entry ?_ _; assumption) | apply X_mem_polys | apply pow_mem | apply Subring.add_mem | apply Subring.sub_mem | apply Subring.mul_mem | apply Subring.one_mem | apply Subring.zero_mem)) (h.excursions_small.positivePart.of_le (sub_le_sub_right P.le _)),
    eventually_all.2 fun j => P.absorbs_geomSum (by (focus repeat' with_reducible first | assumption | (refine VectorIn.entry ?_ _; assumption) | apply X_mem_polys | apply pow_mem | apply Subring.add_mem | apply Subring.sub_mem | apply Subring.mul_mem | apply Subring.one_mem | apply Subring.zero_mem)) (h.a.positivePart j),
    eventually_all.2 fun j => P.absorbs_geomSum (by (focus repeat' with_reducible first | assumption | (refine VectorIn.entry ?_ _; assumption) | apply X_mem_polys | apply pow_mem | apply Subring.add_mem | apply Subring.sub_mem | apply Subring.mul_mem | apply Subring.one_mem | apply Subring.zero_mem)) (h.b.positivePart j),
    eventually_all.2 fun i => eventually_all.2 fun j => P.absorbs_geomSum (hW.sub .one i j) (h.fits i j)]
    with n loops exits entrances satellites
  exact P.suitable h.mem h.acyclic_mat (h.a.length_pos h.weight_lt_one) (h.b.length_pos h.weight_lt_one)
    loops exits entrances satellites

theorem doublingClass_move {Q : SeriesMatrix (Option ι)} (h : Placed P P.δ w m' m D) (h' : Placed P P.δ w m' m E)
    (hl : DifferByMove D.mat E.mat Q) : doublingClass P m' m D mark = doublingClass P m' m E (mark * Q) :=
  doublingClass_congr ((h.suitable.and h'.suitable).mono fun _ h => h.1.move h.2 hl mark)

theorem doublingClass_hubMove (h : Placed P P.δ w m m D) (hn : ∀ j, n j ≤ m j) (hx : VectorIn polys x)
    (hy : VectorIn polys y) (hE : E = D.hubMove x y)
    (old : Side P w m E.a ∧ Side P w m E.b) (new : Side P w n E.a ∧ Side P w n E.b) :
    doublingClass P m m D mark = doublingClass P n n E (mark * hubCol y) := by
  subst hE
  have returns (y) := (Hub.firstReturns_hubMove h.acyclic.unit x y).trans h.firstReturns
  have fits (i j k) (hk : k ≤ m i + m j) := (h.fits i j).mono (mul_le_mul_of_nonneg_left (r_pow_anti hk) P.pos.le)
  have row : Placed P P.δ w m m (D.hubMove x 0) :=
    ⟨h.mem.hubMove hx .zero, h.acyclic, returns _, h.small, old.1, by simpa [Hub.hubMove] using h.b, h.fits⟩
  have col : Placed P P.δ w m m (D.hubMove x y) :=
    ⟨h.mem.hubMove hx hy, h.acyclic, returns _, h.small, old.1, old.2, h.fits⟩
  have entrances : Placed P P.δ w n m (D.hubMove x y) :=
    { col with b := new.2, fits := fun i j => fits i j _ (Nat.add_le_add_right (hn i) _) }
  have exits : Placed P P.δ w n n (D.hubMove x y) :=
    { entrances with a := new.1, fits := fun i j => fits i j _ (Nat.add_le_add (hn i) (hn j)) }
  rw [doublingClass_move h row (D.move_row hx), doublingClass_move row col (D.move_col x hy), Matrix.mul_one]
  refine doublingClass_congr ?_
  filter_upwards [col.suitable, entrances.suitable, exits.suitable] with k first second third
  exact (first.change_y second _).trans (second.change_z third _)

def VectorConverges (u : ℕ → ι → Series) (a : ι → Series) : Prop := ∀ j, Converges atTop (u · j) (a j)

theorem VectorConverges.vecMul {u : ℕ → ι → Series} {M : SeriesMatrix ι} (h : VectorConverges u a) (hM : MatrixIn 𝒪 M) :
    VectorConverges (u · ᵥ* M) (a ᵥ* M) :=
  fun j => converges_sum fun i _ => (h i).mul (converges_const (hM i j))

theorem VectorConverges.mulVec {u : ℕ → ι → Series} {M : SeriesMatrix ι} (h : VectorConverges u a) (hM : MatrixIn 𝒪 M) :
    VectorConverges (M *ᵥ u ·) (M *ᵥ a) := by
  simpa only [vecMul_transpose] using h.vecMul hM.transpose

theorem converges_truncateVec (h : VectorIn 𝒪 a) : VectorConverges (truncateVec · a) a :=
  fun j => converges_truncate (h j)

theorem VectorConverges.const_sub {u : ℕ → ι → Series} (h : VectorConverges u a) (hx : VectorIn 𝒪 x) :
    VectorConverges (x - u ·) (x - a) :=
  fun j => (converges_const (hx j)).sub (h j)

theorem hubMoves_approach {s t : ι → Series} (hD : D.IsPolynomial) (hA : Acyclic D.W) (hV : MatrixIn 𝒪 D.W⁻¹)
    (hs : VectorIn 𝒪 s) (ht : VectorIn 𝒪 t) :
    ∃ x y : ℕ → ι → Series, (∀ k, VectorIn polys (x k)) ∧ (∀ k, VectorIn polys (y k)) ∧
      VectorConverges (fun k => (D.hubMove (x k) (y k)).a) s ∧
      VectorConverges (fun k => (D.hubMove (x k) (y k)).b) t := by
  have h1 := ((converges_truncateVec ((hD.a.to𝒪.sub hs).vecMul hV)).vecMul hD.W.to𝒪).const_sub hD.a.to𝒪
  have h2 := ((converges_truncateVec (hV.mulVec (hD.b.to𝒪.sub ht))).mulVec hD.W.to𝒪).const_sub hD.b.to𝒪
  rw [vecMul_vecMul, hA.inv_mul, vecMul_one, sub_sub_cancel] at h1
  rw [mulVec_mulVec, hA.mul_inv, one_mulVec, sub_sub_cancel] at h2
  exact ⟨_, _, fun _ => truncateVec_polys _ _, fun _ => truncateVec_polys _ _, h1, h2⟩

theorem r_pow_le {z : Series} {k : ℕ} {v : ℝ} (h : X ^ k ≤ z) (hb : NormLE z v) : r ^ k ≤ v := by
  simpa using (hb.positivePart.of_le h) k

theorem VectorConverges.side (P : Room f) {u : ℕ → ι → Series} {v : ι → ℝ} (hu : VectorConverges u a)
    (h : ∀ j, X ^ m j ≤ a j ∧ NormLE (a j) (v j))
    (hv : ∀ j, v j < w j) : ∀ᶠ k in atTop, Side P w m (u k) := by
  filter_upwards [eventually_all.2 fun j => (hu j).normLE (h j).2 (hv j),
    eventually_all.2 fun j => (hu j).near _ (P.bound_pos (P.p + m j))] with k h1 h2
  exact ⟨h1, fun j => (r_pow_le (h j).1 (h j).2).trans (hv j).le,
    fun j => (h2 j).neg.positivePart.of_le (by rw [neg_sub]; exact sub_le_sub_right (h j).1 _)⟩

theorem Placed.small_together (h : Placed P (P.δ / 4) w m m D) (h' : Placed P (P.δ / 4) w' m' m' (D.hubMove x y)) :
    ∃ B, 1 ≤ B ∧ B * ∑ j, 2 * (w j + w' j) ≤ P.δ ∧ ∀ i j, NormLE (D.W⁻¹ i j) B := by
  obtain ⟨B, one_le, light, paths⟩ := h.small
  obtain ⟨B', one_le', light', paths'⟩ := h'.small
  have nonneg : 0 ≤ ∑ j, w j := sum_nonneg fun j _ => (h.a.pos j).le
  have nonneg' : 0 ≤ ∑ j, w' j := sum_nonneg fun j _ => (h'.a.pos j).le
  rw [← Finset.mul_sum, sum_add_distrib]
  rcases le_total B B' with le | le
  · exact ⟨B, one_le, by linarith [mul_le_mul_of_nonneg_right le nonneg'], paths⟩
  · exact ⟨B', one_le', by linarith [mul_le_mul_of_nonneg_right le nonneg], paths'⟩

theorem doublingClass_eq (h : Placed P (P.δ / 4) w m m D) (h' : Placed P (P.δ / 4) w' m' m' (D.hubMove x y))
    (hx : VectorIn polys x) (hy : VectorIn polys y) :
    doublingClass P m m D mark = doublingClass P m' m' (D.hubMove x y) (mark * hubCol y) := by
  have small := h.small_together h'
  have le (j) : w j ≤ 2 * (w j + w' j) := by linarith [h.a.pos j, h'.a.pos j]
  have le' (j) : w' j ≤ 2 * (w j + w' j) := by linarith [h.a.pos j, h'.a.pos j]
  have slack (j) : r ^ m j + r ^ m' j < 2 * (w j + w' j) := by linarith [h.a.pos j, h'.a.pos j, h.a.le j, h'.a.le j]
  have both (j) := (normLE_X_pow (R := ℤ) (m j)).add (normLE_X_pow (m' j))
  obtain ⟨u, v, hu, hv, exits, entrances⟩ := hubMoves_approach h.mem h.acyclic
    (let ⟨_, _, _, paths⟩ := small; fun i j => (paths i j).mem) (fun j => (both j).mem) fun j => (both j).mem
  have placed (n : ι → ℕ) (hn : ∀ j, n j = m j ∨ n j = m' j) :=
    have contains (j) : (X ^ n j : Series) ≤ X ^ m j + X ^ m' j := by rcases hn j with h | h <;> simp [h]
    (exits.side P (fun j => ⟨contains j, both j⟩) slack).and (entrances.side P (fun j => ⟨contains j, both j⟩) slack)
  obtain ⟨k, first, second, shorter⟩ := ((placed m fun _ => .inl rfl).and <| (placed m' fun _ => .inr rfl).and <|
    placed (fun j => min (m j) (m' j)) fun _ => min_choice _ _).exists
  rw [doublingClass_hubMove { h with small, a := h.a.mono le, b := h.b.mono le }
      (fun j => min_le_left (m j) (m' j)) (hu k) (hv k) rfl first shorter,
    doublingClass_hubMove (D := D.hubMove x y) { h' with small, a := h'.a.mono le', b := h'.b.mono le' }
      (fun j => min_le_right (m j) (m' j)) ((hu k).sub hx) ((hv k).sub hy) (by simp [Hub.hubMove_hubMove])
      second shorter,
    Matrix.mul_assoc, hubCol_mul, add_sub_cancel]

theorem Placed.class_eq (h : Placed P (P.δ / 4) w m m D) : signedClass P D mark = doublingClass P m m D mark :=
  Set.ext fun _ => ⟨fun ⟨_, _, _, _, hx, hy, h', hc⟩ => by rwa [doublingClass_eq h h' hx hy],
    fun hc => ⟨0, 0, w, m, .zero, .zero, by rw [Hub.hubMove_zero, hubCol_zero, Matrix.mul_one]; exact ⟨h, hc⟩⟩⟩

theorem class_hubMove (P : Room f) (D : Hub ι) (mark : Matrix τ (Option ι) Series) (hx : VectorIn polys x)
    (hy : VectorIn polys y) :
    signedClass P (D.hubMove x y) (mark * hubCol y) = signedClass P D mark := Set.ext fun _ =>
  ⟨fun ⟨_, _, w, m, hx', hy', h⟩ =>
    ⟨_, _, w, m, hx.add hx', hy.add hy', by rwa [← Hub.hubMove_hubMove, ← hubCol_mul, ← Matrix.mul_assoc]⟩,
    fun ⟨_, _, w, m, hx', hy', h⟩ => ⟨_, _, w, m, hx'.sub hx, hy'.sub hy,
      by simpa [Hub.hubMove_hubMove, Matrix.mul_assoc, hubCol_mul] using h⟩⟩

theorem class_hubMove_act {A B : SeriesMatrix ι} (hx : VectorIn polys x) (hy : VectorIn polys y) (hA : Word polys A)
    (hB : Word polys B) :
    signedClass P ((D.hubMove x y).act A B) (mark * hubCol y * onSatellites B) =
    signedClass P (D.act A B) (mark * onSatellites B) := by
  rw [Hub.act_hubMove _ _ _ hA hB, mul_hubCol_mul_onSatellites hB,
    class_hubMove P _ _ (hx.vecMul hA.inv.matrixIn) (hB.inv.matrixIn.mulVec hy)]

theorem class_congr (P : Room f) (c : SameModRows (D.mat) (mark) (mark')) : signedClass P D mark = signedClass P D mark' := by
  have same {x y w m} (hx : VectorIn polys x) (h : Placed P (P.δ / 4) w m m (D.hubMove x y)) :=
    doublingClass_congr (h.full.suitable.mono fun _ s => s.change_mark (c.hubMove hx y))
  exact Set.ext fun _ => ⟨fun ⟨x, y, w, m, hx, hy, h, hc⟩ => ⟨x, y, w, m, hx, hy, h, same hx h ▸ hc⟩,
    fun ⟨x, y, w, m, hx, hy, h, hc⟩ => ⟨x, y, w, m, hx, hy, h, same hx h ▸ hc⟩⟩
end
end SC16.Signed

-- NegativeCoefficients/SafeSteps
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Radius] {c : ℝ} {W W' W'' : SeriesMatrix ι} {z : Series} {i j : ι}

structure NearlyNonneg (B : ℝ) (ω : ι → ℝ) (W : SeriesMatrix ι) : Prop where
  acyclic : Acyclic W
  inv : ∀ i j, NormLE (W⁻¹ i j) B
  positivePart : ∀ i j, PositivePartLE ((W - 1) i j) (ω i * ω j)

def Safe (c : ℝ) (W W' : SeriesMatrix ι) (z : Series) : Prop :=
  ∃ (B : ℝ) (ω : ι → ℝ), 1 ≤ B ∧ (∀ i, 0 ≤ ω i) ∧ B ^ 2 * ∑ i, ω i < c ∧ NormLE z B ∧ NearlyNonneg B ω W ∧
    NearlyNonneg B ω W'

structure Frame (W : SeriesMatrix ι) : Prop where
  mem : MatrixIn 𝒪 W
  nonneg : EntriesNonneg (1 - W)
  acyclic : Acyclic W
  inv : MatrixIn 𝒪 W⁻¹

theorem MatrixIn.eventually_normLE (h : MatrixIn 𝒪 W) : ∀ᶠ B in atTop, ∀ i j, NormLE (W i j) B :=
  eventually_all.2 fun i => eventually_all.2 fun j => SC16.eventually_normLE (h i j)

theorem EntriesNonneg.positivePart (h : EntriesNonneg (1 - W)) (i j : ι) {a : ℝ} (ha : 0 ≤ a) :
    PositivePartLE ((W - 1) i j) a :=
  positivePart_of_nonpos (sub_nonpos.2 (sub_nonneg.1 (h i j))) ha

theorem Frame.safe (h : Frame W) (h' : Frame W') (hz : z ∈ 𝒪) (hc : 0 < c) : Safe c W W' z := by
  obtain ⟨B, one_le, letter, paths, paths'⟩ := ((eventually_ge_atTop 1).and <| (eventually_normLE hz).and <|
    h.inv.eventually_normLE.and h'.inv.eventually_normLE).exists
  exact ⟨B, 0, one_le, fun _ => le_rfl, by simpa using hc, letter,
    ⟨h.acyclic, paths, fun i j => h.nonneg.positivePart i j (by simp)⟩,
    ⟨h'.acyclic, paths', fun i j => h'.nonneg.positivePart i j (by simp)⟩⟩

theorem safe_room {B : ℝ} {ω : ι → ℝ} (h : B ^ 2 * ∑ i, ω i < c) : ∃ η, 0 < η ∧ (B + η) ^ 2 * ∑ i, (ω i + η) < c :=
  have continuous : ContinuousAt (fun η => (B + η) ^ 2 * ∑ i, (ω i + η)) 0 := by fun_prop
  (continuous.eventually_lt continuousAt_const (by simpa using h)).exists_gt

structure SafeStep (c : ℝ) (i j : ι) (z : Series) (W W' : SeriesMatrix ι) : Prop where
  ne : i ≠ j
  eq : W' = transvection i j z * W
  safe : Safe c W W' z

theorem SafeStep.mem (h : SafeStep c i j z W W') : z ∈ 𝒪 := by
  obtain ⟨B, _, _, _, _, hz, _⟩ := h.safe
  exact hz.mem

theorem SafeStep.symm (h : SafeStep c i j z W W') : SafeStep c i j (-z) W' W := by
  obtain ⟨B, ω, h1, h2, h3, h4, h5, h6⟩ := h.safe
  exact ⟨h.ne, by simp [h.eq, ← mul_assoc, transvection_mul_transvection_same _ _ h.ne],
    B, ω, h1, h2, h3, h4.neg, h6, h5⟩

def SafeWalk (c : ℝ) : SeriesMatrix ι → SeriesMatrix ι → Prop :=
  Relation.ReflTransGen fun W W' => ∃ i j z, SafeStep c i j z W W'

theorem SafeWalk.refl : SafeWalk c W W := Relation.ReflTransGen.refl

theorem SafeWalk.step (h : SafeWalk c W W') (hs : SafeStep c i j z W' W'') : SafeWalk c W W'' := h.tail ⟨i, j, z, hs⟩

theorem SafeWalk.trans : SafeWalk c W W' → SafeWalk c W' W'' → SafeWalk c W W'' := Relation.ReflTransGen.trans

theorem SafeWalk.symm (h : SafeWalk c W W') : SafeWalk c W' W :=
  Relation.ReflTransGen.mono (fun _ _ ⟨i, j, z, hs⟩ => ⟨i, j, -z, hs.symm⟩) _ _ (Relation.reflTransGen_swap.2 h)

structure KeptBySafeSteps (c : ℝ) (W : SeriesMatrix ι) (Y : SeriesMatrix ι → SeriesMatrix ι → Prop) : Prop where
  row : ∀ P Q i j x, Word polys P → Word polys Q → i ≠ j → x ∈ polys →
    Safe c (P * W * Q) (transvection i j x * (P * W * Q)) x → (Y (transvection i j x * P) Q ↔ Y P Q)
  col : ∀ P Q i j x, Word polys P → Word polys Q → i ≠ j → x ∈ polys →
    Safe c (P * W * Q) (P * W * Q * transvection i j x) x → (Y P (Q * transvection i j x) ↔ Y P Q)
  fix : ∀ P Q T Q₀, Word polys P → Word polys Q → MatrixIn polys T → MatrixIn polys Q₀ → Q₀ * (1 + T * W) = 1 →
    (Y (P * (1 + W * T)) (Q₀ * Q) ↔ Y P Q)
end
end SC16

-- NegativeCoefficients/Class/SafeLetters
namespace SC16.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {f : Series} {τ ι : Type} [Fintype ι] [DecidableEq ι] {P : Room f} {D : Hub ι}

theorem exists_hub_lengths {B : ℝ} {ω : ι → ℝ} (hB : 1 ≤ B) (hω : ∀ i, 0 ≤ ω i) (hc : B ^ 2 * ∑ i, ω i < P.c) :
    ∃ m : ι → ℕ, (∀ i j, ω i * ω j ≤ P.γ * r ^ (m i + m j)) ∧ B ^ 2 * ∑ j, r ^ m j ≤ P.δ / 16 := by
  obtain ⟨η, hη, room⟩ := safe_room hc
  have pos (i) : 0 < ω i + η := by linarith [hω i]
  have nonneg : 0 ≤ ∑ i, (ω i + η) := sum_nonneg fun i _ => (pos i).le
  have safe : B ^ 2 * ∑ i, (ω i + η) ≤ P.c := le_trans (by gcongr; linarith) room.le
  have γr := mul_pos P.pos Radius.pos
  have le_γ (i) : ω i + η ≤ P.γ := calc
    _ ≤ ∑ i, (ω i + η) := single_le_sum (fun i _ => (pos i).le) (mem_univ i)
    _ ≤ P.c := (le_mul_of_one_le_left nonneg (one_le_pow₀ hB)).trans safe
    _ ≤ P.γ * r := mul_le_of_le_one_left γr.le (by linarith [P.δ_lt])
    _ ≤ P.γ := mul_le_of_le_one_right P.pos.le Radius.lt_one.le
  choose m lower upper using fun i =>
    exists_nat_pow_near_of_lt_one (div_pos (pos i) P.pos) ((div_le_one P.pos).2 (le_γ i)) Radius.pos Radius.lt_one
  have above (i) : ω i ≤ P.γ * r ^ m i := by linarith [(div_le_iff₀ P.pos).1 (upper i)]
  refine ⟨m, fun i j => ?_, le_of_mul_le_mul_right (le_trans ?_ safe) γr⟩
  · rw [pow_add, ← mul_assoc]
    exact mul_le_mul (above i) ((above j).trans (mul_le_of_le_one_left (r_pow_pos _).le P.lt_one.le)) (hω j)
      (P.bound_pos _).le
  · rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (sq_nonneg B)
    exact le_trans (le_of_eq (by ring)) ((lt_div_iff₀ P.pos).1 (lower i)).le

theorem exists_lasting_edges (m : ι → ℕ) {i j : ι} (hij : i ≠ j) {z : Series} {B : ℝ} (hz : NormLE z B) :
    ∃ t : ι → Series, ∀ s, s = t ∨ s = transvection i j z *ᵥ t →
      ∀ l, X ^ m l ≤ s l ∧ NormLE (s l) (r ^ m l + if l = i then B * r ^ m j else 0) := by
  have surplus (u : Series) (hu : ∀ k, 0 ≤ coeff k u ∧ coeff k u ≤ |coeff k z|) (l : ι) :
      X ^ m l ≤ X ^ m l + (if l = i then u * X ^ m j else 0) ∧
      NormLE (X ^ m l + if l = i then u * X ^ m j else 0) (r ^ m l + if l = i then B * r ^ m j else 0) := by
    have u0 : 0 ≤ u := nonneg_iff_coeff.2 fun k => (hu k).1
    have ub : NormLE u B := hz.of_norm_le fun k => by rw [norm_coeff u0, Int.norm_eq_abs]; exact_mod_cast (hu k).2
    split_ifs
    · exact ⟨le_add_of_nonneg_right (mul_nonneg u0 (X_pow_nonneg _)), (normLE_X_pow _).add (ub.mul (normLE_X_pow _))⟩
    · simpa using normLE_X_pow _
  obtain ⟨u, hu⟩ : ∃ u : Series, ∀ k, coeff k u = max (-coeff k z) 0 := ⟨PowerSeries.mk _, fun k => coeff_mk k _⟩
  refine ⟨fun l => X ^ m l + if l = i then u * X ^ m j else 0, ?_⟩
  rintro s (rfl | rfl) l
  · exact surplus u (fun k => by rw [hu, abs_eq_max_neg]; omega) l
  · rw [show (transvection i j z *ᵥ fun l => X ^ m l + if l = i then u * X ^ m j else 0) l =
      X ^ m l + if l = i then (u + z) * X ^ m j else 0 by rw [letter_mulVec, if_neg hij.symm]; split_ifs <;> ring]
    exact surplus _ (fun k => by rw [map_add, hu, abs_eq_max_neg]; omega) l

theorem class_safe_step (mark : Matrix τ (Option ι) Series) {i j : ι} {z z' : Series} {B : ℝ} {ω : ι → ℝ}
    (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hij : i ≠ j) (hz : z ∈ polys) (hz' : z' ∈ polys)
    (move : ∀ E : Hub ι, DifferByMove E.mat (E.act (transvection i j z) (transvection j i z')).mat (onSatellites (transvection j i z')))
    (hB : 1 ≤ B) (hω : ∀ i, 0 ≤ ω i) (hc : B ^ 2 * ∑ i, ω i < P.c) (size : NormLE z B) (size' : NormLE z' B)
    (near : NearlyNonneg B ω D.W) (near' : NearlyNonneg B ω (transvection i j z * D.W * transvection j i z')) :
    signedClass P (D.act (transvection i j z) (transvection j i z')) (mark * onSatellites (transvection j i z')) = signedClass P D mark := by
  have left : Word polys (transvection i j z) := .letter hij hz
  have right : Word polys (transvection j i z') := .letter hij.symm hz'
  obtain ⟨m, fits, light⟩ := exists_hub_lengths hB hω hc
  obtain ⟨s, hs⟩ := exists_lasting_edges m hij size'
  obtain ⟨t, ht⟩ := exists_lasting_edges m hij size
  have slack (l) := lt_add_of_pos_left (r ^ m l + if l = i then B * r ^ m j else 0) (r_pow_pos (m l))
  have small : B * ∑ l, (r ^ m l + (r ^ m l + if l = i then B * r ^ m j else 0)) ≤ P.δ / 4 := by
    have term : r ^ m j ≤ ∑ l, r ^ m l := single_le_sum (fun l _ => (r_pow_pos (m l)).le) (mem_univ j)
    have square : B ≤ B ^ 2 := le_self_pow₀ hB two_ne_zero
    simp only [sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
    linarith [mul_le_mul_of_nonneg_left term (sq_nonneg B), P.δ_pos,
      mul_le_mul_of_nonneg_right square ((r_pow_pos _).le.trans term)]
  obtain ⟨x, y, hx, hy, exits, entrances⟩ := hubMoves_approach hD near.acyclic (fun i j => (near.inv i j).mem)
    (fun l => (hs s (.inl rfl) l).2.mem) fun l => (ht t (.inl rfl) l).2.mem
  obtain ⟨k, a, b, a', b'⟩ := ((exits.side P (hs _ (.inl rfl)) slack).and <|
    (entrances.side P (ht _ (.inl rfl)) slack).and <|
    ((exits.vecMul right.matrixIn.to𝒪).side P (hs _ (.inr (by rw [← mulVec_transpose, letter_transpose]))) slack).and <|
    (entrances.mulVec left.matrixIn.to𝒪).side P (ht _ (.inr rfl)) slack).exists
  have before : Placed P (P.δ / 4) _ m m (D.hubMove (x k) (y k)) :=
    ⟨hD.hubMove (hx k) (hy k), near.acyclic, (Hub.firstReturns_hubMove near.acyclic.unit _ _).trans hf,
      ⟨B, hB, small, near.inv⟩, a, b, fun i j => (near.positivePart i j).mono (fits i j)⟩
  have after : Placed P (P.δ / 4) _ m m ((D.hubMove (x k) (y k)).act (transvection i j z) (transvection j i z')) :=
    ⟨before.mem.act left right, near'.acyclic, (Hub.firstReturns_act left right).trans before.firstReturns,
      ⟨B, hB, small, near'.inv⟩, a', b', fun i j => (near'.positivePart i j).mono (fits i j)⟩
  rw [← class_hubMove P D mark (hx k) (hy k), before.class_eq, doublingClass_move before.full after.full (move _),
    ← after.class_eq, class_hubMove_act (hx k) (hy k) left right]
variable (mark : Matrix τ (Option ι) Series) {i j : ι} {z : Series}

theorem class_safe_row (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hij : i ≠ j) (hz : z ∈ polys)
    (safe : Safe P.c D.W (transvection i j z * D.W) z) : signedClass P (D.act (transvection i j z) 1) mark = signedClass P D mark := by
  obtain ⟨B, ω, hB, hω, hc, size, near, near'⟩ := safe
  simpa using class_safe_step mark hD hf hij hz (zero_mem _) (by rw [transvection_zero]; exact Hub.move_left hij hz)
    hB hω hc size (normLE_zero size.nonneg) near (by rwa [transvection_zero, mul_one])

theorem class_safe_col (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hij : i ≠ j) (hz : z ∈ polys)
    (safe : Safe P.c D.W (D.W * transvection i j z) z) :
    signedClass P (D.act 1 (transvection i j z)) (mark * onSatellites (transvection i j z)) = signedClass P D mark := by
  obtain ⟨B, ω, hB, hω, hc, size, near, near'⟩ := safe
  simpa using class_safe_step mark hD hf hij.symm (zero_mem _) hz
    (by rw [transvection_zero]; exact Hub.move_right hij hz) hB hω hc (normLE_zero size.nonneg) size near
    (by rwa [transvection_zero, one_mul])
end
end SC16.Signed

-- NegativeCoefficients/Class/OnGraphs
namespace SC16.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {f : Series} {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (P : Room f) (mark : Matrix τ (Option ι) Series) {D : Hub ι} {ε : ℝ} {x y : ι → Series}

def Thin (K : ℕ) (ε : ℝ) (a : ι → Series) : Prop := ∀ j, X ^ K ∣ a j ∧ X ^ K ≤ a j ∧ NormLE (a j) ε

theorem thin_push (h : RichHub D) (hV : MatrixIn 𝒪 D.W⁻¹) (hε : 0 < ε) : ∀ᶠ K in atTop, Thin K ε (D.push K).a := by
  have paths := h.isPolynomial.a.to𝒪.vecMul hV
  have tends := ((converges_truncateVec paths).const_sub paths).vecMul h.W.polys.to𝒪
  rw [sub_self, zero_vecMul] at tends
  refine eventually_all.2 fun j => ?_
  filter_upwards [eventually_ge_atTop 1, (h.row j).eventually_ge_atTop 1, (tends j).normLE (normLE_zero le_rfl) hε]
    with K pos path small
  have nonneg := ((h.push pos).a j).nonneg
  rw [Hub.push_a h.W] at nonneg ⊢
  exact ⟨dvd_front _ _ _ _, X_pow_le nonneg (by rw [h.W.coeff_front]; exact path), small⟩

theorem chain_hubMove (h0 : PlainHub D) (h1 : PlainHub (D.hubMove x 0)) (h2 : PlainHub (D.hubMove x y))
    (hx : VectorIn polys x) (hy : VectorIn polys y) : Chain D.mat mark (D.hubMove x y).mat (mark * hubCol y) := by
  simpa only [Matrix.mul_one] using
    ((D.move_row hx).chain h0.presentation h1.presentation mark).trans
      ((D.move_col x hy).chain h1.presentation h2.presentation _)

theorem eventually_thin (h : RichHub D) (hV : MatrixIn 𝒪 D.W⁻¹) (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∃ x y, VectorIn polys x ∧ VectorIn polys y ∧
      PlainHub (D.hubMove x y) ∧ Chain D.mat mark (D.hubMove x y).mat (mark * hubCol y) ∧
      Thin K ε (D.hubMove x y).a ∧ Thin K ε (D.hubMove x y).b := by
  have hV' : MatrixIn 𝒪 D.Wᵀ⁻¹ := transpose_nonsing_inv D.W ▸ hV.transpose
  filter_upwards [eventually_ge_atTop 1, thin_push h hV hε, thin_push h.flip hV' hε] with K pos exits entrances
  have plain := ((h.push pos).flip.push pos).flip
  rw [Hub.push.eq_1 (Hub.flip _), Hub.flip_hubMove, Hub.flip_row, Hub.push_b] at plain
  change PlainHub ((D.hubMove _ 0).hubMove 0 (truncateVec K (D.W⁻¹ *ᵥ D.b))) at plain
  rw [Hub.hubMove_hubMove, add_zero, zero_add] at plain
  rw [Hub.push, Hub.flip_row, ← Hub.flip_hubMove] at entrances
  exact ⟨_, _, truncateVec_polys _ _, truncateVec_polys _ _, plain,
    chain_hubMove mark h.toPlainHub (h.push pos) plain (truncateVec_polys _ _) (truncateVec_polys _ _),
    exits, entrances⟩

theorem Thin.le_loops {K : ℕ} {z : Series} (thin : Thin K ε D.a) (h : PlainHub D) (short : truncate K z = z)
    (le : z ≤ D.firstReturns) : z ≤ D.h := fun k => by
  by_cases hk : k < K
  · rw [← coeff_congr (Hub.dvd_firstReturns_sub fun j => (thin j).1) hk]; exact le k
  · rw [← short, coeff_truncate, if_neg hk]; exact coeff_nonneg h.h.nonneg k

theorem class_of_above {m : ι → ℕ} {B : ℝ} (h : PlainHub D) (hf : D.firstReturns = f) (hB : 1 ≤ B)
    (hV : ∀ i j, NormLE (D.W⁻¹ i j) B)
    (hε : B * ∑ _j : ι, ε ≤ P.δ / 4) (hh : P.g + 2 * X ^ P.p ≤ D.h)
    (ha : ∀ j, X ^ m j ≤ D.a j ∧ NormLE (D.a j) ε) (hb : ∀ j, X ^ m j ≤ D.b j ∧ NormLE (D.b j) ε) :
    signedClass P D mark = chainClass D.mat mark := by
  have side : ∀ a : ι → Series, (∀ j, X ^ m j ≤ a j ∧ NormLE (a j) ε) → Side P (fun _ => ε) m a := fun a h =>
    ⟨fun j => (h j).2, fun j => r_pow_le (h j).1 (h j).2,
      fun j => positivePart_of_nonpos (sub_nonpos.2 (h j).1) (P.bound_pos _).le⟩
  have placed : Placed P (P.δ / 4) (fun _ => ε) m m D :=
    ⟨h.isPolynomial, h.W.acyclic, hf, ⟨B, hB, hε, hV⟩, side _ ha, side _ hb,
      fun i j => h.W.nonneg.positivePart i j (P.bound_pos _).le⟩
  have hm := placed.a.length_pos placed.full.weight_lt_one
  have le : ∀ {u v : Series} {k : ℕ}, u ≤ v → u - v ≤ X ^ k * P.geomSum 0 := fun h =>
    (sub_nonpos.2 h).trans (mul_nonneg (X_pow_nonneg _) (P.geomSum_nonneg 0))
  have without_Y := P.suitable h.isPolynomial placed.full.acyclic_mat hm hm (le hh) (fun j => le (ha j).1)
    (fun j => le (hb j).1)
    fun i j => le (sub_nonneg.1 (h.W.nonneg i j))
  rw [P.Y_zero] at without_Y
  rw [placed.class_eq]
  exact Set.ext fun _ => (eventually_congr (placed.full.suitable.mono fun _ d => by
    rw [(d.chain_to_presentation without_Y h.presentation mark).class_eq])).trans eventually_const

theorem edges_padVec {a : ι → Series} (h : ∀ j, Edges (a j)) (e : ι ↪ κ) (k : κ) : Edges (padVec e a k) := by
  rcases in_or_out e k with ⟨i, rfl⟩ | hk
  · rw [padVec_apply]; exact h i
  · rw [padVec_out e a hk]; exact .zero

theorem insert_isolated (h : PlainHub D) (e : ι ↪ κ) {u : κ → Series} (hu : ∀ k, Edges (u k)) (h0 : ∀ i, u (e i) = 0)
    (hh : u ⬝ᵥ u ≤ D.h) :
    (D.pad e).hubMove (-u) (-u) = ⟨D.h - u ⬝ᵥ u, padVec e D.a + u, padVec e D.b + u, pad e D.W⟩ ∧
    PlainHub ((D.pad e).hubMove (-u) (-u)) ∧
    Chain D.mat mark ((D.pad e).hubMove (-u) (-u)).mat (padCols e.optionMap mark * hubCol (-u)) := by
  have apart : u ᵥ* inclusion e = 0 := funext fun i => by simp [vecMul, dotProduct, inclusion, h0]
  have uW (N) : u ᵥ* pad e N = u := by
    simp only [pad, vecMul_add, ← vecMul_vecMul, apart, zero_vecMul, vecMul_one, add_zero]
  have Wu : pad e D.W *ᵥ u = u := by rw [← vecMul_transpose, ← pad_transpose, uW]
  have ub (b) : u ⬝ᵥ padVec e b = 0 := by rw [padVec, dotProduct_mulVec, apart, zero_dotProduct]
  have au : padVec e D.a ⬝ᵥ u = 0 := by rw [dotProduct_comm, ub]
  have row : (D.pad e).hubMove (-u) 0 = ⟨D.h, padVec e D.a + u, padVec e D.b, pad e D.W⟩ := by
    simp [Hub.hubMove, Hub.pad, neg_vecMul, uW, ub]
  have col : (D.pad e).hubMove (-u) (-u) = ⟨D.h - u ⬝ᵥ u, padVec e D.a + u, padVec e D.b + u, pad e D.W⟩ := by
    simp [Hub.hubMove, Hub.pad, neg_vecMul, mulVec_neg, uW, Wu, ub, au, sub_eq_add_neg]
  have loops : Edges (u ⬝ᵥ u) := edges_sum fun k => (hu k).mul (hu k)
  have before : PlainHub (D.pad e) := ⟨h.h, edges_padVec h.a e, edges_padVec h.b e, h.W.pad e⟩
  have between : PlainHub ((D.pad e).hubMove (-u) 0) := by
    rw [row]; exact ⟨h.h, fun k => (before.a k).add (hu k), before.b, before.W⟩
  have after : PlainHub ((D.pad e).hubMove (-u) (-u)) := by
    rw [col]
    exact ⟨⟨sub_mem h.h.mem loops.mem, sub_nonneg.2 hh, by simp [h.h.const, loops.const]⟩,
      fun k => (before.a k).add (hu k), fun k => (before.b k).add (hu k), before.W⟩
  have polynomial : VectorIn polys (-u) := VectorIn.neg fun k => (hu k).mem
  exact ⟨col, after, Chain.trans (D.mat_pad e ▸ Chain.pad _ h.presentation)
    (chain_hubMove _ before between after polynomial polynomial)⟩

def newEdges (e : ι ↪ κ) (n : ℕ) (k : κ) : Series := if ∃ i, e i = k then 0 else X ^ n

theorem eventually_spare_returns (grows : Grows f) (e : ι ↪ κ) :
    ∀ᶠ n in atTop, P.g + 2 * X ^ P.p + newEdges e n ⬝ᵥ newEdges e n ≤ f := by
  have reserved : P.g + 2 * X ^ P.p ∈ polys := by have := P.edges.mem; rw [two_mul]; (focus repeat' with_reducible first | assumption | apply X_mem_polys | apply pow_mem | apply Subring.add_mem | apply Subring.sub_mem | apply Subring.mul_mem | apply Subring.one_mem | apply Subring.zero_mem)
  obtain ⟨n₀, late⟩ := eventually_atTop.1 ((mem_polys.1 reserved).and (grows.eventually_ge_atTop (Fintype.card κ)))
  refine (eventually_ge_atTop n₀).mono fun n hn k => ?_
  have needed : newEdges e n ⬝ᵥ newEdges e n ≤ ∑ _k : κ, X ^ (n + n) := sum_le_sum fun k _ => by
    rw [newEdges]; split_ifs <;> simp [← pow_add]
  have needed := le_iff_coeff.1 needed k
  have := le_iff_coeff.1 P.le k
  have := late k
  rw [map_sum, sum_const, coeff_X_pow, card_univ, nsmul_eq_mul] at needed
  rw [map_add]
  split_ifs at needed <;> omega

theorem Thin.add_newEdges {K n : ℕ} {a : ι → Series} (thin : Thin K (r ^ n) a) (e : ι ↪ κ) (k : κ) :
    X ^ (if ∃ i, e i = k then K else n) ≤ (padVec e a + newEdges e n) k ∧
      NormLE ((padVec e a + newEdges e n) k) (r ^ n) := by
  rcases in_or_out e k with ⟨i, rfl⟩ | hk
  · simpa [newEdges] using (thin i).2
  · simpa [newEdges, padVec_out e a hk, hk] using normLE_X_pow n

theorem class_of_richHub (h : RichHub D) (hf : D.firstReturns = f) (hV : MatrixIn 𝒪 D.W⁻¹) (e : ι ↪ κ) :
    signedClass P (D.pad e) (padCols e.optionMap mark) = chainClass D.mat mark := by
  obtain ⟨B, hB, paths⟩ := ((eventually_ge_atTop 1).and (hV.pad e).eventually_normLE).exists
  rw [← pad_inv h.W.acyclic.unit] at paths
  have tends := (tendsto_finsetSum (univ : Finset κ) fun _ _ =>
    tendsto_pow_atTop_nhds_zero_of_lt_one Radius.pos.le Radius.lt_one).const_mul B
  rw [sum_const_zero, mul_zero] at tends
  obtain ⟨n, pos, spare, light⟩ := ((eventually_ge_atTop 1).and <|
    (eventually_spare_returns P (hf ▸ h.firstReturns) e).and <|
    tends.eventually (gt_mem_nhds (div_pos P.δ_pos four_pos))).exists
  have edges (k) : Edges (newEdges e n k) := Edges.zero.ite (edges_X_pow pos)
  have new : VectorIn polys (newEdges e n) := fun k => (edges k).mem
  have reserved : Edges (P.g + 2 * X ^ P.p) := by
    rw [two_mul]; exact P.edges.add ((edges_X_pow P.p_pos).add (edges_X_pow P.p_pos))
  obtain ⟨K, short, x, y, hx, hy, plain, pushing, exits, entrances⟩ :=
    ((truncate_eq_self (add_mem reserved.mem (new.dot new))).and (eventually_thin mark h hV (r_pow_pos n))).exists
  have returns := (Hub.firstReturns_hubMove h.W.acyclic.unit x y).trans hf
  have loops := exits.le_loops plain short (spare.trans_eq returns.symm)
  obtain ⟨result, plain', inserting⟩ := insert_isolated (mark * hubCol y) plain e edges (fun i => by simp [newEdges])
    ((le_add_of_nonneg_left reserved.nonneg).trans loops)
  rw [pushing.class_eq, inserting.class_eq, ← class_hubMove P _ _ (hx.padVec e) (hy.padVec e), ← Hub.pad_hubMove,
    padCols_mul_hubCol, ← class_hubMove P _ _ new.neg new.neg]
  refine class_of_above P _ (m := fun k => if ∃ i, e i = k then K else n) plain'
    ((Hub.firstReturns_hubMove (D := (D.hubMove x y).pad e) plain'.W.acyclic.unit _ _).trans
      ((Hub.firstReturns_pad plain.W.acyclic.unit e).trans returns)) hB paths light.le ?_ ?_ ?_ <;> rw [result]
  exacts [le_sub_iff_add_le.2 loops, exits.add_newEdges e, entrances.add_newEdges e]
end
end SC16.Signed

-- NegativeCoefficients
namespace SC16
open PowerSeries Matrix Signed
variable [Radius] {τ ι : Type} [Fintype ι] [DecidableEq ι] {f : Series}
variable (P : Room f) {D : Hub ι} {mark : Matrix τ (Option ι) Series}

theorem Hub.fixing_pair {T Q : SeriesMatrix ι} (hT : MatrixIn polys T) (hQ : MatrixIn polys Q)
    (e : Q * (1 + T * D.W) = 1) : D.act (1 + D.W * T) Q = D.hubMove (D.a ᵥ* Q ᵥ* T) (-(T *ᵥ D.b)) ∧
      SameModRows ((D.act (1 + D.W * T) Q).mat) (onSatellites Q) (hubCol (-(T *ᵥ D.b))) := by
  have hW : (1 + D.W * T) * D.W * Q = D.W := by
    rw [show (1 + D.W * T) * D.W = D.W * (1 + T * D.W) by noncomm_ring, mul_assoc, mul_eq_one_comm.1 e, mul_one]
  have ha : D.a - D.a ᵥ* Q ᵥ* T ᵥ* D.W = D.a ᵥ* Q := by
    rw [sub_eq_iff_eq_add, vecMul_vecMul, vecMul_vecMul, ← vecMul_add, ← mul_one_add, e, vecMul_one]
  have hb : Q * T * (1 + D.W * T) = T := by
    rw [show Q * T * (1 + D.W * T) = Q * (1 + T * D.W) * T by noncomm_ring, e, one_mul]
  rw [mul_one_add, ← mul_assoc] at e
  refine ⟨?_, bordered 0 0 0 (Q * T), by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem), ?_⟩
  · apply Hub.ext <;> simp only [Hub.act, Hub.hubMove, ha, hW]
    · simp [dotProduct_mulVec]
    · simp [add_mulVec, mulVec_neg]
  · simp [Hub.mat, Hub.act, hubCol, onSatellites, bordered_mul, bordered_add, mulVec_neg, hW, hb, e]

theorem class_kept (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hm : MatrixIn polys mark)
    (target : Set (Marked τ)) :
    KeptBySafeSteps P.c D.W fun A B => signedClass P (D.act A B) (mark * onSatellites B) = target where
  row A B i j z hA hB hij hz safe := Eq.congr_left <| by
    simpa [Hub.act_act] using
      class_safe_row (mark * onSatellites B) (hD.act hA hB) ((Hub.firstReturns_act hA hB).trans hf) hij hz safe
  col A B i j z hA hB hij hz safe := Eq.congr_left <| by
    simpa [Hub.act_act, Matrix.mul_assoc, onSatellites_mul] using
      class_safe_col (mark * onSatellites B) (hD.act hA hB) ((Hub.firstReturns_act hA hB).trans hf) hij hz safe
  fix A B T Q hA hB hT hQ e := by
    obtain ⟨hubs, marks⟩ := Hub.fixing_pair hT hQ e
    rw [← Hub.act_act, ← onSatellites_mul, ← Matrix.mul_assoc, class_congr P ((marks.mul_left hm).act hA B), hubs,
      class_hubMove_act ((hD.a.vecMul hQ).vecMul hT) (hT.mulVec hD.b).neg hA hB]
end SC16

-- Definitions
namespace SC16
open SymbolicDynamics.FullShift (shift)
noncomputable section
variable {α β ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def avoiding (n : ℕ) (words : List (List ℕ)) : Set (ℤ → Fin n) :=
  {x | ∀ w ∈ words, ∀ i : ℤ, ¬ ∀ j : Fin w.length, (x (i + j)).val = w[j]}

def IsBlockCode {X : Set (ℤ → α)} {Y : Set (ℤ → β)} (h : X → Y) : Prop :=
  ∃ w : ℕ, ∀ (x y : X) (i j : ℤ), (∀ d : ℤ, |d| ≤ w → x.1 (i + d) = y.1 (j + d)) → (h x).1 i = (h y).1 j

def IsConjugacy {X : Set (ℤ → α)} {Y : Set (ℤ → β)} (h : X ≃ Y) : Prop := IsBlockCode h ∧ IsBlockCode h.symm

def Conjugate (X : Set (ℤ → α)) (Y : Set (ℤ → β)) : Prop := ∃ h : X ≃ Y, IsConjugacy h

def leastPeriod (x : ℤ → α) : ℕ := Function.minimalPeriod (shift 1) x

structure Edge (ι : Type) where
  src : ι
  tgt : ι
  num : ℕ

theorem Edge.ext {ι : Type} {x y : Edge ι} (a : x.src = y.src) (b : x.tgt = y.tgt) (c : x.num = y.num) : x = y := by
  cases x; cases y; congr
instance : TopologicalSpace (Edge ι) := ⊥

def edgeShift (A : Matrix ι ι ℕ) : Set (ℤ → Edge ι) :=
  {x | ∀ s, (x s).num < A (x s).src (x s).tgt ∧ (x s).tgt = (x (s + 1)).src}

def orbitCount (A : Matrix ι ι ℕ) (k : ℕ) : ℕ := Nat.card {x // x ∈ edgeShift A ∧ leastPeriod x = k} / k

def Primitive (A : Matrix ι ι ℕ) : Prop := (A.map (Nat.cast : ℕ → ℤ)).IsPrimitive

def InfiniteMixing (A : Matrix ι ι ℕ) : Prop := Primitive A ∧ (edgeShift A).Infinite
end
end SC16

-- Equivalences
namespace SC16
open Matrix
variable {ι κ μ : Type}

def Nonneg (A : Matrix ι κ ℤ) : Prop := ∀ i j, 0 ≤ A i j

def toInt (A : Matrix ι κ ℕ) : Matrix ι κ ℤ := A.map Nat.cast

def toNat (A : Matrix ι κ ℤ) : Matrix ι κ ℕ := A.map Int.toNat

@[simp] theorem toInt_apply (A : Matrix ι κ ℕ) (i : ι) (j : κ) : toInt A i j = A i j := rfl

@[simp] theorem toNat_apply (A : Matrix ι κ ℤ) (i : ι) (j : κ) : toNat A i j = (A i j).toNat := rfl

@[simp] theorem toNat_toInt (A : Matrix ι κ ℕ) : toNat (toInt A) = A := rfl

theorem toInt_injective : Function.Injective (toInt : Matrix ι κ ℕ → _) := Function.LeftInverse.injective toNat_toInt

theorem nonneg_toInt (A : Matrix ι κ ℕ) : Nonneg (toInt A) := fun _ _ => Int.natCast_nonneg _

theorem Nonneg.toInt_toNat {A : Matrix ι κ ℤ} (h : Nonneg A) : toInt (toNat A) = A := by
  ext i j; exact Int.toNat_of_nonneg (h i j)

theorem Nonneg.exists_nat {A : Matrix ι κ ℤ} (h : Nonneg A) : ∃ A', A = toInt A' := ⟨_, h.toInt_toNat.symm⟩

theorem Nonneg.zero : Nonneg (0 : Matrix ι κ ℤ) := fun _ _ => le_rfl

theorem Nonneg.one [DecidableEq ι] : Nonneg (1 : Matrix ι ι ℤ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem Nonneg.add {A B : Matrix ι κ ℤ} (hA : Nonneg A) (hB : Nonneg B) : Nonneg (A + B) :=
  fun i j => add_nonneg (hA i j) (hB i j)

theorem Nonneg.transpose {A : Matrix ι κ ℤ} (h : Nonneg A) : Nonneg Aᵀ := fun i j => h j i

theorem Nonneg.mul [Fintype κ] {A : Matrix ι κ ℤ} {B : Matrix κ μ ℤ} (hA : Nonneg A) (hB : Nonneg B) : Nonneg (A * B) :=
  fun i k => Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hB j k)

theorem Nonneg.le_mul [Fintype κ] {A : Matrix ι κ ℤ} {B : Matrix κ μ ℤ} (hA : Nonneg A) (hB : Nonneg B) (i : ι) (j : κ)
    (k : μ) : A i j * B j k ≤ (A * B) i k :=
  Finset.single_le_sum (f := fun j => A i j * B j k) (fun j _ => mul_nonneg (hA i j) (hB j k)) (Finset.mem_univ j)

theorem toInt_mul [Fintype κ] (A : Matrix ι κ ℕ) (B : Matrix κ μ ℕ) : toInt (A * B) = toInt A * toInt B := by
  ext i j; simp [Matrix.mul_apply]

theorem toInt_one [DecidableEq ι] : toInt (1 : Matrix ι ι ℕ) = 1 := by
  ext i j; simp [Matrix.one_apply]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {C : Matrix μ μ ℤ} {R R₁ : Matrix ι κ ℤ} {S : Matrix κ ι ℤ}
  {R' : Matrix κ μ ℤ} {S' : Matrix μ κ ℤ} {l l' : ℕ}

theorem Nonneg.pow (h : Nonneg A) (k : ℕ) : Nonneg (A ^ k) := pow_apply_nonneg h k

theorem toInt_pow (A : Matrix ι ι ℕ) (k : ℕ) : toInt (A ^ k) = toInt A ^ k := A.map_pow (Nat.castRingHom ℤ) k

theorem primitive_iff {A : Matrix ι ι ℕ} : Primitive A ↔ ∃ k, 1 ≤ k ∧ ∀ i j, 0 < (A ^ k) i j :=
  (isPrimitive_iff (toInt A)).trans (by simp [← toInt_pow, Nat.succ_le_iff])

structure Mixing (A : Matrix ι ι ℤ) : Prop where
  nonneg : Nonneg A
  nonempty : Nonempty ι
  two_paths : ∃ k, ∀ i j, 2 ≤ (A ^ k) i j
noncomputable def orbits (A : Matrix ι ι ℤ) : ℕ → ℕ := orbitCount (toNat A)

theorem orbits_toInt (A : Matrix ι ι ℕ) : orbits (toInt A) = orbitCount A := by rw [orbits, toNat_toInt]

theorem pow_intertwine (h : A * R = R * B) (k : ℕ) : A ^ k * R = R * B ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

structure IsShiftEquivalence (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (l : ℕ) :
    Prop where
  AR : A * R = R * B
  BS : B * S = S * A
  RS : R * S = A ^ l
  SR : S * R = B ^ l
namespace IsShiftEquivalence

theorem step (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) : IsShiftEquivalence (R * S) (S * R) R S 1 :=
  ⟨Matrix.mul_assoc .., Matrix.mul_assoc .., (pow_one _).symm, (pow_one _).symm⟩

theorem pow (A : Matrix ι ι ℤ) (a b : ℕ) : IsShiftEquivalence A A (A ^ a) (A ^ b) (a + b) :=
  ⟨(pow_mul_comm' ..).symm, (pow_mul_comm' ..).symm, (pow_add ..).symm, by rw [add_comm, pow_add]⟩

theorem symm (h : IsShiftEquivalence A B R S l) : IsShiftEquivalence B A S R l := ⟨h.BS, h.AR, h.SR, h.RS⟩

theorem trans (h : IsShiftEquivalence A B R S l) (h' : IsShiftEquivalence B C R' S' l') :
    IsShiftEquivalence A C (R * R') (S' * S) (l + l') where
  AR := by rw [← Matrix.mul_assoc, h.AR, Matrix.mul_assoc, h'.AR, Matrix.mul_assoc]
  BS := by rw [← Matrix.mul_assoc, h'.BS, Matrix.mul_assoc, h.BS, Matrix.mul_assoc]
  RS := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R', h'.RS, pow_intertwine h.BS, ← Matrix.mul_assoc, h.RS, pow_add]
  SR := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, h.SR, pow_intertwine h'.AR, ← Matrix.mul_assoc, h'.SR, add_comm,
      pow_add]

theorem delay (h : IsShiftEquivalence A B R S l) (a b : ℕ) :
    IsShiftEquivalence A B (A ^ a * R) (B ^ b * S) (a + b + l) := by
  rw [pow_intertwine h.BS]; exact (pow A a b).trans h
end IsShiftEquivalence

def IsEquivalence (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop := ∃ S l, IsShiftEquivalence A B R S l

def IsPositiveEquivalence (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop :=
  ∃ S l, IsShiftEquivalence A B R S l ∧ Nonneg R ∧ Nonneg S

theorem IsEquivalence.AR (h : IsEquivalence A B R) : A * R = R * B := let ⟨_, _, h⟩ := h; h.AR

theorem IsEquivalence.pow (A : Matrix ι ι ℤ) (a : ℕ) : IsEquivalence A A (A ^ a) := ⟨_, _, .pow A a 0⟩

theorem IsEquivalence.trans : IsEquivalence A B R → IsEquivalence B C R' → IsEquivalence A C (R * R') :=
  fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.trans h'⟩

theorem IsPositiveEquivalence.isEquivalence : IsPositiveEquivalence A B R → IsEquivalence A B R :=
  fun ⟨_, _, h, _⟩ => ⟨_, _, h⟩

inductive Steps (P : ℤ → Prop) : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    Matrix ι ι ℤ → Matrix κ κ ℤ → Matrix ι κ ℤ → Prop
  | step {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
      {R : Matrix ι κ ℤ} (S : Matrix κ ι ℤ) :
      (∀ i j, P (R i j)) → (∀ i j, P (S i j)) → R * S = A → S * R = B → Steps P A B R
  | trans {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {C : Matrix μ μ ℤ} {R : Matrix ι κ ℤ} {R' : Matrix κ μ ℤ} :
      Steps P A B R → Steps P B C R' → Steps P A C (R * R')
abbrev PositiveSteps (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop := Steps (0 ≤ ·) A B R
abbrev SignedSteps (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop := Steps (fun _ => True) A B R
variable {P : ℤ → Prop}

theorem Steps.reverse (h : Steps P A B R) : ∃ S l, Steps P B A S ∧ IsShiftEquivalence A B R S l := by
  induction h with
  | step S hR hS hA hB => subst hA hB; exact ⟨S, 1, .step _ hS hR rfl rfl, .step _ _⟩
  | trans _ _ ih ih' =>
    obtain ⟨S, l, s, e⟩ := ih
    obtain ⟨S', l', s', e'⟩ := ih'
    exact ⟨_, _, s'.trans s, e.trans e'⟩

theorem Steps.isEquivalence (h : Steps P A B R) : IsEquivalence A B R := let ⟨S, l, _, e⟩ := h.reverse; ⟨S, l, e⟩

theorem Steps.nonneg (h : PositiveSteps A B R) : Nonneg A ∧ Nonneg B ∧ Nonneg R := by
  induction h with
  | step S hR hS hA hB => subst hA hB; exact ⟨.mul hR hS, .mul hS hR, hR⟩
  | trans _ _ ih ih' => exact ⟨ih.1, ih'.2.1, ih.2.2.mul ih'.2.2⟩

theorem Steps.isPositiveEquivalence (h : PositiveSteps A B R) : IsPositiveEquivalence A B R :=
  let ⟨S, l, s, e⟩ := h.reverse; ⟨S, l, e, h.nonneg.2.2, s.nonneg.2.2⟩

theorem Steps.pow (hA : Nonneg A) (k : ℕ) : PositiveSteps A A (A ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .step A Nonneg.one hA (one_mul A) (mul_one A)
  | succ k ih => rw [pow_succ]; exact ih.trans (.step 1 hA Nonneg.one (mul_one A) (one_mul A))

def RealizableBySteps (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Prop :=
  ∃ a : ℕ, PositiveSteps A B (A ^ a * R)

theorem Steps.realizable (h : PositiveSteps A B R) : RealizableBySteps A B R := ⟨0, by rwa [pow_zero, Matrix.one_mul]⟩

theorem realizableBySteps_pow_mul (k : ℕ) : RealizableBySteps A B (A ^ k * R) ↔ RealizableBySteps A B R := by
  refine ⟨fun ⟨a, h⟩ => ⟨a + k, by rwa [pow_add, Matrix.mul_assoc]⟩, fun ⟨a, h⟩ => ⟨a, ?_⟩⟩
  rw [← Matrix.mul_assoc, pow_mul_comm, Matrix.mul_assoc]
  exact (Steps.pow h.nonneg.1 k).trans h

theorem RealizableBySteps.trans (h : RealizableBySteps A B R) (hR : A * R = R * B) (h' : RealizableBySteps B C R') :
    RealizableBySteps A C (R * R') := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨a + b, ?_⟩
  rw [pow_add, Matrix.mul_assoc, ← Matrix.mul_assoc _ R, pow_intertwine hR]
  simpa only [Matrix.mul_assoc] using Steps.trans h h'

theorem RealizableBySteps.symm (h : RealizableBySteps A B R) (e : IsShiftEquivalence A B R S l) :
    RealizableBySteps B A S := by
  obtain ⟨a, h⟩ := h
  obtain ⟨S₁, l₁, s, e₁⟩ := h.reverse
  refine ⟨l₁, ?_⟩
  rw [← e₁.SR, Matrix.mul_assoc, Matrix.mul_assoc, e.RS, ← pow_add]
  exact s.trans (.pow h.nonneg.1 _)

theorem RealizableBySteps.mul_iff_right (h : RealizableBySteps A B R) (e : IsEquivalence A B R) :
    RealizableBySteps A C (R * R') ↔ RealizableBySteps B C R' := by
  obtain ⟨S, l, e⟩ := e
  refine ⟨fun h' => ?_, h.trans e.AR⟩
  have := (h.symm e).trans e.BS h'
  rwa [← Matrix.mul_assoc, e.SR, realizableBySteps_pow_mul] at this

theorem RealizableBySteps.mul_iff_left (h' : RealizableBySteps B C R') (e : IsEquivalence B C R') (hR : A * R = R * B) :
    RealizableBySteps A C (R * R') ↔ RealizableBySteps A B R := by
  obtain ⟨S, l, e⟩ := e
  refine ⟨fun h => ?_, fun h => h.trans hR h'⟩
  have := h.trans (by rw [← Matrix.mul_assoc, hR, Matrix.mul_assoc, e.AR, Matrix.mul_assoc]) (h'.symm e)
  rwa [Matrix.mul_assoc, e.RS, ← pow_intertwine hR, realizableBySteps_pow_mul] at this
end SC16

-- EdgeShifts
namespace SC16
open SymbolicDynamics.FullShift (shift)
variable {α β γ ι κ : Type} {X : Set (ℤ → α)} {Y : Set (ℤ → β)} {Z : Set (ℤ → γ)}

theorem IsBlockCode.of_symbols {h : X → Y} (rule : ∀ (x y : X) i j, x.1 i = y.1 j → (h x).1 i = (h y).1 j) :
    IsBlockCode h :=
  ⟨0, fun x y i j same => rule x y i j (by simpa using same 0 (by simp))⟩

theorem IsBlockCode.id : IsBlockCode (id : X → X) := .of_symbols fun _ _ _ _ h => h

theorem IsBlockCode.comp {g : Y → Z} {h : X → Y} (hg : IsBlockCode g) (hh : IsBlockCode h) : IsBlockCode (g ∘ h) := by
  obtain ⟨v, hg⟩ := hg
  obtain ⟨w, hh⟩ := hh
  refine ⟨v + w, fun x y i j e => hg _ _ _ _ fun d hd => hh _ _ _ _ fun d' hd' => ?_⟩
  rw [add_assoc, add_assoc]
  exact e _ ((abs_add_le ..).trans (add_le_add hd hd'))

theorem IsConjugacy.refl : IsConjugacy (Equiv.refl X) := ⟨.id, .id⟩

theorem IsConjugacy.symm {h : X ≃ Y} (c : IsConjugacy h) : IsConjugacy h.symm := ⟨c.2, c.1⟩

theorem IsConjugacy.trans {h : X ≃ Y} {g : Y ≃ Z} (c : IsConjugacy h) (c' : IsConjugacy g) : IsConjugacy (h.trans g) :=
  ⟨c'.1.comp c.1, c.2.comp c'.2⟩

theorem Conjugate.refl (X : Set (ℤ → α)) : Conjugate X X := ⟨_, .refl⟩

theorem Conjugate.symm : Conjugate X Y → Conjugate Y X := fun ⟨_, c⟩ => ⟨_, c.symm⟩

theorem Conjugate.trans : Conjugate X Y → Conjugate Y Z → Conjugate X Z := fun ⟨_, c⟩ ⟨_, c'⟩ => ⟨_, c.trans c'⟩
abbrev Arc (R : Matrix ι κ ℕ) := Σ i j, Fin (R i j)
instance [Fintype ι] [Fintype κ] (R : Matrix ι κ ℕ) : Fintype (Arc R) :=
  (fun R : ι → κ → ℕ => (inferInstance : Fintype (Σ i j, Fin (R i j)))) R

theorem sum_arcs [Fintype ι] [DecidableEq ι] [Fintype κ] {M : Type} [AddCommMonoid M] (R : Matrix ι κ ℕ) (i : ι)
    (F : κ → M) : ∑ e : Arc R, (if e.1 = i then F e.2.1 else 0) = ∑ j, R i j • F j :=
  have (R : ι → κ → ℕ) : ∑ e : Σ i j, Fin (R i j), (if e.1 = i then F e.2.1 else 0) = ∑ j, R i j • F j := by
    simp [Fintype.sum_sigma]
  this R
variable {A : Matrix ι ι ℕ}

def Arc.toEdge (a : Arc A) : Edge ι := ⟨a.1, a.2.1, a.2.2⟩

theorem Arc.toEdge_injective : Function.Injective (Arc.toEdge (A := A)) := by
  rintro ⟨i, j, n, hn⟩ ⟨i', j', n', hn'⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := Edge.mk.inj h
  rfl

def arcAt (x : edgeShift A) (i : ℤ) : Arc A := ⟨(x.1 i).src, (x.1 i).tgt, (x.1 i).num, (x.2 i).1⟩

theorem arcAt_eq_iff {x y : edgeShift A} {i j : ℤ} : arcAt x i = arcAt y j ↔ x.1 i = y.1 j :=
  Arc.toEdge_injective.eq_iff.symm

def ofArcs (p : ℤ → Arc A) (path : ∀ i, (p i).2.1 = (p (i + 1)).1) : edgeShift A :=
  ⟨fun i => (p i).toEdge, fun i => ⟨(p i).2.2.2, path i⟩⟩

@[simp] theorem arcAt_ofArcs (p : ℤ → Arc A) (path) : arcAt (ofArcs p path) = p := rfl

theorem src_eq_tgt (x : edgeShift A) (i : ℤ) : (x.1 i).src = (x.1 (i - 1)).tgt := by
  rw [(x.2 _).2, sub_add_cancel]

theorem shift_mem {x : ℤ → Edge ι} (h : x ∈ edgeShift A) (a : ℤ) : shift a x ∈ edgeShift A :=
  fun i => by simpa only [shift, add_assoc] using h (a + i)
end SC16

-- Periods/LeastPeriods
namespace SC16.Periods
open Finset Function SymbolicDynamics.FullShift
variable {α : Type} {x : ℤ → α} {k : ℕ}

theorem periodic_emod {k : ℤ} (h : Periodic x k) (i : ℤ) : x (i % k) = x i := by
  simpa [Int.emod_def, mul_comm] using h.sub_int_mul_eq (x := i) (i / k)

@[simp] theorem iterate_shift (k : ℕ) (x : ℤ → α) : (shift 1)^[k] x = shift (k : ℤ) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih, Nat.cast_succ, shift_add]

theorem periodic_iff_shift_eq {k : ℤ} : Periodic x k ↔ shift k x = x := by simp [funext_iff, add_comm]

theorem periodic_iff_dvd {k : ℤ} : Periodic x k ↔ (leastPeriod x : ℤ) ∣ k := by
  rw [Int.natCast_dvd, leastPeriod, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, iterate_shift,
    ← periodic_iff_shift_eq]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rfl
  · rw [Int.natAbs_neg]; exact ⟨fun h => neg_neg (n : ℤ) ▸ h.neg, .neg⟩

theorem periodic_leastPeriod (x : ℤ → α) : Periodic x (leastPeriod x : ℤ) := periodic_iff_dvd.2 dvd_rfl

theorem periodic_natCast_iff : Periodic x (k : ℤ) ↔ leastPeriod x ∣ k := periodic_iff_dvd.trans Int.natCast_dvd_natCast

@[simp] theorem leastPeriod_shift (a : ℤ) (x : ℤ → α) : leastPeriod (shift a x) = leastPeriod x := by
  refine Nat.dvd_right_iff_eq.1 fun k => ?_
  simp only [← periodic_natCast_iff]
  exact ⟨fun h => by simpa using h.const_add (-a), (·.const_add a)⟩

theorem dvd_card (hk : 0 < k) (s : Finset (ℤ → α)) (least : ∀ x ∈ s, leastPeriod x = k)
    (invariant : ∀ x ∈ s, ∀ a, shift a x ∈ s) : k ∣ s.card := by
  classical
  have periodic (x) (hx : x ∈ s) : x ∈ periodicPts (shift 1) :=
    minimalPeriod_pos_iff_mem_periodicPts.1 (hk.trans_eq (least x hx).symm)
  rw [card_eq_sum_card_image (periodicOrbit (shift 1))]
  refine dvd_sum (forall_mem_image.2 fun x hx => ?_)
  have orbit : {y ∈ s | periodicOrbit (shift 1) y = periodicOrbit (shift 1) x} =
      (range (leastPeriod x)).image ((shift 1)^[·] x) := by
    ext y
    simp only [mem_filter, mem_image, mem_range]
    refine ⟨fun ⟨hy, same⟩ => ?_, ?_⟩
    · simpa only [leastPeriod, same, periodicOrbit_def _ x, Cycle.mem_coe_iff, List.mem_map, List.mem_range] using
        self_mem_periodicOrbit (periodic y hy)
    · rintro ⟨a, _, rfl⟩
      exact ⟨by simpa using invariant x hx a, periodicOrbit_apply_iterate_eq (periodic x hx) a⟩
  rw [orbit, card_image_of_injOn (by rw [coe_range]; exact iterate_injOn_Iio_minimalPeriod), card_range, least x hx]
end SC16.Periods

-- Periods/ClosedPaths
namespace SC16.Periods
open Matrix Finset Function
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ)

theorem sum_tuples {α : Type} [Fintype α] {k : ℕ} (F : (Fin (k + 1) → α) → ℕ) :
    ∑ f, F f = ∑ a, ∑ f : Fin k → α, F (Fin.cons a f) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]; rfl

theorem count_paths (k : ℕ) (i j : ι) :
    ∑ f : Fin (k + 1) → Arc A, (if (f 0).1 = i then
      if (∀ a : Fin k, (f a.castSucc).2.1 = (f a.succ).1) ∧ (f (Fin.last k)).2.1 = j then 1 else 0 else 0) =
    (A ^ (k + 1)) i j := by
  induction k generalizing i with
  | zero =>
    rw [sum_tuples]
    refine (sum_congr rfl fun e _ => ?_).trans ((sum_arcs A i fun l => if l = j then 1 else 0).trans (by simp))
    rw [Fintype.sum_unique]
    exact if_congr .rfl (if_congr (and_iff_right fun a => a.elim0) rfl rfl) rfl
  | succ k ih =>
    rw [sum_tuples, pow_succ', Matrix.mul_apply]
    refine (sum_congr rfl fun e _ => ?_).trans (sum_arcs A i fun l => (A ^ (k + 1)) l j)
    by_cases h : e.1 = i
    · rw [if_pos h, ← ih]
      refine sum_congr rfl fun f _ => (if_pos h).trans ?_
      rw [← ite_and]
      refine if_congr ?_ rfl rfl
      rw [Fin.forall_fin_succ, and_assoc]
      exact and_congr eq_comm Iff.rfl
    · rw [if_neg h]; exact sum_eq_zero fun _ _ => if_neg h

theorem count_cycles (k : ℕ) :
    Fintype.card {f : Fin (k + 1) → Arc A // ∀ a, (f a).2.1 = (f (a + 1)).1} = trace (A ^ (k + 1)) := by
  simp only [trace, Matrix.diag_apply, ← count_paths]
  rw [sum_comm, Fintype.card_subtype, card_filter]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _)]
  exact if_congr (by rw [Fin.forall_fin_succ']; simp) rfl rfl

theorem count_periodic {k : ℕ} (hk : 0 < k) :
    ∃ s : Finset (ℤ → Edge ι), (∀ x, x ∈ s ↔ x ∈ edgeShift A ∧ Periodic x k) ∧ s.card = trace (A ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨π, hπ⟩ : ∃ π : ℤ → Fin (k + 1), ∀ i, ((π i : ℕ) : ℤ) = i % (k + 1 : ℕ) :=
    ⟨fun i => ⟨(i % (k + 1 : ℕ)).toNat, by have := Int.emod_lt_of_pos i (b := (k + 1 : ℕ)) (by omega); omega⟩,
      fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
  have inj : ∀ {a b : Fin (k + 1)}, ((a : ℕ) : ℤ) = (b : ℕ) → a = b := fun h => Fin.ext (Int.ofNat_inj.1 h)
  have π_val : ∀ a : Fin (k + 1), π (a : ℕ) = a := fun a => inj (by rw [hπ, Int.emod_eq_of_lt] <;> omega)
  have π_succ : ∀ i, π (i + 1) = π i + 1 := fun i => inj (by simp [Fin.val_add, hπ])
  let F : {f : Fin (k + 1) → Arc A // ∀ a, (f a).2.1 = (f (a + 1)).1} ↪ (ℤ → Edge ι) :=
    ⟨fun f i => (f.1 (π i)).toEdge, fun f g h => Subtype.ext (funext fun a => Arc.toEdge_injective (by
      simpa only [π_val] using congrFun h (a : ℕ)))⟩
  refine ⟨univ.map F, fun x => ?_, by rw [card_map, card_univ, count_cycles]⟩
  rw [Finset.mem_map]
  refine ⟨?_, fun ⟨hx, h⟩ => ?_⟩
  · rintro ⟨f, -, rfl⟩
    exact ⟨(ofArcs (fun i => f.1 (π i)) fun i => by rw [π_succ]; exact f.2 _).2,
      fun i => congrArg (fun a => (f.1 a).toEdge) (inj (by rw [hπ, hπ, Int.add_emod_right]))⟩
  · have same : ∀ i, x (π i : ℕ) = x i := fun i => by rw [hπ, periodic_emod h]
    refine ⟨⟨fun a => arcAt ⟨x, hx⟩ (a : ℕ), fun a => ?_⟩, mem_univ _, funext same⟩
    change (x _).tgt = (x _).src
    rw [(hx _).2, ← same, π_succ, π_val]
end SC16.Periods

-- Periods
namespace SC16
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {k c : ℕ}

theorem Periods.exists_finset (A : Matrix ι ι ℕ) (hk : 0 < k) :
    ∃ s : Finset (ℤ → Edge ι), ∀ x, x ∈ edgeShift A ∧ leastPeriod x = k ↔ x ∈ s := by
  obtain ⟨s, hs, -⟩ := count_periodic A hk
  refine ⟨{x ∈ s | leastPeriod x = k}, fun x => ?_⟩
  rw [mem_filter, hs, periodic_natCast_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.dvd⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem card_leastPeriod (A : Matrix ι ι ℕ) (hk : 0 < k) :
    Nat.card {x // x ∈ edgeShift A ∧ leastPeriod x = k} = k * orbitCount A k := by
  obtain ⟨s, hs⟩ := Periods.exists_finset A hk
  refine (Nat.mul_div_cancel' ?_).symm
  simp only [hs, Nat.card_eq_finsetCard]
  exact Periods.dvd_card hk s (fun x h => ((hs x).2 h).2) fun x h a =>
    (hs _).1 ⟨shift_mem ((hs x).2 h).1 a, (Periods.leastPeriod_shift a x).trans ((hs x).2 h).2⟩

theorem orbitCount_pos (A : Matrix ι ι ℕ) (hk : 0 < k) : 0 < orbitCount A k ↔ ∃ x ∈ edgeShift A, leastPeriod x = k := by
  obtain ⟨s, hs⟩ := Periods.exists_finset A hk
  rw [← Nat.mul_pos_iff_of_pos_left hk, ← card_leastPeriod A hk]
  simp only [hs, Nat.card_eq_finsetCard, card_pos, Finset.Nonempty]

theorem trace_pow (hA : Nonneg A) (hk : 0 < k) : (A ^ k).trace = (∑ d ∈ k.divisors, d * orbits A d : ℕ) := by
  obtain ⟨A, rfl⟩ := hA.exists_nat
  obtain ⟨s, hs, card⟩ := Periods.count_periodic A hk
  simp only [Periods.periodic_natCast_iff] at hs
  have cast : (toInt A ^ k).trace = ((A ^ k).trace : ℕ) := by simp [← toInt_pow, trace]
  rw [cast, ← card, Nat.cast_inj, card_eq_sum_card_fiberwise (f := leastPeriod) (t := k.divisors)
    fun x hx => Nat.mem_divisors.2 ⟨((hs x).1 hx).2, hk.ne'⟩]
  refine sum_congr rfl fun d hd => ?_
  rw [orbits_toInt, ← card_leastPeriod A (Nat.pos_of_mem_divisors hd)]
  exact (Nat.subtype_card _ fun x => by have := Nat.dvd_of_mem_divisors hd; aesop).symm

theorem Periods.trace_pow_prime (A : Matrix ι ι ℤ) {p : ℕ} (hp : p.Prime) : (p : ℤ) ∣ (A ^ p).trace - A.trace := by
  have := Fact.mk hp
  have fermat := ZMod.trace_pow_card (A.map (Int.castRingHom (ZMod p)))
  rw [ZMod.pow_card, ← Matrix.map_pow, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace] at fermat
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 fermat.symm

theorem IsEquivalence.trace_eq (h : IsEquivalence A B R) (hk : 0 < k) : (A ^ k).trace = (B ^ k).trace := by
  obtain ⟨S, l, h⟩ := h
  obtain ⟨p, large, hp⟩ := Nat.exists_infinite_primes (l + ((A ^ k).trace - (B ^ k).trace).natAbs + 1)
  have beyond : ((A ^ k) ^ p).trace = ((B ^ k) ^ p).trace := by
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' (show l ≤ k * p from le_trans (by omega) (Nat.le_mul_of_pos_left p hk))
    rw [← pow_mul, ← pow_mul, e, pow_add A, ← h.RS, ← Matrix.mul_assoc, pow_intertwine h.AR, trace_mul_comm,
      ← Matrix.mul_assoc, h.SR, ← pow_add, add_comm]
  have := dvd_sub (Periods.trace_pow_prime (B ^ k) hp) (Periods.trace_pow_prime (A ^ k) hp)
  rw [beyond, sub_sub_sub_cancel_left] at this
  exact sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega))

theorem orbits_eq_iff_traces (hA : Nonneg A) (hB : Nonneg B) :
    orbits A = orbits B ↔ ∀ k, 0 < k → (A ^ k).trace = (B ^ k).trace := by
  refine ⟨fun h k hk => by rw [trace_pow hA hk, trace_pow hB hk, h], fun h => funext fun k => ?_⟩
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  obtain rfl | hk := k.eq_zero_or_pos
  · simp [orbits, orbitCount]
  have := h k hk
  rw [trace_pow hA hk, trace_pow hB hk, Nat.cast_inj, ← Nat.cons_self_properDivisors hk.ne', sum_cons, sum_cons,
    sum_congr rfl fun d hd => by rw [ih d (Nat.mem_properDivisors.1 hd).2]] at this
  exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel this)

theorem IsEquivalence.orbits_eq (h : IsEquivalence A B R) (hA : Nonneg A) (hB : Nonneg B) : orbits A = orbits B :=
  (orbits_eq_iff_traces hA hB).2 fun _ => h.trace_eq

theorem Periods.length_pos [Nonempty ι] (h : ∀ i j, 2 ≤ (A ^ c) i j) : 0 < c := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine Nat.pos_of_ne_zero fun e => ?_
  simpa [e] using h i i

theorem Periods.many_paths [Nonempty ι] (hA : Nonneg A) (h : ∀ i j, 2 ≤ (A ^ c) i j) (a : ℕ) (hk : c * (a + 1) ≤ k)
    (i j : ι) : 2 ^ (a + 1) ≤ (A ^ k) i j := by
  induction k, hk using Nat.le_induction generalizing i with
  | base =>
    induction a with
    | zero => simpa using h i j
    | succ a ih =>
      rw [mul_add_one c (a + 1), pow_add A, pow_succ]
      exact (mul_le_mul ih (h j j) zero_le_two (hA.pow _ i j)).trans ((hA.pow _).le_mul (hA.pow _) i j j)
  | succ k _ ih =>
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (length_pos h)
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero
      (show (A * A ^ c) i i ≠ 0 by rw [← pow_succ']; exact (two_pos.trans_le (h i i)).ne')
    have edge : 1 ≤ A i l := (hA i l).lt_of_ne' (left_ne_zero_of_mul hl)
    rw [pow_succ' A]
    exact ((ih l).trans (le_mul_of_one_le_left (hA.pow k l j) edge)).trans (hA.le_mul (hA.pow k) i l j)

theorem Periods.exists_doublings (hc : 0 < c) (hk : 100 * (c + 1) ^ 2 ≤ k) :
    ∃ a, 2 * c * (a + 1) ≤ k ∧ k + 2 ≤ 2 ^ (a + 1) := by
  have big : 4 * c + 4 ≤ k / (2 * c) := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
  have square : ∀ b, 4 ≤ b → b * b ≤ 2 ^ b := Nat.le_induction le_rfl fun b hb ih => by rw [pow_succ]; nlinarith
  have low := Nat.mul_div_le k (2 * c)
  have high := Nat.lt_mul_div_succ k (show 0 < 2 * c by omega)
  generalize k / (2 * c) = b at *
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
  exact ⟨a, low, le_trans (by nlinarith) (square _ (by omega))⟩

theorem Periods.trace_growth [Nonempty ι] (hA : Nonneg A) (h : ∀ i j, 2 ≤ (A ^ c) i j) (hk : 100 * (c + 1) ^ 2 ≤ k)
    {d : ℕ} (hd : 2 * d ≤ k) : (k + 2) * (A ^ d).trace ≤ (A ^ k).trace := by
  obtain ⟨a, short, large⟩ := exists_doublings (length_pos h) hk
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ k by omega)
  rw [trace, mul_sum, pow_add A e]
  refine sum_le_sum fun i _ =>
    le_trans (mul_le_mul_of_nonneg_right ?_ (hA.pow d i i)) ((hA.pow e).le_mul (hA.pow d) i i i)
  exact le_trans (by exact_mod_cast large) (many_paths hA h a (by nlinarith) i i)

theorem Periods.trace_le_of_missing (hA : Nonneg A) (hk : 0 < k) (missing : orbits A k = 0) :
    (A ^ k).trace ≤ ∑ d ∈ k.properDivisors, (A ^ d).trace := by
  rw [trace_pow hA hk, ← Nat.cons_self_properDivisors hk.ne', sum_cons, missing, mul_zero, zero_add, Nat.cast_sum]
  refine sum_le_sum fun d hd => ?_
  have pos := Nat.pos_of_mem_properDivisors hd
  rw [trace_pow hA pos, ← Nat.cons_self_properDivisors pos.ne', sum_cons]
  omega

theorem orbits_pos_of_two_paths [Nonempty ι] (hA : Nonneg A) (h : ∀ i j, 2 ≤ (A ^ c) i j) (hk : 100 * (c + 1) ^ 2 ≤ k) :
    0 < orbits A k := by
  have some : 0 < (A ^ k).trace := by
    refine lt_of_lt_of_le (mul_pos (by omega) ?_) (Periods.trace_growth hA h hk (d := 0) k.zero_le)
    rw [pow_zero, trace_one]
    exact Int.natCast_pos.2 Fintype.card_pos
  refine Nat.pos_of_ne_zero fun missing => ?_
  have short (d) (hd : d ∈ k.properDivisors) : 2 * d ≤ k :=
    (Nat.mul_le_mul_right d (Nat.one_lt_div_of_mem_properDivisors hd)).trans (k.div_mul_le_self d)
  have few : (k + 2) * (A ^ k).trace ≤ k * (A ^ k).trace := calc
    _ ≤ (k + 2) * ∑ d ∈ k.properDivisors, (A ^ d).trace :=
      mul_le_mul_of_nonneg_left (Periods.trace_le_of_missing hA (lt_of_lt_of_le (by positivity) hk) missing) (by omega)
    _ ≤ #k.properDivisors • (A ^ k).trace := by
      rw [mul_sum]
      exact sum_le_card_nsmul _ _ _ fun d hd => Periods.trace_growth hA h hk (short d hd)
    _ ≤ k * (A ^ k).trace := by
      rw [nsmul_eq_mul]
      gcongr
      exact (card_le_card Nat.properDivisors_subset_divisors).trans k.card_divisors_le_self
  linarith

theorem Mixing.eventually_orbits_pos (h : Mixing A) : ∃ q, ∀ k, q ≤ k → 0 < orbits A k :=
  let ⟨hA, _, _, h⟩ := h; ⟨_, fun _ => orbits_pos_of_two_paths hA h⟩

theorem infinite_of_long_orbits {A : Matrix ι ι ℕ} (q : ℕ) (h : ∀ k, q ≤ k → 0 < orbitCount A k) :
    (edgeShift A).Infinite :=
  .of_image leastPeriod ((Set.Ioi_infinite q).mono fun k (hk : q < k) => (orbitCount_pos A hk.pos).1 (h k hk.le))
omit [Fintype ι] [DecidableEq ι] in

theorem two_le_of_infinite [Subsingleton ι] {A : Matrix ι ι ℕ} (infinite : (edgeShift A).Infinite) (i j : ι) :
    2 ≤ A i j := by
  refine by_contra fun h =>
    infinite ((Set.finite_singleton fun _ => (⟨i, j, 0⟩ : Edge ι)).subset fun y hy => funext fun s => ?_)
  have := (hy s).1
  rw [Subsingleton.elim (y s).src i, Subsingleton.elim (y s).tgt j] at this
  exact Edge.ext (Subsingleton.elim ..) (Subsingleton.elim ..) (show (y s).num = 0 by omega)

theorem Primitive.mixing [Nontrivial ι] {A : Matrix ι ι ℕ} (h : Primitive A) : Mixing (toInt A) := by
  obtain ⟨k, _, pos⟩ := primitive_iff.1 h
  obtain ⟨u, v, ne⟩ := exists_pair_ne ι
  refine ⟨nonneg_toInt A, ⟨u⟩, k + k, fun i j => ?_⟩
  rw [← toInt_pow, toInt_apply, pow_add, Matrix.mul_apply]
  exact Int.ofNat_le.2 <| le_trans (Nat.add_le_add (Nat.mul_pos (pos i u) (pos u j)) (Nat.mul_pos (pos i v) (pos v j)))
    ((sum_pair (f := fun l => (A ^ k) i l * (A ^ k) l j) ne).ge.trans (sum_le_sum_of_subset (subset_univ _)))

theorem mixing_toInt (A : Matrix ι ι ℕ) : Mixing (toInt A) ↔ InfiniteMixing A := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.eventually_orbits_pos
    obtain ⟨-, _, k, two⟩ := h
    refine ⟨primitive_iff.2 ⟨k, Periods.length_pos two, fun i j => ?_⟩, infinite_of_long_orbits q hq⟩
    have := two i j
    rw [← toInt_pow, toInt_apply] at this
    omega
  · rintro ⟨primitive, infinite⟩
    obtain ⟨x, -⟩ := infinite.nonempty
    obtain _ | _ := subsingleton_or_nontrivial ι
    · exact ⟨nonneg_toInt A, ⟨(x 0).src⟩, 1, fun i j => by
        rw [pow_one]; exact Int.ofNat_le.2 (two_le_of_infinite infinite i j)⟩
    · exact primitive.mixing
end SC16

-- Obstruction/RowSpans
namespace SC16.Wagoner
open Matrix
variable {ι κ ι' κ' ι'' κ'' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype ι''] [Fintype κ'']

structure RowBasis (M : Matrix ι κ ℤ) where
  index : Type
  [fintype : Fintype index]
  [decEq : DecidableEq index]
  rows : Matrix index κ ℤ
  independent : ∀ v, v ᵥ* rows = 0 → v = 0
  spans : ∃ U : Matrix ι index ℤ, M = U * rows
  inside : ∃ U : Matrix index ι ℤ, rows = U * M
instance {M : Matrix ι κ ℤ} (b : RowBasis M) : Fintype b.index := b.fintype
instance {M : Matrix ι κ ℤ} (b : RowBasis M) : DecidableEq b.index := b.decEq

theorem nonempty_rowBasis (M : Matrix ι κ ℤ) : Nonempty (RowBasis M) := by
  classical
  obtain ⟨n, b⟩ := (LinearMap.range M.vecMulLinear).basisOfPid (Pi.basisFun ℤ κ)
  let rows : Matrix (Fin n) κ ℤ := of fun i => (b i).1
  have combination (v : Fin n → ℤ) : v ᵥ* rows = (b.equivFun.symm v).1 := by
    rw [b.equivFun_symm_apply, vecMul_eq_sum, Submodule.coe_sum]; rfl
  choose U hU using fun i => (b i).2
  have coordinates (i : ι) : ∃ v, v ᵥ* rows = M i :=
    ⟨b.equivFun ⟨M i, Pi.single i 1, single_one_vecMul i M⟩, by rw [combination, b.equivFun.symm_apply_apply]⟩
  choose V hV using coordinates
  refine ⟨⟨Fin n, rows, fun v hv => ?_, ⟨of V, (funext hV).symm⟩, of U, funext fun i => (hU i).symm⟩⟩
  rwa [combination, Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at hv
noncomputable def rowBasis (M : Matrix ι κ ℤ) : RowBasis M := (nonempty_rowBasis M).some
abbrev standard (ι : Type) [Fintype ι] [DecidableEq ι] : RowBasis (1 : Matrix ι ι ℤ) :=
  ⟨ι, 1, by simp, ⟨1, by simp⟩, 1, by simp⟩

def Maps (M : Matrix ι κ ℤ) (D : Matrix κ κ' ℤ) (M' : Matrix ι' κ' ℤ) : Prop := ∃ D₁ : Matrix ι ι' ℤ, M * D = D₁ * M'
variable {M : Matrix ι κ ℤ} {M' : Matrix ι' κ' ℤ} {M'' : Matrix ι'' κ'' ℤ} {D : Matrix κ κ' ℤ} {D' : Matrix κ' κ'' ℤ}
omit [Fintype ι] in

theorem maps_one [DecidableEq κ'] (M : Matrix ι κ ℤ) (D : Matrix κ κ' ℤ) : Maps M D (1 : Matrix κ' κ' ℤ) :=
  ⟨_, (Matrix.mul_one _).symm⟩
noncomputable def restrict (L : RowBasis M) (L' : RowBasis M') (D : Matrix κ κ' ℤ) : Matrix L.index L'.index ℤ :=
  Classical.epsilon fun X => X * L'.rows = L.rows * D

theorem restrict_eq {L : RowBasis M} {L' : RowBasis M'} {X : Matrix L.index L'.index ℤ} (h : X * L'.rows = L.rows * D) :
    restrict L L' D = X := by
  have e : restrict L L' D * L'.rows = L.rows * D :=
    Classical.epsilon_spec (p := fun X => X * L'.rows = L.rows * D) ⟨X, h⟩
  rw [← h, ← sub_eq_zero, ← Matrix.sub_mul] at e
  exact sub_eq_zero.1 (funext fun i => L'.independent _ (congrFun e i))

theorem Maps.restrict_mul (h : Maps M D M') (L : RowBasis M) (L' : RowBasis M') :
    restrict L L' D * L'.rows = L.rows * D := by
  obtain ⟨D₁, h⟩ := h
  obtain ⟨U, hU⟩ := L.inside
  obtain ⟨U', hU'⟩ := L'.spans
  have : U * D₁ * U' * L'.rows = L.rows * D := by
    rw [Matrix.mul_assoc, ← hU', hU, Matrix.mul_assoc, Matrix.mul_assoc, h]
  rwa [restrict_eq this]

theorem restrict_comp (L : RowBasis M) (L' : RowBasis M') (L'' : RowBasis M'') (h : Maps M D M') (h' : Maps M' D' M'')
    {DD : Matrix κ κ'' ℤ} (e : M * (D * D') = M * DD) : restrict L L' D * restrict L' L'' D' = restrict L L'' DD := by
  obtain ⟨U, hU⟩ := L.inside
  refine (restrict_eq ?_).symm
  rw [Matrix.mul_assoc, h'.restrict_mul, ← Matrix.mul_assoc, h.restrict_mul, hU]
  simp only [Matrix.mul_assoc, e]

theorem restrict_standard [DecidableEq κ] [DecidableEq κ'] (D : Matrix κ κ' ℤ) :
    restrict (standard κ) (standard κ') D = D :=
  restrict_eq ((Matrix.mul_one D).trans (Matrix.one_mul D).symm)
end SC16.Wagoner

-- Obstruction/Wagoner
namespace SC16.Wagoner
open Matrix
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]


@[simp] def bridge (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (j i : ℕ) :=
  fromBlocks (A ^ j) R S (B ^ i)

@[simp] def diag (X : Matrix ι μ ℤ) (Y : Matrix κ κ ℤ) := fromBlocks X 0 0 Y
section
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l : ℕ}

theorem maps_first (A : Matrix ι ι ℤ) (B R) (S : Matrix κ ι ℤ) (l : ℕ) :
    Maps (1 : Matrix ι ι ℤ) (fromCols 1 R) (bridge A B R S 0 l) :=
  ⟨fromCols 1 0, by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc]⟩

theorem maps_forward (h : IsShiftEquivalence A B R S l) (j i : ℕ) :
    Maps (bridge A B R S j (i + 1)) (diag A 1) (bridge A B R S (j + 1) i) :=
  ⟨diag 1 B, by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc, h.BS, pow_succ A, pow_succ' B]⟩

theorem maps_back (h : IsShiftEquivalence A B R S l) (j i : ℕ) :
    Maps (bridge A B R S (j + 1) i) (diag 1 B) (bridge A B R S j (i + 1)) :=
  ⟨diag A 1, by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc, h.AR, pow_succ' A, pow_succ B]⟩

theorem signedStep (RS : R * S = A) (SR : S * R = B) : SignedSteps A B R :=
  .step S (fun _ _ => trivial) (fun _ _ => trivial) RS SR

theorem signedSteps_tail (h : IsShiftEquivalence A B R S l) (F : ∀ j i, RowBasis (bridge A B R S j i)) (i j : ℕ)
    (lag : j + i = l) :
    SignedSteps (restrict (F j i) (F j i) (diag A B)) B (restrict (F j i) (standard κ) (fromRows 0 1)) := by
  induction i generalizing j with
  | zero =>
    obtain rfl : j = l := lag
    have back : Maps (1 : Matrix κ κ ℤ) (fromCols (B * S) B) (bridge A B R S j 0) := ⟨fromCols 0 B, by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc]⟩
    exact signedStep (restrict_comp _ (standard κ) _ (maps_one _ _) back (by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc, ← h.RS, h.BS]))
      ((restrict_comp (standard κ) _ (standard κ) back (maps_one _ _) (by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc])).trans (restrict_standard B))
  | succ i ih =>
    have forward := maps_forward h j i
    have back := maps_back h j i
    rw [← restrict_comp _ (F (j + 1) i) _ forward (maps_one _ (fromRows 0 1)) (by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc]) (DD := fromRows 0 1)]
    exact .trans (signedStep (restrict_comp _ _ _ forward back (by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc])) (restrict_comp _ _ _ back forward (by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc])))
      (ih (j + 1) (by omega))

theorem signedSteps (h : IsShiftEquivalence A B R S l) : SignedSteps A B R := by
  let F j i := rowBasis (bridge A B R S j i)
  have into := maps_first A B R S l
  have back := maps_one (bridge A B R S 0 l) (fromRows A 0)
  have first := signedStep
    ((restrict_comp (standard ι) (F 0 l) (standard ι) into back (by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc])).trans (restrict_standard A))
    (restrict_comp _ (standard ι) _ back into (DD := diag A B) (by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc, ← h.SR, h.AR]))
  have all := Steps.trans first (signedSteps_tail h F l 0 (zero_add l))
  rwa [restrict_comp (standard ι) _ (standard κ) into (maps_one _ _) (DD := R) (by simp [fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_assoc]), restrict_standard] at all
end
end SC16.Wagoner

-- PolynomialGraphs/IntegerMatrices
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ : Type}

def toSeries (A : Matrix ι κ ℤ) : Matrix ι κ Series := A.map (C : ℤ →+* Series)

theorem toSeries_apply (A : Matrix ι κ ℤ) (i : ι) (j : κ) : toSeries A i j = C (A i j) := rfl

theorem toSeries_polys (A : Matrix ι κ ℤ) : MatrixIn polys (toSeries A) := fun _ _ => C_mem_polys _

theorem Nonneg.toSeries {A : Matrix ι κ ℤ} (h : Nonneg A) : EntriesNonneg (toSeries A) := fun i j => C_nonneg (h i j)

theorem toSeries_mul [Fintype ι] (A : Matrix τ ι ℤ) (B : Matrix ι κ ℤ) : toSeries (A * B) = toSeries A * toSeries B :=
  Matrix.map_mul

@[simp] theorem toSeries_one [DecidableEq ι] : toSeries (1 : Matrix ι ι ℤ) = 1 := map_one_matrix _
variable [Fintype ι] [DecidableEq ι]

def presentationOf (A : Matrix ι ι ℤ) : SeriesMatrix ι := 1 - (X : Series) • toSeries A

theorem one_sub_presentationOf (A : Matrix ι ι ℤ) (i j : ι) : (1 - presentationOf A) i j = X * C (A i j) := by
  rw [presentationOf, sub_sub_cancel]; rfl

theorem acyclic_presentationOf (A : Matrix ι ι ℤ) : Acyclic (presentationOf A) :=
  acyclic_of_const fun i j => by rw [one_sub_presentationOf]; simp

theorem plain_presentationOf {A : Matrix ι ι ℤ} (h : ∀ i j, 0 ≤ A i j) : Plain (presentationOf A) :=
  ⟨MatrixIn.one.sub fun _ _ => mul_mem X_mem_polys (C_mem_polys _),
    fun i j => by rw [one_sub_presentationOf]; exact mul_nonneg X_nonneg (C_nonneg (h i j)),
    fun i j => by rw [one_sub_presentationOf]; simp⟩

theorem coeff_presentationOf_inv (A : Matrix ι ι ℤ) (k : ℕ) (i j : ι) :
    coeff k ((presentationOf A)⁻¹ i j) = (A ^ k) i j := by
  induction k generalizing i with
  | zero =>
    rw [(acyclic_presentationOf A).inv_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, one_sub_presentationOf, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [(acyclic_presentationOf A).inv_eq, pow_succ']
    simp only [Matrix.add_apply, Matrix.mul_apply, one_sub_presentationOf, map_add, map_sum, mul_assoc,
      coeff_succ_X_mul, coeff_C_mul, ih, Matrix.one_apply]
    split_ifs <;> simp [coeff_one]

theorem SameModRows.eq_mul_pow [Fintype τ] {A : Matrix ι ι ℤ} {R R' : Matrix τ ι ℤ} {a b : ℕ}
    (h : SameModRows (presentationOf A) ((X ^ a : Series) • toSeries R) ((X ^ b : Series) • toSeries R')) :
    ∃ k l : ℕ, R * A ^ k = R' * A ^ l := by
  obtain ⟨Y, hY, h⟩ := h
  obtain ⟨n, hn⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_all.2 fun j => mem_polys.1 (hY i j))
  have paths (R : Matrix τ ι ℤ) (a k : ℕ) (i : τ) (j : ι) :
      coeff (k + a) (((X ^ a : Series) • toSeries R * (presentationOf A)⁻¹) i j) = (R * A ^ k) i j := by
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, coeff_X_pow_mul]
    simp only [Matrix.mul_apply, map_sum, toSeries_apply, coeff_C_mul, coeff_presentationOf_inv]
  refine ⟨n + b, n + a, Matrix.ext fun i j => ?_⟩
  rw [← paths R a, ← paths R' b, h, Matrix.add_mul, Matrix.mul_assoc Y, (acyclic_presentationOf A).mul_inv,
    Matrix.mul_one, Matrix.add_apply, map_add, hn _ (by omega), add_zero, add_right_comm]

theorem Mixing.exists_path_to {A : Matrix ι ι ℤ} (hA : Mixing A) (k : ℕ) (j : ι) : ∃ i, 1 ≤ (A ^ k) i j := by
  obtain ⟨c, two⟩ := hA.two_paths
  obtain _ | c := c
  · simpa using two j j
  induction k with
  | zero => exact ⟨j, by simp⟩
  | succ k ih =>
    obtain ⟨l, path⟩ := ih
    have cycle := (two_pos.trans_le (two l l)).ne'
    rw [pow_succ, Matrix.mul_apply] at cycle
    obtain ⟨i, -, last⟩ := exists_ne_zero_of_sum_ne_zero cycle
    have edge : 1 ≤ A i l := lt_of_le_of_ne' (hA.nonneg i l) (right_ne_zero_of_mul last)
    rw [pow_succ']
    exact ⟨i, (one_le_mul_of_one_le_of_one_le edge path).trans (hA.nonneg.le_mul (hA.nonneg.pow k) i l j)⟩

theorem Mixing.exists_many_paths {A : Matrix ι ι ℤ} (hA : Mixing A) (n : ℕ) : ∃ k, ∀ i j, (n : ℤ) < (A ^ k) i j := by
  obtain ⟨c, two⟩ := hA.two_paths
  induction n with
  | zero => exact ⟨c, fun i j => lt_of_lt_of_le (by simp) (two i j)⟩
  | succ n ih =>
    obtain ⟨k, many⟩ := ih
    refine ⟨k + c, fun i j => ?_⟩
    rw [pow_add]
    push_cast
    nlinarith [(hA.nonneg.pow k).le_mul (hA.nonneg.pow c) i j j, many i j, two j j]

theorem Mixing.rich {A : Matrix ι ι ℤ} (hA : Mixing A) : Rich (presentationOf A) := by
  refine ⟨plain_presentationOf hA.nonneg, fun i j => grows_iff.2 fun b => ?_⟩
  obtain ⟨n, many⟩ := hA.exists_many_paths b.toNat
  refine eventually_atTop.2 ⟨n, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l, last⟩ := hA.exists_path_to k j
  rw [coeff_presentationOf_inv, pow_add]
  calc b ≤ (A ^ n) i l := (Int.self_le_toNat b).trans (many i l).le
    _ ≤ (A ^ n) i l * (A ^ k) l j := le_mul_of_one_le_right (hA.nonneg.pow n i l) last
    _ ≤ (A ^ n * A ^ k) i j := (hA.nonneg.pow n).le_mul (hA.nonneg.pow k) i l j
end
end SC16

-- PolynomialGraphs/Moves/MatrixClasses
namespace SC16.Moves
open PowerSeries Matrix Finset
noncomputable section
variable {ι κ μ ν τ : Type}

def natMatrix (A : Matrix ι κ ℕ) : Matrix ι κ Series := A.map fun a => C (a : ℤ)

theorem natMatrix_apply (A : Matrix ι κ ℕ) (i j) : natMatrix A i j = C (A i j : ℤ) := rfl

theorem natMatrix_polys (A : Matrix ι κ ℕ) : MatrixIn polys (natMatrix A) := fun _ _ => C_mem_polys _

@[simp] theorem natMatrix_zero : natMatrix (0 : Matrix ι κ ℕ) = 0 := Matrix.ext fun i j => by simp [natMatrix_apply]

theorem natMatrix_diagonal [DecidableEq ι] (d : ι → ℕ) : natMatrix (diagonal d) = diagonal fun i => C (d i : ℤ) :=
  diagonal_map (by simp)

@[simp] theorem natMatrix_one [DecidableEq ι] : natMatrix (1 : Matrix ι ι ℕ) = 1 := by
  simpa using natMatrix_diagonal fun _ : ι => 1

theorem natMatrix_add (A B : Matrix ι κ ℕ) : natMatrix (A + B) = natMatrix A + natMatrix B :=
  Matrix.map_add _ (by simp) A B

theorem natMatrix_mul [Fintype κ] (A : Matrix ι κ ℕ) (B : Matrix κ μ ℕ) :
    natMatrix (A * B) = natMatrix A * natMatrix B :=
  Matrix.map_mul (f := C.comp (Nat.castRingHom ℤ))

theorem natMatrix_fromRows (A : Matrix ι μ ℕ) (B : Matrix κ μ ℕ) :
    natMatrix (fromRows A B) = fromRows (natMatrix A) (natMatrix B) :=
  fromRows_map ..

theorem natMatrix_fromCols (A : Matrix μ ι ℕ) (B : Matrix μ κ ℕ) :
    natMatrix (fromCols A B) = fromCols (natMatrix A) (natMatrix B) :=
  fromCols_map ..

theorem natMatrix_blocks (A : Matrix ι μ ℕ) (B : Matrix ι ν ℕ) (A' : Matrix κ μ ℕ) (B' : Matrix κ ν ℕ) :
    natMatrix (fromBlocks A B A' B') = fromBlocks (natMatrix A) (natMatrix B) (natMatrix A') (natMatrix B') :=
  fromBlocks_map ..

def NoCycles (M : Matrix κ κ ℕ) : Prop := ∃ h : κ → ℕ, ∀ i j, h i ≤ h j → M i j = 0

theorem NoCycles.zero : NoCycles (0 : Matrix κ κ ℕ) := ⟨0, fun _ _ _ => rfl⟩

theorem eq_of_add_cancel {a b c d : Matrix ι κ ℕ} (h : a = b) (h' : c + b = d + a) : c = d :=
  add_right_cancel (h ▸ h')
variable [Fintype ι] [Fintype κ] [Fintype μ] {M : Matrix κ κ ℕ} {M' : Matrix μ μ ℕ}

theorem NoCycles.blocks (h : NoCycles M) (h' : NoCycles M') (B : Matrix κ μ ℕ) : NoCycles (fromBlocks M B 0 M') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨Sum.elim (fun i => f i + univ.sup g + 1) g, ?_⟩
  rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
  · exact hf i j (by omega)
  · have := le_sup (f := g) (mem_univ j); omega
  · rfl
  · exact hg i j hij

theorem NoCycles.isNilpotent [DecidableEq κ] (hM : NoCycles M) : IsNilpotent M :=
  let ⟨_, down⟩ := hM; nilpotent_of_heights down

theorem NoCycles.star (hM : NoCycles M) :
    ∃ G : Matrix κ κ ℕ, ∀ {ν : Type} (V Z : Matrix κ ν ℕ), Z = V + M * Z ↔ Z = G * V := by
  classical
  obtain ⟨n, hn⟩ := hM.isNilpotent
  have h0 : ∑ i ∈ range n, M ^ i = 1 + ∑ i ∈ range n, M ^ (i + 1) := by
    have := sum_range_succ' (M ^ ·) n
    rwa [sum_range_succ, hn, add_zero, pow_zero, add_comm] at this
  obtain ⟨G, h1, h2⟩ : ∃ G, G = 1 + M * G ∧ G = 1 + G * M :=
    ⟨∑ i ∈ range n, M ^ i, by simpa only [pow_succ', Finset.mul_sum] using h0,
      by simpa only [pow_succ, Finset.sum_mul] using h0⟩
  refine ⟨G, fun V Z => ⟨fun h => ?_, ?_⟩⟩
  · have e : (1 + G * M) * Z = G * (V + M * Z) := by rw [← h2, ← h]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc] at e
    exact eq_of_add_cancel rfl e
  · rintro rfl
    conv_lhs => rw [h1, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]

theorem NoCycles.solve (hM : NoCycles M) (V : Matrix κ ν ℕ) : ∃ Z : Matrix κ ν ℕ, Z = V + M * Z := by
  obtain ⟨G, hG⟩ := hM.star
  exact ⟨_, (hG V _).2 rfl⟩

structure MatrixClass (τ : Type) where
  has : ∀ {ι : Type} [Fintype ι], Matrix ι ι ℕ → Matrix τ ι Series → Prop
  step : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (R : Matrix ι κ ℕ) (Q : Matrix κ ι ℕ) (m : Matrix τ ι Series),
    has (R * Q) m ↔ has (Q * R) (m * natMatrix R)
  congr : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℕ} {m m' : Matrix τ ι Series},
    SameModRows (1 - (X : Series) • natMatrix L) (m) (m') → has L m → has L m'
variable (I : MatrixClass τ)

theorem MatrixClass.swap {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series}
    (R : Matrix ι κ ℕ) (Q : Matrix κ ι ℕ) (hA : R * Q = A) (hB : Q * R = B) (hm : m * natMatrix R = m') :
    I.has A m ↔ I.has B m' := by
  subst hA hB hm; exact I.step R Q m

theorem MatrixClass.drop (hM : NoCycles M) (U : Matrix κ ι ℕ) (E : Matrix ι ι ℕ) (m : Matrix τ ι Series) :
    I.has (fromBlocks M U 0 E) (fromCols 0 m) ↔ I.has E m := by
  classical
  obtain ⟨h, hh⟩ := hM
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Matrix κ κ ℕ, ∀ n, P n = diagonal fun i => if h i < n then 1 else 0 := ⟨_, fun _ => rfl⟩
  have key : ∀ n, I.has (fromBlocks (P n * M) (P n * U) 0 E) (fromCols 0 m) ↔ I.has E m := fun n => by
    induction n with
    | zero =>
      exact I.swap (fromRows (0 : Matrix κ ι ℕ) 1) (fromCols 0 E) (by rw [fromRows_mul_fromCols]; simp [hP])
        (by simp [fromCols_mul_fromRows]) (by simp [natMatrix_fromRows, fromCols_mul_fromRows])
    | succ n ih =>
      have h1 : P (n + 1) * M * P n = P (n + 1) * M := Matrix.ext fun i j => by
        have := hh i j
        simp only [hP, mul_diagonal, diagonal_mul]; split_ifs <;> omega
      have h2 : P n * P (n + 1) = P n := by
        simp only [hP, diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> omega
      exact (I.swap (fromBlocks (P n) 0 0 1) (fromBlocks (P (n + 1) * M) (P (n + 1) * U) 0 E)
        (by simp [fromBlocks_multiply, ← Matrix.mul_assoc, h2]) (by simp [fromBlocks_multiply, h1])
        (by simp [natMatrix_blocks, fromCols_mul_fromBlocks])).symm.trans ih
  have : P (univ.sup h + 1) = 1 := by
    rw [hP, ← diagonal_one]; congr 1; funext i; exact if_pos (Nat.lt_succ_of_le (le_sup (mem_univ i)))
  simpa only [this, Matrix.one_mul] using key (univ.sup h + 1)

theorem MatrixClass.delay (E : Matrix ι ι ℕ) (m : Matrix τ ι Series) :
    ∃ (p : Matrix (ι ⊕ ι) ι ℕ) (q : Matrix ι (ι ⊕ ι) ℕ) (F : Matrix (ι ⊕ ι) (ι ⊕ ι) ℕ) (m' : Matrix τ (ι ⊕ ι) Series),
    ∀ {κ : Type} [Fintype κ] (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ) (V : Matrix ι κ ℕ),
      I.has (fromBlocks M U V E) (fromCols 0 m) ↔
      I.has (fromBlocks M (U * q) (p * V * M) (p * (V * U) * q + F)) (fromCols 0 m') := by
  classical
  refine ⟨fromRows 1 0, fromCols 0 1, fromRows (0 : Matrix ι ι ℕ) 1 * fromCols 1 E, m * natMatrix (fromCols 1 E),
    fun M U V => I.swap (fromBlocks M (U * fromCols (0 : Matrix ι ι ℕ) 1) 0 (fromCols 1 E))
      (fromBlocks 1 0 (fromRows 1 (0 : Matrix ι ι ℕ) * V) (fromRows 0 1)) ?_ ?_ ?_⟩
  · simp [fromBlocks_multiply, mul_fromCols, ← Matrix.mul_assoc, fromCols_mul_fromRows]
  · simp [fromBlocks_multiply, Matrix.mul_assoc]
  · simp [natMatrix_blocks, fromCols_mul_fromBlocks]

theorem MatrixClass.paths [DecidableEq κ] [DecidableEq μ] (hM : NoCycles M) (hM' : NoCycles M') (E : Matrix ι ι ℕ)
    (m : Matrix τ ι Series) {U : Matrix κ ι ℕ} {V : Matrix ι κ ℕ} {U' : Matrix μ ι ℕ} {V' : Matrix ι μ ℕ}
    (h : ∀ k : ℕ, V * M ^ k * U = V' * M' ^ k * U') :
    I.has (fromBlocks M U V E) (fromCols 0 m) ↔ I.has (fromBlocks M' U' V' E) (fromCols 0 m) := by
  obtain ⟨n, h1, h2⟩ : ∃ n : ℕ, V * M ^ n = 0 ∧ V' * M' ^ n = 0 := by
    obtain ⟨a, ha⟩ := hM.isNilpotent
    obtain ⟨b, hb⟩ := hM'.isNilpotent
    exact ⟨a + b, by simp [pow_add, ha], by simp [pow_add, hb]⟩
  induction n generalizing ι with
  | zero =>
    rw [pow_zero, Matrix.mul_one] at h1 h2
    rw [h1, h2, I.drop hM, I.drop hM']
  | succ n ih =>
    obtain ⟨p, q, F, m', hF⟩ := I.delay E m
    have h0 : V * U = V' * U' := by simpa using h 0
    rw [hF M, hF M', h0]
    refine ih _ _ (fun k => ?_) ?_ ?_
    · simpa only [pow_succ', Matrix.mul_assoc] using congrArg (fun Y : Matrix ι ι ℕ => p * Y * q) (h (k + 1))
    · rw [Matrix.mul_assoc, ← pow_succ', Matrix.mul_assoc, h1, Matrix.mul_zero]
    · rw [Matrix.mul_assoc, ← pow_succ', Matrix.mul_assoc, h2, Matrix.mul_zero]

theorem MatrixClass.returns [DecidableEq κ] [DecidableEq μ] (hM : NoCycles M) (hM' : NoCycles M')
    (m : Matrix τ ι Series) {U : Matrix κ ι ℕ} {Z : Matrix ι κ ℕ} {U' : Matrix μ ι ℕ} {Z' : Matrix ι μ ℕ}
    (h : ∀ k : ℕ, Z * M ^ k * U = Z' * M' ^ k * U') :
    I.has (M + U * Z) (m * natMatrix Z) ↔ I.has (M' + U' * Z') (m * natMatrix Z') := by
  have e : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ) (Z : Matrix ι κ ℕ),
      I.has (M + U * Z) (m * natMatrix Z) ↔ I.has (fromBlocks M U (Z * M) (Z * U)) (fromCols 0 m) := fun M U Z =>
    (I.swap (fromRows 1 Z) (fromCols M U) (by simp [fromRows_mul_fromCols]) (by simp [fromCols_mul_fromRows])
      (by simp [natMatrix_fromRows, fromCols_mul_fromRows])).symm
  have h0 : Z * U = Z' * U' := by simpa using h 0
  rw [e, e, h0]
  exact I.paths hM hM' _ m fun k => by simpa only [pow_succ', Matrix.mul_assoc] using h (k + 1)
end
end SC16.Moves

-- PolynomialGraphs/Moves/Recodings
namespace SC16.Moves
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {s : ι → Prop} {N x y : SeriesMatrix ι} {P : SeriesMatrix ι → Prop}

def Cut (s : ι → Prop) (x : SeriesMatrix ι) : Prop := MatrixIn polys x ∧ ∀ i j, x i j ≠ 0 → s i ∧ ¬ s j

theorem Cut.mul (hx : Cut s x) (hy : Cut s y) : x * y = 0 := Matrix.ext fun i j => sum_eq_zero fun k _ =>
  by_contra fun h => (hx.2 i k (left_ne_zero_of_mul h)).2 (hy.2 k j (right_ne_zero_of_mul h)).1

theorem Cut.mono (hx : Cut s x) (h : ∀ k i j, coeff k (x i j) = 0 → coeff k (y i j) = 0) : Cut s y :=
  ⟨fun i j => mem_polys.2 ((mem_polys.1 (hx.1 i j)).mono fun k => h k i j),
    fun i j h0 => hx.2 i j fun h1 => h0 (PowerSeries.ext fun k => by simpa [h1] using h k i j)⟩

theorem Cut.comp (hx : Cut s (x - y)) (hy : Cut s y) (N : SeriesMatrix ι) :
    (1 + (x - y)) * ((1 + y) * N) = (1 + x) * N := by
  rw [← mul_assoc, mul_add, add_mul _ _ y, hx.mul hy]; congr 1; noncomm_ring

theorem entriesNonneg_iff : EntriesNonneg x ↔ ∀ k i j, 0 ≤ coeff k (x i j) :=
  ⟨fun h k i j => coeff_nonneg (h i j) k, fun h i j => nonneg_iff_coeff.2 fun k => h k i j⟩

theorem coeff_sub_apply (x y : SeriesMatrix ι) (k i j) : coeff k ((x - y) i j) = coeff k (x i j) - coeff k (y i j) :=
  map_sub _ _ _

theorem coeff_move (x N : SeriesMatrix ι) (k i j) : coeff k ((1 - (1 + x) * N) i j) =
    coeff k ((1 - N) i j) - coeff k (x i j) + coeff k ((x * (1 - N)) i j) := by
  rw [show 1 - (1 + x) * N = 1 - N - x + x * (1 - N) by noncomm_ring, Matrix.add_apply, map_add, coeff_sub_apply]

theorem exists_coeff (f : ℕ → ι → ι → ℤ) : ∃ y : SeriesMatrix ι, ∀ k i j, coeff k (y i j) = f k i j :=
  ⟨of fun i j => PowerSeries.mk fun k => f k i j, fun k i j => by simp⟩

theorem exists_degree (h : MatrixIn polys x) : ∃ K, ∀ k, K ≤ k → ∀ i j, coeff k (x i j) = 0 :=
  eventually_atTop.1 (eventually_all.2 fun i => eventually_all.2 fun j => mem_polys.1 (h i j))

structure Recodable (N x : SeriesMatrix ι) : Prop where
  presentation : Presentation N
  polys : MatrixIn polys x
  separated : Separated x
  nonneg : EntriesNonneg x
  rest : EntriesNonneg (1 - N - x)

theorem Recodable.transpose (h : Recodable N x) : Recodable Nᵀ xᵀ :=
  ⟨h.presentation.transpose, h.polys.transpose, h.separated.transpose, h.nonneg.transpose,
    by simpa using h.rest.transpose⟩

theorem Recodable.edges_row (h : Recodable N x) : 1 - (1 + x) * N = (1 + x) * (1 - N - x) := by
  rw [← sub_zero (1 - _ * N), ← h.separated.mul_self]; noncomm_ring

theorem Recodable.edges_col (h : Recodable N x) : 1 - N * (1 + x) = (1 - N - x) * (1 + x) := by
  rw [← sub_zero (1 - N * _), ← h.separated.mul_self]; noncomm_ring

theorem Recodable.row (h : Recodable N x) : Presentation ((1 + x) * N) := by
  obtain ⟨⟨_, nonneg, height, down⟩, _, -, hx, rest⟩ := h
  have edges : 1 - (1 + x) * N = 1 - N - x + x * (1 - N) := by noncomm_ring
  have down_x : Descends height height x := fun i j hij => by
    have lower := entriesNonneg_iff.1 hx 0 i j
    have upper := entriesNonneg_iff.1 rest 0 i j
    rw [coeff_sub_apply] at upper
    rw [coeff_zero_eq_constantCoeff] at lower upper
    have := down i j hij
    omega
  have down_rest : Descends height height (1 - N - x) := fun i j hij => by
    rw [Matrix.sub_apply, map_sub, down i j hij, down_x i j hij, sub_zero]
  exact ⟨by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks), edges ▸ rest.add (hx.mul nonneg), height, edges ▸ down_rest.add (down_x.mul down)⟩

theorem Recodable.col (h : Recodable N x) : Presentation (N * (1 + x)) := by simpa using h.transpose.row.transpose

theorem exists_edge (hN : Presentation N) (hx : EntriesNonneg x) (h : EntriesNonneg (1 - (1 + x) * N)) (h0 : x ≠ 0) :
    ∃ k i j, 0 < coeff k (x i j) ∧ 0 < coeff k ((1 - N) i j) := by
  by_contra! disjoint
  have below : EntriesNonneg (x * (1 - N) - x) := entriesNonneg_iff.2 fun k i j => by
    have after := entriesNonneg_iff.1 h k i j
    have := entriesNonneg_iff.1 (hx.mul hN.nonneg) k i j
    have := disjoint k i j
    rw [coeff_move] at after
    rw [coeff_sub_apply]; omega
  have nonpos := below.mul (hN.acyclic.inv_nonneg hN.nonneg)
  rw [show (x * (1 - N) - x) * N⁻¹ = -(x * (N * N⁻¹)) by noncomm_ring, hN.acyclic.mul_inv, mul_one] at nonpos
  exact h0 (Matrix.ext fun i j => le_antisymm (neg_nonneg.1 (nonpos i j)) (hx i j))

theorem exists_recoding (hN : Presentation N) (hc : Cut s x) (hx : EntriesNonneg x)
    (h : EntriesNonneg (1 - (1 + x) * N)) (h0 : x ≠ 0) : ∃ y, Recodable N y ∧
      (∀ k i j, 0 ≤ coeff k (y i j) ∧ coeff k (y i j) ≤ coeff k (x i j)) ∧ ∃ k i j, 0 < coeff k (y i j) := by
  obtain ⟨y, hy⟩ := exists_coeff fun k i j => min (coeff k (x i j)) (coeff k ((1 - N) i j))
  have between (k i j) : 0 ≤ coeff k (y i j) ∧ coeff k (y i j) ≤ coeff k (x i j) := by
    rw [hy]; exact ⟨le_min (coeff_nonneg (hx i j) k) (coeff_nonneg (hN.nonneg i j) k), min_le_left ..⟩
  have cut : Cut s y := hc.mono fun k i j _ => by have := between k i j; omega
  have rest : EntriesNonneg (1 - N - y) := entriesNonneg_iff.2 fun k i j => by rw [coeff_sub_apply, hy]; omega
  obtain ⟨k, i, j, _, _⟩ := exists_edge hN hx h h0
  exact ⟨y, ⟨hN, cut.1, ⟨s, cut.2⟩, entriesNonneg_iff.2 fun k i j => (between k i j).1, rest⟩, between,
    k, i, j, by rw [hy]; omega⟩

def KeptByRecodings (P : SeriesMatrix ι → Prop) : Prop :=
  ∀ N x : SeriesMatrix ι, Recodable N x → (P N ↔ P ((1 + x) * N))

theorem KeptByRecodings.nonneg_move (hP : KeptByRecodings P) (hN : Presentation N) (hc : Cut s x) (hx : EntriesNonneg x)
    (h : EntriesNonneg (1 - (1 + x) * N)) : P N ↔ P ((1 + x) * N) := by
  obtain ⟨K, degree⟩ := exists_degree hc.1
  induction sum : ∑ a : Fin K × ι × ι, (coeff a.1 (x a.2.1 a.2.2)).toNat using Nat.strong_induction_on
    generalizing N x with | _ n ih => ?_
  by_cases h0 : x = 0
  · rw [h0, add_zero, one_mul]
  obtain ⟨y, recodable, between, k, i, j, pos⟩ := exists_recoding hN hc hx h h0
  have zero (k i j) (_ : coeff k (x i j) = 0) : coeff k ((x - y) i j) = 0 := by
    have := between k i j; rw [coeff_sub_apply]; omega
  have nonneg : EntriesNonneg (x - y) := entriesNonneg_iff.2 fun k i j => by
    have := between k i j; rw [coeff_sub_apply]; omega
  have smaller : ∑ a : Fin K × ι × ι, (coeff a.1 ((x - y) a.2.1 a.2.2)).toNat < n := by
    have := between k i j
    have low : k < K := not_le.1 fun high => by have := degree k high i j; omega
    rw [← sum]
    refine sum_lt_sum (fun a _ => ?_) ⟨(⟨k, low⟩, i, j), mem_univ _, ?_⟩
    · have := between a.1 a.2.1 a.2.2
      rw [coeff_sub_apply]; omega
    · change (coeff k ((x - y) i j)).toNat < (coeff k (x i j)).toNat
      rw [coeff_sub_apply]; omega
  have cut : Cut s y := hc.mono fun k i j _ => by have := between k i j; omega
  rw [← (hc.mono zero).comp cut] at h ⊢
  exact (hP N y recodable).trans
    (ih _ smaller recodable.row (hc.mono zero) nonneg h (fun k hk i j => zero k i j (degree k hk i j)) rfl)

structure RecodingInvariant (τ : Type) where
  holds : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], SeriesMatrix ι → Matrix τ ι Series → Prop
  row : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N x : SeriesMatrix ι} {m : Matrix τ ι Series},
    Recodable N x → (holds N m ↔ holds ((1 + x) * N) m)
  col : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N x : SeriesMatrix ι} {m : Matrix τ ι Series},
    Recodable N x → MatrixIn polys m → (holds N m ↔ holds (N * (1 + x)) (m * (1 + x)))
  pad : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι}
    {m : Matrix τ ι Series} (e : ι ↪ κ), Presentation N → (holds N m ↔ holds (pad e N) (padCols e m))
  congr : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : SeriesMatrix ι} {m m' : Matrix τ ι Series},
    SameModRows (N) (m) (m') → holds N m → holds N m'
end
end SC16.Moves

-- PolynomialGraphs/Moves/UnitEdges
namespace SC16.Moves
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ μ ν : Type}

theorem coeff_zero_split (D : Matrix ι κ ℕ) (B : Matrix ι κ Series) (i j) :
    coeff 0 ((natMatrix D + (X : Series) • B) i j) = D i j := by
  change coeff 0 (C (D i j : ℤ) + X * B i j) = _
  rw [map_add, coeff_zero_C, coeff_zero_X_mul, add_zero]

theorem coeff_succ_split (D : Matrix ι κ ℕ) (B : Matrix ι κ Series) (k i j) :
    coeff (k + 1) ((natMatrix D + (X : Series) • B) i j) = coeff k (B i j) := by
  change coeff (k + 1) (C (D i j : ℤ) + X * B i j) = _
  rw [map_add, coeff_succ_C, coeff_succ_X_mul, zero_add]
variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def Realization (A : SeriesMatrix ι) (D : Matrix ι ι ℕ) (V : Matrix ι κ ℕ) (M : Matrix κ κ ℕ)
    (U : Matrix κ ι ℕ) : Prop :=
  NoCycles M ∧ ∃ Y : Matrix κ ι Series,
    Y = (X : Series) • (natMatrix U + natMatrix M * Y) ∧ A = natMatrix D + natMatrix V * Y
variable {A A' x : SeriesMatrix ι} {D D' : Matrix ι ι ℕ} {V Z : Matrix ι κ ℕ} {M : Matrix κ κ ℕ} {U : Matrix κ ι ℕ}
  {V' : Matrix ι μ ℕ} {M' : Matrix μ μ ℕ} {U' : Matrix μ ι ℕ}

theorem Realization.tail (h : Realization A D V M U) :
    ∃ B, A = natMatrix D + (X : Series) • B ∧ Realization B (V * U) (V * M) M U := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  refine ⟨_, ?_, hM, Y, hY, rfl⟩
  conv_lhs => rw [hY]
  simp only [natMatrix_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_assoc]

theorem Realization.coeff_zero (h : Realization A D V M U) (i j) : coeff 0 (A i j) = D i j := by
  obtain ⟨B, rfl, -⟩ := h.tail
  exact coeff_zero_split ..

theorem Realization.coeff_succ [DecidableEq κ] (h : Realization A D V M U) (k i j) :
    coeff (k + 1) (A i j) = ((V * M ^ k * U) i j : ℕ) := by
  induction k generalizing A D V with
  | zero =>
    obtain ⟨B, rfl, hB⟩ := h.tail
    rw [coeff_succ_split, hB.coeff_zero, pow_zero, Matrix.mul_one]
  | succ k ih =>
    obtain ⟨B, rfl, hB⟩ := h.tail
    rw [coeff_succ_split, ih hB, pow_succ', Matrix.mul_assoc V M]

theorem Realization.const_add (h : Realization A D V M U) (E : Matrix ι ι ℕ) :
    Realization (natMatrix E + A) (E + D) V M U := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  exact ⟨hM, Y, hY, by rw [natMatrix_add, add_assoc]⟩

theorem Realization.conj (h : Realization A D V M U) (p : Matrix ν ι ℕ) (q : Matrix ι ν ℕ) :
    Realization (natMatrix p * A * natMatrix q) (p * D * q) (p * V) M (U * q) := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  refine ⟨hM, Y * natMatrix q, ?_, by simp only [natMatrix_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]⟩
  conv_lhs => rw [hY]
  simp only [natMatrix_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc]

theorem Realization.add (h : Realization A D V M U) (h' : Realization A' D' V' M' U') :
    Realization (A + A') (D + D') (fromCols V V') (fromBlocks M 0 0 M') (fromRows U U') := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  obtain ⟨hM', Y', hY', rfl⟩ := h'
  refine ⟨hM.blocks hM' _, fromRows Y Y', ?_, by rw [natMatrix_add, natMatrix_fromCols, fromCols_mul_fromRows]; abel⟩
  simp only [natMatrix_fromRows, natMatrix_blocks, fromBlocks_mul_fromRows, fromRows_add, fromRows_smul, natMatrix_zero,
    Matrix.zero_mul, add_zero, zero_add]
  rw [← hY, ← hY']

theorem Realization.mul (h : Realization A D V M U) (h' : Realization A' D' V' M' U') :
    Realization (A * A') (D * D') (fromCols V (D * V')) (fromBlocks M (U * V') 0 M') (fromRows (U * D') U') := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  obtain ⟨hM', Y', hY', e⟩ := h'
  refine ⟨hM.blocks hM' _, fromRows (Y * A') Y', ?_, ?_⟩
  · simp only [natMatrix_fromRows, natMatrix_blocks, fromBlocks_mul_fromRows, fromRows_add, fromRows_smul,
      natMatrix_zero, Matrix.zero_mul, zero_add]
    refine congrArg₂ fromRows ?_ hY'
    conv_lhs => rw [hY, Matrix.smul_mul]
    refine congrArg _ ?_
    simp only [e, natMatrix_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  · simp only [natMatrix_fromCols, fromCols_mul_fromRows, e, natMatrix_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
    abel
variable [DecidableEq ι]

theorem realization_linear (E : Matrix ι ι ℕ) : Realization ((X : Series) • natMatrix E) 0 1 0 E :=
  ⟨.zero, (X : Series) • natMatrix E, by simp, by simp⟩

theorem exists_realization (hp : MatrixIn polys A) (hn : EntriesNonneg A) :
    ∃ (κ : Type) (_ : Fintype κ) (D : Matrix ι ι ℕ)
    (V : Matrix ι κ ℕ) (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ), Realization A D V M U := by
  obtain ⟨K, hK⟩ := exists_degree hp
  clear hp
  induction K generalizing A with
  | zero =>
    obtain rfl : A = (X : Series) • natMatrix 0 := by ext i j k; simp [hK]
    exact ⟨_, _, _, _, _, _, realization_linear 0⟩
  | succ K ih =>
    obtain ⟨B, hB⟩ : ∃ B : SeriesMatrix ι, ∀ k i j, coeff k (B i j) = coeff (k + 1) (A i j) :=
      ⟨of fun i j => PowerSeries.mk fun k => coeff (k + 1) (A i j), fun k i j => by simp⟩
    obtain ⟨κ, _, D, V, M, U, h⟩ :=
      ih (A := B) (fun i j => nonneg_iff_coeff.2 fun k => hB k i j ▸ coeff_nonneg (hn i j) _)
      fun k hk i j => by rw [hB, hK _ (by omega)]
    have e : A = natMatrix (of fun i j => (coeff 0 (A i j)).toNat) +
        (X : Series) • natMatrix (1 : Matrix ι ι ℕ) * B := by
      rw [natMatrix_one, Matrix.smul_mul, Matrix.one_mul]
      ext i j (_ | k)
      · rw [coeff_zero_split, of_apply, Int.toNat_of_nonneg (coeff_nonneg (hn i j) _)]
      · rw [coeff_succ_split, hB]
    rw [e]
    exact ⟨_, _, _, _, _, _, ((realization_linear 1).mul h).const_add _⟩

theorem Realization.noCycles {N : SeriesMatrix ι} (h : Realization (1 - N) D V M U) (hN : Acyclic N) : NoCycles D :=
  hN.imp fun f hf i j hij => by
  have := h.coeff_zero i j
  rw [coeff_zero_eq_constantCoeff, hf i j hij] at this
  omega

theorem NoCycles.sameModRows [DecidableEq μ] (hM : NoCycles M) {Y : Matrix κ ι Series}
    (hY : Y = (X : Series) • (natMatrix U + natMatrix M * Y))
    {L : Matrix μ μ ℕ} {J : Matrix κ μ ℕ} {W : Matrix ι μ ℕ} (h : J * L = M * J + U * W) :
    SameModRows (1 - (X : Series) • natMatrix L) (natMatrix J) (Y * natMatrix W) := by
  classical
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = natMatrix J - Y * natMatrix W := ⟨_, rfl⟩
  have once : SameModRows (1 - (X : Series) • natMatrix L) ((X : Series) • natMatrix M * Δ) (Δ) := by
    refine ⟨natMatrix J, natMatrix_polys J, ?_⟩
    conv_lhs => rw [hΔ, hY]
    rw [hΔ, Matrix.mul_sub (natMatrix J), Matrix.mul_smul, ← natMatrix_mul, h]
    simp only [natMatrix_add, natMatrix_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.mul_one, smul_add, smul_sub]
    abel
  have often (n : ℕ) : SameModRows (1 - (X : Series) • natMatrix L) ((X ^ n : Series) • natMatrix (M ^ n) * Δ) (Δ) := by
    induction n with
    | zero => exact .of_eq (by simp)
    | succ n ih =>
      refine .trans (.of_eq ?_) ((once.mul_left ((natMatrix_polys (M ^ n)).smul (pow_mem X_mem_polys n))).trans ih)
      simp only [pow_succ, natMatrix_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul, mul_comm]
  obtain ⟨n, hn⟩ := hM.isNilpotent
  simpa [hn, hΔ] using (often n).symm.add_left (Y * natMatrix W)

theorem Realization.sameModRows [DecidableEq μ] (h : Realization A D V M U) {L : Matrix μ μ ℕ} (J : Matrix κ μ ℕ)
    (W : Matrix ι μ ℕ) (leads : J * L = M * J + U * W) :
    SameModRows (1 - (X : Series) • natMatrix L) (natMatrix (D * W + V * J)) (A * natMatrix W) := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  simpa only [natMatrix_add, natMatrix_mul, Matrix.add_mul, Matrix.mul_assoc] using
    ((hM.sameModRows hY leads).mul_left (natMatrix_polys V)).add_left (natMatrix D * natMatrix W)
end
end SC16.Moves

-- PolynomialGraphs/Moves/Invariance
namespace SC16.Moves
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ν] (I : MatrixClass τ)
  {N x : SeriesMatrix ι} {m m' : Matrix τ ι Series} {D : Matrix ι ι ℕ} {V : Matrix ι κ ℕ} {M : Matrix κ κ ℕ}
    {U : Matrix κ ι ℕ}

def MatrixClass.Holds (N : SeriesMatrix ι) (m : Matrix τ ι Series) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (D : Matrix ι ι ℕ) (V Z : Matrix ι κ ℕ) (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ),
    Realization (1 - N) D V M U ∧ Z = V + D * Z ∧ I.has (M + U * Z) (m * natMatrix Z)

theorem MatrixClass.holds_iff (hN : Acyclic N) (h : Realization (1 - N) D V M U) (Z : Matrix ι κ ℕ)
    (hZ : Z = V + D * Z) : I.Holds N m ↔ I.has (M + U * Z) (m * natMatrix Z) := by
  classical
  refine ⟨?_, fun hI => ⟨_, _, _, _, _, _, _, h, hZ, hI⟩⟩
  rintro ⟨μ, _, D', V', Z', M', U', h', hZ', hI⟩
  obtain rfl : D = D' := Matrix.ext fun i j => Int.ofNat_inj.1 ((h.coeff_zero i j).symm.trans (h'.coeff_zero i j))
  obtain ⟨G, hG⟩ := (h.noCycles hN).star
  refine (I.returns h.1 h'.1 m fun k => ?_).2 hI
  have : V * M ^ k * U = V' * M' ^ k * U' :=
    Matrix.ext fun i j => Int.ofNat_inj.1 ((h.coeff_succ k i j).symm.trans (h'.coeff_succ k i j))
  rw [(hG _ _).1 hZ, (hG _ _).1 hZ']
  simp only [Matrix.mul_assoc G, this]

theorem MatrixClass.holds_congr (c : SameModRows (N) (m) (m')) : I.Holds N m → I.Holds N m' := by
  classical
  rintro ⟨κ, _, D, V, Z, M, U, h, hZ, hI⟩
  refine ⟨κ, _, D, V, Z, M, U, h, hZ, I.congr ?_ hI⟩
  obtain ⟨hM, Y, hY, hN⟩ := h
  obtain ⟨G, hG, e⟩ := (hM.sameModRows hY (L := M + U * Z) (J := 1) (W := Z) (by simp)).symm
  refine c.map ((natMatrix_polys V).mul hG) ?_
  rw [Matrix.mul_assoc, ← sub_eq_of_eq_add' e, ← sub_sub_cancel 1 N, hN, Matrix.sub_mul, Matrix.one_mul]
  nth_rewrite 1 [hZ]
  simp only [natMatrix_add, natMatrix_mul, natMatrix_one, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_assoc]
  abel

theorem MatrixClass.holds_pad [DecidableEq ν] (e : ι ↪ ν) (hN : Presentation N) :
    I.Holds N m ↔ I.Holds (pad e N) (padCols e m) := by
  obtain ⟨κ, _, D, V, M, U, h⟩ := exists_realization (MatrixIn.one.sub hN.polys) hN.nonneg
  obtain ⟨Z, hZ⟩ := (h.noCycles hN.acyclic).solve V
  obtain ⟨p, place, injective⟩ : ∃ p : Matrix ν ι ℕ, natMatrix p = inclusion e ∧ pᵀ * p = 1 :=
    ⟨of fun k i => if e i = k then 1 else 0,
      Matrix.ext fun k i => by simp only [natMatrix_apply, inclusion, of_apply]; split_ifs <;> simp,
      Matrix.ext fun i j => by simp [Matrix.mul_apply, Matrix.one_apply]⟩
  have back : pᵀ * (p * Z) = Z := by rw [← Matrix.mul_assoc, injective, Matrix.one_mul]
  have edges : natMatrix p * (1 - N) * natMatrix pᵀ = 1 - pad e N := by
    rw [show natMatrix pᵀ = (natMatrix p)ᵀ from rfl, place, pad]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have h' := h.conj p pᵀ
  rw [edges] at h'
  rw [I.holds_iff hN.acyclic h Z hZ, I.holds_iff (hN.acyclic.pad e) h' (p * Z), Matrix.mul_assoc, back, natMatrix_mul,
    place, ← Matrix.mul_assoc, padCols_mul_inclusion]
  rw [Matrix.mul_assoc, back, Matrix.mul_assoc, ← Matrix.mul_add, ← hZ]

structure Misses {ν : Type} (T : Matrix ν ι ℕ) (D : Matrix ι ι ℕ) (V : Matrix ι κ ℕ) : Prop where
  edges : ∀ {μ : Type} (Z : Matrix ι μ ℕ), T * (D * Z) = 0
  steps : T * V = 0

theorem Recodable.exists_realization (rec : Recodable N x) :
    ∃ (κ : Type) (_ : Fintype κ) (D : Matrix ι ι ℕ) (V : Matrix ι κ ℕ) (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ),
      Realization x D V M U ∧ Misses D D V ∧ Misses U D V := by
  classical
  obtain ⟨κ, _, D, V, M, U, h⟩ := Moves.exists_realization rec.polys rec.nonneg
  obtain ⟨s, hs⟩ := rec.separated
  let p : Matrix ι ι ℕ := diagonal fun i => if s i then 1 else 0
  let q : Matrix ι ι ℕ := diagonal fun i => if s i then 0 else 1
  have same : natMatrix p * x * natMatrix q = x := Matrix.ext fun i j => by
    rw [natMatrix_diagonal, natMatrix_diagonal, mul_diagonal, diagonal_mul]
    by_cases h0 : x i j = 0
    · simp [h0]
    · simp [hs i j h0]
  have apart {μ : Type} (Z : Matrix ι μ ℕ) : q * (p * Z) = 0 := Matrix.ext fun i j => by
    rw [diagonal_mul, diagonal_mul]; split_ifs <;> simp
  have misses {ν : Type} (T : Matrix ν ι ℕ) : Misses (T * q) (p * D * q) (p * V) := by
    constructor <;> simp only [Matrix.mul_assoc, apart, Matrix.mul_zero, implies_true]
  exact ⟨κ, _, _, _, _, _, same ▸ h.conj p q, misses _, misses _⟩

theorem MatrixClass.holds_row (rec : Recodable N x) : I.Holds N m ↔ I.Holds ((1 + x) * N) m := by
  have hN := rec.presentation
  obtain ⟨κ, _, D, V, M, U, glued, hD, hU⟩ := rec.exists_realization
  obtain ⟨μ, _, D', V', M', U', others⟩ := exists_realization ((MatrixIn.one.sub hN.polys).sub rec.polys) rec.rest
  have before := glued.add others
  have after := (glued.const_add 1).mul others
  rw [add_sub_cancel] at before
  rw [natMatrix_one, ← rec.edges_row] at after
  obtain ⟨Z, hZ⟩ := (before.noCycles hN.acyclic).solve V
  obtain ⟨Z', hZ'⟩ := (before.noCycles hN.acyclic).solve V'
  have next {ν : Type} {T : Matrix ν ι ℕ} (hT : Misses T D V) :
      T * Z = T * (D' * Z) ∧ T * Z' = T * V' + T * (D' * Z') :=
    ⟨(congrArg (T * ·) hZ).trans (by (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, hT.edges, hT.steps] <;> abel)), (congrArg (T * ·) hZ').trans (by (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, hT.edges] <;> abel))⟩
  rw [I.holds_iff hN.acyclic before (fromCols Z Z'), I.holds_iff rec.row.acyclic after (fromCols Z Z')]
  · (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, fromRows_mul_fromCols, fromBlocks_add, next hU] <;> abel)
  · rw [mul_fromCols, fromCols_add, fromCols_ext_iff]
    exact ⟨hZ.trans (by (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, next hD] <;> abel)), hZ'.trans (by (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, next hD] <;> abel))⟩
  · rw [mul_fromCols, fromCols_add, ← hZ, ← hZ']

theorem MatrixClass.holds_col (rec : Recodable N x) (hm : MatrixIn polys m) :
    I.Holds N m ↔ I.Holds (N * (1 + x)) (m * (1 + x)) := by
  classical
  have hN := rec.presentation
  obtain ⟨κ, _, D, V, M, U, glued, hD, hU⟩ := rec.exists_realization
  obtain ⟨μ, _, D', V', M', U', others⟩ := exists_realization ((MatrixIn.one.sub hN.polys).sub rec.polys) rec.rest
  have before := others.add glued
  have after := others.mul (glued.const_add 1)
  rw [sub_add_cancel] at before
  rw [natMatrix_one, ← rec.edges_col] at after
  obtain ⟨Z, hZ⟩ := (after.noCycles rec.col.acyclic).solve V'
  obtain ⟨Z', hZ'⟩ := (after.noCycles rec.col.acyclic).solve (D' * V)
  have graphs : fromBlocks M' 0 0 M + fromRows U' U * fromCols ((1 + D) * Z) (V + (1 + D) * Z') =
      fromBlocks M' (U' * V) 0 M + fromRows (U' * (1 + D)) U * fromCols Z Z' := by
    (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, fromRows_mul_fromCols, fromBlocks_add, hU.edges, hU.steps] <;> abel)
  have marks : SameModRows (1 - (X : Series) • natMatrix (fromBlocks M' (U' * V) 0 M + fromRows (U' * (1 + D)) U * fromCols Z Z')) (natMatrix (fromCols ((1 + D) * Z) (V + (1 + D) * Z'))) ((1 + x) * natMatrix (fromCols Z Z')) := by
    rw [Matrix.add_mul 1 x, Matrix.one_mul]
    refine .trans (.of_eq ?_) ((glued.sameModRows (fromCols 0 1) (fromCols Z Z') ?_).add_left _)
    · rw [← natMatrix_add, add_comm V]
      (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, mul_fromCols, fromCols_add, add_assoc] <;> abel)
    · rw [Matrix.mul_add, fromCols_mul_fromBlocks, ← Matrix.mul_assoc (fromCols 0 1), fromCols_mul_fromRows,
        mul_fromCols M]
      simp
  rw [I.holds_iff hN.acyclic before (fromCols ((1 + D) * Z) (V + (1 + D) * Z')),
    I.holds_iff rec.col.acyclic after (fromCols Z Z'), graphs, Matrix.mul_assoc m]
  · exact ⟨I.congr (marks.mul_left hm), I.congr (marks.mul_left hm).symm⟩
  · rw [mul_fromCols, fromCols_add, ← hZ, ← hZ']
  · rw [mul_fromCols, fromCols_add, fromCols_ext_iff]
    exact ⟨eq_of_add_cancel hZ (by (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, hD.edges] <;> abel)), eq_of_add_cancel hZ' (by (simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, hD.edges, hD.steps] <;> abel))⟩

def MatrixClass.invariant : RecodingInvariant τ where
  holds N m := I.Holds N m
  row := I.holds_row
  col := I.holds_col
  pad := I.holds_pad
  congr := I.holds_congr
end
end SC16.Moves

-- PolynomialGraphs/Linearization
namespace SC16
open PowerSeries Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure CongruentWord (q : ℕ) (P : SeriesMatrix ι) : Prop where
  word : Word polys P
  dvd : ∀ i j, X ^ q ∣ (P - 1) i j
noncomputable def transfer {R : Type} [CommRing R] (i j : ι) (a b v : R) : Matrix ι ι R :=
  transvection i j (a * v) * transvection j i b * transvection i j (-a) * transvection j i (-(b * v))

def Linearization (N : SeriesMatrix ι) (L : Matrix κ κ ℤ) (Z : Matrix ι κ ℤ) : Prop :=
  ∃ (M : Matrix κ κ ℤ) (U : Matrix κ ι ℤ) (height : κ → ℕ), Nonneg Z ∧ Nonneg M ∧ Nonneg U ∧
    (∀ i j, height i ≤ height j → M i j = 0) ∧ L = M + U * Z ∧
    ∀ (s : ℕ) (i j : ι), coeff (s + 1) ((1 - N) i j) = (Z * M ^ s * U) i j
end SC16

-- PolynomialGraphs/Moves/Steps
namespace SC16
open PowerSeries Matrix Moves
noncomputable section
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  {A : Matrix ι ι ℤ} {L : Matrix κ κ ℤ} {m₀ m₁ : Matrix τ ι Series} {m : Matrix τ κ Series}

theorem SameModRows.intertwine {R : Matrix ι κ ℤ} (h : SameModRows (presentationOf A) (m₀) (m₁)) (e : A * R = R * L) :
    SameModRows (presentationOf L) (m₀ * toSeries R) (m₁ * toSeries R) :=
  h.map (toSeries_polys R) (by
    simp only [presentationOf, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, ← toSeries_mul, e])

def StepsTake (A : Matrix ι ι ℤ) (m₀ : Matrix τ ι Series) (L : Matrix κ κ ℤ) (m : Matrix τ κ Series) : Prop :=
  ∃ (R : Matrix ι κ ℤ) (a c : ℕ), PositiveSteps A L R ∧
    SameModRows (presentationOf L) ((X ^ a : Series) • (m₀ * toSeries R)) (m * toSeries (L ^ c))

theorem StepsTake.refl (hA : Nonneg A) : StepsTake A m₀ A m₀ := ⟨_, 0, 0, .pow hA 0, .of_eq (by simp)⟩

theorem StepsTake.step {R : Matrix κ μ ℤ} {Q : Matrix μ κ ℤ} (h : StepsTake A m₀ (R * Q) m) (hR : Nonneg R)
    (hQ : Nonneg Q) : StepsTake A m₀ (Q * R) (m * toSeries R) := by
  obtain ⟨R₀, a, c, steps, h⟩ := h
  refine ⟨R₀ * R, a, c, Steps.trans steps (.step Q hR hQ rfl rfl), ?_⟩
  have := h.intertwine (Matrix.mul_assoc R Q R)
  rwa [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← toSeries_mul, ← toSeries_mul,
    pow_intertwine (Matrix.mul_assoc R Q R), toSeries_mul R, ← Matrix.mul_assoc] at this

theorem stepsTake_step_iff {R : Matrix κ μ ℤ} {Q : Matrix μ κ ℤ} (hR : Nonneg R) (hQ : Nonneg Q) :
    StepsTake A m₀ (R * Q) m ↔ StepsTake A m₀ (Q * R) (m * toSeries R) := by
  refine ⟨fun h => h.step hR hQ, fun h => ?_⟩
  obtain ⟨R₀, a, c, steps, h⟩ := h.step hQ hR
  exact ⟨R₀, a, c + 1, steps, by simpa only [pow_succ', toSeries_mul, Matrix.mul_assoc] using h⟩

def Moves.classOf (A : Matrix ι ι ℤ) (m₀ : Matrix τ ι Series) : MatrixClass τ where
  has {κ} _ L m := letI := Classical.decEq κ; StepsTake A m₀ (toInt L) m
  step {κ μ} _ _ R Q m := by
    let := Classical.decEq κ
    let := Classical.decEq μ
    rw [toInt_mul, toInt_mul]
    exact stepsTake_step_iff (nonneg_toInt R) (nonneg_toInt Q)
  congr {κ} _ d L m m' h := by
    rw [Subsingleton.elim (Classical.decEq κ) d]
    exact fun ⟨R, a, c, steps, h'⟩ =>
      ⟨R, a, c, steps, h'.trans (SameModRows.intertwine (A := toInt L) h (pow_mul_comm' _ c).symm)⟩

theorem Moves.classOf_has {κ : Type} [Fintype κ] [d : DecidableEq κ] (L : Matrix κ κ ℕ) (m : Matrix τ κ Series) :
    (classOf A m₀).has L m ↔ StepsTake A m₀ (toInt L) m := by
  obtain rfl := Subsingleton.elim (Classical.decEq κ) d; rfl

theorem Linearization.holds_iff {N : SeriesMatrix μ} {Z : Matrix μ κ ℤ} (h : Linearization N L Z) (hN : Plain N)
    (m : Matrix τ μ Series) : (classOf A m₀).Holds N m ↔ StepsTake A m₀ L (m * toSeries Z) := by
  obtain ⟨M, U, height, hZ, hM, hU, down, rfl, paths⟩ := h
  obtain ⟨Z, rfl⟩ := hZ.exists_nat
  obtain ⟨M, rfl⟩ := hM.exists_nat
  obtain ⟨U, rfl⟩ := hU.exists_nat
  obtain ⟨ν, _, D, V, M', U', h⟩ := exists_realization (MatrixIn.one.sub hN.polys) hN.nonneg
  have := Classical.decEq ν
  obtain rfl : D = 0 := Matrix.ext fun i j => by
    have := h.coeff_zero i j
    rw [coeff_zero_eq_constantCoeff, hN.const] at this
    exact Int.natCast_eq_zero.1 this.symm
  have down : NoCycles M := ⟨height, fun i j hij => Int.natCast_eq_zero.1 (down i j hij)⟩
  rw [MatrixClass.holds_iff _ hN.acyclic h V (by simp), MatrixClass.returns _ h.1 down m (U' := U) (Z' := Z),
    classOf_has, ← toInt_mul]
  · rfl
  · refine fun k => toInt_injective (Matrix.ext fun i j => ?_)
    rw [toInt_apply, ← h.coeff_succ, paths, toInt_mul, toInt_mul, toInt_pow]

theorem linearization_presentationOf (hA : Nonneg A) : Linearization (presentationOf A) A 1 := by
  refine ⟨0, A, 0, .one, .zero, hA, fun _ _ _ => rfl, by simp, fun s i j => ?_⟩
  rw [one_sub_presentationOf, coeff_succ_X_mul, coeff_C]
  cases s <;> simp
end
end SC16

-- PolynomialGraphs/PositiveCone
namespace SC16
open PowerSeries Matrix Moves
variable {τ ι κ : Type} [Fintype τ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {N : SeriesMatrix ι} {m : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series}

structure GeneratesCone (N : SeriesMatrix ι) (m : Matrix τ ι Series) : Prop where
  positive : ∃ n, EntriesNonneg n ∧ SameModRows (N) (m) (n)
  spans : ∃ w : Matrix ι τ Series, MatrixIn polys w ∧ EntriesNonneg w ∧ SameModRows (N) (w * m) (1)

theorem GeneratesCone.map (R L : Matrix ι κ Series) (Q : Matrix κ ι Series) (hR : EntriesNonneg R)
    (hL : MatrixIn polys L)
    (hQ : MatrixIn polys Q) (Q0 : EntriesNonneg Q) (hom : N * R = L * M) (sect : SameModRows (M) (Q * R) (1))
    (marks : SameModRows (M) (m * R) (m')) :
    GeneratesCone N m → GeneratesCone M m' := by
  rintro ⟨⟨n, n0, hn⟩, w, hw, w0, h⟩
  refine ⟨⟨n * R, n0.mul hR, marks.symm.trans (hn.map hL hom)⟩, Q * w, hQ.mul hw, Q0.mul w0,
    (marks.symm.mul_left (hQ.mul hw)).trans (.trans ?_ sect)⟩
  simpa only [Matrix.mul_assoc, Matrix.one_mul] using (h.map hL hom).mul_left hQ

theorem inclusion_nonneg (e : ι ↪ κ) : EntriesNonneg (inclusion e) := fun k i => by
  simp only [inclusion, of_apply]; split_ifs <;> simp

theorem generatesCone_col {x : SeriesMatrix ι} (h : Recodable N x) (hm : MatrixIn polys m) :
    GeneratesCone N m ↔ GeneratesCone (N * (1 + x)) (m * (1 + x)) := by
  have hN := h.presentation.polys
  have hx := h.polys
  have forth : EntriesNonneg (1 + x) := .add .one h.nonneg
  have left : (1 + x) * (1 - N - x) = 1 - (1 + x) * N := h.edges_row.symm
  have right : (1 - N - x) * (1 + x) = 1 - N * (1 + x) := h.edges_col.symm
  constructor
  · exact .map (1 + x) 1 (1 - N - x) forth .one (by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks)) h.rest (one_mul _).symm ⟨1, .one, by simp [right]⟩ (.refl _)
  · refine .map (1 - N - x) (1 - N * (1 + x)) (1 + x) h.rest (by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks)) (by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks)) forth ?_
      ⟨1 + x, by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks), by simp [left]⟩ ⟨m * (1 + x), by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks), ?_⟩
    · rw [mul_assoc, left]; noncomm_ring
    · rw [Matrix.mul_assoc, left]; simp [Matrix.mul_sub, Matrix.mul_assoc]

theorem generatesCone_pad (e : ι ↪ κ) : GeneratesCone N m ↔ GeneratesCone (pad e N) (padCols e m) := by
  have nonneg := inclusion_nonneg e
  have polynomial : MatrixIn polys (inclusion e) := matrixIn_inclusion e
  constructor
  · exact .map (inclusion e)ᵀ _ (inclusion e) nonneg.transpose polynomial.transpose polynomial nonneg
      (inclusion_mul_pad e N).symm (by simpa [padCols] using sameModRows_padCols (N := N) e MatrixIn.one) (.refl _)
  · exact .map (inclusion e) _ (inclusion e)ᵀ nonneg polynomial polynomial.transpose nonneg.transpose
      (pad_mul_inclusion e N) (.of_eq (inclusion_cancel e)) (.of_eq (padCols_mul_inclusion m e))

def coneInvariant (τ : Type) [Fintype τ] : RecodingInvariant τ where
  holds := GeneratesCone
  row h := by
    have w : Word polys _ := h.separated.word h.polys
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> simp_all only [sameModRows_word_mul w]
  col := generatesCone_col
  pad e _ := generatesCone_pad e
  congr h := .map 1 1 1 .one .one .one .one (by simp) (.of_eq (mul_one _)) (by rwa [Matrix.mul_one])

theorem IsPositiveEquivalence.generatesCone {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}
    (h : IsPositiveEquivalence A B R) : GeneratesCone (presentationOf B) (toSeries R) := by
  obtain ⟨Q, l, h, hR, hQ⟩ := h
  refine ⟨⟨_, hR.toSeries, .refl _⟩, (X ^ l : Series) • toSeries Q, (toSeries_polys Q).smul (pow_mem X_mem_polys l),
    hQ.toSeries.smul (X_pow_nonneg l), ?_⟩
  rw [Matrix.smul_mul, ← toSeries_mul, h.SR]
  clear h
  induction l with
  | zero => exact .of_eq (by simp)
  | succ l ih =>
    refine .trans ⟨(X ^ l : Series) • toSeries (B ^ l), (toSeries_polys _).smul (pow_mem X_mem_polys l), ?_⟩ ih
    rw [presentationOf, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, pow_succ, toSeries_mul,
      add_sub_cancel]

theorem generatesCone_one : GeneratesCone N (1 : SeriesMatrix ι) :=
  ⟨⟨1, .one, .refl _⟩, 1, .one, .one, .of_eq (mul_one _)⟩
end SC16

-- PolynomialGraphs/WithoutPositivity
namespace SC16
open PowerSeries Matrix
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {N N' N'' : SeriesMatrix ι} {m n n' : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series}
  {K : SeriesMatrix μ} {m'' : Matrix τ μ Series}

def WordsTake (N : SeriesMatrix ι) (m : Matrix τ ι Series) (N' : SeriesMatrix ι) (n : Matrix τ ι Series) : Prop :=
  ∃ P Q : SeriesMatrix ι, Word polys P ∧ Word polys Q ∧ N' = P * N * Q ∧ SameModRows (N') (m * Q) (n)

theorem SameModRows.wordsTake (h : SameModRows (N) (m) (n)) : WordsTake N m N n :=
  ⟨1, 1, .one, .one, by simp, by rwa [Matrix.mul_one]⟩

theorem WordsTake.symm (h : WordsTake N m N' n) : WordsTake N' n N m := by
  obtain ⟨P, Q, hP, hQ, e, h⟩ := h
  have e' : N = P⁻¹ * N' * Q⁻¹ := by rw [e, ← mul_assoc, hQ.mul_inv_cancel_right, ← mul_assoc, hP.inv_mul, one_mul]
  exact ⟨_, _, hP.inv, hQ.inv, e', by simpa only [← e', hQ.mul_inv_cancel_right] using h.symm.words hP.inv Q⁻¹⟩

theorem WordsTake.trans (h : WordsTake N m N' n) (h' : WordsTake N' n N'' n') : WordsTake N m N'' n' := by
  obtain ⟨P, Q, hP, hQ, e, h⟩ := h
  obtain ⟨P', Q', hP', hQ', rfl, h'⟩ := h'
  exact ⟨_, _, hP'.mul hP, hQ.mul hQ',
    by simp only [e, mul_assoc], by rw [← Matrix.mul_assoc]; exact (h.words hP' Q').trans h'⟩

theorem WordsTake.pad (h : WordsTake N m N' n) (e : ι ↪ κ) :
    WordsTake (pad e N) (padCols e m) (pad e N') (padCols e n) := by
  obtain ⟨P, Q, hP, hQ, eq, h⟩ := h
  exact ⟨_, _, hP.pad e, hQ.pad e, by rw [eq, pad_mul, pad_mul], by rw [padCols_mul_pad]; exact h.pad e⟩

def RelatedByWords (N : SeriesMatrix ι) (m : Matrix τ ι Series) (M : SeriesMatrix κ) (m' : Matrix τ κ Series) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (e : ι ↪ ν) (e' : κ ↪ ν),
    WordsTake (pad e N) (padCols e m) (pad e' M) (padCols e' m')

theorem WordsTake.related (h : WordsTake N m N' n) : RelatedByWords N m N' n :=
  ⟨ι, ‹_›, ‹_›, .refl _, .refl _, by simpa using h⟩

theorem RelatedByWords.symm : RelatedByWords N m M m' → RelatedByWords M m' N m :=
  fun ⟨ν, _, _, e, e', h⟩ => ⟨ν, _, _, e', e, h.symm⟩

theorem amalgam (e : ι ↪ κ) (e' : ι ↪ μ) : ∃ g : μ ↪ κ ⊕ μ, e'.trans g = e.trans .inl := by
  refine ⟨⟨Function.extend e' (Sum.inl ∘ e) Sum.inr, fun k l => ?_⟩, ?_⟩
  · rcases in_or_out e' k with ⟨i, rfl⟩ | hk <;> rcases in_or_out e' l with ⟨j, rfl⟩ | hl <;>
      simp [e'.injective.extend_apply, Function.extend_apply', *]
  · ext i; exact e'.injective.extend_apply _ _ i

theorem RelatedByWords.trans (h : RelatedByWords N m M m') (h' : RelatedByWords M m' K m'') :
    RelatedByWords N m K m'' := by
  obtain ⟨ν, _, _, e, e', h⟩ := h
  obtain ⟨ν', _, _, f, f', h'⟩ := h'
  obtain ⟨g, hg⟩ := amalgam e' f
  have h := h.pad (.inl : ν ↪ ν ⊕ ν')
  have h' := h'.pad g
  simp only [pad_pad, padCols_padCols, hg] at h h'
  exact ⟨ν ⊕ ν', _, _, _, _, h.trans h'⟩

theorem Chain.related (h : Chain N m M m') : RelatedByWords N m M m' := by
  induction h with
  | row _ _ hx hs => exact WordsTake.related ⟨_, 1, hs.word hx, .one, (mul_one _).symm, .of_eq (Matrix.mul_one _)⟩
  | col _ _ hx hs => exact WordsTake.related ⟨1, _, .one, hs.word hx, by rw [one_mul], .refl _⟩
  | @pad _ κ _ _ _ _ _ _ e =>
    exact ⟨κ, ‹_›, ‹_›, e, .refl _, by rw [pad_refl, padCols_refl]; exact (SameModRows.refl _).wordsTake⟩
  | congr _ h => exact h.wordsTake.related
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
end SC16

-- PolynomialGraphs/PeriodicPoints
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {N N' x P Q : SeriesMatrix ι} {M : SeriesMatrix κ} {M' : SeriesMatrix μ}

def tDeriv : Series →+ Series := .mk' (fun x => X * d⁄dX ℤ x) (by simp [mul_add])

theorem coeff_tDeriv (x : Series) (k : ℕ) : coeff k (tDeriv x) = k * coeff k x := by
  cases k <;> simp [tDeriv, coeff_derivative, Int.mul_comm]

theorem tDeriv_mul (x y : Series) : tDeriv (x * y) = tDeriv x * y + x * tDeriv y := by simp [tDeriv]; ring

@[simp] theorem tDeriv_one : tDeriv 1 = 0 := by simp [tDeriv]

theorem map_tDeriv_mul (A : Matrix ι κ Series) (B : Matrix κ μ Series) :
    (A * B).map tDeriv = A.map tDeriv * B + A * B.map tDeriv :=
  Matrix.ext fun i j => by simp [Matrix.mul_apply, tDeriv_mul, sum_add_distrib]

@[simp] theorem map_tDeriv_one : (1 : SeriesMatrix ι).map tDeriv = 0 :=
  Matrix.ext fun i j => by simp [Matrix.one_apply, apply_ite tDeriv]

def periodicPoints (N : SeriesMatrix ι) : Series := -trace (N⁻¹ * N.map tDeriv)

theorem periodicPoints_mul (h : IsUnit N.det) (h' : IsUnit N'.det) :
    periodicPoints (N * N') = periodicPoints N + periodicPoints N' := by
  simp only [periodicPoints, Matrix.mul_inv_rev, map_tDeriv_mul, mul_add, trace_add, neg_add, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ h]
  rw [trace_mul_comm N'⁻¹]
  simp only [mul_assoc, mul_nonsing_inv _ h', mul_one]

theorem WordWith.periodicPoints_eq {p : Series → Prop} (h : WordWith p P) : periodicPoints P = 0 := by
  induction h with
  | one => simp [periodicPoints]
  | @step i j a P hij ha hP ih =>
    have : (transvection i j a).map tDeriv = single i j (tDeriv a) := by rw [transvection, Matrix.map_add _ tDeriv.map_add]; simp
    rw [periodicPoints_mul (WordWith.letter (p := p) hij ha).unit hP.unit, ih, periodicPoints, this, letter_inv hij]
    simp [trace_mul_single, letter_apply, hij, hij.symm]

theorem periodicPoints_pad (h : IsUnit N.det) (e : ι ↪ κ) : periodicPoints (pad e N) = periodicPoints N := by
  have h0 : (inclusion e).map tDeriv = 0 := Matrix.ext fun i j => by simp [inclusion, apply_ite tDeriv]
  have : (pad e N).map tDeriv = inclusion e * N.map tDeriv * (inclusion e)ᵀ := by
    rw [pad, Matrix.map_add _ tDeriv.map_add, map_tDeriv_mul, map_tDeriv_mul, transpose_map, h0,
      Matrix.map_sub _ tDeriv.map_sub]; simp
  rw [periodicPoints, pad_inv h, this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pad_mul_inclusion, trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, inclusion_cancel, one_mul, periodicPoints]

theorem RelatedByWords.periodicPoints_eq {τ : Type} {m : Matrix τ ι Series} {m' : Matrix τ κ Series}
    (h : RelatedByWords N m M m') (hN : IsUnit N.det) (hM : IsUnit M.det) : periodicPoints M = periodicPoints N := by
  obtain ⟨ν, _, _, e, e', P, Q, hP, hQ, h, -⟩ := h
  rw [← periodicPoints_pad hM e', h, periodicPoints_mul (by rw [det_mul]; exact hP.unit.mul (pad_unit hN e)) hQ.unit,
    periodicPoints_mul hP.unit (pad_unit hN e), hP.periodicPoints_eq, hQ.periodicPoints_eq, periodicPoints_pad hN,
      zero_add, add_zero]

theorem periodicPoints_congr {n : ℕ} {E : SeriesMatrix ι} (hN : IsUnit N.det) (hN' : IsUnit N'.det)
    (h : N' = N + (X ^ n : Series) • E) :
    X ^ n ∣ periodicPoints N' - periodicPoints N := by
  obtain ⟨E', hE⟩ := inv_congr hN hN' h
  have : ∀ i j, X ^ n ∣ tDeriv (X ^ n * E i j) := fun i j => X_pow_dvd_iff.2 fun k hk => by
    rw [coeff_tDeriv, X_pow_dvd_iff.1 (dvd_mul_right _ _) k hk, mul_zero]
  choose F hF using this
  have hd : N'.map tDeriv = N.map tDeriv + (X ^ n : Series) • of F := Matrix.ext fun i j => by simp [h, hF]
  refine ⟨-trace (N⁻¹ * of F + E' * N'.map tDeriv), ?_⟩
  simp only [periodicPoints, hE, hd, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul,
    smul_eq_mul]
  ring

def CountsOrbits (p : Series) (o : ℕ → ℕ) (k0 : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k < k0 → coeff k p = ∑ d ∈ k.divisors, (d * o d : ℤ)

def HoldsOrbits (W : SeriesMatrix ι) (o : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ (k0 : ℕ) (v : ι) (φ : Series), q < k0 ∧ CountsOrbits (periodicPoints W) o k0 ∧ W⁻¹ v v * (1 - φ) = 1 ∧
    ∀ k, k0 ≤ k → 0 < coeff k φ

theorem HoldsOrbits.pad {o : ℕ → ℕ} {q : ℕ} (h : HoldsOrbits N o q) (hN : Acyclic N) (e : ι ↪ κ) :
    HoldsOrbits (pad e N) o q := by
  obtain ⟨k0, v, φ, h⟩ := h
  exact ⟨k0, e v, φ, by rw [periodicPoints_pad hN.unit, pad_inv hN.unit, pad_apply]; exact h⟩

theorem coeff_periodicPoints (A : Matrix ι ι ℤ) {k : ℕ} (hk : 1 ≤ k) :
    coeff k (periodicPoints (presentationOf A)) = trace (A ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : (presentationOf A).map tDeriv = -(1 - presentationOf A) := by
    nth_rewrite 1 [← sub_sub_cancel 1 (presentationOf A)]
    rw [Matrix.map_sub _ tDeriv.map_sub, map_tDeriv_one, zero_sub, neg_inj]
    ext i j k
    simp only [Matrix.map_apply, one_sub_presentationOf, coeff_tDeriv, coeff_mul_C, coeff_X]
    split_ifs with h <;> simp [h]
  rw [periodicPoints, e, mul_neg, trace_neg, neg_neg, pow_succ]
  simp only [trace, diag_apply, Matrix.mul_apply, one_sub_presentationOf, map_sum, ← mul_assoc, coeff_mul_C,
    coeff_succ_mul_X, coeff_presentationOf_inv]
end
end SC16

-- PolynomialGraphs
namespace SC16
open PowerSeries Matrix Finset Moves
noncomputable section
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  {N x : SeriesMatrix ι} {m : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series}
  {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}

theorem move_from_recodings {P : SeriesMatrix ι → Prop} (hP : KeptByRecodings P) (hN : Presentation N)
    (hN' : Presentation ((1 + x) * N)) (hp : MatrixIn polys x) (hs : Separated x) : P N ↔ P ((1 + x) * N) := by
  obtain ⟨s, hs⟩ := hs
  have cut : Cut s x := ⟨hp, hs⟩
  obtain ⟨y, hy⟩ := exists_coeff fun k i j => max (coeff k (x i j)) 0
  have cut_y : Cut s y := cut.mono fun k i j _ => by rw [hy]; omega
  have cut_rest : Cut s (y - x) := cut.mono fun k i j _ => by rw [coeff_sub_apply, hy]; omega
  have nonneg_y : EntriesNonneg y := entriesNonneg_iff.2 fun k i j => by rw [hy]; omega
  have nonneg_rest : EntriesNonneg (y - x) := entriesNonneg_iff.2 fun k i j => by rw [coeff_sub_apply, hy]; omega
  have graph : EntriesNonneg (1 - (1 + y) * N) := entriesNonneg_iff.2 fun k i j => by
    have before := entriesNonneg_iff.1 hN.nonneg k i j
    have after := entriesNonneg_iff.1 hN'.nonneg k i j
    have glued := entriesNonneg_iff.1 (nonneg_y.mul hN.nonneg) k i j
    have more := entriesNonneg_iff.1 (nonneg_rest.mul hN.nonneg) k i j
    rw [coeff_move] at after ⊢
    rw [sub_mul, coeff_sub_apply] at more
    rw [hy]; omega
  rw [hP.nonneg_move hN cut_y nonneg_y graph, hP.nonneg_move hN' cut_rest nonneg_rest (by rwa [cut_rest.comp cut]),
    cut_rest.comp cut]

theorem Chain.keeps (I : RecodingInvariant τ) (h : Chain N m M m') (hm : MatrixIn polys m) :
    I.holds N m ↔ I.holds M m' := by
  induction h with
  | @row _ _ _ _ _ m hN hN' hx hs => exact move_from_recodings (P := (I.holds · m)) (fun _ _ => I.row) hN hN' hx hs
  | @col ι _ _ N x m hN hN' hx hs =>
    have kept : KeptByRecodings fun N' : SeriesMatrix ι =>
        MatrixIn polys (m * N⁻¹ * N'ᵀ) ∧ I.holds N'ᵀ (m * N⁻¹ * N'ᵀ) := by
      intro N' y h
      have h := h.transpose
      simp only [transpose_mul, transpose_add, transpose_one, ← Matrix.mul_assoc,
        ← (Chain.col h.presentation h.col h.polys h.separated).matrixIn]
      exact and_congr_right (I.col h)
    have key := move_from_recodings kept hN.transpose (by simpa using hN'.transpose) hx.transpose hs.transpose
    have back : m * N⁻¹ * N = m := by rw [Matrix.mul_assoc, hN.acyclic.inv_mul, Matrix.mul_one]
    simpa only [transpose_mul, transpose_add, transpose_one, transpose_transpose, ← Matrix.mul_assoc, back, hm,
      hm.mul (MatrixIn.one.add hx), true_and] using key
  | pad e hN => exact I.pad e hN
  | congr _ h => exact ⟨I.congr h, I.congr h.symm⟩
  | symm h ih => exact (ih (h.matrixIn.2 hm)).symm
  | trans h _ ih ih' => exact (ih hm).trans (ih' (h.matrixIn.1 hm))

theorem Chain.generatesCone [Fintype τ] (h : Chain N m M m') (hm : MatrixIn polys m) :
    GeneratesCone N m → GeneratesCone M m' :=
  (h.keeps (coneInvariant τ) hm).1

theorem Chain.stepsTake {L : Matrix μ μ ℤ} {Z : Matrix κ μ ℤ} (h : Chain (presentationOf A) m M m') (hA : Nonneg A)
    (hm : MatrixIn polys m) (hM : Plain M) (hL : Linearization M L Z) : StepsTake A m L (m' * toSeries Z) := by
  refine (hL.holds_iff hM m').1 ((h.keeps (classOf A m).invariant hm).1
    (((linearization_presentationOf hA).holds_iff (plain_presentationOf hA) m).2 ?_))
  rw [toSeries_one, Matrix.mul_one]
  exact .refl hA

theorem realizable_of_chain (hA : Nonneg A) (hB : Nonneg B) (hR : A * R = R * B)
    (h : Chain (presentationOf A) (1 : SeriesMatrix ι) (presentationOf B) (toSeries R)) : RealizableBySteps A B R := by
  obtain ⟨R₀, a, c, steps, same⟩ := h.stepsTake hA .one (plain_presentationOf hB) (linearization_presentationOf hB)
  obtain ⟨k, l, e⟩ := SameModRows.eq_mul_pow (A := B) (R := R₀) (R' := R * B ^ c) (a := a) (b := 0)
    (by simpa [toSeries_mul] using same)
  refine ⟨c + l, ?_⟩
  rw [pow_intertwine hR, pow_add, ← Matrix.mul_assoc, ← e]
  exact Steps.trans steps (.pow hB k)

theorem related_of_step {R : Matrix ι κ Series} {Q : Matrix κ ι Series} (hR : MatrixIn polys R) (hQ : MatrixIn polys Q)
    (hm : MatrixIn polys m) : RelatedByWords (1 - R * Q) m (1 - Q * R) (m * R) := by
  have left : WordsTake (fromBlocks 1 (-R) (-Q) 1) (fromCols m 0) (pad .inl (1 - R * Q)) (padCols .inl m) :=
    ⟨_, _, word_upper hR, word_lower hQ, by simp [pad_inl, fromBlocks_multiply, sub_eq_add_neg],
      .of_eq (by simp [padCols_inl, fromCols_mul_fromBlocks])⟩
  have right : WordsTake (fromBlocks 1 (-R) (-Q) 1) (fromCols m 0) (pad .inr (1 - Q * R)) (padCols .inr (m * R)) :=
    ⟨_, _, word_lower hQ, word_upper hR, by simp [pad_inr, fromBlocks_multiply, sub_eq_neg_add],
      _, hm.neg.padCols .inl, by simp [pad_inr, padCols_inl, padCols_inr, fromCols_mul_fromBlocks, fromCols_add]⟩
  exact ⟨ι ⊕ κ, _, _, _, _, left.symm.trans right⟩

theorem Steps.related (h : SignedSteps A B R) (hm : MatrixIn polys m) :
    RelatedByWords (presentationOf A) m (presentationOf B) (m * toSeries R) := by
  induction h with
  | step Q _ _ hA hB =>
    rw [← hA, ← hB, presentationOf, presentationOf, toSeries_mul, toSeries_mul, ← Matrix.mul_smul, ← Matrix.smul_mul]
    exact related_of_step (toSeries_polys _) ((toSeries_polys Q).smul X_mem_polys) hm
  | trans _ _ ih ih' =>
    rw [toSeries_mul, ← Matrix.mul_assoc]
    exact (ih hm).trans (ih' (hm.mul (toSeries_polys _)))

theorem IsEquivalence.related (h : IsEquivalence A B R) :
    RelatedByWords (presentationOf A) (1 : SeriesMatrix ι) (presentationOf B) (toSeries R) := by
  obtain ⟨_, _, h⟩ := h
  simpa only [Matrix.one_mul] using (Wagoner.signedSteps h).related MatrixIn.one

theorem orbits_are_counted (hA : Nonneg A) (k0 : ℕ) : CountsOrbits (periodicPoints (presentationOf A)) (orbits A) k0 :=
  fun k hk _ => by rw [coeff_periodicPoints A hk, trace_pow hA hk]; push_cast; rfl
end
end SC16

-- CommonLimit/MatchedHubs/Matched
namespace SC16
open PowerSeries Matrix
variable {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def HubRelated (D : Hub ι) (m : Matrix τ (Option ι) Series) (E : Hub ι) (m' : Matrix τ (Option ι) Series) : Prop :=
  ∃ P Q x y, Word polys P ∧ Word polys Q ∧ VectorIn polys x ∧ VectorIn polys y ∧ E = (D.act P Q).hubMove x y ∧
    SameModRows (E.mat) (m * onSatellites Q * hubCol y) (m')
variable {D E F : Hub ι} {x y : ι → Series} {P Q : SeriesMatrix ι} {m m' m'' : Matrix τ (Option ι) Series}

theorem SameModRows.hubRelated (h : SameModRows (D.mat) (m) (m')) : HubRelated D m D m' :=
  ⟨1, 1, 0, 0, .one, .one, .zero, .zero, by simp, by simpa using h⟩

theorem hubRelated_hubMove (D : Hub ι) (m : Matrix τ (Option ι) Series) (hx : VectorIn polys x)
    (hy : VectorIn polys y) : HubRelated D m (D.hubMove x y) (m * hubCol y) :=
  ⟨1, 1, x, y, .one, .one, hx, hy, by simp, .of_eq (by simp)⟩

theorem hubRelated_act (D : Hub ι) (m : Matrix τ (Option ι) Series) (hP : Word polys P) (hQ : Word polys Q) :
    HubRelated D m (D.act P Q) (m * onSatellites Q) := ⟨P, Q, 0, 0, hP, hQ, .zero, .zero, by simp, .of_eq (by simp)⟩

theorem HubRelated.trans (h : HubRelated D m E m') (h' : HubRelated E m' F m'') : HubRelated D m F m'' := by
  obtain ⟨P, Q, x, y, hP, hQ, hx, hy, rfl, c⟩ := h
  obtain ⟨P', Q', x', y', hP', hQ', hx', hy', rfl, c'⟩ := h'
  refine ⟨_, _, _, _, hP'.mul hP, hQ.mul hQ',
    (hx.vecMul hP'.inv.matrixIn).add hx', (hQ'.inv.matrixIn.mulVec hy).add hy',
    by rw [Hub.act_hubMove _ _ _ hP' hQ', Hub.hubMove_hubMove, Hub.act_act],
    .trans (.of_eq ?_) (((c.act hP' Q').hubMove hx' y').trans c')⟩
  rw [mul_hubCol_mul_onSatellites hQ', ← hubCol_mul, ← onSatellites_mul]
  simp only [Matrix.mul_assoc]

theorem HubRelated.symm (h : HubRelated D m E m') : HubRelated E m' D m := by
  obtain ⟨P, Q, x, y, hP, hQ, hx, hy, rfl, c⟩ := h
  have back := (c.symm.hubRelated.trans (hubRelated_hubMove _ _ hx.neg hy.neg)).trans (hubRelated_act _ _ hP.inv hQ.inv)
  rw [Matrix.mul_assoc _ (hubCol y), hubCol_mul] at back
  simpa [Hub.hubMove_hubMove, Hub.act_act, hP.inv_mul, hQ.mul_inv, Matrix.mul_assoc, onSatellites_mul] using back

theorem hubRelated_pad_act (D : Hub ι) (m : Matrix τ ι Series) (hP : Word polys P) (hQ : Word polys Q) (e : ι ↪ κ) :
    HubRelated (D.pad e) (offHub (padCols e m)) ((D.act P Q).pad e) (offHub (padCols e (m * Q))) := by
  rw [Hub.pad_act, ← padCols_mul_pad, ← offHub_mul_onSatellites]
  exact hubRelated_act _ _ (hP.pad e) (hQ.pad e)

def Matched (D : Hub ι) (m : Matrix τ ι Series) (E : Hub κ) (m' : Matrix τ κ Series) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (e : ι ↪ ν) (e' : κ ↪ ν),
    HubRelated (D.pad e) (offHub (padCols e m)) (E.pad e') (offHub (padCols e' m'))

theorem Matched.act {E : Hub κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series} {P' Q' : SeriesMatrix κ}
    (h : Matched D m E m') (hP : Word polys P) (hQ : Word polys Q) (hP' : Word polys P') (hQ' : Word polys Q') :
    Matched (D.act P Q) (m * Q) (E.act P' Q') (m' * Q') :=
  let ⟨ν, _, _, e, e', h⟩ := h
  ⟨ν, _, _, e, e', ((hubRelated_pad_act D m hP hQ e).symm.trans h).trans (hubRelated_pad_act E m' hP' hQ' e')⟩
end SC16

-- CommonLimit/MatchedHubs/NewHub
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def insertHub (s : Series) (D : Hub ι) : Hub ι := ⟨0, s • D.a, s • D.b, D.W + vecMulVec (s • D.b) (s • D.a)⟩

theorem insertHub_pad (s : Series) (D : Hub ι) (e : ι ↪ κ) : (insertHub s D).pad e = insertHub s (D.pad e) := by
  simp only [insertHub, Hub.pad, pad_add_vecMulVec, padVec_smul]

theorem insertHub_act (s : Series) (D : Hub ι) (P Q : SeriesMatrix ι) :
    (insertHub s D).act P Q = insertHub s (D.act P Q) := by
  simp only [insertHub, Hub.act, mul_add, add_mul, mul_vecMulVec, vecMulVec_mul, smul_vecMul, mulVec_smul]

theorem insertHub_flip (s : Series) (D : Hub ι) : (insertHub s D).flip = insertHub s D.flip := by
  simp only [insertHub, Hub.flip, transpose_add, transpose_vecMulVec]

def auxiliaryHub (s : Series) (D : Hub ι) : Hub (Option ι) :=
  ⟨1, -Pi.single none 1, Pi.single none 1, bordered (1 + s * s * D.h) (s • D.a) (-(s • D.b)) D.W⟩
variable {s : Series} {D : Hub ι} {m n : Matrix τ ι Series}

theorem offHub_mul_bordered (m : Matrix τ ι Series) (h : Series) (a : ι → Series) (W : SeriesMatrix ι) :
    offHub m * bordered h a 0 W = offHub (m * W) :=
  Matrix.ext (by rintro s (_ | j) <;> simp [offHub, Matrix.mul_apply, Fintype.sum_option])

theorem SameModRows.insertHub (c : SameModRows (D.W) (m) (n)) (hb : VectorIn polys (s • D.b)) :
    SameModRows ((insertHub s D).mat) (offHub m) (offHub n) := by
  obtain ⟨Y, hY, rfl⟩ := c
  refine (sameModRows_word_mul (word_col hb)).1 ⟨offHub Y, padCols_some Y ▸ hY.padCols _, ?_⟩
  rw [show bordered 1 0 (s • D.b) 1 * (SC16.insertHub s D).mat = bordered 1 (-(s • D.a)) 0 D.W by
    simp [SC16.insertHub, Hub.mat, bordered_mul], offHub_mul_bordered]
  exact Matrix.ext (by rintro s (_ | j) <;> simp [offHub])

theorem auxiliaryHub_hubMove (hs : s ∈ polys) (D : Hub ι) (hm : MatrixIn polys m) {x y : ι → Series}
    (hx : VectorIn polys x) (hy : VectorIn polys y) :
    HubRelated (auxiliaryHub s D) (offHub (offHub m)) (auxiliaryHub s (D.hubMove x y)) (offHub (offHub m)) := by
  have hubs : auxiliaryHub s (D.hubMove x y) =
      (auxiliaryHub s D).act (bordered 1 (-(s • x)) 0 1) (bordered 1 0 (s • y) 1) := by
    apply Hub.ext <;> simp only [auxiliaryHub, Hub.act, Hub.hubMove, bordered_mul, neg_vecMul]
    · funext i; cases i <;> simp
    · funext i; cases i <;> simp
    · apply bordered_congr <;> simp [smul_vecMul, mulVec_smul, smul_sub] <;> first | module | ring
  refine ⟨_, _, 0, 0, word_row (hx.smul hs).neg, word_col (hy.smul hs), .zero, .zero,
    by rw [Hub.hubMove_zero, hubs], ?_⟩
  rw [hubCol_zero, Matrix.mul_one, offHub_mul_onSatellites]
  refine ⟨of fun k i => i.elim (-(m k ⬝ᵥ (s • y))) 0, ?_, Matrix.ext ?_⟩
  · rintro k (_ | i); exacts [neg_mem (VectorIn.dot (hm k) (hy.smul hs)), zero_mem _]
  · rintro k (_ | _ | j) <;>
      simp [offHub, Matrix.mul_apply, Fintype.sum_option, auxiliaryHub, Hub.mat, dotProduct, Matrix.one_apply]

theorem auxiliaryHub_insertHub (hs : s ∈ polys) (m : Matrix τ ι Series) (ha : VectorIn polys D.a)
    (hb : VectorIn polys D.b) (loopless : D.h = 0) :
    HubRelated (auxiliaryHub s D) (offHub (offHub m)) ((insertHub s D).pad .some) (offHub (offHub m)) := by
  refine ⟨_, _, -Pi.single none 1, Pi.single none 1, word_col (hb.smul hs), word_row (ha.smul hs).neg,
    by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem), by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem), ?_, .of_eq ?_⟩
  · simp only [auxiliaryHub, insertHub, loopless, mul_zero, add_zero]
    generalize s • D.a = a
    generalize s • D.b = b
    have pivot : bordered 1 0 b 1 * bordered 1 a (-b) D.W * bordered 1 (-a) 0 1 =
        bordered 1 0 0 (D.W + vecMulVec b a) := by simp [bordered_mul, add_comm]
    have padded (a : ι → Series) : padVec .some a = fun i => i.elim 0 a := funext fun
      | none => padVec_out _ _ Option.some_ne_none
      | some i => padVec_apply .some a i
    apply Hub.ext <;> simp only [Hub.act, Hub.hubMove, Hub.pad, pivot, padded, neg_vecMul, pad_some]
    · simp
    · funext i; cases i <;> simp
    · funext i; cases i <;> simp
  · rw [offHub_mul_onSatellites, offHub_mul_bordered, Matrix.mul_one]
    refine Matrix.ext ?_
    rintro k (_ | _ | j) <;> simp [offHub, hubCol, Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]

def VectorsCorrespond (D : Hub ι) (m : Matrix τ ι Series) (E : Hub κ) (m' : Matrix τ κ Series) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (e : ι ↪ ν) (e' : κ ↪ ν) (P Q : SeriesMatrix ν) (x y : ν → Series),
    Word polys P ∧ Word polys Q ∧ VectorIn polys x ∧ VectorIn polys y ∧ E.pad e' = ((D.pad e).act P Q).hubMove x y ∧
      SameModRows ((E.pad e').W) (padCols e m * Q) (padCols e' m')

theorem VectorsCorrespond.matched {E : Hub κ} {m' : Matrix τ κ Series} (h : VectorsCorrespond D m E m') (hs : s ∈ polys)
    (hD : D.IsPolynomial) (hm : MatrixIn polys m) (looplessD : D.h = 0) (looplessE : E.h = 0) :
    Matched (insertHub s D) m (insertHub s E) m' := by
  obtain ⟨ν, _, _, e, e', P, Q, x, y, hP, hQ, hx, hy, h, c⟩ := h
  have before := (hD.pad e).act hP hQ
  have after : (E.pad e').IsPolynomial := h ▸ before.hubMove hx hy
  have words := hubRelated_pad_act (insertHub s (D.pad e)) (padCols e m) hP hQ .some
  have moves := auxiliaryHub_hubMove hs ((D.pad e).act P Q) ((hm.padCols e).mul hQ.matrixIn) hx hy
  have marks := (c.insertHub (after.b.smul hs)).pad (.optionMap .some)
  rw [← h] at moves
  simp only [insertHub_act, ← Hub.mat_pad, padCols_offHub, padCols_some] at words marks
  refine ⟨Option ν, inferInstance, inferInstance, e.trans .some, e'.trans .some, ?_⟩
  rw [← Hub.pad_pad, ← Hub.pad_pad, insertHub_pad s D, insertHub_pad s E, ← padCols_padCols, ← padCols_padCols,
    padCols_some, padCols_some]
  exact (((words.trans (auxiliaryHub_insertHub hs _ before.a before.b looplessD).symm).trans moves).trans
    (auxiliaryHub_insertHub hs _ after.a after.b looplessE)).trans marks.hubRelated
end
end SC16

-- CommonLimit/MatchedHubs/Vectors
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  {N : SeriesMatrix ι} {M : SeriesMatrix κ}

theorem Grows.not_mem_polys {x : Series} (h : Grows x) : x ∉ polys := fun hx => by
  obtain ⟨k, positive, zero⟩ := ((h.eventually_ge_atTop 1).and (mem_polys.1 hx)).exists
  omega

theorem eventually_nonneg [Fintype τ] {m : Matrix τ ι Series} {m' : Matrix τ κ Series} {e : ι ↪ ν} {e' : κ ↪ ν}
    {P Q : SeriesMatrix ν} (hN : Plain N) (coneN : GeneratesCone N m) (coneM : GeneratesCone M m') (hP : Word polys P)
    (hQ : Word polys Q) (eq : pad e' M = P * pad e N * Q) (marks : SameModRows (pad e' M) (padCols e m * Q) (padCols e' m'))
    (i : κ) (j : ν) : ∀ᶠ k in atTop, 0 ≤ coeff k ((Q⁻¹ * (pad e N)⁻¹) (e' i) j) := by
  obtain ⟨w, polys_w, nonneg_w, spans⟩ := coneM.spans
  obtain ⟨n, nonneg_n, positive⟩ := coneN.positive
  have overM := marks.mul_left polys_w
  rw [← Matrix.mul_assoc, mul_padCols, mul_padCols] at overM
  have overN := (overM.trans (spans.pad e')).map (R := Q⁻¹) (M := pad e N) hP.matrixIn
    (by rw [eq, hQ.mul_inv_cancel_right])
  rw [hQ.mul_inv_cancel_right] at overN
  obtain ⟨Y, polys_Y, rows⟩ := ((positive.symm.mul_left polys_w).pad e).trans overN
  have entry (Φ : SeriesMatrix ν) : Φ (e' i) j = (padCols e' (1 : SeriesMatrix κ) * Φ) i j := by
    rw [padCols, Matrix.one_mul]
    simp [Matrix.mul_apply, inclusion]
  rw [entry (Q⁻¹ * _), ← Matrix.mul_assoc, rows, Matrix.add_mul, Matrix.mul_assoc Y, (hN.pad e).acyclic.mul_inv,
    Matrix.mul_one]
  filter_upwards [mem_polys.1 (polys_Y i j)] with k vanishes
  rw [Matrix.add_apply, map_add, vanishes, add_zero]
  exact coeff_nonneg ((((nonneg_w.mul nonneg_n).mul (inclusion_nonneg e).transpose).mul (hN.pad e).inv_nonneg) i j) k

structure PosVec (u : ι → Series) : Prop where
  mem : VectorIn polys u
  nonneg : 0 ≤ u
  ne : u ≠ 0

theorem posVec_front (hN : Plain N) {ξ : ι → Series} (start : VectorIn polys (ξ ᵥ* N))
    (late : ∀ j, ∀ᶠ k in atTop, 0 ≤ coeff k (ξ j)) (infinite : ¬ VectorIn polys ξ) :
    ∀ᶠ K in atTop, PosVec (front N K ξ) := by
  have coeff_tail (η : ι → Series) (K j n) : coeff n ((η - truncateVec K η) j) = if n < K then 0 else coeff n (η j) :=
    coeff_sub_truncate ..
  have finite (K) : VectorIn polys (front N K ξ) := by
    rw [front, sub_vecMul]; exact start.sub ((truncateVec_polys _ _).vecMul hN.polys)
  obtain ⟨K₀, nonneg⟩ := eventually_atTop.1 (eventually_all.2 late)
  obtain ⟨K₁, ended⟩ := eventually_atTop.1 (eventually_all.2 fun j => mem_polys.1 (finite K₀ j))
  filter_upwards [eventually_ge_atTop K₀, eventually_ge_atTop K₁] with K le₀ le₁
  refine ⟨finite K, ?_, fun zero => infinite ?_⟩
  · have tail (j) : 0 ≤ (ξ - truncateVec K₀ ξ) j :=
      nonneg_iff_coeff.2 fun n => by rw [coeff_tail]; split_ifs; exacts [le_rfl, nonneg n (by omega) j]
    have same : front N K (ξ - truncateVec K₀ ξ) = front N K ξ :=
      congrArg (· ᵥ* N) (funext fun j => PowerSeries.ext fun n => by simp only [coeff_tail]; split_ifs <;> omega)
    exact same ▸ front_nonneg hN.nonneg (fun j => truncate_nonneg (tail j) K) fun j k hk => (ended k (by omega) j).ge
  · have paths := congrArg (· ᵥ* N⁻¹) zero
    simp only [front, vecMul_vecMul, hN.acyclic.mul_inv, vecMul_one, zero_vecMul, sub_eq_zero] at paths
    exact paths ▸ truncateVec_polys K ξ

theorem late_front (hN : Plain N) (e : ι ↪ κ) {ξ u₀ : κ → Series} (counts : ξ ᵥ* pad e N = u₀)
    (start : VectorIn polys u₀) (late : ∀ j, ∀ᶠ k in atTop, 0 ≤ coeff k (ξ (e j))) (infinite : ¬ VectorIn polys ξ) :
    ∀ᶠ K in atTop, ∃ u, PosVec u ∧ padVec e u = u₀ - truncateVec K ξ ᵥ* pad e N := by
  subst counts
  have isolated (η : κ → Series) {k} (hk : ∀ i, e i ≠ k) : (η ᵥ* pad e N) k = η k := by
    simp [vecMul, dotProduct, pad_out_right e N hk, Matrix.one_apply]
  obtain ⟨K₀, degree⟩ := eventually_atTop.1 (eventually_all.2 fun k => mem_polys.1 (start k))
  have everywhere (k) : ∀ᶠ n in atTop, 0 ≤ coeff n (ξ k) := by
    obtain ⟨i, rfl⟩ | hk := in_or_out e k
    exacts [late i, eventually_atTop.2 ⟨K₀, fun n hn => isolated ξ hk ▸ (degree n hn k).ge⟩]
  filter_upwards [posVec_front (hN.pad e) start everywhere infinite, eventually_ge_atTop K₀] with K positive le
  have padded : padVec e (fun i => front (pad e N) K ξ (e i)) = front (pad e N) K ξ := funext fun k => by
    obtain ⟨i, rfl⟩ | hk := in_or_out e k
    · exact padVec_apply ..
    rw [padVec_out e _ hk, front, isolated _ hk]
    refine PowerSeries.ext fun n => .symm ((coeff_sub_truncate ..).trans ?_)
    rw [map_zero, ← isolated ξ hk]; split_ifs; exacts [rfl, degree n (by omega) k]
  refine ⟨_, ⟨fun i => positive.mem _, fun i => positive.nonneg _, fun zero => ?_⟩, padded.trans (sub_vecMul ..)⟩
  exact positive.ne (by rw [← padded, zero, padVec, mulVec_zero])
end
end SC16

-- CommonLimit/FirstHub
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι}

def HasHub (N : SeriesMatrix ι) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (D : Hub ν), RichHub D ∧ JoinedByChain N D.mat

theorem JoinedByChain.hasHub {M : SeriesMatrix κ} (h : JoinedByChain N M) : HasHub M → HasHub N :=
  fun ⟨ν, _, _, D, rich, chain⟩ => ⟨ν, _, _, D, rich, h.trans chain⟩

theorem PlainHub.remove {τ : Type} {a b : ι → Series} (h : PlainHub ⟨0, a, b, N + vecMulVec b a⟩)
    (m : Matrix τ ι Series) : Presentation N ∧ Chain N m (Hub.mat ⟨0, a, b, N + vecMulVec b a⟩) (offHub m) := by
  have graph := h.presentation
  simp only [Hub.mat, sub_zero] at graph ⊢
  have removed := graph.remove m
  rw [neg_vecMulVec, vecMulVec_neg, neg_neg, add_sub_cancel_right] at removed
  exact ⟨removed.1, removed.2.symm⟩
namespace FirstHub
variable {i j : ι} {K : ℕ}

theorem grows_of_window (h : Plain N) {l : ι} {a : ℕ} (pos : 1 ≤ a)
    (window : ∀ i k, a ≤ k → k < 2 * a → 2 ≤ coeff k (N⁻¹ i l)) (i : ι) : Grows (N⁻¹ i l) := by
  have doubles {k} (hk : a ≤ k) : 2 * coeff (k - a) (N⁻¹ i l) ≤ coeff k (N⁻¹ i l) := by
    have joined := h.join i l l (k - a) a
    rw [Nat.sub_add_cancel hk, mul_comm] at joined
    exact (mul_le_mul_of_nonneg_right (window l a le_rfl (by omega)) (coeff_nonneg (h.inv_nonneg i l) _)).trans joined
  have unbounded (n : ℕ) : ∃ K, ∀ k, K ≤ k → (n : ℤ) < coeff k (N⁻¹ i l) := by
    induction n with
    | zero =>
      refine ⟨a, fun k => ?_⟩
      induction k using Nat.strong_induction_on with | _ k ih => ?_
      intro hk
      have := window i k hk; have := ih (k - a); have := doubles hk
      omega
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K + a, fun k hk => ?_⟩
      have := hK (k - a); have := doubles (k := k) (by omega)
      omega
  exact tendsto_atTop_atTop.2 fun B => (unbounded B.toNat).imp fun K hK k hk => by have := hK k hk; omega

theorem grows_of_edge (h : Plain N) {k : ι} (grows : Grows (N⁻¹ k i)) (edge : (1 - N) i j ≠ 0) : Grows (N⁻¹ k j) := by
  refine (grows.mul_left (h.inv_nonneg k i) (h.nonneg i j) edge).mono ?_
  have continued : _ ≤ (N⁻¹ * (1 - N)) k j := le_dot (h.inv_nonneg k) (fun i => h.nonneg i j) i
  rw [mul_sub, h.acyclic.inv_mul, mul_one, mul_comm] at continued
  exact continued.trans (sub_le_self _ (EntriesNonneg.one k j))

theorem exists_edge_out (h : Rich N) (hij : i ≠ j) : ∃ l, l ≠ j ∧ N j l ≠ 0 := by
  by_contra! trapped
  have entry := congrFun₂ h.acyclic.mul_inv j i
  rw [Matrix.mul_apply, one_apply_ne hij.symm,
    sum_eq_single_of_mem j (mem_univ j) fun l _ hl => by rw [trapped l hl, zero_mul]] at entry
  exact (h.grows j i).ne_zero ((isUnit_iff_constantCoeff.2 (by simp [h.const_apply])).mul_right_eq_zero.1 entry)

structure OnCirclingPaths (N : SeriesMatrix ι) (i j : ι) (K : ℕ) (D : Hub ι) : Prop where
  plain : PlainHub D
  joined : JoinedByChain N D.mat
  entrance : D.b i = (1 - N) i j * (1 - N) j j ^ K
  exit : ∀ l, l ≠ j → D.a l = (1 - N) j l
  bypass : (1 - D.W) i j = (1 - N) i j * (1 - N) j j ^ (K + 1)
  short : ∀ k l n, l ≠ j → n < K → coeff n (D.W⁻¹ k l) = coeff n (N⁻¹ k l)

theorem exists_onCirclingPaths (h : Plain N) (hij : i ≠ j) (K : ℕ) : ∃ D, OnCirclingPaths N i j K D := by
  obtain ⟨G, hG⟩ : ∃ G, 1 - N = G := ⟨_, rfl⟩
  have edges : ∀ k l, Edges (G k l) := hG ▸ h.edges
  have hN (k l) : N k l = (if k = l then 1 else 0) - G k l := by simp [← hG, Matrix.one_apply]
  have circling (n) : Edges (G i j * G j j ^ n) :=
    (edges i j).mul_right (pow_mem (edges j j).mem n) (pow_nonneg (edges j j).nonneg n)
  obtain ⟨fewer, edges_fewer, geometric⟩ : ∃ s, Edges s ∧ s * (1 - G j j) = G i j * (1 - G j j ^ K) :=
    ⟨∑ n ∈ range K, G i j * G j j ^ n, edges_sum circling, by rw [← Finset.mul_sum, mul_assoc, geom_sum_mul_neg]⟩
  obtain ⟨M, recoded⟩ : ∃ M, M = transvection i j (fewer + G i j * G j j ^ K) * N := ⟨_, rfl⟩
  let a (l : ι) : Series := if l = j then 0 else G j l
  let b (k : ι) : Series := if k = i then G i j * G j j ^ K else 0
  have satellites (k l) : (1 - (M + vecMulVec b a)) k l =
      if k = i then (if l = j then G i j * G j j ^ (K + 1) else G i l + fewer * G j l) else G k l := by
    simp only [recoded, Matrix.sub_apply, Matrix.add_apply, letter_mul_apply, vecMulVec_apply, Matrix.one_apply, hN,
      a, b]
    by_cases hk : k = i
    · by_cases hl : l = j
      · simp only [hk, hl, ite_true]; linear_combination -geometric
      · simp only [hk, hl, Ne.symm hl, ite_true, ite_false]; ring
    · simp only [hk, ite_false]; ring
  have plainW : Plain (M + vecMulVec b a) := plain_of_edges fun k l =>
    satellites k l ▸ ((circling _).ite ((edges i l).add (edges_fewer.mul (edges j l)))).ite (edges k l)
  have plain : PlainHub ⟨0, a, b, M + vecMulVec b a⟩ :=
    ⟨.zero, fun l => Edges.zero.ite (edges j l), fun k => (circling K).ite .zero, plainW⟩
  obtain ⟨graphM, subdivide⟩ := plain.remove N
  have recode : Chain N N M N := chain_row _ h.presentation graphM (.single (edges_fewer.add (circling K)).mem)
    (separated_single hij) (by rw [recoded, transvection, one_add_mul])
  refine ⟨_, plain, (recode.trans subdivide).joined, hG ▸ if_pos rfl, fun l hl => hG ▸ if_neg hl,
    by rw [satellites, if_pos rfl, if_pos rfl, hG], fun k l n hl short => ?_⟩
  obtain ⟨E, inverse⟩ := inv_congr (z := G j j ^ K) (E := vecMulVec (fun k => if k = i then G i j else 0) a)
    graphM.acyclic.unit plainW.acyclic.unit (by rw [← smul_vecMulVec]; congr 2; funext k; simp [b, mul_comm])
  have long := (pow_dvd_pow_of_dvd (X_dvd_iff.2 (edges j j).const) K).mul_right (E k l)
  rw [inverse, Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul, X_pow_dvd_iff.1 long n short, add_zero,
    recoded, Matrix.mul_inv_rev, letter_inv hij, mul_letter_apply, if_neg hl, add_zero]

theorem hasHub_of_loop (h : Rich N) {other : ι} (ne : other ≠ j) (loop : (1 - N) j j ≠ 0) : HasHub N := by
  obtain ⟨i, hij, into⟩ := exists_edge_out h.transpose ne
  obtain ⟨o, hoj, out⟩ := exists_edge_out h ne
  obtain ⟨a, two_paths⟩ := eventually_atTop.1
    (eventually_all.2 fun i => eventually_all.2 fun j => (h.grows i j).eventually_ge_atTop 2)
  obtain ⟨D, hD⟩ := exists_onCirclingPaths h.toPlain hij (2 * (a + 1))
  have circling (n) : (1 - N) i j * (1 - N) j j ^ n ≠ 0 :=
    (mul_pos ((h.nonneg i j).lt_of_ne' (by simpa [hij] using into)) (pow_pos ((h.nonneg j j).lt_of_ne' loop) n)).ne'
  have elsewhere (k l) (hl : l ≠ j) : Grows (D.W⁻¹ k l) :=
    grows_of_window hD.plain.W a.succ_pos (fun k n _ short => hD.short k l n hl short ▸ two_paths n (by omega) k l) k
  refine ⟨ι, _, _, D, ⟨hD.plain, fun k l => ?_, Function.ne_iff.2 ⟨o, ?_⟩, Function.ne_iff.2 ⟨i, ?_⟩⟩, hD.joined⟩
  · obtain rfl | hl := eq_or_ne l j
    exacts [grows_of_edge hD.plain.W (elsewhere k i hij) (hD.bypass ▸ circling _), elsewhere k l hl]
  · simpa [hD.exit o hoj, hoj.symm] using out
  · exact hD.entrance ▸ circling _
variable {c v e e' : Series}

theorem exists_two_loops (hc : Edges c) (hv : v = 1 + c * v) (grows : Grows v) :
    ∃ e e', Edges e ∧ Edges e' ∧ e ≠ 0 ∧ e' ≠ 0 ∧ c = e + e' := by
  obtain ⟨K, two⟩ := eventually_atTop.1 (grows.eventually_ge_atTop 2)
  obtain ⟨k, hk⟩ := exists_coeff_pos hc.nonneg fun zero => by
    simpa [zero, coeff_one] using (two (K + 1) K.le_succ).trans_eq (congrArg _ hv)
  have pos : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp [hc.const] at hk)
  have first := edges_X_pow pos
  have rest : Edges (c - X ^ k) :=
    ⟨sub_mem hc.mem first.mem, sub_nonneg.2 (X_pow_le hc.nonneg hk), by rw [map_sub, hc.const, first.const, sub_zero]⟩
  refine ⟨_, _, first, rest, (X_pow_pos k).ne', fun single => ?_, by ring⟩
  have one (n) : coeff (k * n) v = 1 := by
    induction n with
    | zero => rw [hv]; simp [hc.const]
    | succ n ih =>
      rw [hv, sub_eq_zero.1 single, map_add, Nat.mul_succ, coeff_X_pow_mul, ih, coeff_one, if_neg (by omega), zero_add]
  linarith [one K, two (k * K) (Nat.le_mul_of_pos_left K pos)]

def splitGraph (e e' : Series) : SeriesMatrix (Option (Fin 1)) := of fun _ j => j.elim e fun _ => e'

theorem rich_splitGraph (he : Edges e) (he' : Edges e') (ne : e ≠ 0) (ne' : e' ≠ 0) (hv : v = 1 + (e + e') * v)
    (nonneg : 0 ≤ v) (grows : Grows v) : Rich (1 - splitGraph e e') := by
  have edges : ∀ i j, Edges (splitGraph e e' i j) ∧ splitGraph e e' i j ≠ 0 := by
    rintro i (_ | j); exacts [⟨he, ne⟩, ⟨he', ne'⟩]
  have square : splitGraph e e' * splitGraph e e' = (e + e') • splitGraph e e' :=
    Matrix.ext fun i j => by simp [splitGraph, Matrix.mul_apply, Fintype.sum_option]; ring
  have paths : (1 - splitGraph e e')⁻¹ = 1 + v • splitGraph e e' := inv_eq_right_inv <| by
    rw [sub_mul, one_mul, mul_add, mul_one, Matrix.mul_smul, square]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination splitGraph e e' i j * hv
  refine ⟨plain_of_edges fun i j => by rw [sub_sub_cancel]; exact (edges i j).1, fun i j => ?_⟩
  refine (grows.mul_left nonneg (edges i j).1.nonneg (edges i j).2).mono ?_
  rw [paths, mul_comm]
  exact le_add_of_nonneg_left (EntriesNonneg.one i j)

theorem joined_splitGraph {N : SeriesMatrix (Fin 1)} (he : Edges e) (he' : Edges e') (loops : (1 - N) 0 0 = e + e')
    (split : Presentation (1 - splitGraph e e')) : JoinedByChain (1 - splitGraph e e') N := by
  let D : Hub (Fin 1) := ⟨0, fun _ => 1, fun _ => e, 1 - of fun _ _ => e'⟩
  have subdivided : Presentation D.mat := by
    refine ⟨Hub.IsPolynomial.mat ⟨zero_mem _, fun _ => one_mem _, fun _ => he.mem, MatrixIn.one.sub fun _ _ => he'.mem⟩,
      ?_, fun i => i.elim 1 fun _ => 0, ?_⟩
    all_goals simp only [Hub.one_sub_mat, D, sub_sub_cancel]; rintro (_ | i) (_ | j)
    exacts [le_rfl, zero_le_one, he.nonneg, he'.nonneg,
      fun _ => map_zero _, by simp, fun _ => he.const, fun _ => he'.const]
  have addRow : JoinedByChain (1 - splitGraph e e') D.mat := Chain.joined (m := splitGraph e e') <|
    chain_row (single none (some 0) (-1)) split subdivided (by (focus repeat' with_reducible first | assumption | apply MatrixIn.single | apply Subring.neg_mem | apply Subring.one_mem)) (separated_single (by simp)) <| Matrix.ext <| by
      rintro (_ | i) (_ | j) <;> simp [D, splitGraph, Hub.mat, Matrix.one_apply, Fin.fin_one_eq_zero]
      ring
  simp only [Hub.mat, D, sub_zero] at subdivided addRow
  refine addRow.trans ?_
  convert (subdivided.remove N).2.joined using 1
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sub_apply, one_apply_eq] at loops
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  simp [vecMulVec_apply]
  linear_combination -loops

theorem hasHub_of_one_vertex {N : SeriesMatrix (Fin 1)} (h : Rich N) : HasHub N := by
  have paths := congrFun₂ h.acyclic.inv_eq 0 0
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, one_apply_eq] at paths
  obtain ⟨e, e', he, he', ne, ne', loops⟩ := exists_two_loops (h.edges 0 0) paths (h.grows 0 0)
  have rich := rich_splitGraph he he' ne ne' (loops ▸ paths) (h.inv_nonneg 0 0) (h.grows 0 0)
  exact (joined_splitGraph he he' loops rich.presentation).symm.hasHub
    (hasHub_of_loop rich (Option.some_ne_none 0) (by rwa [sub_sub_cancel]))

theorem exists_smaller {n : ℕ} {N : SeriesMatrix (Fin (n + 1))} (h : Rich N) (loopless : N 0 0 = 1) :
    ∃ M : SeriesMatrix (Fin n), Rich M ∧ JoinedByChain N M := by
  have blocks : N.submatrix (finSuccEquiv n).symm (finSuccEquiv n).symm =
      bordered 1 (fun j => N 0 j.succ) (fun i => N i.succ 0) (N.submatrix Fin.succ Fin.succ) :=
    Matrix.ext (by rintro (_ | i) (_ | j) <;> simp [loopless])
  obtain ⟨renumbered, renumber⟩ := blocks ▸ h.presentation.submatrix (finSuccEquiv n).symm N
  obtain ⟨smaller, remove⟩ := renumbered.remove (0 : SeriesMatrix _)
  refine ⟨_, ⟨⟨smaller.polys, smaller.nonneg, fun i j => ?_⟩, ?_⟩, renumber.joined.trans remove.joined⟩
  · simp [vecMulVec_apply, h.const_apply, Matrix.one_apply, Fin.succ_ne_zero]
  rw [inv_eq_right_inv (B := N⁻¹.submatrix Fin.succ Fin.succ) (Matrix.ext fun i j => ?_)]
  · exact fun i j => h.grows _ _
  have row := congrFun₂ h.acyclic.mul_inv i.succ j.succ
  have firstRow := congrFun₂ h.acyclic.mul_inv 0 j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at row firstRow
  rw [one_apply_ne (Fin.succ_ne_zero j).symm, loopless] at firstRow
  simp only [Matrix.mul_apply, Matrix.sub_apply, submatrix_apply, vecMulVec_apply, sub_mul, sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, Matrix.one_apply, Fin.succ_inj] at row ⊢
  linear_combination row - N i.succ 0 * firstRow

theorem hasHub_of_numbered {n : ℕ} {N : SeriesMatrix (Fin (n + 1))} (h : Rich N) : HasHub N := by
  induction n with
  | zero => exact hasHub_of_one_vertex h
  | succ n ih =>
    by_cases loopless : N 0 0 = 1
    · obtain ⟨M, rich, joined⟩ := exists_smaller h loopless
      exact joined.hasHub (ih rich)
    · exact hasHub_of_loop h (Fin.succ_ne_zero 0) (by rwa [Matrix.sub_apply, one_apply_eq, sub_ne_zero, ne_comm])
end FirstHub

theorem first_hub [Nonempty ι] (h : Rich N) : HasHub N := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := ι))
  let e : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  refine (Chain.pad (m := N) e.toEmbedding h.presentation).joined.hasHub
    (FirstHub.hasHub_of_numbered ⟨h.toPlain.pad _, ?_⟩)
  rw [pad_inv h.acyclic.unit, pad_equiv]
  exact fun _ _ => h.grows _ _
end
end SC16

-- CommonLimit/MatchedHubs/LongPaths
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Hub ι} {u : Option ι → Series}

theorem Grows.outweighs {x : Series} (h : Grows x) (nonneg : 0 ≤ x) (y : Series) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ k, k ≤ n + d → 0 ≤ coeff k (x - X ^ n * y) ∧ (n ≤ k → 0 < coeff k (x - X ^ n * y)) := by
  obtain ⟨K, large⟩ := eventually_atTop.1 (eventually_all.2 fun j : Fin (d + 1) => h.eventually_gt_atTop (coeff j y))
  filter_upwards [eventually_ge_atTop K] with n hn k hk
  rw [map_sub, coeff_X_pow_mul']
  split_ifs
  · have : coeff (k - n) y < coeff k x := large k (by omega) ⟨k - n, by omega⟩
    omega
  · have := coeff_nonneg nonneg k
    omega

def Hub.subtract (D : Hub ι) (u : Option ι → Series) (n : ℕ) : Hub ι :=
  ⟨D.h - X ^ n * u none, D.a - (X ^ n : Series) • (u ∘ some), D.b, D.W⟩

theorem Hub.row_subtract (n : ℕ) (j : ι) :
    ((D.subtract u n).a ᵥ* (D.subtract u n).W⁻¹) j = (D.a ᵥ* D.W⁻¹) j - X ^ n * ((u ∘ some) ᵥ* D.W⁻¹) j := by
  simp only [Hub.subtract, sub_vecMul, smul_vecMul]; rfl

theorem Hub.firstReturns_subtract (n : ℕ) :
    (D.subtract u n).firstReturns = D.firstReturns - X ^ n * (u none + ((u ∘ some) ᵥ* D.W⁻¹) ⬝ᵥ D.b) := by
  simp only [Hub.subtract, Hub.firstReturns, sub_vecMul, smul_vecMul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

theorem RichHub.repair (h : RichHub D) (hu : VectorIn polys u) : ∀ᶠ n in atTop, ∃ K,
    RichHub ((D.subtract u n).push K) ∧ ∀ k, n ≤ k → 0 < coeff k ((D.subtract u n).push K).firstReturns := by
  obtain ⟨o, -⟩ := Function.ne_iff.1 h.a_ne
  obtain ⟨d, beyond⟩ := eventually_atTop.1
    ((eventually_all.2 fun j => mem_polys.1 (hu j)).and ((h.col o).eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop 1,
    eventually_all.2 fun j => (h.row j).outweighs (h.row_nonneg j) (((u ∘ some) ᵥ* D.W⁻¹) j) d,
    h.firstReturns.outweighs h.firstReturns_nonneg (u none + ((u ∘ some) ᵥ* D.W⁻¹) ⬝ᵥ D.b) (d + d)]
    with n pos paths returns
  simp only [← Hub.row_subtract] at paths
  rw [← Hub.firstReturns_subtract] at returns
  have untouched {x} (j k) (hx : Edges x) (hk : n + d ≤ k) : 0 ≤ coeff k (x - X ^ n * u j) := by
    rw [map_sub, coeff_X_pow_mul', (beyond (k - n) (by omega)).1 j, ite_self, sub_zero]
    exact coeff_nonneg hx.nonneg k
  have long := edges_X_pow pos
  have satellites : Plain (D.subtract u n).W := h.W
  have polynomial : (D.subtract u n).IsPolynomial := ⟨sub_mem h.h.mem (mul_mem long.mem (hu _)),
    h.isPolynomial.a.sub (.smul long.mem fun _ => hu _), h.isPolynomial.b, h.W.polys⟩
  have graph : PlainHub ((D.subtract u n).push (n + d)) := by
    refine plainHub_push polynomial satellites h.b (by omega) ?_ (fun j => nonneg_iff_coeff.2 fun k => ?_)
      (fun k hk => (returns k (by omega)).1) (fun j k => untouched _ k (h.a j)) fun k => untouched _ k h.h
    · simp only [Hub.subtract, map_sub, map_mul, long.const, h.h.const, zero_mul, sub_zero]
    · rw [truncateVec, coeff_truncate]; split_ifs with hk; exacts [(paths j k hk.le).1, le_rfl]
  have exit : 0 < coeff (n + d) (((D.subtract u n).push (n + d)).a o) := by
    rw [Hub.push_a satellites, satellites.coeff_front]; exact (paths o _ le_rfl).2 (by omega)
  refine ⟨n + d, ⟨graph, h.grows, Function.ne_iff.2 ⟨o, ne_zero_of_coeff_pos exit⟩, by rw [Hub.push_b]; exact h.b_ne⟩,
    fun k hk => ?_⟩
  by_cases short : k ≤ n + (d + d)
  · rw [Hub.push, Hub.firstReturns_hubMove satellites.acyclic.unit]; exact (returns k short).2 hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show n + d ≤ k by omega)
  refine (mul_pos exit ?_).trans_le
    ((le_coeff_mul (graph.a_nonneg o) (graph.col_nonneg o) _ j).trans (le_iff_coeff.1 (graph.le_firstReturns o) _))
  rw [Hub.push_b]; exact (beyond j (by omega)).2

theorem PosVec.lengthen {κ : Type} {u : κ → Series} (h : PosVec u) {L : ℕ} (hL : 1 ≤ L) :
    (∀ j, Edges (((X ^ L : Series) • u) j)) ∧ (X ^ L : Series) • u ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h.ne
  exact ⟨fun j => (edges_X_pow hL).mul_right (h.mem j) (h.nonneg j),
    Function.ne_iff.2 ⟨j, (mul_pos (X_pow_pos L) (lt_of_le_of_ne' (h.nonneg j) hj)).ne'⟩⟩

theorem posVec_single (o : ι) : PosVec (Pi.single o 1) :=
  ⟨by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem), Pi.single_nonneg.2 zero_le_one, Function.ne_iff.2 ⟨o, by simp⟩⟩

theorem chain_insertHub {τ : Type} {s : Series} {P Q : SeriesMatrix ι} (hW : Presentation D.W)
    (move : DifferByMove D.W (P * D.W * Q) Q) (h : PlainHub ((insertHub s D).act P Q)) (m : Matrix τ ι Series) :
    Chain D.W m ((insertHub s D).act P Q).mat (offHub (m * Q)) := by
  rw [insertHub_act] at h ⊢
  obtain ⟨graph, subdivide⟩ := PlainHub.remove (N := P * D.W * Q) h (m * Q)
  exact (move.chain hW graph m).trans subdivide

theorem PlainHub.holdsOrbits (h : PlainHub D) {N E : SeriesMatrix (Option ι)} {n q : ℕ} {o : ℕ → ℕ} (hN : Acyclic N)
    (near : D.mat = N + (X ^ n : Series) • E) (returns : ∀ k, n ≤ k → 0 < coeff k D.firstReturns)
    (counts : CountsOrbits (periodicPoints N) o n) (long : q < n) : HoldsOrbits D.mat o q := by
  refine ⟨n, none, D.firstReturns, long, fun k pos short => ?_, ?_, returns⟩
  · rw [← counts k pos short]
    exact coeff_congr (periodicPoints_congr hN.unit h.presentation.acyclic.unit near) short
  · simp only [h.inv, bordered_none_none]; rw [mul_comm, mul_geomSeries h.firstReturns_const]

theorem RichHub.insertHub_rich (h : RichHub D) (hu : PosVec u) (q : ℕ) :
    ∀ᶠ L in atTop, ∃ z E, MatrixIn polys z ∧ Separated z ∧
      E = (insertHub (X ^ L) ⟨0, u, Pi.single none 1, D.mat⟩).act (1 + z) 1 ∧ RichHub E ∧
      ∀ o, (∀ n, CountsOrbits (periodicPoints D.mat) o n) → HoldsOrbits E.W o q := by
  obtain ⟨n, repair⟩ := eventually_atTop.1 (h.repair hu.mem)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop n, eventually_gt_atTop q] with L pos long longer
  obtain ⟨F, x, hx, moved, richF, returns⟩ : ∃ F x, VectorIn polys x ∧ F = (D.subtract u (L + L)).hubMove x 0 ∧
      RichHub F ∧ ∀ k, L + L ≤ k → 0 < coeff k F.firstReturns :=
    let ⟨K, repaired⟩ := repair (L + L) (by omega)
    ⟨(D.subtract u (L + L)).push K, _, truncateVec_polys _ _, rfl, repaired⟩
  have satellites : F.mat =
      (D.hubMove x 0).mat + vecMulVec ((X ^ L : Series) • Pi.single none 1) ((X ^ L : Series) • u) := by
    refine Matrix.ext ?_
    rintro (_ | i) (_ | j) <;> simp [moved, Hub.mat, Hub.hubMove, Hub.subtract, vecMulVec_apply] <;> ring
  obtain ⟨exits, exits_ne⟩ := hu.lengthen pos
  obtain ⟨entrance, entrance_ne⟩ := (posVec_single (none : Option ι)).lengthen pos
  have rich : RichHub ⟨0, (X ^ L : Series) • u, (X ^ L : Series) • Pi.single none 1, F.mat⟩ :=
    ⟨⟨.zero, exits, entrance, richF.plain⟩, richF.rich.grows, exits_ne, entrance_ne⟩
  refine ⟨bordered 0 x 0 0, _, by (focus repeat' with_reducible first | assumption | apply MatrixIn.zero | apply MatrixIn.one | apply MatrixIn.add | apply MatrixIn.sub | apply MatrixIn.neg | apply MatrixIn.mul | apply MatrixIn.blocks | apply MatrixIn.bordered | apply VectorIn.zero | apply VectorIn.neg | apply VectorIn.single | apply MatrixIn.single | apply VectorIn.sub | apply VectorIn.vecMul | apply MatrixIn.mulVec | apply VectorIn.dot | apply Subring.zero_mem | apply Subring.one_mem | apply Subring.add_mem), separated_row x, ?_, rich, fun o counts => ?_⟩
  · have move : 1 + bordered 0 x 0 0 = bordered 1 x 0 1 := by simp [← bordered_one, bordered_add]
    have fixed : bordered 1 x 0 1 *ᵥ Pi.single none 1 = Pi.single none 1 := by funext i; cases i <;> simp
    rw [move, insertHub_act]
    simp only [insertHub, Hub.act, fixed, satellites, vecMul_one, Hub.mat_hubMove, bordered_one]
  · have graph := (PlainHub.remove (satellites ▸ rich.toPlainHub) D.mat).1
    have recode := (D.move_row hx).chain h.presentation graph D.mat
    rw [← recode.related.periodicPoints_eq h.presentation.acyclic.unit graph.acyclic.unit] at counts
    rw [smul_vecMulVec, vecMulVec_smul, smul_smul, ← pow_add] at satellites
    exact richF.holdsOrbits graph.acyclic satellites returns (counts _) (by omega)
end
end SC16

-- CommonLimit/Radius
namespace SC16
open PowerSeries Matrix Finset Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Hub ι}
namespace ChoiceOfRadius
variable {x y z f : Series} {ε : ℝ}

def partialNorm (x : Series) (K : ℕ) (ρ : ℝ) : ℝ := ∑ k ∈ range K, ‖coeff k x‖ * ρ ^ k

theorem continuous_partialNorm (x : Series) (K : ℕ) : Continuous (partialNorm x K) := by unfold partialNorm; fun_prop

theorem partialNorm_zero (h : constantCoeff x = 0) (K : ℕ) : partialNorm x K 0 = 0 :=
  sum_eq_zero fun k _ => by cases k <;> simp [h]

theorem partialNorm_open {ρ a b : ℝ} (hx : x ∈ polys) (h : ∀ K, partialNorm x K ρ ≤ a) (hab : a < b) :
    ∀ᶠ s in 𝓝 ρ, 0 ≤ s → ∀ K, partialNorm x K s ≤ b := by
  obtain ⟨d, degree⟩ := eventually_atTop.1 (mem_polys.1 hx)
  filter_upwards [((continuous_partialNorm x d).tendsto ρ).eventually_lt_const ((h d).trans_lt hab)]
    with s near nonneg K
  refine le_trans ?_ near.le
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left K d)) fun _ _ _ => by positivity).trans ?_
  simp [sum_range_add, fun k => degree (d + k) (Nat.le_add_right _ _), partialNorm]

theorem exists_critical_radius (nonneg : 0 ≤ f) (const : constantCoeff f = 0) (grows : Grows f) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ IsGreatest {ρ | ρ ≤ 1 ∧ ∀ K, partialNorm f K ρ ≤ 1} ρ := by
  let s : Set ℝ := {ρ | ρ ≤ 1 ∧ ∀ K, partialNorm f K ρ ≤ 1}
  have zero : 0 ∈ s := ⟨zero_le_one, fun K => by rw [partialNorm_zero const]; exact zero_le_one⟩
  have closed : IsClosed s := isClosed_Iic.and <| by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun K => isClosed_le (continuous_partialNorm f K) continuous_const
  have last := closed.isGreatest_csSup ⟨0, zero⟩ ⟨1, fun _ h => h.1⟩
  refine ⟨sSup s, last.2 zero, last.1.1.lt_of_ne fun one => ?_, last⟩
  obtain ⟨k, two⟩ := (grows.eventually_gt_atTop 1).exists
  have total := last.1.2 (k + 1)
  simp only [one, partialNorm, one_pow, mul_one] at total
  have term := (single_le_sum (f := (‖coeff · f‖)) (fun _ _ => norm_nonneg _) (self_mem_range_succ k)).trans total
  rw [norm_coeff nonneg] at term
  exact two.not_ge (mod_cast term)
variable [Radius]

theorem mem_of_mul_le (hz : z ∈ 𝒪) (hx : 0 ≤ x) (ne : x ≠ 0) (hy : 0 ≤ y) (le : x * y ≤ z) : y ∈ 𝒪 :=
  let ⟨_, bound⟩ := hz
  let ⟨k, term⟩ := exists_X_pow_le hx ne
  (bound.of_le (mul_nonneg (X_pow_nonneg k) hy) ((mul_le_mul_of_nonneg_right term hy).trans le)).unshift.mem

theorem satellites_converge (h : RichHub D) (returns : D.firstReturns ∈ 𝒪) : MatrixIn 𝒪 D.W⁻¹ := fun i j => by
  obtain ⟨a, exit⟩ := Function.ne_iff.1 h.a_ne
  obtain ⟨b, entrance⟩ := Function.ne_iff.1 h.b_ne
  have toHub := mem_of_mul_le returns (h.a_nonneg a) exit (h.col_nonneg a) (h.le_firstReturns a)
  have across := mem_of_mul_le toHub (h.b_nonneg b) entrance (h.W.inv_nonneg a b)
    (by rw [mul_comm]; exact le_dot (h.W.inv_nonneg a) h.b_nonneg b)
  obtain ⟨s, detour⟩ := h.W.dominate (fun i j => (h.grows i j).ne_zero) a b i j
  exact mem_of_mul_le across (X_pow_nonneg s) (X_pow_pos s).ne' (h.W.inv_nonneg i j) detour

theorem exists_near_inverse {W : SeriesMatrix ι} (hW : Plain W) (paths : MatrixIn 𝒪 W⁻¹) (hε : 0 < ε) :
    ∃ T : SeriesMatrix ι, MatrixIn polys T ∧ ∀ i j, NormLE ((1 - T * W) i j) ε := by
  have limit (i j) : Converges atTop (fun K => (W⁻¹.map (truncate K) * W) i j) ((W⁻¹ * W) i j) :=
    converges_sum fun k _ => (converges_truncate (paths i k)).mul (converges_const (hW.polys.to𝒪 k j))
  rw [hW.acyclic.inv_mul] at limit
  obtain ⟨K, near⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => (limit i j).near ε hε).exists
  exact ⟨W⁻¹.map (truncate K), fun _ _ => truncate_mem_polys _ _,
    fun i j => (near i j).neg.cast (neg_sub _ _).symm le_rfl⟩

theorem converges_of_near_inverse {W T : SeriesMatrix ι} (hW : Acyclic W) (hT : MatrixIn polys T)
    (near : ∀ i j, NormLE ((1 - T * W) i j) ε) (lt_one : ε < 1) (contracts : Fintype.card ι * ε ≤ 1 / 2) :
    MatrixIn 𝒪 W⁻¹ := by
  obtain ⟨B, nonneg, bound⟩ := ((eventually_ge_atTop 0).and hT.to𝒪.eventually_normLE).exists
  have approx (n) : ∃ U : SeriesMatrix ι, ∀ i j, X ^ n ∣ (W⁻¹ - U) i j ∧ NormLE (U i j) (2 * B) := by
    induction n with
    | zero => exact ⟨0, fun i j => ⟨by simp, normLE_zero (by linarith)⟩⟩
    | succ n ih =>
      obtain ⟨U, hU⟩ := ih
      have error : W⁻¹ - (T + (1 - T * W) * U) = (1 - T * W) * (W⁻¹ - U) := by
        rw [mul_sub, sub_mul _ _ W⁻¹, mul_assoc, hW.mul_inv, one_mul, mul_one, sub_sub]
      refine ⟨T + (1 - T * W) * U, fun i j => ⟨?_, ?_⟩⟩
      · rw [error, pow_succ']
        exact dvd_sum fun k _ => mul_dvd_mul (X_dvd_iff.2 ((near i k).const lt_one)) (hU k j).1
      · refine ((bound i j).add (normLE_sum fun k _ => (near i k).mul (hU k j).2)).mono ?_
        rw [sum_const, card_univ, nsmul_eq_mul]; nlinarith
  exact fun i j => (normLE_of_approx fun n => (approx n).elim fun U hU => ⟨U i j, hU i j⟩).mem
end ChoiceOfRadius
open ChoiceOfRadius in

theorem exists_radius (h : RichHub D) : ∃ _ : Radius, MatrixIn 𝒪 D.W⁻¹ ∧ ¬ NormLE D.firstReturns 1 := by
  obtain ⟨ρ, nonneg, lt_one, ⟨-, returns⟩, last⟩ :=
    exists_critical_radius h.firstReturns_nonneg h.firstReturns_const h.firstReturns
  obtain ⟨ε, pos, small⟩ : ∃ ε : ℝ, 0 < ε ∧ (Fintype.card ι + 1) * ε = 1 / 2 :=
    ⟨1 / 2 / (Fintype.card ι + 1), by positivity, by field_simp⟩
  have : 0 ≤ Fintype.card ι * ε := by positivity
  obtain ⟨T, hT, near⟩ : ∃ T : SeriesMatrix ι, MatrixIn polys T ∧
      ∀ i j K, partialNorm ((1 - T * D.W) i j) K ρ ≤ ε / 2 := by
    obtain rfl | positive := nonneg.eq_or_lt
    · exact ⟨1, .one, fun i j K => by rw [one_mul, partialNorm_zero (h.W.const i j)]; linarith⟩
    · let _ : Radius := ⟨ρ, positive, lt_one⟩
      exact exists_near_inverse h.W (satellites_converge h ⟨1, returns⟩) (half_pos pos)
  obtain ⟨s, larger, below, near⟩ := Eventually.exists_gt <| (eventually_lt_nhds lt_one).and <|
    eventually_all.2 fun i => eventually_all.2 fun j =>
      partialNorm_open (MatrixIn.one.sub (hT.mul h.W.polys) i j) (near i j) (half_lt_self pos)
  have positive := nonneg.trans_lt larger
  let radius : Radius := ⟨s, positive, below⟩
  refine ⟨radius, ?_, fun returns => larger.not_ge (last ⟨below.le, returns⟩)⟩
  exact converges_of_near_inverse (ε := ε) h.W.acyclic hT (fun i j => near i j positive.le) (by linarith) (by linarith)
end
end SC16

-- CommonLimit/Walk/Cutting
namespace SC16.Walks
open PowerSeries Matrix Finset Filter
open Function (update)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} {i j : ι} {x : ι → Series}
  {W W' : SeriesMatrix ι} {a b e w z α β γ δ α' β' γ' δ' : Series}

def diagonalGraph (x : ι → Series) : SeriesMatrix ι := diagonal fun i => 1 - x i

theorem one_sub_diagonalGraph (x : ι → Series) (i j : ι) : (1 - diagonalGraph x) i j = if i = j then x i else 0 := by
  simp only [diagonalGraph, Matrix.sub_apply, Matrix.one_apply, diagonal_apply]; split_ifs <;> simp

theorem diagonalGraph_mul (h : ∀ i, constantCoeff (x i) = 0) :
    diagonalGraph x * diagonal (fun i => geomSeries (x i)) = 1 := by
  simp only [diagonalGraph, diagonal_mul_diagonal, mul_geomSeries (h _), diagonal_one]

theorem diagonalGraph_inv (h : ∀ i, constantCoeff (x i) = 0) :
    (diagonalGraph x)⁻¹ = diagonal fun i => geomSeries (x i) :=
  inv_eq_right_inv (diagonalGraph_mul h)

def blockGraph (i j : ι) (x : ι → Series) (α β γ δ : Series) : SeriesMatrix ι := 1 - of fun k l =>
  if k = i then (if l = i then α else if l = j then β else 0)
  else if k = j then (if l = i then γ else if l = j then δ else 0) else if k = l then x k else 0

theorem blockGraph_up (h : i ≠ j) (hα : α' = α + z * γ) (hβ : β' = β - z * (1 - δ)) :
    blockGraph i j x α' β' γ δ = transvection i j z * blockGraph i j x α β γ δ := by
  refine Matrix.ext fun k l => ?_
  simp only [letter_mul_apply, blockGraph, Matrix.sub_apply, Matrix.one_apply, of_apply, h.symm, ite_true, ite_false]
  grind

theorem blockGraph_down (h : i ≠ j) (hγ : γ' = γ - z * (1 - α)) (hδ : δ' = δ + z * β) :
    blockGraph i j x α β γ' δ' = transvection j i z * blockGraph i j x α β γ δ := by
  refine Matrix.ext fun k l => ?_
  simp only [letter_mul_apply, blockGraph, Matrix.sub_apply, Matrix.one_apply, of_apply, ite_true]; grind

theorem blockGraph_diag (h : i ≠ j) : blockGraph i j x α 0 0 δ = diagonalGraph (update (update x i α) j δ) := by
  rw [← sub_sub_cancel 1 (diagonalGraph _), blockGraph]
  congr 1
  refine Matrix.ext fun k l => ?_
  simp only [one_sub_diagonalGraph, of_apply, Function.update_apply]; grind

structure Pos (z : Series) : Prop where
  nonneg : 0 ≤ z
  const : constantCoeff z = 0

theorem pos_zero : Pos 0 := ⟨le_rfl, map_zero _⟩

theorem pos_X_pow {k : ℕ} (h : 1 ≤ k) : Pos (X ^ k) := ⟨X_pow_nonneg k, const_of_dvd dvd_rfl h⟩

theorem Pos.add (h : Pos a) (h' : Pos b) : Pos (a + b) := ⟨add_nonneg h.nonneg h'.nonneg, by simp [h.const, h'.const]⟩

theorem Pos.sub (h : Pos a) (h' : Pos b) (hle : b ≤ a) : Pos (a - b) :=
  ⟨sub_nonneg.2 hle, by simp [h.const, h'.const]⟩

theorem Pos.mul (h : Pos a) (h' : 0 ≤ b) : Pos (a * b) := ⟨mul_nonneg h.nonneg h', by simp [h.const]⟩

theorem blockGraph_isGraph (h : i ≠ j) (hx : ∀ k, Pos (x k)) (hα : Pos α) (hβ : 0 ≤ β) (hγ : Pos γ) (hδ : Pos δ) :
    EntriesNonneg (1 - blockGraph i j x α β γ δ) ∧ Acyclic (blockGraph i j x α β γ δ) := by
  refine ⟨fun k l => ?_, fun k => if k = i then 1 else 0, fun k l => ?_⟩ <;>
    simp only [blockGraph, sub_sub_cancel, of_apply]
  · split_ifs <;> simp [hα.nonneg, hβ, hγ.nonneg, hδ.nonneg, (hx k).nonneg]
  · split_ifs <;> simp [hα.const, hγ.const, hδ.const, (hx k).const]

def remainder (z e : Series) : Series := (z - e) * geomSeries e

theorem one_sub_remainder (he : Pos e) : 1 - remainder z e = geomSeries e * (1 - z) := by
  rw [remainder]; linear_combination -mul_geomSeries he.const

theorem Pos.remainder (hz : Pos z) (he : Pos e) (h : e ≤ z) : Pos (remainder z e) :=
  (hz.sub he h).mul (geomSeries_nonneg he.nonneg)

theorem geomSeries_remainder (hz : Pos z) (he : Pos e) (h : e ≤ z) :
    geomSeries (remainder z e) = (1 - e) * geomSeries z := by
  refine (eq_geomSeries (hz.remainder he h).const ?_).symm
  rw [one_sub_remainder he]
  linear_combination (1 - z) * geomSeries z * mul_geomSeries he.const + mul_geomSeries hz.const

theorem geomSeries_remainder_le (hz : Pos z) (he : Pos e) (h : e ≤ z) :
    geomSeries (remainder z e) ≤ geomSeries z := by
  rw [geomSeries_remainder hz he h, sub_mul, one_mul]
  exact sub_le_self _ (mul_nonneg he.nonneg (geomSeries_nonneg hz.nonneg))

theorem all_update {α : Type} [DecidableEq α] {p : Series → Prop} {x : α → Series} (h : ∀ k, p (x k)) (i : α)
    (hz : p z) (k : α) : p (update x i z k) := by
  rw [Function.update_apply]; split_ifs; exacts [hz, h k]
variable [Radius]

structure Loop (z : Series) : Prop where
  pos : Pos z
  star : geomSeries z ∈ 𝒪

theorem Loop.mem (h : Loop z) : z ∈ 𝒪 := mem_𝒪_of_le h.star h.pos.nonneg (le_geomSeries h.pos.nonneg h.pos.const)

theorem loop_zero : Loop 0 := ⟨pos_zero, by simp⟩

theorem Loop.of_geomSeries_le (h : Loop z) (he : Pos e) (hle : geomSeries e ≤ geomSeries z) : Loop e :=
  ⟨he, mem_𝒪_of_le h.star (geomSeries_nonneg he.nonneg) hle⟩

theorem Loop.of_le (h : Loop z) (he : Pos e) (hle : e ≤ z) : Loop e :=
  h.of_geomSeries_le he (geomSeries_mono he.nonneg hle)

theorem Loop.remainder (h : Loop z) (he : Pos e) (hle : e ≤ z) : Loop (remainder z e) :=
  h.of_geomSeries_le (h.pos.remainder he hle) (geomSeries_remainder_le h.pos he hle)

theorem frame_diagonalGraph (h : ∀ i, Loop (x i)) : Frame (diagonalGraph x) := by
  have edges (i j) : Pos ((1 - diagonalGraph x) i j) := by
    rw [one_sub_diagonalGraph]; split_ifs; exacts [(h i).pos, pos_zero]
  refine ⟨MatrixIn.diagonal fun i => sub_mem (one_mem _) (h i).mem, fun i j => (edges i j).nonneg,
    acyclic_of_const fun i j => (edges i j).const, ?_⟩
  rw [diagonalGraph_inv fun i => (h i).pos.const]; exact MatrixIn.diagonal fun i => (h i).star

theorem frame_step (hc : 0 < c) (h : Frame W) (hij : i ≠ j) (hz : z ∈ 𝒪) (graph : EntriesNonneg (1 - W') ∧ Acyclic W')
    (e : W' = transvection i j z * W) : Frame W' ∧ SafeStep c i j z W W' := by
  have frame : Frame W' := ⟨e ▸ (MatrixIn.letter hz).mul h.mem, graph.1, graph.2, by
    rw [e, Matrix.mul_inv_rev, letter_inv hij]; exact h.inv.mul (MatrixIn.letter (neg_mem hz))⟩
  exact ⟨frame, hij, e, h.safe frame hz hc⟩

theorem five_matrices (hc : 0 < c) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hj : x j = 0) (ha : 0 ≤ a) (hb : Pos b)
    (he : Pos e) (haO : a ∈ 𝒪) (hbO : b ∈ 𝒪) (hi : x i = e + a * b) : ∃ W₁ W₂ W₃,
    SafeStep c j i (-(b * geomSeries (x i))) (diagonalGraph x) W₁ ∧
    SafeStep c i j (-a) W₁ W₂ ∧
    SafeStep c j i (b * geomSeries e) W₂ W₃ ∧
    SafeStep c i j (a * geomSeries (remainder (x i) e)) W₃
      (diagonalGraph (update (update x i e) j (remainder (x i) e))) := by
  have pos k := (hx k).pos
  have hle : e ≤ x i := by rw [hi]; exact le_add_of_nonneg_right (mul_nonneg ha hb.nonneg)
  have stay := (hx i).of_le he hle
  have leave := (hx i).remainder he hle
  have start : diagonalGraph x = blockGraph i j x (x i) 0 0 0 := by
    rw [blockGraph_diag hij, Function.update_eq_self, ← hj, Function.update_eq_self]
  have frame₀ := start ▸ frame_diagonalGraph hx
  rw [← blockGraph_diag hij, start]
  obtain ⟨frame₁, step₁⟩ := frame_step hc frame₀ hij.symm (neg_mem (mul_mem hbO (hx i).star))
    (blockGraph_isGraph hij pos (pos i) le_rfl hb pos_zero)
    (blockGraph_down hij (by linear_combination -b * mul_geomSeries (pos i).const) (by ring))
  obtain ⟨frame₂, step₂⟩ := frame_step hc frame₁ hij (neg_mem haO)
    (blockGraph_isGraph hij pos he ha hb pos_zero)
    (blockGraph_up hij (by linear_combination -hi) (by ring))
  obtain ⟨frame₃, step₃⟩ := frame_step hc frame₂ hij.symm (mul_mem hbO stay.star)
    (blockGraph_isGraph hij pos he ha pos_zero leave.pos)
    (blockGraph_down hij (by linear_combination b * mul_geomSeries he.const) (by rw [remainder, hi]; ring))
  obtain ⟨-, step₄⟩ := frame_step hc frame₃ hij (mul_mem haO leave.star)
    (blockGraph_isGraph hij pos he le_rfl pos_zero leave.pos)
    (blockGraph_up hij (by ring) (by linear_combination a * mul_geomSeries leave.pos.const))
  exact ⟨_, _, _, step₁, step₂, step₃, step₄⟩

theorem walk_keeping (hc : 0 < c) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hj : x j = 0) (he : Pos e) (hle : e ≤ x i) :
    SafeWalk c (diagonalGraph x) (diagonalGraph (update (update x i e) j (remainder (x i) e))) := by
  obtain ⟨_, _, _, step₁, step₂, step₃, step₄⟩ := five_matrices hc hx hij hj zero_le_one ((hx i).pos.sub he hle) he
    (one_mem _) (sub_mem (hx i).mem ((hx i).of_le he hle).mem) (by ring)
  exact (((SafeWalk.refl.step step₁).step step₂).step step₃).step step₄

theorem walk_cutting (hc : 0 < c) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hj : x j = 0) (he : Pos e) (hle : e ≤ x i) :
    SafeWalk c (diagonalGraph x) (diagonalGraph (update (update x j e) i (remainder (x i) e))) := by
  have there := walk_keeping hc hx hij hj pos_zero (hx i).pos.nonneg
  rw [remainder, sub_zero, geomSeries_zero, mul_one] at there
  have back := walk_keeping (x := update (update x i 0) j (x i)) hc (all_update (all_update hx i loop_zero) j (hx i))
    hij.symm (by simp [hij]) he (by simpa using hle)
  convert there.trans back using 2
  funext k; simp only [Function.update_apply]; grind
end
end SC16.Walks

-- CommonLimit/Walk/DiagonalForm
namespace SC16.Walks
open PowerSeries Matrix Finset Filter
variable [Radius] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c : ℝ} {i j o : ι}
  {W U : SeriesMatrix ι} {z : Series}

theorem frame_pad (h : Frame W) (f : ι ↪ κ) : Frame (pad f W) :=
  ⟨h.mem.pad f, one_sub_pad_all (p := (0 ≤ ·)) le_rfl h.nonneg f, h.acyclic.pad f,
    by rw [pad_inv h.acyclic.unit]; exact h.inv.pad f⟩

structure Elimination (c : ℝ) (o : ι) (W U : SeriesMatrix ι) : Prop where
  frame : Frame U
  pos : ∀ i j, Pos ((1 - U) i j)
  walk : ∀ s, SafeWalk c (pad (.inl : ι ↪ ι ⊕ Fin s) W) (pad .inl U)
  det : U.det = W.det
  periodicPoints : periodicPoints U = periodicPoints W
  returns : U⁻¹ o o = W⁻¹ o o
namespace Elimination

theorem start (h : Plain W) (paths : MatrixIn 𝒪 W⁻¹) : Elimination c o W W :=
  ⟨⟨h.polys.to𝒪, h.nonneg, h.acyclic, paths⟩, fun i j => ⟨h.nonneg i j, h.const i j⟩, fun _ => .refl, rfl, rfl, rfl⟩

theorem loop (h : Elimination c o W U) (j : ι) : Loop ((1 - U) j j) := by
  have loops := h.pos j j
  refine ⟨loops, mem_𝒪_of_le (h.frame.inv j j) (geomSeries_nonneg loops.nonneg) ?_⟩
  have loopFirst : (1 - U) j j * U⁻¹ j j ≤ ((1 - U) * U⁻¹) j j :=
    le_dot (h.frame.nonneg j) (fun l => h.frame.acyclic.inv_nonneg h.frame.nonneg l j) j
  rw [sub_mul, one_mul, h.frame.acyclic.mul_inv, Matrix.sub_apply U⁻¹, one_apply_eq] at loopFirst
  refine sub_nonneg.1 ((mul_nonneg (geomSeries_nonneg loops.nonneg) (sub_nonneg.2 loopFirst)).trans_eq ?_)
  linear_combination U⁻¹ j j * mul_geomSeries loops.const

theorem pivot_inverse (h : Elimination c o W U) (j : ι) : U j j * geomSeries ((1 - U) j j) = 1 := by
  simpa using mul_geomSeries (h.pos j j).const

theorem letter (hc : 0 < c) (h : Elimination c o W U) (hij : i ≠ j) (hz : z ∈ 𝒪)
    (graph : ∀ k l, Pos ((1 - transvection i j z * U) k l)) (unreached : o = j → ∀ k, k ≠ i → U k i = 0) :
    Elimination c o W (transvection i j z * U) := by
  have frame := (frame_step hc h.frame hij hz
    ⟨fun k l => (graph k l).nonneg, acyclic_of_const fun k l => (graph k l).const⟩ rfl).1
  have word : Word 𝒪 (transvection i j z) := .letter hij hz
  refine ⟨frame, graph, fun s => ?_, ?_, ?_, ?_⟩
  · exact (h.walk s).step ⟨(Function.Embedding.inl : ι ↪ ι ⊕ Fin s).injective.ne hij, by rw [pad_mul, pad_letter],
      (frame_pad h.frame _).safe (frame_pad frame _) hz hc⟩
  · rw [det_mul, word.det, one_mul, h.det]
  · rw [periodicPoints_mul word.unit h.frame.acyclic.unit, word.periodicPoints_eq, zero_add, h.periodicPoints]
  · rw [Matrix.mul_inv_rev, letter_inv hij, mul_letter_apply, ← h.returns]
    split_ifs with chosen
    · have none : (U⁻¹ * U) o i = 0 := by rw [h.frame.acyclic.inv_mul, chosen, one_apply_ne hij.symm]
      rw [Matrix.mul_apply, Fintype.sum_eq_single i fun k hk => by rw [unreached chosen k hk, mul_zero]] at none
      linear_combination z * U⁻¹ o i * h.pivot_inverse i - z * geomSeries ((1 - U) i i) * none
    · exact add_zero _

theorem clear_entry (hc : 0 < c) (h : Elimination c o W U) (hij : i ≠ j) (unreached : o = j → ∀ k, k ≠ i → U k i = 0) :
    ∃ U', Elimination c o W U' ∧ U' i j = 0 ∧ ∀ k m, k ≠ i ∨ U j m = 0 → U' k m = U k m := by
  obtain ⟨z, pos, mem, cleared⟩ : ∃ z, Pos z ∧ z ∈ 𝒪 ∧ (transvection i j z * U) i j = 0 := by
    refine ⟨(1 - U) i j * geomSeries ((1 - U) j j), (h.pos i j).mul (geomSeries_nonneg (h.pos j j).nonneg),
      mul_mem (MatrixIn.one.sub h.frame.mem i j) (h.loop j).star, ?_⟩
    rw [letter_mul_apply, if_pos rfl, Matrix.sub_apply 1 U i j, one_apply_ne hij]
    linear_combination -U i j * h.pivot_inverse j
  refine ⟨_, h.letter hc hij mem (fun k l => ?_) unreached, cleared,
    by rintro k m (h | h) <;> simp [letter_mul_apply, h]⟩
  by_cases hk : k = i
  · by_cases hl : j = l
    · rw [hk, ← hl, Matrix.sub_apply, cleared, one_apply_ne hij, sub_zero]; exact pos_zero
    convert (h.pos k l).add (pos.mul (h.pos j l).nonneg) using 1
    simp only [Matrix.sub_apply, letter_mul_apply, if_pos hk, one_apply_ne hl]; ring
  · simpa [letter_mul_apply, hk] using h.pos k l
end Elimination

theorem clear_column (hc : 0 < c) {s : Finset ι} (new : j ∉ s) (last : o = j → ∀ i, i ≠ j → i ∈ s)
    (before : ∃ U, Elimination c o W U ∧ ∀ k m, k ≠ m → m ∈ s → U k m = 0) :
    ∃ U, Elimination c o W U ∧ ∀ k m, k ≠ m → m ∈ insert j s → U k m = 0 := by
  suffices ∀ rows : Finset ι, ∃ U, Elimination c o W U ∧ ∀ k m, k ≠ m → m = j ∧ k ∈ rows ∨ m ∈ s → U k m = 0 by
    simpa using this univ
  intro rows
  induction rows using Finset.induction_on with
  | empty => simpa using before
  | insert i rows hi ih =>
    obtain ⟨U, stage, zero⟩ := ih
    simp only [Finset.mem_insert]
    by_cases hij : i = j
    · exact ⟨U, stage, fun k m ne _ => zero k m ne (by clear before zero; grind)⟩
    obtain ⟨U', next, cleared, same⟩ := stage.clear_entry hc hij fun e k hk => zero k i hk (.inr (last e i hij))
    refine ⟨U', next, ?_⟩
    rintro k m ne (⟨rfl, rfl | mem⟩ | mem)
    · exact cleared
    · rw [same k m (.inl (by rintro rfl; exact hi mem)), zero k m ne (.inl ⟨rfl, mem⟩)]
    · rw [same k m (.inr (zero j m (by rintro rfl; exact new mem) (.inr mem))), zero k m ne (.inr mem)]

theorem diagonal_form (hc : 0 < c) (h : Plain W) (paths : MatrixIn 𝒪 W⁻¹) (o : ι) :
    ∃ x, (∀ i, Loop (x i)) ∧ Elimination c o W (diagonalGraph x) := by
  have others (s : Finset ι) : o ∉ s → ∃ U, Elimination c o W U ∧ ∀ k m, k ≠ m → m ∈ s → U k m = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨W, .start h paths, by simp⟩
    | insert j s new ih =>
      rw [Finset.mem_insert, not_or]
      exact fun ho => clear_column hc new (fun e => absurd e ho.1) (ih ho.2)
  obtain ⟨U, stage, zero⟩ := clear_column (j := o) hc (by simp) (by simp) (others (univ.erase o) (by simp))
  refine ⟨_, stage.loop, ?_⟩
  convert stage using 1
  refine Matrix.ext fun i j => ?_
  rw [diagonalGraph, diagonal_apply]; split_ifs with h
  · simp [h]
  · exact (zero i j h (by simp [em])).symm
end SC16.Walks

-- CommonLimit/Walk/ShortOrbits
namespace SC16.Walks
open PowerSeries Matrix Finset Filter
open Function (update)
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c : ℝ} {x x₀ x₀' : ι → Series}
  {W W' : SeriesMatrix ι} {e z p : Series} {k n : ℕ} {y : ℕ → Series}

def loopPoints (z : Series) : Series := tDeriv z * geomSeries z

theorem periodicPoints_diagonalGraph (h : ∀ i, constantCoeff (x i) = 0) :
    periodicPoints (diagonalGraph x) = ∑ i, loopPoints (x i) := by
  rw [periodicPoints, diagonalGraph_inv h]; simp [Matrix.trace, diagonalGraph, loopPoints, mul_comm]

theorem coeff_loopPoints (h : X ^ k ∣ z) : coeff k (loopPoints z) = k * coeff k z := by
  have order : X ^ k ∣ tDeriv z :=
    X_pow_dvd_iff.2 fun m hm => by rw [coeff_tDeriv, X_pow_dvd_iff.1 h m hm, mul_zero]
  rw [loopPoints, coeff_mul_of_dvd order, coeff_tDeriv, const_geomSeries, mul_one]

theorem loopPoints_remainder (hz : Pos z) (he : Pos e) (h : e ≤ z) :
    loopPoints (remainder z e) = loopPoints z - loopPoints e := by
  have product : (1 - e) * (1 - remainder z e) = 1 - z := by
    rw [one_sub_remainder he, ← mul_assoc, mul_geomSeries he.const, one_mul]
  have derivative := congrArg tDeriv product
  simp only [tDeriv_mul, map_sub, tDeriv_one] at derivative
  rw [one_sub_remainder he] at derivative
  simp only [loopPoints, geomSeries_remainder hz he h]
  linear_combination -geomSeries z * derivative - tDeriv e * geomSeries e * mul_geomSeries hz.const

theorem coeff_geomSeries_X_pow (hk : 1 ≤ k) (m : ℕ) :
    coeff m (geomSeries (X ^ k : Series)) = if k ∣ m then 1 else 0 := by
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [geomSeries_eq (pos_X_pow hk).const, map_add, coeff_one, if_neg hm.ne', zero_add, coeff_X_pow_mul']
  by_cases h : k ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [if_pos h, Nat.add_sub_cancel_left, ih d (by omega)]
    simp only [Nat.dvd_add_right (dvd_refl k)]
  · rw [if_neg h, if_neg fun h' => h (Nat.le_of_dvd hm h')]

theorem coeff_loopPoints_X_pow (hk : 1 ≤ k) {m : ℕ} (hm : m ≠ 0) :
    coeff m (loopPoints (X ^ k)) = if k ∣ m then (k : ℤ) else 0 := by
  have derivative : tDeriv (X ^ k) = C (k : ℤ) * X ^ k := PowerSeries.ext fun m => by
    rw [coeff_tDeriv, coeff_C_mul, coeff_X_pow]; split_ifs with h <;> simp [h]
  have points : loopPoints (X ^ k) = C (k : ℤ) * (geomSeries (X ^ k) - 1) := by
    rw [loopPoints, derivative]; linear_combination -C (k : ℤ) * geomSeries_eq (pos_X_pow hk).const
  rw [points, coeff_C_mul, map_sub, coeff_geomSeries_X_pow hk, coeff_one, if_neg hm]; simp

theorem diagonalGraph_elim (x : ι → Series) (y : κ → Series) :
    diagonalGraph (Sum.elim x y) = fromBlocks (diagonalGraph x) 0 0 (diagonalGraph y) := by
  rw [diagonalGraph, diagonalGraph, diagonalGraph, fromBlocks_diagonal]
  exact congrArg diagonal (Sum.comp_elim (1 - ·) x y)
variable [Radius]

def Tame (z : Series) : Prop := Pos z ∧ NormLE (geomSeries z) (1 / (1 - r))

theorem Tame.loop (h : Tame z) : Loop z := ⟨h.1, h.2.mem⟩

theorem Pos.tame (h : Pos z) (bound : NormLE z r) : Tame z := ⟨h, bound.geomSeries h.const Radius.lt_one⟩

structure CutStage (c : ℝ) (W : SeriesMatrix ι) (x₀ : ι → Series) (k n : ℕ) (y : ℕ → Series) (x : ι → Series) :
    Prop where
  tame : ∀ j, Tame (y j)
  isolated : ∀ j, n ≤ j → y j = 0
  loop : ∀ i, Loop (x i)
  long : ∀ i, X ^ k ∣ x i
  fewer_paths : ∀ i, geomSeries (x i) ≤ geomSeries (x₀ i)
  walk : ∀ s, n ≤ s → SafeWalk c (pad .inl W) (diagonalGraph (Sum.elim x fun j : Fin s => y j))

theorem Elimination.cutStage {o : ι} (h : Elimination c o W (diagonalGraph x)) (hx : ∀ i, Loop (x i)) :
    CutStage c W x 1 0 (fun _ => 0) x where
  tame _ := pos_zero.tame (normLE_zero Radius.pos.le)
  isolated _ _ := rfl
  loop := hx
  long i := by rw [pow_one]; exact X_dvd_iff.2 (hx i).pos.const
  fewer_paths _ := le_rfl
  walk s _ := by
    have isolated : diagonalGraph (fun _ : Fin s => 0) = 1 := by simp [diagonalGraph]
    rw [diagonalGraph_elim, isolated, ← pad_inl]; exact h.walk s
namespace CutStage

theorem loops (h : CutStage c W x₀ k n y x) (s : ℕ) : ∀ l, Loop (Sum.elim x (fun j : Fin s => y j) l) := by
  rintro (i | j); exacts [h.loop i, (h.tame j).loop]

theorem count (h : CutStage c W x₀ k n y x) : coeff k (∑ i, loopPoints (x i)) = k * ∑ i, coeff k (x i) := by
  simp only [map_sum, coeff_loopPoints (h.long _), Finset.mul_sum]

theorem exists_loop (h : CutStage c W x₀ k n y x) (points : 0 < coeff k (∑ i, loopPoints (x i))) :
    ∃ i, 0 < coeff k (x i) := by
  by_contra! none
  rw [h.count, sum_eq_zero fun i _ => le_antisymm (none i) (coeff_nonneg (h.loop i).pos.nonneg k)] at points
  simp at points

theorem next (h : CutStage c W x₀ k n y x) (hk : 1 ≤ k) (none : coeff k (∑ i, loopPoints (x i)) = 0) :
    CutStage c W x₀ (k + 1) n y x := by
  refine { h with long := fun i => X_pow_dvd_iff.2 fun m hm => ?_ }
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
  · exact X_pow_dvd_iff.1 (h.long i) m hm
  rw [h.count] at none
  exact (sum_eq_zero_iff_of_nonneg fun i _ => coeff_nonneg (h.loop i).pos.nonneg m).1
    ((mul_eq_zero.1 none).resolve_left (by omega)) i (mem_univ _)

theorem cut (hc : 0 < c) (h : CutStage c W x₀ k n y x) (hk : 1 ≤ k) (points : 0 < coeff k (∑ i, loopPoints (x i))) :
    ∃ x', CutStage c W x₀ k (n + 1) (update y n (X ^ k)) x' ∧
      ∑ i, loopPoints (x' i) = ∑ i, loopPoints (x i) - loopPoints (X ^ k) ∧
      ∏ i, (1 - x' i) = geomSeries (X ^ k) * ∏ i, (1 - x i) := by
  obtain ⟨i, hi⟩ := h.exists_loop points
  have hx := (h.loop i).pos
  have he := pos_X_pow hk
  have hle := X_pow_le hx.nonneg hi
  have stage : CutStage c W x₀ k (n + 1) (update y n (X ^ k)) (update x i (remainder (x i) (X ^ k))) :=
    { tame := all_update h.tame n (he.tame ((normLE_X_pow k).mono ((r_pow_anti hk).trans_eq (pow_one _))))
      isolated := fun j hj => by rw [Function.update_apply, if_neg (by omega), h.isolated j (by omega)]
      loop := all_update h.loop i ((h.loop i).remainder he hle)
      long := all_update (p := (X ^ k ∣ ·)) h.long i ((dvd_sub (h.long i) dvd_rfl).mul_right _)
      fewer_paths := fun l => by
        rw [Function.update_apply]; split_ifs with hl
        exacts [hl ▸ (geomSeries_remainder_le hx he hle).trans (h.fewer_paths i), h.fewer_paths l]
      walk := fun s hs => by
        have last := walk_cutting (ι := ι ⊕ Fin s) (i := .inl i) (j := .inr ⟨n, hs⟩) hc (h.loops s) (by simp)
          (h.isolated n le_rfl) he hle
        convert (h.walk s (by omega)).trans last using 2
        funext l
        rcases l with l | l <;> simp only [Function.update_apply, Sum.elim_inl, Sum.elim_inr] <;> simp [Fin.ext_iff] }
  have orbit (l) : loopPoints (update x i (remainder (x i) (X ^ k)) l) =
      loopPoints (x l) - if l = i then loopPoints (X ^ k) else 0 := by
    by_cases hl : l = i <;> simp [hl, loopPoints_remainder hx he hle]
  have factor (l) : 1 - update x i (remainder (x i) (X ^ k)) l =
      (if l = i then geomSeries (X ^ k) else 1) * (1 - x l) := by
    by_cases hl : l = i <;> simp [hl, one_sub_remainder he]
  exact ⟨_, stage, by simp [orbit], by simp only [factor, prod_mul_distrib, Fintype.prod_ite_eq']⟩
end CutStage

def CutFromBoth (c : ℝ) (W W' : SeriesMatrix ι) (x₀ x₀' : ι → Series) (k : ℕ) (p : Series) : Prop :=
  ∃ n y x x', CutStage c W x₀ k n y x ∧ CutStage c W' x₀' k n y x' ∧
    ∑ i, loopPoints (x i) = p ∧ ∑ i, loopPoints (x' i) = p ∧ ∏ i, (1 - x' i) = ∏ i, (1 - x i)

theorem CutFromBoth.next (hc : 0 < c) (h : CutFromBoth c W W' x₀ x₀' k p) (hk : 1 ≤ k) :
    ∃ p', CutFromBoth c W W' x₀ x₀' (k + 1) p' ∧
      ∀ m, m ≠ 0 → coeff m p' = coeff m p - if k ∣ m then coeff k p else 0 := by
  induction left : (coeff k p).toNat using Nat.strong_induction_on generalizing p with | _ N ih => ?_
  obtain ⟨n, y, x, x', h, h', points, points', det⟩ := h
  have nonneg : 0 ≤ coeff k p := by
    rw [← points, h.count]; exact mul_nonneg (by omega) (sum_nonneg fun i _ => coeff_nonneg (h.loop i).pos.nonneg k)
  obtain none | some := nonneg.eq_or_lt
  · exact ⟨p, ⟨n, y, x, x', h.next hk (by rw [points, ← none]), h'.next hk (by rw [points', ← none]),
      points, points', det⟩, by simp [← none]⟩
  obtain ⟨z, hz, orbit, factor⟩ := h.cut hc hk (by rwa [points])
  obtain ⟨z', hz', orbit', factor'⟩ := h'.cut hc hk (by rwa [points'])
  have both : CutFromBoth c W W' x₀ x₀' k (p - loopPoints (X ^ k)) :=
    ⟨_, _, z, z', hz, hz', by rw [orbit, points], by rw [orbit', points'], by rw [factor, factor', det]⟩
  have fewer : coeff k (p - loopPoints (X ^ k)) = coeff k p - k := by
    rw [map_sub, coeff_loopPoints_X_pow hk (by omega), if_pos dvd_rfl]
  obtain ⟨p', finished, count⟩ := ih (coeff k p - k).toNat (by omega) both (by rw [fewer])
  refine ⟨p', finished, fun m hm => ?_⟩
  rw [count m hm, fewer, map_sub, coeff_loopPoints_X_pow hk hm]; split_ifs <;> ring

theorem CutFromBoth.up_to (hc : 0 < c) (h : CutFromBoth c W W' x₀ x₀' 1 p) {o : ℕ → ℕ} {limit : ℕ}
    (counts : CountsOrbits p o limit) (k : ℕ) :
    ∃ p', CutFromBoth c W W' x₀ x₀' (k + 1) p' ∧ (k + 1 < limit → coeff (k + 1) p' = (k + 1 : ℕ) * o (k + 1)) := by
  suffices ∃ p', CutFromBoth c W W' x₀ x₀' (k + 1) p' ∧
      ∀ m, k < m → m < limit → coeff m p' = ∑ d ∈ Ico (k + 1) (m + 1), if d ∣ m then (d * o d : ℤ) else 0 from
    this.imp fun p' ⟨both, count⟩ => ⟨both, fun short => by rw [count _ (by omega) short]; simp⟩
  induction k with
  | zero => exact ⟨p, h, fun m pos short => (counts m pos short).trans (sum_filter ..)⟩
  | succ k ih =>
    obtain ⟨p₁, before, count⟩ := ih
    obtain ⟨p₂, after, lost⟩ := before.next hc (by omega)
    refine ⟨p₂, after, fun m long short => ?_⟩
    rw [lost m (by omega), count m (by omega) short, sum_eq_sum_Ico_succ_bot (by omega),
      count (k + 1) (by omega) (by omega)]
    simp
end
end SC16.Walks

-- Words/Sequences
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {x : Series}

def sequences : Subring ((ℕ → Series) × Series) where
  carrier := {p | (∀ n, p.1 n ∈ polys) ∧ Converges atTop p.1 p.2}
  zero_mem' := ⟨fun _ => zero_mem _, converges_const (zero_mem _)⟩
  one_mem' := ⟨fun _ => one_mem _, converges_const (one_mem _)⟩
  add_mem' h h' := ⟨fun n => add_mem (h.1 n) (h'.1 n), h.2.add h'.2⟩
  neg_mem' h := ⟨fun n => neg_mem (h.1 n), h.2.neg⟩
  mul_mem' h h' := ⟨fun n => mul_mem (h.1 n) (h'.1 n), h.2.mul h'.2⟩

def 𝒮 : Type := sequences
instance : CommRing 𝒮 := inferInstanceAs (CommRing sequences)

def 𝒮.lim : 𝒮 →+* Series := (RingHom.snd _ _).comp sequences.subtype

def 𝒮.term (n : ℕ) : 𝒮 →+* Series :=
  (Pi.evalRingHom (fun _ => Series) n).comp ((RingHom.fst _ _).comp sequences.subtype)

def 𝒮.mk (f : ℕ → Series) (x : Series) (hf : ∀ n, f n ∈ polys) (h : Converges atTop f x) : 𝒮 :=
  (⟨(f, x), hf, h⟩ : sequences)

@[simp] theorem 𝒮.lim_mk (f x hf h) : 𝒮.lim (𝒮.mk f x hf h) = x := rfl

@[simp] theorem 𝒮.term_mk (f x hf h n) : 𝒮.term n (𝒮.mk f x hf h) = f n := rfl

theorem 𝒮.term_mem (s : 𝒮) (n : ℕ) : 𝒮.term n s ∈ polys := (Subtype.property s).1 n

theorem 𝒮.conv (s : 𝒮) : Converges atTop (fun n => 𝒮.term n s) (𝒮.lim s) := (Subtype.property s).2

theorem 𝒮.lim_mem (s : 𝒮) : 𝒮.lim s ∈ 𝒪 := s.conv.mem

theorem 𝒮.ext {s s' : 𝒮} (h : ∀ n, 𝒮.term n s = 𝒮.term n s') (hl : 𝒮.lim s = 𝒮.lim s') : s = s' :=
  Subtype.ext (Prod.ext (funext h) hl)

theorem 𝒮.exists_lift (h : x ∈ 𝒪) : ∃ s : 𝒮, 𝒮.lim s = x :=
  ⟨𝒮.mk _ x (fun n => truncate_mem_polys n x) (converges_truncate h), rfl⟩

theorem 𝒮.exists_const (h : x ∈ polys) : ∃ s : 𝒮, 𝒮.lim s = x ∧ ∀ n, 𝒮.term n s = x :=
  ⟨𝒮.mk _ x (fun _ => h) (converges_const (mem_𝒪_of_polys h)), rfl, fun _ => rfl⟩

def 𝒮.t : 𝒮 := .mk (fun _ => X) X (fun _ => X_mem_polys) (converges_const X_mem_𝒪)

@[simp] theorem 𝒮.lim_t : 𝒮.lim 𝒮.t = X := rfl

@[simp] theorem 𝒮.term_t (n : ℕ) : 𝒮.term n 𝒮.t = X := rfl
variable {a b : 𝒮} {k : ℕ}

def tIdeal (k : ℕ) : Ideal 𝒮 := Ideal.comap 𝒮.lim (Ideal.span {(X ^ k : Series)})

theorem mem_tIdeal : a ∈ tIdeal k ↔ X ^ k ∣ 𝒮.lim a := Ideal.mem_span_singleton

theorem t_pow_mem_tIdeal (k : ℕ) : 𝒮.t ^ k ∈ tIdeal k := by rw [mem_tIdeal, map_pow, 𝒮.lim_t]

def 𝒮.mod (k : ℕ) : 𝒮 →+* 𝒮 ⧸ tIdeal k := Ideal.Quotient.mk _

theorem 𝒮.mod_eq_zero : 𝒮.mod k a = 0 ↔ X ^ k ∣ 𝒮.lim a := Ideal.Quotient.eq_zero_iff_mem.trans mem_tIdeal

theorem 𝒮.mod_mul_eq_zero (ha : a ∈ tIdeal 1) (hb : b ∈ tIdeal k) : 𝒮.mod (k + 1) (a * b) = 0 := by
  rw [𝒮.mod_eq_zero, map_mul, add_comm, pow_add]
  exact mul_dvd_mul (mem_tIdeal.1 ha) (mem_tIdeal.1 hb)

theorem 𝒮.exists_cofactor (h : X ^ k ∣ 𝒮.lim a) : ∃ b : 𝒮, 𝒮.lim a = X ^ k * 𝒮.lim b := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨B, hB⟩ := a.lim_mem
  rw [hx] at hB
  obtain ⟨b, hb⟩ := 𝒮.exists_lift hB.unshift.mem
  exact ⟨b, by rw [hb, hx]⟩

theorem sub_const_mem_tIdeal (a : 𝒮) : a - ((constantCoeff (𝒮.lim a) : ℤ) : 𝒮) ∈ tIdeal 1 := by
  rw [mem_tIdeal, pow_one, X_dvd_iff, map_sub, map_sub, map_intCast, map_intCast]; simp

theorem exists_slow_orders {x : ℕ → Series} (h : Converges atTop x 0) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
    ∀ n, X ^ m n ∣ x n ∧ (m n ≠ 0 → NormLE (x n) (r ^ m n * r ^ m n)) := by
  classical
  let good (n m : ℕ) : Prop := X ^ m ∣ x n ∧ NormLE (x n) (r ^ m * r ^ m)
  refine ⟨fun n => Nat.findGreatest (good n) n, tendsto_atTop.2 fun k => ?_, fun n => ?_⟩
  · filter_upwards [h.dvd k, h.near _ (mul_pos (r_pow_pos k) (r_pow_pos k)), eventually_ge_atTop k] with n dvd near le
    rw [sub_zero] at dvd near
    exact Nat.le_findGreatest le ⟨dvd, near⟩
  · by_cases zero : Nat.findGreatest (good n) n = 0
    · simp [zero]
    · exact (Nat.findGreatest_of_ne_zero rfl zero : good n _).imp_right fun near _ => near

theorem null_is_product (h : 𝒮.lim a = 0) : ∃ x y : 𝒮, 𝒮.lim x = 0 ∧ 𝒮.lim y = 0 ∧ a = x * y := by
  obtain ⟨m, grows, slow⟩ := exists_slow_orders (h ▸ a.conv)
  choose y hy using fun n => exists_eq_mul_right_of_dvd (slow n).1
  have polynomial (n) : y n ∈ polys := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (mem_polys.1 (a.term_mem n))
    refine mem_polys.2 (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
    rw [← hK (k + m n) (by omega), hy, coeff_X_pow_mul]
  have null : Converges atTop y 0 := ⟨zero_mem _, fun ε hε => by
    filter_upwards [grows.eventually (r_pow_small hε), grows.eventually (eventually_ge_atTop 1)] with n small pos
    have near := (slow n).2 (by omega)
    rw [hy] at near
    exact near.unshift.cast (sub_zero _) (by rw [mul_div_cancel_right₀ _ (r_pow_pos _).ne']; exact small.le)⟩
  exact ⟨𝒮.mk (fun n => X ^ m n) 0 (fun n => pow_mem X_mem_polys _) (converges_X_pow.comp grows),
    𝒮.mk y 0 polynomial null, rfl, rfl, 𝒮.ext (fun n => by rw [map_mul]; exact hy n) (by simp [h])⟩
end
end SC16

-- Words/Weights
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι]

inductive WeightLE : Matrix ι ι 𝒮 → ℝ → Prop
  | one {w : ℝ} : 0 ≤ w → WeightLE 1 w
  | step {i j : ι} {a : 𝒮} {P : Matrix ι ι 𝒮} {u v w : ℝ} :
      i ≠ j → NormLE (𝒮.lim a) u → WeightLE P v → u + v ≤ w → WeightLE (transvection i j a * P) w
variable {P Q : Matrix ι ι 𝒮} {u v w : ℝ} {i j : ι}

theorem WeightLE.nonneg (h : WeightLE P w) : 0 ≤ w := by
  induction h with
  | one h => exact h
  | step _ ha _ _ _ => linarith [ha.nonneg]

theorem WeightLE.mono (h : WeightLE P u) (huv : u ≤ v) : WeightLE P v := by
  cases h with
  | one h => exact .one (h.trans huv)
  | step h1 h2 h3 h4 => exact .step h1 h2 h3 (h4.trans huv)

theorem WeightLE.letter {a : 𝒮} (h : i ≠ j) (ha : NormLE (𝒮.lim a) u) : WeightLE (transvection i j a) u := by
  simpa only [mul_one] using WeightLE.step h ha (.one le_rfl) (add_zero u).le

theorem WeightLE.mul (h : WeightLE P u) (h' : WeightLE Q v) : WeightLE (P * Q) (u + v) := by
  induction h with
  | one h => rw [one_mul]; exact WeightLE.mono h' (by linarith)
  | step h1 h2 _ h4 ih => rw [mul_assoc]; exact .step h1 h2 ih (by linarith)

theorem WeightLE.word (h : WeightLE P u) : Word ⊤ P := by
  induction h with
  | one _ => exact .one
  | step h1 _ _ _ ih => exact ih.step h1 trivial

theorem WeightLE.inv (h : WeightLE P u) : WeightLE P⁻¹ u := by
  induction h with
  | one h => rw [inv_one]; exact .one h
  | step h1 h2 _ h4 ih =>
    rw [Matrix.mul_inv_rev, letter_inv h1]
    exact WeightLE.mono (WeightLE.mul ih (WeightLE.letter h1 (h2.neg.cast (map_neg _ _) le_rfl))) (by linarith)

theorem WeightLE.near (h : WeightLE P w) (hw : 2 * w ≤ 1) (k m : ι) :
    NormLE (P.map 𝒮.lim k m - (1 : SeriesMatrix ι) k m) (2 * w) ∧
    NormLE ((P.map 𝒮.lim)⁻¹ k m - (1 : SeriesMatrix ι) k m) (2 * w) := by
  induction h generalizing k m with
  | one h => rw [map_one_matrix, inv_one, sub_self, and_self]; exact normLE_zero (by linarith)
  | @step i j a P u v w hij ha hP h ih =>
    have hu := ha.nonneg
    have ih := ih (by linarith)
    have operation {x y z : Series} {i j : ι} (p : Prop) [Decidable p] (hz : NormLE z u)
        (hx : NormLE (x - (1 : SeriesMatrix ι) k m) (2 * v)) (hy : NormLE (y - (1 : SeriesMatrix ι) i j) (2 * v)) :
        NormLE ((x + if p then z * y else 0) - (1 : SeriesMatrix ι) k m) (2 * w) := by
      have one : NormLE ((1 : SeriesMatrix ι) i j) 1 := by
        rw [Matrix.one_apply]; split_ifs; exacts [normLE_one, normLE_zero zero_le_one]
      have two : NormLE y 2 := (hy.add one).cast (by ring) (by linarith)
      split_ifs
      · exact (hx.add (hz.mul two)).cast (by ring) (by linarith)
      · exact hx.cast (by ring) (by linarith)
    rw [Matrix.map_mul, letter_map, Matrix.mul_inv_rev, letter_inv hij, letter_mul_apply, mul_letter_apply]
    exact ⟨operation _ ha (ih _ _).1 (ih _ _).1, operation _ ha.neg (ih _ _).2 (ih _ _).2⟩

def light : Filter (Matrix ι ι 𝒮) where
  sets := {s | ∃ ε : ℝ, 0 < ε ∧ ∀ P, WeightLE P ε → P ∈ s}
  univ_sets := ⟨1, one_pos, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨ε, hε, h⟩ hs => ⟨ε, hε, fun P hP => hs (h P hP)⟩
  inter_sets := fun ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩ =>
    ⟨min ε δ, lt_min hε hδ, fun P hP =>
      ⟨h P (WeightLE.mono hP (min_le_left _ _)), h' P (WeightLE.mono hP (min_le_right _ _))⟩⟩
end
end SC16

-- Words/Rounding/SmallWords
namespace SC16.Rounding
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} {l : Filter α}
section normed
variable {R : Type} [NormedCommRing R] [NormOneClass R] {f g : α → Matrix ι ι R⟦X⟧} {A B : Matrix ι ι R⟦X⟧}

def NearOne (n : ℕ) (A : Matrix ι ι R⟦X⟧) : Prop := ∀ i j, NormLE (A i j - (1 : Matrix ι ι R⟦X⟧) i j) (r ^ n)

def MatrixConverges (l : Filter α) (f : α → Matrix ι ι R⟦X⟧) (A : Matrix ι ι R⟦X⟧) : Prop :=
  ∀ i j, Converges l (fun n => f n i j) (A i j)

theorem near_one (n : ℕ) : NearOne n (1 : Matrix ι ι R⟦X⟧) := fun i j => by
  rw [sub_self]; exact normLE_zero (r_pow_pos n).le

theorem converges_ite (p : Prop) [Decidable p] {f g : α → R⟦X⟧} {x y : R⟦X⟧} (hf : Converges l f x)
    (hg : Converges l g y) : Converges l (fun n => if p then f n else g n) (if p then x else y) := by
  split_ifs <;> assumption

theorem matrixConverges_const (h : MatrixIn 𝒪 A) : MatrixConverges l (fun _ => A) A :=
  fun i j => converges_const (h i j)

theorem MatrixConverges.mul (hf : MatrixConverges l f A) (hg : MatrixConverges l g B) :
    MatrixConverges l (fun n => f n * g n) (A * B) := fun i j => by
  simp only [Matrix.mul_apply]
  exact converges_sum fun k _ => (hf i k).mul (hg k j)

theorem MatrixConverges.mul_one (hf : MatrixConverges l f 1) (hg : MatrixConverges l g 1) :
    MatrixConverges l (fun n => f n * g n) 1 := by
  simpa only [_root_.mul_one] using hf.mul hg

theorem MatrixConverges.det (hf : MatrixConverges l f A) : Converges l (fun n => (f n).det) A.det := by
  simp only [det_apply']
  exact converges_sum fun σ _ => (converges_const (intCast_mem _ _)).mul (converges_prod fun i _ => hf _ _)

theorem MatrixConverges.adj (hf : MatrixConverges l f A) : MatrixConverges l (fun n => adjugate (f n)) (adjugate A) :=
  fun i j => by
  simp only [adjugate_apply]
  refine MatrixConverges.det fun a b => ?_
  simp only [updateRow_apply]
  exact converges_ite _ (converges_const (VectorIn.single (one_mem _) b)) (hf a b)

theorem matrixConverges_letter (i j : ι) {z : α → R⟦X⟧} (h : Converges l z 0) :
    MatrixConverges l (fun n => transvection i j (z n)) 1 := by
  rw [← transvection_zero (i := i) (j := j)]
  intro a b
  simp only [letter_apply]
  exact (converges_const (by (focus repeat' with_reducible first | assumption | apply ite_mem' | apply Subring.one_mem | apply Subring.zero_mem))).add (converges_ite _ h (converges_const (zero_mem _)))

theorem MatrixConverges.near (hf : MatrixConverges l f 1) (k : ℕ) : ∀ᶠ n in l, NearOne k (f n) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (hf i j).near _ (r_pow_pos k)

theorem matrixConverges_of_nearOne {f : ℕ → Matrix ι ι R⟦X⟧} (h : ∀ n, NearOne n (f n)) : MatrixConverges atTop f 1 :=
  fun i j => ⟨MatrixIn.one i j, fun _ hε => (r_pow_small hε).mono fun n hn => (h n i j).mono hn.le⟩

theorem near_triple (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ m, ∀ A B D : Matrix ι ι R⟦X⟧, NearOne m A → NearOne m B → NearOne m D → NearOne n (A * B * adjugate D) := by
  by_contra! h
  choose A B D hA hB hD h using h
  have hd := (matrixConverges_of_nearOne hD).adj
  rw [adjugate_one] at hd
  obtain ⟨m, hm⟩ :=
    ((((matrixConverges_of_nearOne hA).mul_one (matrixConverges_of_nearOne hB)).mul_one hd).near n).exists
  exact h m hm
end normed

theorem converges_inverse {u : α → Series} (h : Converges l u 1) :
    ∃ v : α → Series, Converges l v 1 ∧ ∀ᶠ n in l, u n * v n = 1 := by
  have geometric : ∀ᶠ n in l, u n * geomSeries (1 - u n) = 1 ∧ NormLE (geomSeries (1 - u n)) 2 := by
    filter_upwards [h.near (1 / 2) (by norm_num)] with n hn
    have half : NormLE (1 - u n) (1 / 2) := hn.neg.cast (by ring) le_rfl
    have const := half.const (by norm_num)
    exact ⟨by linear_combination mul_geomSeries const, (half.geomSeries const (by norm_num)).mono (by norm_num)⟩
  refine ⟨fun n => geomSeries (1 - u n), ⟨one_mem _, fun ε hε => ?_⟩, geometric.mono fun _ h => h.1⟩
  filter_upwards [geometric, h.near _ (half_pos hε)] with n ⟨inverse, bounded⟩ near
  exact (bounded.mul near).neg.cast (by linear_combination inverse) (by linarith)
variable {u v : ℝ} {A B : SeriesMatrix ι} {i j : ι}

def LimitOfWeight (A : SeriesMatrix ι) (u : ℝ) : Prop := ∃ P, WeightLE P u ∧ P.map 𝒮.lim = A

theorem LimitOfWeight.cast (h : LimitOfWeight A u) (e : B = A) (huv : u ≤ v) : LimitOfWeight B v :=
  h.imp fun _ h => ⟨WeightLE.mono h.1 huv, h.2.trans e.symm⟩

theorem LimitOfWeight.mul (h : LimitOfWeight A u) (h' : LimitOfWeight B v) : LimitOfWeight (A * B) (u + v) := by
  obtain ⟨P, hP, rfl⟩ := h
  obtain ⟨Q, hQ, rfl⟩ := h'
  exact ⟨_, WeightLE.mul hP hQ, Matrix.map_mul⟩

theorem limitOfWeight_letter {z : Series} (h : i ≠ j) (hz : NormLE z u) : LimitOfWeight (transvection i j z) u := by
  obtain ⟨a, rfl⟩ := 𝒮.exists_lift hz.mem
  exact ⟨_, WeightLE.letter h hz, letter_map _⟩

def WeightVanishes (l : Filter α) (f : α → SeriesMatrix ι) : Prop := ∀ η, 0 < η → ∀ᶠ n in l, LimitOfWeight (f n) η
variable {f g : α → SeriesMatrix ι}

theorem weightVanishes_one : WeightVanishes l fun _ => (1 : SeriesMatrix ι) :=
  fun _ h => .of_forall fun _ => ⟨1, .one h.le, map_one_matrix _⟩

theorem WeightVanishes.congr (h : WeightVanishes l f) (e : ∀ᶠ n in l, g n = f n) : WeightVanishes l g := fun η hη =>
  ((h η hη).and e).mono fun _ h => h.1.cast h.2 le_rfl

theorem WeightVanishes.mul (h : WeightVanishes l f) (h' : WeightVanishes l g) : WeightVanishes l fun n => f n * g n :=
  fun η hη => ((h _ (half_pos hη)).and (h' _ (half_pos hη))).mono fun _ h => (h.1.mul h.2).cast rfl (by linarith)

theorem weightVanishes_letter {z : α → Series} (h : i ≠ j) (hz : Converges l z 0) :
    WeightVanishes l fun n => transvection i j (z n) := fun η hη =>
  (hz.normLE (normLE_zero le_rfl) hη).mono fun _ => limitOfWeight_letter h

theorem whitehead {R : Type} [CommRing R] (h : i ≠ j) {a b u v : R} (h1 : u - 1 = a * b) (h2 : u * v = 1) :
    (diagonal fun k => (if k = i then u else 1) * if k = j then v else 1) =
      transvection j i (-(b * v)) * (transvection i j a * (transvection j i b * transvection i j (-(a * v)))) := by
  refine Matrix.ext fun k m => ?_
  simp only [letter_mul_apply, letter_apply, diagonal_apply, h, h.symm, ite_true, ite_false, true_and, false_and]
  grind

theorem weightVanishes_pair (i j : ι) {u v : α → Series} (hu : Converges l u 1) (hv : Converges l v 1)
    (e : ∀ᶠ n in l, u n * v n = 1) :
    WeightVanishes l fun n => diagonal fun k => (if k = i then u n else 1) * if k = j then v n else 1 := by
  by_cases h : i = j
  · refine weightVanishes_one.congr (e.mono fun n hn => ?_)
    rw [← diagonal_one, h]; congr 1; funext k; split_ifs; exacts [hn, mul_one 1]
  intro η hη
  obtain ⟨m, hm⟩ := (r_pow_small (ε := η / 6) (by linarith)).exists
  filter_upwards [e, hu.dvd m, hu.near _ (mul_pos (r_pow_pos m) (r_pow_pos m)), hv.normLE normLE_one one_lt_two]
    with n inverse ⟨b, factor⟩ near bounded
  rw [factor] at near
  have ha := normLE_X_pow (R := ℤ) m
  have hb : NormLE b (r ^ m) := near.unshift.mono (mul_div_cancel_right₀ _ (r_pow_pos m).ne').le
  have letters := (limitOfWeight_letter (Ne.symm h) (hb.mul bounded).neg).mul <| (limitOfWeight_letter h ha).mul <|
    (limitOfWeight_letter (Ne.symm h) hb).mul (limitOfWeight_letter h (ha.mul bounded).neg)
  exact letters.cast (whitehead h factor inverse) (by linarith)

theorem weightVanishes_diagonal (o : ι) {d : α → ι → Series} (hd : ∀ i, Converges l (fun n => d n i) 1)
    (det : ∀ᶠ n in l, ∏ i, d n i = 1) : WeightVanishes l fun n => diagonal (d n) := by
  choose v hv e using fun i => converges_inverse (hd i)
  have pairs (s : Finset ι) : WeightVanishes l fun n =>
      diagonal fun k => (if k ∈ s then d n k else 1) * if k = o then ∏ i ∈ s, v i n else 1 := by
    induction s using Finset.induction_on with
    | empty => exact weightVanishes_one.congr (.of_forall fun n => by simp)
    | insert i s hi ih =>
      refine ((weightVanishes_pair i o (hd i) (hv i) (e i)).mul ih).congr (.of_forall fun n => ?_)
      rw [diagonal_mul_diagonal, prod_insert hi]
      congr 1; funext k; simp only [Finset.mem_insert]; grind
  refine (pairs univ).congr ?_
  filter_upwards [det, eventually_all.2 e] with n det inverse
  have : ∏ i, d n i * v i n = 1 := prod_eq_one fun i _ => inverse i
  rw [prod_mul_distrib, det, one_mul] at this
  simp [this]

structure Heavy (l : Filter α) (f : α → SeriesMatrix ι) : Prop where
  conv : MatrixConverges l f 1
  det : ∀ n, (f n).det = 1
  heavy : ¬ WeightVanishes l f

theorem Heavy.clear_entry (h : Heavy l f) (hij : i ≠ j) : ∃ g : α → SeriesMatrix ι, Heavy l g ∧
    ∀ᶠ n in l, g n i j = 0 ∧ ∀ k m, k ≠ i ∨ f n j m = 0 → g n k m = f n k m := by
  obtain ⟨v, hv, pivot⟩ := converges_inverse (u := fun n => f n j j) (by simpa using h.conv j j)
  have small : Converges l (fun n => f n i j * v n) 0 := by simpa [hij] using (h.conv i j).mul hv
  refine ⟨fun n => transvection i j (-(f n i j * v n)) * f n, ⟨?_, fun n => ?_, fun light => h.heavy ?_⟩,
    pivot.mono fun n inverse => ⟨?_, ?_⟩⟩
  · exact (matrixConverges_letter i j (by simpa using small.neg)).mul_one h.conv
  · rw [det_mul, det_transvection_of_ne _ _ hij, h.det, mul_one]
  · exact ((weightVanishes_letter hij small).mul light).congr
      (.of_forall fun n => by simp [← mul_assoc, transvection_mul_transvection_same _ _ hij])
  · simp only [letter_mul_apply, ite_true]; linear_combination -f n i j * inverse
  · rintro k m (h | h) <;> simp [letter_mul_apply, h]

theorem Heavy.clear_column (h : Heavy l f) {s : Finset ι} (hj : j ∉ s)
    (cleared : ∀ᶠ n in l, ∀ k m, k ≠ m → m ∈ s → f n k m = 0) (u : Finset ι) :
    ∃ g : α → SeriesMatrix ι, Heavy l g ∧ ∀ᶠ n in l, ∀ k m, k ≠ m → m = j ∧ k ∈ u ∨ m ∈ s → g n k m = 0 := by
  induction u using Finset.induction_on with
  | empty => exact ⟨f, h, by simpa using cleared⟩
  | insert i u hi ih =>
    obtain ⟨g, hg, before⟩ := ih
    simp only [Finset.mem_insert]
    by_cases hij : i = j
    · exact ⟨g, hg, before.mono fun n before k m ne _ => before k m ne (by grind)⟩
    obtain ⟨g', hg', after⟩ := hg.clear_entry hij
    refine ⟨g', hg', (before.and after).mono fun n ⟨before, entry, unchanged⟩ k m ne => ?_⟩
    rintro (⟨rfl, rfl | hk⟩ | hm)
    · exact entry
    · rw [unchanged k m (.inl (by rintro rfl; exact hi hk)), before k m ne (.inl ⟨rfl, hk⟩)]
    · rw [unchanged k m (.inr (before j m (by rintro rfl; exact hj hm) (.inr hm))), before k m ne (.inr hm)]

theorem Heavy.clear_columns (h : Heavy l f) (s : Finset ι) :
    ∃ g : α → SeriesMatrix ι, Heavy l g ∧ ∀ᶠ n in l, ∀ k m, k ≠ m → m ∈ s → g n k m = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f, h, by simp⟩
  | insert j s hj ih =>
    obtain ⟨g, hg, cleared⟩ := ih
    simpa using hg.clear_column hj cleared univ

theorem small_word (o : ι) {η : ℝ} (hη : 0 < η) :
    ∃ n, ∀ A : SeriesMatrix ι, A.det = 1 → NearOne n A → LimitOfWeight A η := by
  by_contra! h
  choose f det near heavy using h
  obtain ⟨g, hg, cleared⟩ :=
    Heavy.clear_columns ⟨matrixConverges_of_nearOne near, det, fun h => (h η hη).exists.elim heavy⟩ univ
  have diag : ∀ᶠ n in atTop, g n = diagonal fun i => g n i i := cleared.mono fun n hn => Matrix.ext fun i j => by
    rw [diagonal_apply]; split_ifs with h
    · rw [h]
    · exact hn i j h (mem_univ _)
  exact hg.heavy ((weightVanishes_diagonal o (d := fun n i => g n i i) (fun i => by simpa using hg.conv i i)
    (diag.mono fun n hn => by rw [← det_diagonal, ← hn, hg.det])).congr diag)
end
end SC16.Rounding

-- CommonLimit/Walk/Meeting
namespace SC16.Walks
open PowerSeries Matrix Finset Filter
open Rounding (LimitOfWeight)
variable [Radius] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c δ η B : ℝ}
  {x x₀ x₀' : ι → Series} {W W' : SeriesMatrix ι} {P : Matrix ι ι 𝒮}

theorem normLE_of_small_word (small : δ ≤ 1 / 8) (hP : WeightLE P δ) (i j : ι) : NormLE (P.map 𝒮.lim i j) 2 := by
  have one : NormLE ((1 : SeriesMatrix ι) i j) 1 := by
    rw [Matrix.one_apply]; split_ifs; exacts [normLE_one, normLE_zero zero_le_one]
  exact ((hP.near (by linarith) i j).1.add one).cast (by ring) (by linarith)

theorem small_word_bounds (small : δ ≤ 1 / 8) (hx : ∀ i, NormLE (x i) δ) (hP : WeightLE P δ) :
    (∀ i j, NormLE ((P.map 𝒮.lim * diagonalGraph x - 1) i j) (4 * δ)) ∧
      ∃ V : SeriesMatrix ι, P.map 𝒮.lim * diagonalGraph x * V = 1 ∧ ∀ i j, NormLE (V i j) 4 := by
  have const (i) : constantCoeff (x i) = 0 := (hx i).const (by linarith)
  refine ⟨fun i j => ?_, diagonal (fun i => geomSeries (x i)) * P⁻¹.map 𝒮.lim, ?_, fun i j => ?_⟩
  · exact ((hP.near (by linarith) i j).1.sub ((normLE_of_small_word small hP i j).mul (hx j))).cast
      (by rw [Matrix.sub_apply, diagonalGraph, mul_diagonal]; ring) (by linarith)
  · rw [mul_assoc, ← mul_assoc (diagonalGraph x), diagonalGraph_mul const, one_mul, ← Matrix.map_mul,
      (WeightLE.word hP).mul_inv, map_one_matrix]
  · have paths := ((hx i).mono small).geomSeries (const i) (by norm_num)
    rw [diagonal_mul]
    exact (paths.mul (normLE_of_small_word small (WeightLE.inv hP) i j)).mono (by norm_num)

theorem nearlyNonneg_with_new_vertices {V : SeriesMatrix ι} {y : κ → Series} (near : ∀ i j, NormLE ((W - 1) i j) δ)
    (lt_one : δ < 1) (small : δ ≤ η * η) (inverse : W * V = 1) (bound : ∀ i j, NormLE (V i j) B)
    (tame : ∀ j, Tame (y j)) (nonneg : 0 ≤ B) (large : 1 / (1 - r) ≤ B) :
    NearlyNonneg B (Sum.elim (fun _ => η) fun _ => 0) (fromBlocks W 0 0 (diagonalGraph y)) where
  acyclic := acyclic_of_const <| by
    rw [one_sub_blocks, neg_zero, neg_zero, ← neg_sub]
    rintro (i | i) (j | j)
    · exact (near i j).neg.const lt_one
    · exact map_zero _
    · exact map_zero _
    · rw [fromBlocks_apply₂₂, one_sub_diagonalGraph]; split_ifs; exacts [(tame i).1.const, map_zero _]
  inv := by
    rw [inv_eq_right_inv (B := fromBlocks V 0 0 (diagonal fun j => geomSeries (y j)))
      (by rw [fromBlocks_multiply, inverse, diagonalGraph_mul fun j => (tame j).1.const]; simp)]
    rintro (i | i) (j | j)
    · exact bound i j
    · exact normLE_zero nonneg
    · exact normLE_zero nonneg
    · rw [fromBlocks_apply₂₂, diagonal_apply]; split_ifs; exacts [(tame i).2.mono large, normLE_zero nonneg]
  positivePart := by
    rw [← fromBlocks_one, blocks_sub, sub_zero, sub_zero]
    rintro (i | i) (j | j)
    · exact (near i j).positivePart.mono small
    · exact positivePart_of_nonpos le_rfl (by simp)
    · exact positivePart_of_nonpos le_rfl (by simp)
    · exact (frame_diagonalGraph fun j => (tame j).loop).nonneg.positivePart i j (by simp)

theorem small_word_walk (ι : Type) [Fintype ι] [DecidableEq ι] (hc : 0 < c) :
    ∃ δ, 0 < δ ∧ ∀ (s : ℕ) (y : Fin s → Series) (x : ι → Series) (A : SeriesMatrix ι),
      (∀ j, Tame (y j)) → (∀ i, NormLE (x i) δ) → LimitOfWeight A δ →
      SafeWalk c (fromBlocks (diagonalGraph x) 0 0 (diagonalGraph y))
        (fromBlocks (A * diagonalGraph x) 0 0 (diagonalGraph y)) := by
  obtain ⟨B, four, large⟩ : ∃ B : ℝ, 4 ≤ B ∧ 1 / (1 - r) ≤ B := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨η, hη, room⟩ := safe_room (c := c) (B := B) (ω := fun _ : ι => 0) (by simpa using hc)
  obtain ⟨δ, hδ, small, smaller⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ δ ≤ η * η / 4 :=
    ⟨_, lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, hδ, ?_⟩
  rintro s y x _ tame hx ⟨P, hP, rfl⟩
  have nearlyNonneg {P : Matrix ι ι 𝒮} (hP : WeightLE P δ) : NearlyNonneg (B + η) (Sum.elim (fun _ => η) fun _ => 0)
      (fromBlocks (P.map 𝒮.lim * diagonalGraph x) 0 0 (diagonalGraph y)) := by
    obtain ⟨near, V, inverse, bound⟩ := small_word_bounds small hx hP
    exact nearlyNonneg_with_new_vertices near (by linarith) (by linarith) inverse
      (fun i j => (bound i j).mono (by linarith)) tame (by linarith) (by linarith)
  obtain ⟨w, le, weight⟩ : ∃ w, w ≤ δ ∧ WeightLE P w := ⟨δ, le_rfl, hP⟩
  induction weight with
  | one _ => rw [map_one_matrix, one_mul]; exact .refl
  | @step i j a P u v w hij letter rest sum ih =>
    have le' : v ≤ δ := by linarith [letter.nonneg]
    refine (ih (WeightLE.mono rest le') le').step (z := 𝒮.lim a)
      ⟨(Function.Embedding.inl : ι ↪ ι ⊕ Fin s).injective.ne hij, ?_, B + η, _, by linarith, ?_, ?_,
        letter.mono (by linarith [rest.nonneg]), nearlyNonneg (WeightLE.mono rest le'), nearlyNonneg hP⟩
    · rw [← pad_letter, pad_inl, Matrix.map_mul, letter_map]; simp [fromBlocks_multiply, mul_assoc]
    · rintro (i | i); exacts [hη.le, le_rfl]
    · simpa [Fintype.sum_sum_type] using room

theorem remainder_converges {n : ℕ → ℕ} {y : ℕ → ℕ → Series} {x : ℕ → ι → Series}
    (h : ∀ k, CutStage c W x₀ (k + 1) (n k) (y k) (x k)) (h₀ : ∀ i, Loop (x₀ i)) (i : ι) :
    Converges atTop (fun k => 1 - x k i) 1 := by
  refine ⟨one_mem _, fun ε hε => ((h₀ i).star.choose_spec.tail hε).mono fun k tail => ?_⟩
  have pos := ((h k).loop i).pos
  refine (tail.of_le pos.nonneg fun m => ?_).neg.cast (by ring) le_rfl
  rw [coeff_sub_truncate]; split_ifs with hm
  · exact (X_pow_dvd_iff.1 ((h k).long i) m (by omega)).le
  · exact le_iff_coeff.1 ((le_geomSeries pos.nonneg pos.const).trans ((h k).fewer_paths i)) m

theorem walks_meet (hc : 0 < c) (o : ι) (h₀ : ∀ i, Loop (x₀ i)) (h₀' : ∀ i, Loop (x₀' i)) {p : ℕ → Series}
    (h : ∀ k, CutFromBoth c W W' x₀ x₀' (k + 1) (p k)) :
    ∀ᶠ s in atTop, SafeWalk c (pad (.inl : ι ↪ ι ⊕ Fin s) W) (pad .inl W') := by
  choose n y x x' stage stage' _ _ det using h
  obtain ⟨δ, hδ, safe⟩ := small_word_walk ι hc
  choose v limit inverse using fun i => Rounding.converges_inverse (remainder_converges stage h₀ i)
  replace inverse := eventually_all.2 inverse
  have vanishes := Rounding.weightVanishes_diagonal o (d := fun k i => (1 - x' k i) * v i k)
    (fun i => by simpa using (remainder_converges stage' h₀' i).mul (limit i))
    (inverse.mono fun k hk => by rw [prod_mul_distrib, det, ← prod_mul_distrib]; exact prod_eq_one fun i _ => hk i)
  obtain ⟨k, inverse, word, near⟩ := (inverse.and <| (vanishes δ hδ).and <|
    eventually_all.2 fun i => (remainder_converges stage h₀ i).near δ hδ).exists
  have quotient : diagonalGraph (x' k) = diagonal (fun i => (1 - x' k i) * v i k) * diagonalGraph (x k) := by
    rw [diagonalGraph, diagonalGraph, diagonal_mul_diagonal]
    congr 1; funext i; linear_combination (x' k i - 1) * inverse i
  filter_upwards [eventually_ge_atTop (n k)] with s hs
  refine ((stage k).walk s hs).trans (SafeWalk.trans ?_ ((stage' k).walk s hs).symm)
  rw [diagonalGraph_elim, diagonalGraph_elim, quotient]
  exact safe s _ _ _ (fun j => (stage k).tame j) (fun i => (near i).neg.cast (by ring) le_rfl) word
end SC16.Walks

-- CommonLimit/Walk/SingleLoops
namespace SC16.Walks
open PowerSeries Matrix Finset
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} {x x₀ : ι → Series} {W : SeriesMatrix ι} {k n d s : ℕ}
  {y : ℕ → Series}

def HasOrbit (c : ℝ) (W : SeriesMatrix ι) (d : ℕ) : Prop :=
  ∃ x i j, SafeWalk c W (diagonalGraph x) ∧ (∀ k, Loop (x k)) ∧ i ≠ j ∧ x i = X ^ d ∧ x j = 0

def HasTwoOrbits (c : ℝ) (W : SeriesMatrix ι) (d : ℕ) : Prop :=
  ∃ x i j l, SafeWalk c W (diagonalGraph x) ∧ (∀ k, Loop (x k)) ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    x i = X ^ d ∧ x j = X ^ d ∧ x l = 0

theorem CutStage.hasOrbit (hc : 0 < c) (h : CutStage c W x₀ k n y x) (space : n + 2 < s) (hd : 1 ≤ d) {i : ι}
    (loop : 0 < coeff d (x i)) : HasOrbit c (pad (.inl : ι ↪ ι ⊕ Fin s) W) d := by
  have he := pos_X_pow hd
  have hle := X_pow_le (h.loop i).pos.nonneg loop
  have last := walk_cutting (ι := ι ⊕ Fin s) (i := .inl i) (j := .inr ⟨n, by omega⟩) hc (h.loops s) (by simp)
    (h.isolated n le_rfl) he hle
  refine ⟨_, .inr ⟨n, by omega⟩, .inr ⟨n + 1, by omega⟩, (h.walk s (by omega)).trans last,
    all_update (all_update (h.loops s) _ ((h.loop i).of_le he hle)) _ ((h.loop i).remainder he hle), ?_⟩
  simp only [Function.update_apply]
  simp [h.isolated (n + 1) n.le_succ]

theorem CutStage.hasTwoOrbits (hc : 0 < c) (h : CutStage c W x₀ k n y x) (space : n + 2 < s) (hk : 1 ≤ k)
    (points : (k : ℤ) < coeff k (∑ i, loopPoints (x i))) : HasTwoOrbits c (pad (.inl : ι ↪ ι ⊕ Fin s) W) k := by
  obtain ⟨x₁, once, count, -⟩ := h.cut hc hk (by omega)
  obtain ⟨x₂, twice, -⟩ := once.cut hc hk
    (by rw [count, map_sub, coeff_loopPoints_X_pow hk (by omega), if_pos dvd_rfl]; omega)
  refine ⟨_, .inr ⟨n, by omega⟩, .inr ⟨n + 1, by omega⟩, .inr ⟨n + 2, space⟩, twice.walk s space.le, twice.loops s, ?_⟩
  simp [Function.update_apply, h.isolated (n + 2) (by omega)]
end SC16.Walks

-- CommonLimit
namespace SC16
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
section
variable {N : SeriesMatrix ι} {M : SeriesMatrix κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series} {e : ι ↪ ν}
  {e' : κ ↪ ν} {P Q Φ : SeriesMatrix ν}

theorem vectorsCorrespond_of_cut {o : ι} {o' : κ} {K : ℕ} {u : ι → Series} {v : κ → Series} (hP : Word polys P)
    (hQ : Word polys Q) (eq : pad e' M = P * pad e N * Q) (marks : SameModRows (pad e' M) (padCols e m * Q) (padCols e' m'))
    (row : padVec e u = Q⁻¹ (e' o') - truncateVec K (Φ (e' o')) ᵥ* pad e N)
    (col : padVec e' v = Pᵀ (e o) - truncateVec K (Φᵀ (e o)) ᵥ* pad e' Mᵀ) :
    VectorsCorrespond ⟨0, u, Pi.single o 1, N⟩ m ⟨0, Pi.single o' 1, v, M⟩ m' := by
  rw [pad_transpose, vecMul_transpose, eq] at col
  let D : Hub ν := ⟨-truncate K (Φ (e' o') (e o)), Q⁻¹ (e' o'), Pi.single (e o) 1, pad e N⟩
  have left : Hub.pad ⟨0, u, Pi.single o 1, N⟩ e = D.hubMove (truncateVec K (Φ (e' o'))) 0 := by
    simp [Hub.pad, Hub.hubMove, D, row, padVec_single, truncateVec]
  have right : Hub.pad ⟨0, Pi.single o' 1, v, M⟩ e' = (D.act P Q).hubMove 0 (truncateVec K (Φᵀ (e o))) := by
    have exits : Q⁻¹ (e' o') ᵥ* Q = Pi.single (e' o') 1 := by
      rw [← mul_apply_eq_vecMul, hQ.inv_mul]; exact funext fun _ => one_eq_pi_single
    have entrances : P *ᵥ Pi.single (e o) 1 = Pᵀ (e o) := mulVec_single_one _ _
    simp only [Hub.act, D, exits, entrances]
    simp [Hub.pad, Hub.hubMove, col, eq, padVec_single, truncateVec]
  exact ⟨ν, ‹_›, ‹_›, e, e', P, Q, _, _, hP, hQ, ((truncateVec_polys K (Φ (e' o'))).vecMul hP.inv.matrixIn).neg,
    truncateVec_polys K (Φᵀ (e o)),
    by rw [left, right, Hub.act_hubMove _ _ _ hP hQ, Hub.hubMove_hubMove, add_neg_cancel, mulVec_zero, zero_add],
    by rwa [Hub.pad_W]⟩

theorem corresponding_vectors [Fintype τ] (hN : Rich N) (hM : Rich M) (coneN : GeneratesCone N m)
    (coneM : GeneratesCone M m') (h : RelatedByWords N m M m') (o : ι) (o' : κ) :
    ∃ u v, PosVec u ∧ PosVec v ∧ VectorsCorrespond ⟨0, u, Pi.single o 1, N⟩ m ⟨0, Pi.single o' 1, v, M⟩ m' := by
  obtain ⟨ν, _, _, e, e', P, Q, hP, hQ, eq, marks⟩ := h
  have late := eventually_nonneg hN.toPlain coneN coneM hP hQ eq marks
  generalize hΦ : Q⁻¹ * (pad e N)⁻¹ = Φ at late
  have unit := (hN.acyclic.pad e).unit
  have rows : Φ * pad e N = Q⁻¹ := by rw [← hΦ, nonsing_inv_mul_cancel_right _ _ unit]
  have cols : Φᵀ * pad e' Mᵀ = Pᵀ := by
    rw [pad_transpose, ← transpose_mul, eq, ← hΦ, mul_assoc, mul_nonsing_inv_cancel_left _ _ hQ.unit,
      mul_nonsing_inv_cancel_right _ _ unit]
  have row_infinite : ¬ VectorIn polys (Φ (e' o')) := fun h => (hM.grows o' o').not_mem_polys <| by
    rw [← pad_apply e' M⁻¹, ← pad_inv hM.acyclic.unit, eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc, hΦ]
    exact h.vecMul hP.inv.matrixIn _
  have col_infinite : ¬ VectorIn polys (Φᵀ (e o)) := fun h => (hN.grows o o).not_mem_polys <| by
    rw [← pad_apply e N⁻¹, ← pad_inv hN.acyclic.unit, ← mul_nonsing_inv_cancel_left Q (pad e N)⁻¹ hQ.unit, hΦ]
    exact hQ.matrixIn.mulVec h _
  have cutRow := late_front hN.toPlain e (ξ := Φ (e' o')) (congrFun rows (e' o')) (hQ.inv.matrixIn _)
    (fun _ => late o' _) row_infinite
  have cutCol := late_front hM.toPlain.transpose e' (ξ := Φᵀ (e o)) (congrFun cols (e o)) (hP.matrixIn.transpose _)
    (fun i => late i _) col_infinite
  obtain ⟨K, ⟨u, hu, row⟩, v, hv, col⟩ := (cutRow.and cutCol).exists
  exact ⟨u, v, hu, hv, vectorsCorrespond_of_cut hP hQ eq marks row col⟩
end

theorem second_hubs {D : Hub ι} {E : Hub κ} {m : Matrix τ (Option ι) Series} {m' : Matrix τ (Option κ) Series}
    {u : Option ι → Series} {v : Option κ → Series} {o : ℕ → ℕ} (hD : RichHub D) (hE : RichHub E) (hu : PosVec u)
    (hv : PosVec v) (hm : MatrixIn polys m)
    (correspond : VectorsCorrespond ⟨0, u, Pi.single none 1, D.mat⟩ m ⟨0, Pi.single none 1, v, E.mat⟩ m')
    (counts : ∀ n, CountsOrbits (periodicPoints D.mat) o n) (q : ℕ) :
    ∃ (D' : Hub (Option ι)) (E' : Hub (Option κ)) (n : Matrix τ (Option ι) Series) (n' : Matrix τ (Option κ) Series),
      RichHub D' ∧ RichHub E' ∧ Chain D.mat m D'.mat (offHub n) ∧ Chain E.mat m' E'.mat (offHub n') ∧
      Matched D' n E' n' ∧ HoldsOrbits D'.W o q := by
  obtain ⟨L, ⟨x, _, hx, moveX, rfl, richD, holds⟩, y, _, hy, moveY, rfl, flipped, -⟩ :=
    ((hD.insertHub_rich hu q).and (hE.flip.insertHub_rich hv q)).exists
  have richE : RichHub ((insertHub (X ^ L) ⟨0, Pi.single none 1, v, E.mat⟩).act 1 (1 + yᵀ)) := by
    have := flipped.flip
    rwa [Hub.flip_act, insertHub_flip, Hub.mat_flip, transpose_add, transpose_one] at this
  have matched := correspond.matched (pow_mem X_mem_polys L)
    ⟨zero_mem _, hu.mem, (posVec_single _).mem, hD.presentation.polys⟩ hm rfl rfl
  exact ⟨_, _, _, _, richD, richE,
    chain_insertHub hD.presentation ⟨x, hx, moveX, .inl (by simp [add_mul])⟩ richD.toPlainHub m,
    chain_insertHub hE.presentation ⟨yᵀ, hy.transpose, moveY.transpose, .inr (by simp [mul_add])⟩ richE.toPlainHub m',
    matched.act (moveX.word hx) .one .one (moveY.transpose.word hy.transpose), holds o counts⟩

theorem matched_hubs {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} (hA : Mixing A) (hB : Mixing B)
    (hR : IsPositiveEquivalence A B R) (q : ℕ) :
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ') (_ : DecidableEq κ')
      (D : Hub ι') (E : Hub κ') (m : Matrix ι ι' Series) (m' : Matrix ι κ' Series), RichHub D ∧ RichHub E ∧
      Chain (presentationOf A) 1 D.mat (offHub m) ∧ Chain (presentationOf B) (toSeries R) E.mat (offHub m') ∧
      Matched D m E m' ∧ HoldsOrbits D.W (orbits A) q := by
  have := hA.nonempty; have := hB.nonempty
  obtain ⟨ι', _, _, D, hD, joinedD⟩ := first_hub hA.rich
  obtain ⟨κ', _, _, E, hE, joinedE⟩ := first_hub hB.rich
  obtain ⟨m, toD⟩ := joinedD.1 ι 1 .one
  obtain ⟨m', toE⟩ := joinedE.1 ι (toSeries R) (toSeries_polys R)
  obtain ⟨u, v, hu, hv, correspond⟩ := corresponding_vectors hD.rich hE.rich
    (toD.generatesCone .one generatesCone_one) (toE.generatesCone (toSeries_polys R) hR.generatesCone)
    ((toD.related.symm.trans hR.isEquivalence.related).trans toE.related) none none
  have counts := orbits_are_counted hA.nonneg
  rw [← toD.related.periodicPoints_eq (acyclic_presentationOf A).unit hD.presentation.acyclic.unit] at counts
  obtain ⟨D', E', n, n', hD', hE', toD', toE', matched⟩ :=
    second_hubs hD hE hu hv (toD.matrixIn.1 .one) correspond counts q
  exact ⟨_, _, _, _, _, _, D', E', n, n', hD', hE', toD.trans toD', toE.trans toE', matched⟩
open Walks
variable [Radius] {c : ℝ} {W P Q : SeriesMatrix ι}

theorem separate_short_orbits (hc : 0 < c) (hP : Word polys P) (hQ : Word polys Q) (hW : Plain W)
    (hW' : Plain (P * W * Q)) (paths : MatrixIn 𝒪 W⁻¹) (v : ι) {o : ℕ → ℕ} {limit : ℕ}
    (counts : CountsOrbits (periodicPoints W) o limit) :
    ∃ x x', (∀ i, Loop (x i)) ∧ (∀ i, Loop (x' i)) ∧ Elimination c v W (diagonalGraph x) ∧ ∀ k, ∃ p,
      CutFromBoth c W (P * W * Q) x x' (k + 1) p ∧ (k + 1 < limit → coeff (k + 1) p = (k + 1 : ℕ) * o (k + 1)) := by
  have paths' : MatrixIn 𝒪 (P * W * Q)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]; exact hQ.inv.matrixIn.to𝒪.mul (paths.mul hP.inv.matrixIn.to𝒪)
  obtain ⟨x, hx, h⟩ := diagonal_form hc hW paths v
  obtain ⟨x', hx', h'⟩ := diagonal_form hc hW' paths' v
  have points : ∑ i, loopPoints (x i) = periodicPoints W := by
    rw [← periodicPoints_diagonalGraph fun i => (hx i).pos.const, h.periodicPoints]
  have points' : ∑ i, loopPoints (x' i) = periodicPoints W := by
    rw [← periodicPoints_diagonalGraph fun i => (hx' i).pos.const, h'.periodicPoints,
      (WordsTake.related (m := W) ⟨P, Q, hP, hQ, rfl, .refl _⟩).periodicPoints_eq hW.acyclic.unit hW'.acyclic.unit]
  have det : ∏ i, (1 - x' i) = ∏ i, (1 - x i) := by
    have := h'.det
    rwa [det_mul, det_mul, hP.det, hQ.det, one_mul, mul_one, ← h.det, diagonalGraph, diagonalGraph, det_diagonal,
      det_diagonal] at this
  have start : CutFromBoth c W (P * W * Q) x x' 1 (periodicPoints W) :=
    ⟨_, _, x, x', h.cutStage hx, h'.cutStage hx', points, points', det⟩
  exact ⟨x, x', hx, hx', h, start.up_to hc counts⟩

theorem satellites_joined (hc : 0 < c) (hP : Word polys P) (hQ : Word polys Q) (hW : Plain W) (hW' : Plain (P * W * Q))
    (paths : MatrixIn 𝒪 W⁻¹) (v : ι) :
    ∀ᶠ s in atTop, SafeWalk c (pad (.inl : ι ↪ ι ⊕ Fin s) W) (pad .inl (P * W * Q)) := by
  obtain ⟨x, x', hx, hx', -, cuts⟩ :=
    separate_short_orbits hc hP hQ hW hW' paths v (o := 0) (limit := 0) fun k _ h => absurd h k.not_lt_zero
  choose p cuts _ using cuts
  exact walks_meet hc v hx hx' cuts

theorem orbits_are_reached {o : ℕ → ℕ} {q : ℕ} (hc : 0 < c) (hW : Plain W) (paths : MatrixIn 𝒪 W⁻¹)
    (holds : HoldsOrbits W o q) :
    ∀ᶠ s in atTop, (∀ d, 1 ≤ d → 0 < o d → HasOrbit c (pad (.inl : ι ↪ ι ⊕ Fin s) W) d) ∧
      ∀ d, 1 ≤ d → d ≤ q → 2 ≤ o d → HasTwoOrbits c (pad (.inl : ι ↪ ι ⊕ Fin s) W) d := by
  obtain ⟨limit, v, f, hq, counts, firstReturns, long⟩ := holds
  obtain ⟨x, x', hx, -, diagonal, cuts⟩ :=
    separate_short_orbits hc .one .one hW (by rwa [one_mul, mul_one]) paths v counts
  choose p cuts count using cuts
  choose n y z z' stage _ points _ using cuts
  filter_upwards [eventually_gt_atTop ((range limit).sup n + 2)] with s hs
  have space {k : ℕ} (hk : k + 1 < limit) : n k + 2 < s := by
    have := le_sup (f := n) (Finset.mem_range.2 (k.lt_succ_self.trans hk))
    omega
  constructor <;> intro d hd <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  · intro present
    by_cases short : k + 1 < limit
    ·
      obtain ⟨i, loop⟩ := (stage k).exists_loop (by rw [points, count k short]; positivity)
      exact (stage k).hasOrbit hc (space short) hd loop
    ·
      have const i := (hx i).pos.const
      rw [← diagonal.returns, diagonalGraph_inv const, diagonal_apply_eq] at firstReturns
      have loops : x v = f := by linear_combination (1 - x v) * firstReturns - (1 - f) * mul_geomSeries (const v)
      exact (diagonal.cutStage hx).hasOrbit hc (by omega) hd (i := v) (loops ▸ long _ (by omega))
  · intro short two
    refine (stage k).hasTwoOrbits hc (space (by omega)) hd ?_
    rw [points, count k (by omega)]
    exact_mod_cast lt_mul_of_one_lt_right k.succ_pos two
end
end SC16

-- Words/RelativeGroups/Shears
namespace SC16.WordGroups
open Matrix Finset
noncomputable section
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] [Fintype ι] [DecidableEq ι]
  {u v v' w w' : ι → R} {P P' Q : Matrix ι ι R} {i j l : ι} {a b c d : R} {p : R → Prop}

class ThreeIndices (ι : Type) : Prop where
  third : ∀ i j : ι, ∃ l, l ≠ i ∧ l ≠ j
export ThreeIndices (third)

def shear (v w : ι → R) : Matrix ι ι R := 1 + vecMulVec v w

theorem shear_apply : shear v w i j = (if i = j then 1 else 0) + v i * w j := rfl

@[simp] theorem shear_zero : shear v 0 = 1 := by simp [shear]

theorem shear_mul (h : w ⬝ᵥ v' = 0) : shear v w * shear v' w' = 1 + vecMulVec v w + vecMulVec v' w' := by
  simp [shear, mul_add, add_mul, vecMulVec_mul_vecMulVec, h]

theorem shear_add_right (h : w ⬝ᵥ v = 0) : shear v (w + w') = shear v w * shear v w' := by
  rw [shear_mul h, shear, vecMulVec_add, add_assoc]

theorem shear_add_left (h : w ⬝ᵥ v' = 0) : shear (v + v') w = shear v w * shear v' w := by
  rw [shear_mul h, shear, add_vecMulVec, add_assoc]

theorem shear_mul_neg (h : w ⬝ᵥ v = 0) : shear v w * shear v (-w) = 1 := by
  rw [← shear_add_right h]; simp

theorem shear_conj (h : P * P' = 1) : P * shear v w * P' = shear (P *ᵥ v) (w ᵥ* P') := by
  rw [shear, mul_add, add_mul, mul_one, h, mul_vecMulVec, vecMulVec_mul, shear]

theorem shear_conj_shear (h : w' ⬝ᵥ v' = 0) :
    shear v' w' * shear v w * (shear v' w')⁻¹ = shear (v + (w' ⬝ᵥ v) • v') (w - (w ⬝ᵥ v') • w') := by
  rw [inv_eq_right_inv (shear_mul_neg h), shear_conj (shear_mul_neg h)]
  congr 1
  · rw [shear, add_mulVec, one_mulVec, vecMulVec_mulVec]; ext i; simp [mul_comm]
  · rw [shear, vecMul_add, vecMul_one, vecMul_vecMulVec, smul_neg, sub_eq_add_neg]

theorem letter_eq_shear (i j : ι) (a : R) : transvection i j a = shear (Pi.single i 1) (Pi.single j a) := by
  ext k l; (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))

theorem shear_word (h : ∀ i, v i = 0 ∨ w i = 0) (hp : ∀ i j, p (v i * w j)) : WordWith p (shear v w) :=
  Separated.word ⟨fun i => v i ≠ 0, fun i j => by rw [vecMulVec_apply]; have := h j; grind⟩ hp

theorem dot_of_disjoint (h : ∀ i, v i = 0 ∨ w i = 0) : w ⬝ᵥ v = 0 :=
  sum_eq_zero fun i _ => by rcases h i with h | h <;> simp [h]

structure ShearRules (M : (ι → R) → (ι → R) → Prop) : Prop where
  separated : ∀ {v w}, (∀ i, v i = 0 ∨ w i = 0) → M v w
  add_left : ∀ {v v' w}, w ⬝ᵥ v' = 0 → M v w → M v' w → M (v + v') w
  add_right : ∀ {v w w'}, w ⬝ᵥ v = 0 → M v w → M v w' → M v (w + w')
  neg : ∀ {v w}, M v (-w) → M (-v) w

theorem shearRules {A : Matrix ι ι R → Prop} {q : Ideal R} (hd : d ∈ q) (hL : ∀ P, WordWith (· ∈ q) P → A P)
    (hm : ∀ P Q, A P → A Q → A (P * Q)) : ShearRules fun v w => A (shear v (d • w)) where
  separated h := hL _ (shear_word (fun i => (h i).imp id fun h => by simp [h])
    fun i j => q.mul_mem_left _ (q.mul_mem_right _ hd))
  add_left h h1 h2 := by rw [shear_add_left (by simp [h])]; exact hm _ _ h1 h2
  add_right h h1 h2 := by rw [smul_add, shear_add_right (by simp [h])]; exact hm _ _ h1 h2
  neg h := by convert h using 1; ext i j; simp [shear_apply]
section
variable {M : (ι → R) → (ι → R) → Prop} (hM : ShearRules M)
include hM

theorem ShearRules.change (h' : M v' w) (h : ∀ i, v i = v' i ∨ w i = 0) : M v w := by
  have h0 : ∀ i, (v - v') i = 0 ∨ w i = 0 := fun i => (h i).imp sub_eq_zero.2 id
  simpa using hM.add_left (dot_of_disjoint h0) h' (hM.separated h0)

theorem ShearRules.sum {f : ι → ι → R} (h : ∀ i, f i ⬝ᵥ v = 0 ∧ M v (f i)) :
    (∑ i, f i) ⬝ᵥ v = 0 ∧ M v (∑ i, f i) :=
  sum_induction f (fun w => w ⬝ᵥ v = 0 ∧ M v w) (fun _ _ h h' => ⟨by simp [h.1, h'.1], hM.add_right h.1 h.2 h'.2⟩)
    ⟨by simp, hM.separated fun _ => .inr rfl⟩ fun i _ => h i

theorem ShearRules.of_unimodular [ThreeIndices ι] (c : R) (h : ∀ v w l, v l = c → w l = 0 → w ⬝ᵥ v = 0 → M v w)
    (hu : u ⬝ᵥ v = 1) (hw : w ⬝ᵥ v = 0) : M v w := by
  have e : w = ∑ i, ∑ j, (Pi.single i (w i * (u j * v j)) - Pi.single j (w i * v i * u j) : ι → R) := by
    ext k
    simp only [Finset.sum_apply, Pi.sub_apply, sum_sub_distrib]
    rw [sum_comm]
    simp only [sum_pi_single, mem_univ, ite_true, ← mul_sum, ← sum_mul]
    change w k = w k * (u ⬝ᵥ v) - (w ⬝ᵥ v) * u k
    rw [hu, hw]; ring
  rw [e]
  refine (hM.sum fun i => hM.sum fun j => ⟨by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0)), ?_⟩).2
  obtain ⟨l, hi, hj⟩ := third i j
  exact hM.change (h (Function.update v l c) _ l (by simp) (by simp [hi, hj]) (by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0)))) fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
omit hM in

def OppositePairs (M : (ι → R) → (ι → R) → Prop) (c : R) : Prop :=
  ∀ i j v b, i ≠ j → v j = 1 → v i = c → M v (Pi.single i b - Pi.single j (b * c))

theorem ShearRules.of_oppositePairs (hl : v l = 1) (h : ∀ i, OppositePairs M (v i)) (hw : w ⬝ᵥ v = 0) : M v w := by
  have e : w = ∑ i, (Pi.single i (w i) - Pi.single l (w i * v i) : ι → R) := by
    ext k
    simp only [Finset.sum_apply, Pi.sub_apply, sum_sub_distrib, sum_pi_single, mem_univ, ite_true]
    have : ∑ i, w i * v i = 0 := hw
    by_cases hk : k = l <;> simp [hk, this]
  rw [e]
  refine (hM.sum fun i => ⟨by simp [hl], ?_⟩).2
  by_cases hi : i = l
  · exact hM.separated fun k => .inr (by simp [hi, hl])
  · exact h i i l v _ hi hl rfl

theorem ShearRules.oppositePairs_zero : OppositePairs M 0 :=
  fun i j v b _ _ _ => hM.separated fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))

theorem ShearRules.oppositePairs_sub [ThreeIndices ι] (h1 : OppositePairs M 1) (hc : OppositePairs M c)
    (hd : OppositePairs M d) : OppositePairs M (c - d) := by
  intro i j v b hij hj hi
  obtain ⟨l, li, lj⟩ := third i j
  have h0 := hM.oppositePairs_zero
  have m1 : M (fun k => if k = i then c else 1) (Pi.single i b - Pi.single j (b * (c - d)) - Pi.single l (b * d)) :=
    hM.of_oppositePairs (l := l) (by simp [li]) (fun k => by split_ifs <;> assumption) (by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0)))
  have m2 : M (fun k => if k = i then d else if k = j then 0 else 1)
      (-(Pi.single i b - Pi.single j (b * (c - d)) - Pi.single l (b * d))) :=
    hM.of_oppositePairs (l := l) (by simp [li, lj]) (fun k => by split_ifs <;> assumption) (by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0)))
  have m3 := hM.add_right (w' := Pi.single l (b * d)) (by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))) (hM.add_left (by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))) m1 (hM.neg m2))
    (hM.separated fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0)))
  rw [sub_add_cancel] at m3
  exact hM.change m3 fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
end

theorem conj_letter_eq_shear (h : P * P' = 1) (hij : i ≠ j) (d : R) :
    ∃ u v w : ι → R, u ⬝ᵥ v = 1 ∧ w ⬝ᵥ v = 0 ∧ P * transvection i j d * P' = shear v (d • w) := by
  have h' : P' * P = 1 := mul_eq_one_comm.1 h
  refine ⟨P' i, fun k => P k i, P' j, ?_, ?_, ?_⟩
  · exact (congrFun (congrFun h' i) i).trans (one_apply_eq i)
  · exact (congrFun (congrFun h' j) i).trans (one_apply_ne hij.symm)
  · rw [letter_eq_shear, shear_conj h, mulVec_single_one, single_vecMul]; rfl

theorem shear_commutator {q : Ideal R} (ha : a ∈ q) (hb : b ∈ q) (hv : v l = 0) (hw : w l = 0)
    (orthogonal : w ⬝ᵥ v = 0) : WordWith (· ∈ q) (shear v ((a * b) • w)) := by
  have column : WordWith (· ∈ q) (shear v (a • (Pi.single l 1 : ι → R))) :=
    shear_word (fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))) fun _ _ => q.mul_mem_left _ (q.mul_mem_right _ ha)
  have row (c) : WordWith (· ∈ q) (shear (Pi.single l c) (b • w)) :=
    shear_word (fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))) fun _ _ => q.mul_mem_left _ (q.mul_mem_right _ hb)
  have commutator := ((column.mul (row 1)).mul (column.inv' fun _ => neg_mem)).mul (row (-1))
  rw [shear_conj_shear (by simp [hv]), smul_dotProduct b w v, orthogonal, smul_zero, zero_smul, sub_zero,
    ← shear_add_left (by simp [hw])] at commutator
  convert commutator using 1
  ext k m; (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))

theorem suslin [ThreeIndices ι] {q : Ideal R} (h : P * P' = 1) (hij : i ≠ j) (ha : a ∈ q) (hb : b ∈ q) :
    WordWith (· ∈ q) (P * transvection i j (a * b) * P') := by
  obtain ⟨u, v, w, hu, hw, e⟩ := conj_letter_eq_shear h hij (a * b)
  have rules := shearRules (ι := ι) (A := WordWith (· ∈ q)) (q.mul_mem_left a hb) (fun _ => id)
    fun _ _ => WordWith.mul
  rw [e]
  exact rules.of_unimodular 0 (fun _ _ _ => shear_commutator ha hb) hu hw
end
end SC16.WordGroups

-- Words/RelativeGroups/Quotients
namespace SC16.WordGroups
open Matrix Finset
noncomputable section
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] [Fintype ι] [DecidableEq ι]
  {u v v' w w' : ι → R} {P P' Q : Matrix ι ι R} {i j l : ι} {a b c d : R} {p : R → Prop}
abbrev InEL (P : Matrix ι ι R) : Prop := Word ⊤ P

theorem inEL_of (h : WordWith p P) : InEL P := h.mono fun _ _ => trivial

theorem inEL_letter (h : i ≠ j) : InEL (transvection i j a) := .letter h trivial

structure WordHom (φ : Matrix ι ι R → G) : Prop where
  mul : ∀ {P Q}, InEL P → InEL Q → φ (P * Q) = φ P * φ Q

def Kills (φ : Matrix ι ι R → G) (p : R → Prop) : Prop := ∀ i j a, i ≠ j → p a → φ (transvection i j a) = 1

theorem map_inv_word (f : R →+* R') (h : WordWith p P) : P⁻¹.map f = (P.map f)⁻¹ :=
  (inv_eq_right_inv (by rw [← Matrix.map_mul, h.mul_inv, map_one_matrix])).symm

theorem inEL_map (f : R →+* R') (h : WordWith p P) : InEL (P.map f) := h.map f fun _ _ => trivial
section hom
variable {φ : Matrix ι ι R → G} (hφ : WordHom φ)
include hφ

theorem WordHom.one : φ 1 = 1 := mul_eq_left.1 (by rw [← hφ.mul .one .one, mul_one])

theorem WordHom.inv (h : InEL P) : φ P⁻¹ = (φ P)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hφ.mul h.inv h, h.inv_mul, hφ.one])

theorem WordHom.pow (h : InEL P) (n : ℕ) : φ (P ^ n) = φ P ^ n := by
  suffices InEL (P ^ n) ∧ φ (P ^ n) = φ P ^ n from this.2
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨.one, hφ.one⟩
  | succ n ih => rw [pow_succ, pow_succ, hφ.mul ih.1 h, ih.2]; exact ⟨ih.1.mul h, rfl⟩

theorem WordHom.conj (h : InEL P) (h' : InEL Q) : φ (P * Q * P⁻¹) = φ P * φ Q * (φ P)⁻¹ := by
  rw [hφ.mul (h.mul h') h.inv, hφ.mul h h', hφ.inv h]

theorem WordHom.add (h : i ≠ j) : φ (transvection i j (a + b)) = φ (transvection i j a) * φ (transvection i j b) := by
  rw [← transvection_mul_transvection_same _ _ h, hφ.mul (inEL_letter h) (inEL_letter h)]

theorem WordHom.neg (h : i ≠ j) : φ (transvection i j (-a)) = (φ (transvection i j a))⁻¹ := by rw [← letter_inv h, hφ.inv (inEL_letter h)]

theorem WordHom.congr (hk : Kills φ p) (h : i ≠ j) (hab : p (a - b)) : φ (transvection i j a) = φ (transvection i j b) := by
  rw [← sub_add_cancel a b, hφ.add h, hk _ _ _ h hab, one_mul]

theorem WordHom.map_congr (hk : Kills φ p) (f g : R' →+* R) (h : ∀ a, p (f a - g a)) {p' : R' → Prop}
    {P : Matrix ι ι R'} (hP : WordWith p' P) : φ (P.map f) = φ (P.map g) := by
  induction hP with
  | one => rw [map_one_matrix, map_one_matrix]
  | step hij _ hP ih =>
    rw [Matrix.map_mul, Matrix.map_mul, letter_map, letter_map, hφ.mul (inEL_letter hij) (inEL_map _ hP),
      hφ.mul (inEL_letter hij) (inEL_map _ hP), ih, hφ.congr hk hij (h _)]

theorem WordHom.eq_one (hk : Kills φ p) (hP : WordWith p P) : φ P = 1 := by
  induction hP with
  | one => exact hφ.one
  | step hij ha hP ih => rw [hφ.mul (inEL_letter hij) (inEL_of hP), ih, hk _ _ _ hij ha, mul_one]

theorem WordHom.commute {g : G} (hP : WordWith p P) (h : ∀ i j a, i ≠ j → p a → Commute g (φ (transvection i j a))) :
    Commute g (φ P) := by
  induction hP with
  | one => rw [hφ.one]; exact Commute.one_right g
  | step hij ha hP ih => rw [hφ.mul (inEL_letter hij) (inEL_of hP)]; exact (h _ _ _ hij ha).mul_right ih

theorem WordHom.central [ThreeIndices ι] (f : R →+* R') (hk : Kills φ (f · = 0)) (hP : InEL P)
    (congruent : P.map f = 1) (hQ : InEL Q) : Commute (φ P) (φ Q) := by
  let fst := f.pullbackFst f
  let snd := f.pullbackSnd f
  have lift (P : Matrix ι ι R) (h : P.map f = 1) : ∃ U : Matrix ι ι (f.pullback f), U.map fst = P ∧ U.map snd = 1 :=
    ⟨of fun i j => ⟨(P i j, (1 : Matrix ι ι R) i j), congrFun₂ (h.trans (map_one_matrix f).symm) i j⟩, rfl, rfl⟩
  obtain ⟨U, U₁, U₂⟩ := lift P congruent
  obtain ⟨V, V₁, V₂⟩ := lift P⁻¹ (by rw [map_inv_word f hP, congruent, inv_one])
  have inverse : U * V = 1 := by
    have first : (U * V).map fst = .map 1 fst := by rw [Matrix.map_mul, U₁, V₁, hP.mul_inv, map_one_matrix]
    have second : (U * V).map snd = .map 1 snd := by rw [Matrix.map_mul, U₂, V₂, mul_one, map_one_matrix]
    exact Matrix.ext fun i j => Subtype.ext (Prod.ext (congrFun₂ first i j) (congrFun₂ second i j))
  refine hφ.commute hQ fun i j a hij _ => ?_
  obtain ⟨x, x₁, x₂⟩ : ∃ x, fst x = a ∧ snd x = a := ⟨⟨(a, a), rfl⟩, rfl, rfl⟩
  have same := hφ.map_congr hk fst snd (fun x => by rw [map_sub, sub_eq_zero]; exact x.2)
    (suslin (q := ⊤) (a := x) (b := 1) inverse hij trivial trivial)
  simp only [Matrix.map_mul, letter_map, mul_one, one_mul, U₁, U₂, V₁, V₂, x₁, x₂] at same
  rw [hφ.conj hP (inEL_letter hij)] at same
  exact mul_inv_eq_iff_eq_mul.1 same
end hom

structure WordGroup (N : Matrix ι ι R → Prop) : Prop where
  word : ∀ {P}, N P → InEL P
  one : N 1
  mul : ∀ {P Q}, N P → N Q → N (P * Q)
  inv : ∀ {P}, N P → N P⁻¹

theorem WordGroup.pow {N : Matrix ι ι R → Prop} (h : WordGroup N) (hP : N P) (n : ℕ) : N (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact h.one
  | succ n ih => rw [pow_succ]; exact h.mul ih hP

structure NormalWordGroup (N : Matrix ι ι R → Prop) : Prop extends WordGroup N where
  conj : ∀ {P Q}, InEL P → N Q → N (P * Q * P⁻¹)

def WordGroup.subgroup {N : Matrix ι ι R → Prop} (h : WordGroup N) : Subgroup (GL ι R) where
  carrier := {P | N P}
  one_mem' := h.one
  mul_mem' := h.mul
  inv_mem' hP := by simpa using h.inv hP

theorem NormalWordGroup.exists_quotient {N : Matrix ι ι R → Prop} (h : NormalWordGroup N) :
    ∃ (G : Type) (_ : Group G) (φ : Matrix ι ι R → G), WordHom φ ∧ ∀ {P}, InEL P → (φ P = 1 ↔ N P) := by
  classical
  let EL : Subgroup (GL ι R) := WordGroup.subgroup (N := InEL) ⟨id, .one, .mul, .inv⟩
  let element {P} (hP : InEL P) : EL := ⟨nonsingInvUnit P hP.unit, hP⟩
  let H := h.subgroup.subgroupOf EL
  have : H.Normal := ⟨fun Q hQ P => show N (P.1 * Q.1 * ↑P.1⁻¹) from coe_units_inv P.1 ▸ h.conj P.2 hQ⟩
  refine ⟨EL ⧸ H, inferInstance, fun P => if hP : InEL P then element hP else 1, ⟨fun hP hQ => ?_⟩, fun hP => ?_⟩
  · rw [dif_pos hP, dif_pos hQ, dif_pos (hP.mul hQ)]
    exact congrArg QuotientGroup.mk (Subtype.ext (Units.ext rfl))
  · simp only [dif_pos hP]; exact QuotientGroup.eq_one_iff _
end
end SC16.WordGroups

-- Words/RelativeGroups/Commutation
namespace SC16.WordGroups
open Matrix Finset
noncomputable section
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] [Fintype ι] [DecidableEq ι]
  {w : ι → R} {P Q L : Matrix ι ι R} {i j k l : ι} {a b c d : R} {q m : Ideal R} {N : Matrix ι ι R → Prop}
  {φ : Matrix ι ι R → G} {f : R →+* R'}

inductive JoinEL (N : Matrix ι ι R → Prop) (q : Ideal R) : Matrix ι ι R → Prop
  | base {P : Matrix ι ι R} : N P → JoinEL N q P
  | conj {P : Matrix ι ι R} {i j : ι} {a : R} : InEL P → i ≠ j → a ∈ q → JoinEL N q (P * transvection i j a * P⁻¹)
  | mul {P Q : Matrix ι ι R} : JoinEL N q P → JoinEL N q Q → JoinEL N q (P * Q)

theorem JoinEL.letter (h : i ≠ j) (ha : a ∈ q) : JoinEL N q (transvection i j a) := by
  simpa using JoinEL.conj (N := N) .one h ha

theorem conj_mul (h : InEL P) (A B : Matrix ι ι R) : P * (A * B) * P⁻¹ = P * A * P⁻¹ * (P * B * P⁻¹) := by
  simp only [← mul_assoc, nonsing_inv_mul_cancel_right _ _ h.unit]

theorem NormalWordGroup.joinEL (h : NormalWordGroup N) (q : Ideal R) : NormalWordGroup (JoinEL N q) where
  word hP := by
    induction hP with
    | base hP => exact h.word hP
    | conj _ _ _ => (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))
    | mul _ _ _ _ => (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))
  one := .base h.one
  mul := .mul
  inv hP := by
    induction hP with
    | base hP => exact .base (h.inv hP)
    | conj hP hij ha =>
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hP.unit, letter_inv hij, ← mul_assoc]
      exact .conj hP hij (neg_mem ha)
    | mul _ _ h1 h2 => rw [Matrix.mul_inv_rev]; exact h2.mul h1
  conj hP hQ := by
    induction hQ with
    | base hQ => exact .base (h.conj hP hQ)
    | conj hQ hij ha => simpa only [Matrix.mul_inv_rev, mul_assoc] using JoinEL.conj (N := N) (hP.mul hQ) hij ha
    | mul _ _ h1 h2 => rw [conj_mul hP]; exact h1.mul h2

theorem JoinEL.map_eq (h : JoinEL N q P) (hN : ∀ P, N P → P.map f = 1) (hq : ∀ a ∈ q, f a = 0) : P.map f = 1 := by
  induction h with
  | base h => exact hN _ h
  | conj hP _ ha =>
    rw [Matrix.map_mul, Matrix.map_mul, letter_map, hq _ ha, transvection_zero, mul_one, ← Matrix.map_mul, hP.mul_inv,
      map_one_matrix]
  | mul _ _ h1 h2 => rw [Matrix.map_mul, h1, h2, mul_one]

theorem WordHom.map_eq (hφ : WordHom φ) (hk : ∀ P, InEL P → φ P = 1 → P.map f = 1) (hP : InEL P) (hQ : InEL Q)
    (h : φ P = φ Q) : P.map f = Q.map f := by
  have := hk (P * Q⁻¹) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by rw [hφ.mul hP hQ.inv, hφ.inv hQ, h, mul_inv_cancel])
  rw [← nonsing_inv_mul_cancel_right Q P hQ.unit, Matrix.map_mul, this, one_mul]
section
variable (hφ : WordHom φ)
include hφ

theorem WordHom.commute_of_apart (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) :
    Commute (φ (transvection i j a)) (φ (transvection k l b)) := by
  change _ * _ = _ * _
  rw [← hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))), ← hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done)))]
  congr 1; ext x y; (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))

theorem WordHom.steinberg (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    φ (transvection i j a) * φ (transvection j l b) = φ (transvection i l (a * b)) * (φ (transvection j l b) * φ (transvection i j a)) := by
  rw [← hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))), ← hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))), ← hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done)))]
  congr 1; ext x y; (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
variable (hk : Kills φ (f · = 0))
include hk

theorem WordHom.commute_of_not_opposite (hij : i ≠ j) (hkl : k ≠ l) (h : ¬ (j = k ∧ i = l)) (hab : f (a * b) = 0) :
    Commute (φ (transvection i j a)) (φ (transvection k l b)) := by
  by_cases hjk : j = k
  · have hil : i ≠ l := fun e => h ⟨hjk, e⟩
    subst hjk
    exact (hφ.steinberg hij hkl hil).trans (by rw [hk _ _ _ hil hab, one_mul])
  by_cases hil : i = l
  · subst hil
    exact ((hφ.steinberg hkl hij (Ne.symm hjk)).trans (by rw [mul_comm b a, hk _ _ _ (Ne.symm hjk) hab, one_mul])).symm
  exact hφ.commute_of_apart hij hkl hjk hil

theorem WordHom.commute_move_factor (hij : i ≠ j) (hil : i ≠ l) (hlj : l ≠ j) (hab : f (a * b) = 0)
    (h : Commute (φ (transvection i l a)) (φ (transvection l i (c * b)))) : Commute (φ (transvection i j (a * c))) (φ (transvection j i b)) := by
  have before : Commute (φ (transvection i l a)) (φ (transvection j i b)) :=
    hφ.commute_of_not_opposite hk hil hij.symm (fun e => hlj e.1) hab
  have corrections : Commute (φ (transvection i j (a * c))) (φ (transvection l i (c * b))) :=
    hφ.commute_of_not_opposite hk hij hil.symm (fun e => hlj e.1.symm)
      (by rw [show a * c * (c * b) = c * c * (a * b) by ring, map_mul, hab, mul_zero])
  have after := before.conj (φ (transvection l j c))
  rw [hφ.steinberg hlj hij.symm hil.symm,
    eq_inv_mul_iff_mul_eq.2 (hφ.steinberg (a := a) (b := c) hil hlj hij).symm] at after
  simp only [mul_assoc, mul_inv_cancel, mul_one] at after
  have left := (after.mul_left (h.mul_right before).inv_left).inv_left
  rw [mul_inv_cancel_right, inv_inv] at left
  simpa only [inv_mul_cancel_left] using corrections.inv_right.mul_right left

theorem WordHom.commute_all_places [ThreeIndices ι] (hab : f (a * b) = 0) (hkl : k ≠ l)
    (h : Commute (φ (transvection k l a)) (φ (transvection l k b))) (hij : i ≠ j) : Commute (φ (transvection i j a)) (φ (transvection j i b)) := by
  have pass : ∀ {a b : R} {i j l : ι}, f (a * b) = 0 → i ≠ l → i ≠ j → Commute (φ (transvection i l a)) (φ (transvection l i b)) →
      Commute (φ (transvection i j a)) (φ (transvection j i b)) := fun {a b i j l} hab hil hij h => by
    by_cases e : l = j
    · rwa [← e]
    · simpa only [mul_one] using hφ.commute_move_factor (c := 1) hk hij hil e hab (by rwa [one_mul])
  obtain ⟨o, ok, oi⟩ := third k i
  exact pass hab oi.symm hij (pass (by rwa [mul_comm]) ok oi (pass hab hkl ok.symm h).symm).symm

theorem WordHom.commute_multiples [ThreeIndices ι] (hab : f (a * b) = 0) (hz : ∀ c, ∃ n : ℤ, f (c * b - n * b) = 0)
    (hkl : k ≠ l) (h : Commute (φ (transvection k l a)) (φ (transvection l k b))) (hij : i ≠ j) :
    Commute (φ (transvection i j (a * c))) (φ (transvection j i (b * d))) := by
  obtain ⟨o, oi, oj⟩ := third i j
  refine hφ.commute_move_factor hk hij oi.symm oj (by rw [← mul_assoc, map_mul, hab, zero_mul]) ?_
  obtain ⟨n, hn⟩ := hz (c * d)
  rw [mul_comm b, ← mul_assoc, hφ.congr hk oi hn]
  clear hn
  have h1 := hφ.commute_all_places hk hab hkl h oi.symm
  induction n using Int.induction_on with
  | zero => simp [hφ.one]
  | succ n ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hφ.add oi]; exact ih.mul_right h1
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg, hφ.add oi, hφ.neg oi]
    exact ih.mul_right h1.inv_right
end
end
end SC16.WordGroups

-- Words/RelativeGroups/OneLevel
namespace SC16.WordGroups
open Matrix Finset
noncomputable section
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] [Fintype ι] [DecidableEq ι]
  {w : ι → R} {P Q L : Matrix ι ι R} {i j k l : ι} {a b c d : R} {q m : Ideal R} {N : Matrix ι ι R → Prop}
  {φ : Matrix ι ι R → G} {f : R →+* R'}

structure Layer (φ : Matrix ι ι R → G) (f : R →+* R') (m q : Ideal R) : Prop extends WordHom φ where
  kills : Kills φ (f · = 0)
  ker : ∀ P, InEL P → φ P = 1 → P.map f = 1
  le : ∀ {a}, a ∈ q → a ∈ m
  mul_vanishes : ∀ {a b}, a ∈ m → b ∈ q → f (a * b) = 0
  exists_int : ∀ c : R, ∃ n : ℤ, c - n ∈ m
  opposite : ∀ {i j a b}, i ≠ j → a ∈ m → b ∈ q → Commute (φ (transvection i j a)) (φ (transvection j i b))

theorem sub_one_mem (h : WordWith (· ∈ q) L) (k l : ι) : L k l - (if k = l then 1 else 0) ∈ q := by
  induction h with
  | one => simp [Matrix.one_apply]
  | step _ ha _ ih =>
    rw [letter_mul_apply, add_sub_right_comm]
    refine add_mem ih ?_
    split_ifs
    exacts [q.mul_mem_right _ ha, zero_mem _]

def spread (R : Type) [CommRing R] (o : ι) : Matrix ι ι R := shear (1 - Pi.single o 1) (Pi.single o 1)

theorem inEL_spread (o : ι) : InEL (spread R o) := shear_word (fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))) fun _ _ => trivial

theorem ones_conj (o : ι) (hw : w ⬝ᵥ 1 = 0) (hq : ∀ i, w i ∈ q) :
    ∃ L, WordWith (· ∈ q) L ∧ shear 1 w = spread R o * L * (spread R o)⁻¹ := by
  refine ⟨shear (Pi.single o 1) (w - Pi.single o (w o)),
    shear_word (fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))) fun i j => q.mul_mem_left _ ?_, ?_⟩
  · by_cases h : j = o <;> simp [h, hq]
  · rw [spread, shear_conj_shear (by simp), sub_dotProduct, dotProduct_sub w, hw, dotProduct_single w]
    congr 1 <;> ext k <;> (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))

theorem inEL_ones [Nonempty ι] (hw : w ⬝ᵥ 1 = 0) : InEL (shear 1 w) := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨L, hL, e⟩ := ones_conj (q := ⊤) o hw fun _ => trivial
  exact e ▸ ((inEL_spread o).mul (inEL_of hL)).mul (inEL_spread o).inv

def HasNormalForm (φ : Matrix ι ι R → G) (q : Ideal R) (P : Matrix ι ι R) : Prop :=
  InEL P ∧ ∃ (L : Matrix ι ι R) (w : ι → R),
    WordWith (· ∈ q) L ∧ w ⬝ᵥ 1 = 0 ∧ (∀ i, w i ∈ q) ∧ φ P = φ L * φ (shear 1 w)
section
variable (H : Layer φ f m q)
include H

theorem Layer.commute_words (hP : WordWith (· ∈ q) P) (hQ : WordWith (· ∈ q) Q) : Commute (φ P) (φ Q) :=
  H.toWordHom.commute hQ fun i j a hij ha => (H.toWordHom.commute hP fun k l b hkl hb => by
    by_cases h : j = k ∧ i = l
    · rw [← h.1, ← h.2]; exact H.opposite hij (H.le ha) hb
    · exact H.toWordHom.commute_of_not_opposite H.kills hij hkl h (H.mul_vanishes (H.le ha) hb)).symm

theorem Layer.commute_ones [ThreeIndices ι] (hw : w ⬝ᵥ 1 = 0) (hq : ∀ i, w i ∈ q) (hP : WordWith (· ∈ q) P) :
    Commute (φ (shear 1 w)) (φ P) := by
  refine H.toWordHom.commute hP fun i j a hij ha => ?_
  obtain ⟨o, oi, oj⟩ := third i j
  obtain ⟨L, hL, e⟩ := ones_conj o hw hq
  have h1 : WordWith (· ∈ q) (transvection i j a * transvection i o a) := (WordWith.letter oi.symm ha).step hij ha
  have e' : transvection i j a = spread R o * (transvection i j a * transvection i o a) * (spread R o)⁻¹ := by
    rw [letter_eq_shear i j, letter_eq_shear i o, ← shear_add_right (by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))), spread, shear_conj_shear (by simp)]
    congr 1 <;> ext k <;> (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
  rw [e, e', H.toWordHom.conj (inEL_spread o) (inEL_of hL), H.toWordHom.conj (inEL_spread o) (inEL_of h1)]
  exact (H.commute_words hL h1).conj _

theorem Layer.entry (hL : WordWith (· ∈ q) L) (ha : a ∈ q) (k l : ι) :
    f ((transvection i j a * L) k l) = f (L k l) + if k = i ∧ l = j then f a else 0 := by
  have := H.mul_vanishes (H.le ha) (sub_one_mem hL j l)
  simp only [letter_mul_apply, map_add, map_mul, map_sub, apply_ite f, map_zero, map_one] at this ⊢
  grind

theorem Layer.diag (hL : WordWith (· ∈ q) L) (k : ι) : f (L k k) = 1 := by
  induction hL with
  | one => simp
  | step hij ha hL ih => rw [H.entry hL ha, ih, if_neg fun h => hij (h.1.symm.trans h.2), add_zero]

theorem Layer.prod_entries (hL : WordWith (· ∈ q) L) (hij : i ≠ j) (ha : a ∈ q) {u : List (ι × ι)} (nodup : u.Nodup)
    (off : ∀ x ∈ u, x.1 ≠ x.2) : (u.map fun x => φ (transvection x.1 x.2 ((transvection i j a * L) x.1 x.2))).prod =
      (if (i, j) ∈ u then φ (transvection i j a) else 1) * (u.map fun x => φ (transvection x.1 x.2 (L x.1 x.2))).prod := by
  have hφ := H.toWordHom
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨k, l⟩ := x
    have hkl : k ≠ l := off (k, l) (by simp)
    rw [List.nodup_cons] at nodup
    simp only [List.map_cons, List.prod_cons, List.mem_cons]
    rw [ih nodup.2 fun x hx => off x (by simp [hx])]
    by_cases here : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := here
      rw [hφ.congr (b := a + L k l) H.kills hkl (by rw [map_sub, H.entry hL ha]; simp [add_comm]), hφ.add hkl]
      simp [nodup.1, mul_assoc]
    · rw [hφ.congr (b := L k l) H.kills hkl (by rw [map_sub, H.entry hL ha, if_neg here]; simp)]
      simp only [show (i, j) ≠ (k, l) by grind, false_or]
      split_ifs
      · exact (H.commute_words (.letter hkl (by simpa [hkl] using sub_one_mem hL k l)) (.letter hij ha)).left_comm _
      · simp

theorem Layer.word_eq_one (hL : WordWith (· ∈ q) L) (congruent : L.map f = 1) : φ L = 1 := by
  obtain ⟨u, nodup, mem⟩ : ∃ u : List (ι × ι), u.Nodup ∧ ∀ x, x ∈ u ↔ x.1 ≠ x.2 :=
    ⟨(univ.filter fun x : ι × ι => x.1 ≠ x.2).toList, nodup_toList _, by simp⟩
  have read (L : Matrix ι ι R) (h : L.map f = 1) : (u.map fun x => φ (transvection x.1 x.2 (L x.1 x.2))).prod = 1 :=
    List.prod_eq_one <| List.forall_mem_map.2 fun x hx =>
      H.kills _ _ _ ((mem x).1 hx) ((congrFun₂ h x.1 x.2).trans (one_apply_ne ((mem x).1 hx)))
  rw [← read L congruent]
  clear congruent
  induction hL with
  | one => rw [read 1 (map_one_matrix f), H.toWordHom.one]
  | step hij ha hL ih =>
    rw [H.prod_entries hL hij ha nodup fun x => (mem x).1, if_pos ((mem _).2 hij), ← ih,
      H.mul (inEL_letter hij) (inEL_of hL)]

theorem Layer.ones_eq_one [Nonempty ι] (hw : w ⬝ᵥ 1 = 0) (zero : ∀ i, f (w i) = 0) : φ (shear 1 w) = 1 := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨L, hL, e⟩ := ones_conj (q := RingHom.ker f) o hw fun i => RingHom.mem_ker.2 (zero i)
  rw [e, H.toWordHom.conj (inEL_spread o) (inEL_of hL), H.toWordHom.eq_one H.kills (hL.mono fun _ => RingHom.mem_ker.1),
    mul_one, mul_inv_cancel]

theorem Layer.normalForm_of_word (hP : InEL P) (hL : WordWith (· ∈ q) L) (e : φ P = φ L) : HasNormalForm φ q P :=
  ⟨hP, L, 0, hL, by simp, fun _ => zero_mem q, by rw [shear_zero, H.toWordHom.one, mul_one, e]⟩
variable [ThreeIndices ι] [Nonempty ι]

theorem Layer.normalForm_mul : HasNormalForm φ q P → HasNormalForm φ q Q → HasNormalForm φ q (P * Q) := by
  rintro ⟨hP, L, w, hL, hw, hq, e⟩ ⟨hQ, L', w', hL', hw', hq', e'⟩
  refine ⟨hP.mul hQ, L * L', w + w', hL.mul hL', by rw [add_dotProduct, hw, hw', add_zero],
    fun i => add_mem (hq i) (hq' i), ?_⟩
  rw [H.mul hP hQ, e, e', shear_add_right hw, H.mul (inEL_ones hw) (inEL_ones hw'),
    H.mul (inEL_of hL) (inEL_of hL'), (H.commute_ones hw hq hL').mul_mul_mul_comm]

theorem Layer.normalForm_conj (hP : InEL P) (hij : i ≠ j) (hd : d ∈ q) : HasNormalForm φ q (P * transvection i j d * P⁻¹) := by
  have hφ := H.toWordHom
  let M (v w : ι → R) : Prop := HasNormalForm φ q (shear v (d • w))
  have hM : ShearRules M :=
    shearRules hd (fun L hL => H.normalForm_of_word (inEL_of hL) hL rfl) fun _ _ => H.normalForm_mul
  have one : OppositePairs M 1 := fun i j v b hij hj hi => by
    have sum : (d • (Pi.single i b - Pi.single j (b * 1) : ι → R)) ⬝ᵥ 1 = 0 := by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
    exact hM.change (v' := 1) ⟨inEL_ones sum, 1, _, .one, sum, fun _ => q.mul_mem_right _ hd, by rw [hφ.one, one_mul]⟩
      fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
  have integer (n : ℤ) : OppositePairs M (n : R) := by
    induction n using Int.induction_on with
    | zero => simpa using hM.oppositePairs_zero
    | succ n ih => simpa using hM.oppositePairs_sub one ih (hM.oppositePairs_sub one hM.oppositePairs_zero one)
    | pred n ih => simpa using hM.oppositePairs_sub one ih one
  have small (c) (hc : c ∈ m) : OppositePairs M c := fun i j v b hij hj hi => by
    have hb := q.mul_mem_right b hd
    have conjugate := H.normalForm_of_word (P := transvection i j c * transvection j i (d * b) * (transvection i j c)⁻¹) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done)))
      (.letter hij.symm hb) (by rw [hφ.conj (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))), (H.opposite hij hc hb).eq, mul_inv_cancel_right])
    refine hM.change (v' := Pi.single j 1 + Pi.single i c) (cast (congrArg (HasNormalForm φ q) ?_) conjugate)
      fun k => by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
    rw [letter_eq_shear i j, letter_eq_shear j i, shear_conj_shear (by (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0)))]
    congr 1 <;> ext k <;> (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
  have all (c : R) : OppositePairs M c := by
    obtain ⟨n, hn⟩ := H.exists_int c
    simpa using hM.oppositePairs_sub one (small _ hn) (integer (-n))
  obtain ⟨u, v, w, hu, hw, e⟩ := conj_letter_eq_shear hP.mul_inv hij d
  rw [e]
  exact hM.of_unimodular 1 (fun v w l hl _ => hM.of_oppositePairs hl fun i => all (v i)) hu hw

theorem Layer.normalForm (hN : ∀ P, N P → InEL P ∧ φ P = 1) (hP : JoinEL N q P) : HasNormalForm φ q P := by
  induction hP with
  | base h => exact H.normalForm_of_word (hN _ h).1 .one (by rw [(hN _ h).2, H.toWordHom.one])
  | conj hP hij hd => exact H.normalForm_conj hP hij hd
  | mul _ _ h h' => exact H.normalForm_mul h h'

theorem Layer.eq_one_of_congruent (hN : ∀ P, N P → InEL P ∧ φ P = 1) (hP : JoinEL N q P) (congruent : P.map f = 1) :
    φ P = 1 := by
  have hφ := H.toWordHom
  obtain ⟨hP, L, w, hL, hw, -, e⟩ := H.normalForm hN hP
  have product := hφ.map_eq H.ker hP ((inEL_of hL).mul (inEL_ones hw)) (by rw [e, hφ.mul (inEL_of hL) (inEL_ones hw)])
  have inverse : L.map f = (shear 1 (-w)).map f := by
    rw [← mul_one L, ← shear_mul_neg hw, ← mul_assoc, Matrix.map_mul, ← product, congruent, one_mul]
  have diagonal (i) : f (w i) = 0 := by simpa [H.diag hL, shear_apply] using congrFun₂ inverse i i
  rw [H.ones_eq_one hw diagonal, mul_one] at e
  exact e.trans (H.word_eq_one hL ((hφ.map_eq H.ker hP (inEL_of hL) e).symm.trans congruent))
end
end
end SC16.WordGroups

-- Words/Rounding/Contraction
namespace SC16.Rounding
open PowerSeries Matrix Finset Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Series} {θ a : ℝ}
abbrev RealMatrix (ι : Type) := Matrix ι ι ℝ⟦X⟧

def dilate (θ : ℝ) : Series →+* ℝ⟦X⟧ := (rescale θ).comp (PowerSeries.map (Int.castRingHom ℝ))

theorem coeff_dilate (θ : ℝ) (x : Series) (k : ℕ) : coeff k (dilate θ x) = θ ^ k * ((coeff k x : ℤ) : ℝ) := by
  simp [dilate]

theorem dilate_injective : Function.Injective (dilate 1) := fun x y h => PowerSeries.ext fun k => by
  simpa [coeff_dilate] using congrArg (coeff k) h

theorem dvd_dilate {n : ℕ} (h : X ^ n ∣ x) (θ : ℝ) : X ^ n ∣ dilate θ x :=
  X_pow_dvd_iff.2 fun k hk => by simp [coeff_dilate, X_pow_dvd_iff.1 h k hk]

theorem dilate_zero (h : constantCoeff x = 0) : dilate 0 x = 0 := PowerSeries.ext fun k => by
  rw [coeff_dilate]; cases k <;> simp [h]

theorem det_dilate (A : SeriesMatrix ι) : (A.map (dilate θ)).det = dilate θ A.det := (RingHom.map_det _ _).symm
variable [Radius]

theorem normLE_dilate (h : NormLE x a) (hθ : θ ∈ Set.Icc 0 1) : NormLE (dilate θ x) a := h.of_norm_le fun k => by
  rw [coeff_dilate, norm_mul, Int.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hθ.1 k)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hθ.1 hθ.2)

theorem normLE_of_dilate (h : NormLE (dilate 1 x) a) : NormLE x a := h.of_norm_le fun k => by
  rw [coeff_dilate, one_pow, one_mul, Int.norm_cast_real]

theorem nearOne_of_dilate {n : ℕ} {A : SeriesMatrix ι} (h : NearOne n (A.map (dilate 1))) : NearOne n A := fun i j =>
  normLE_of_dilate ((h i j).cast (by rw [map_sub, ← map_one_matrix (dilate 1)]; rfl) le_rfl)

theorem converges_dilate_polys (h : x ∈ polys) (θ : ℝ) : Converges (𝓝 θ) (fun θ' => dilate θ' x) (dilate θ x) := by
  refine polys_induction (p := fun x => Converges (𝓝 θ) (fun θ' => dilate θ' x) (dilate θ x)) ?_
    (fun x a k _ ih => ?_) h
  · simp only [map_zero]; exact converges_const (zero_mem _)
  have e : ∀ θ : ℝ, dilate θ (C a * X ^ k) = C (θ ^ k * a) * X ^ k := fun θ => PowerSeries.ext fun n => by
    rw [coeff_dilate, coeff_C_mul_X_pow, coeff_C_mul_X_pow]; split_ifs with h <;> simp [h]
  simp only [map_add, e]
  refine ih.add (Converges.mul ⟨C_mem_𝒪 _, fun ε hε => ?_⟩ (converges_const (pow_mem X_mem_𝒪 k)))
  have : Tendsto (fun θ : ℝ => θ ^ k * a) (𝓝 θ) (𝓝 (θ ^ k * a)) := (tendsto_id.pow k).mul tendsto_const_nhds
  filter_upwards [Metric.tendsto_nhds.1 this ε hε] with θ' h
  rw [dist_eq_norm] at h
  exact (normLE_C _).cast (map_sub _ _ _).symm h.le

theorem converges_dilate (h : x ∈ 𝒪) (hθ : θ ∈ Set.Icc 0 1) :
    Converges (𝓝[Set.Icc 0 1] θ) (fun θ' => dilate θ' x) (dilate θ x) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(normLE_dilate ha hθ).mem, fun ε hε => ?_⟩
  have pos : 0 < ε / 3 := by linarith
  obtain ⟨K, tail⟩ := (ha.tail pos).exists
  filter_upwards [((converges_dilate_polys (truncate_mem_polys K x) θ).near _ pos).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with θ' head hθ'
  exact ((head.add (normLE_dilate tail hθ')).sub (normLE_dilate tail hθ)).cast
    (by simp only [map_sub]; ring) (by linarith)

def Close (n : ℕ) (P' P : RealMatrix ι) : Prop := ∃ E, NearOne n E ∧ P' = E * P

theorem Close.refl (n : ℕ) (P : RealMatrix ι) : Close n P P := ⟨1, near_one n, (one_mul _).symm⟩

theorem close_dilate {A : SeriesMatrix ι} (h : Word 𝒪 A) (hθ : θ ∈ Set.Icc 0 1) (m : ℕ) :
    ∀ᶠ θ' in 𝓝[Set.Icc 0 1] θ, Close m (A.map (dilate θ')) (A.map (dilate θ)) := by
  have continuous : MatrixConverges (𝓝[Set.Icc 0 1] θ) (fun θ' => A.map (dilate θ')) (A.map (dilate θ)) :=
    fun i j => converges_dilate (h.matrixIn i j) hθ
  have quotient := continuous.mul
    (matrixConverges_const (A := A⁻¹.map (dilate θ)) fun i j => (converges_dilate (h.inv.matrixIn i j) hθ).mem)
  rw [← Matrix.map_mul, h.mul_inv, map_one_matrix] at quotient
  exact (quotient.near m).mono fun θ' near =>
    ⟨_, near, by rw [mul_assoc, ← Matrix.map_mul, h.inv_mul, map_one_matrix, mul_one]⟩

theorem close_letter (i j : ι) (A : SeriesMatrix ι) {m : ℕ} (h : NormLE x (r ^ m)) (hθ : θ ∈ Set.Icc 0 1) :
    Close m ((transvection i j x * A).map (dilate θ)) (A.map (dilate θ)) := by
  refine ⟨_, fun a b => ?_, Matrix.map_mul⟩
  rw [letter_map, letter_apply, Matrix.one_apply, add_sub_cancel_left]
  split_ifs; exacts [normLE_dilate h hθ, normLE_zero h.nonneg]
end
end SC16.Rounding

-- Words/Rounding/RealMatrices
namespace SC16.Rounding
open PowerSeries Matrix Finset Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev LongWord (l : ℕ) (P : RealMatrix ι) : Prop := WordWith (X ^ l ∣ ·) P

theorem word_sub_one_dvd {R : Type} [CommRing R] {z : R} {P : Matrix ι ι R} (h : WordWith (z ∣ ·) P) (i j : ι) :
    z ∣ (P - 1) i j := by
  induction h with
  | one => simp
  | step _ ha _ ih =>
    rw [Matrix.sub_apply, letter_mul_apply, add_sub_right_comm]
    exact dvd_add ih (by split_ifs; exacts [Dvd.dvd.mul_right ha _, dvd_zero _])

def digit (A : Matrix ι ι ℝ⟦X⟧) (i : ι) (k : ℕ) (j : ι) : ℝ :=
  Int.fract (-(coeff k (A i j) + ∑ m, ∑ d : Fin k, digit A i d m * coeff (k - d) (A m j)))
termination_by k
decreasing_by exact d.2
variable [Radius]

theorem exists_correction {A : Matrix ι ι ℝ⟦X⟧} {l : ℕ} (hl : 1 ≤ l) (hA : ∀ i j, X ^ l ∣ A i j) :
    ∃ (G : SeriesMatrix ι) (u : Matrix ι ι ℝ⟦X⟧), G.map (dilate 1) = A + u + u * A ∧
    ∀ i j, NormLE (u i j) (r ^ l * (1 / (1 - r))) := by
  refine ⟨of fun i j => PowerSeries.mk fun k =>
      -⌊-(coeff k (A i j) + ∑ m, ∑ d : Fin k, digit A i d m * coeff (k - d) (A m j))⌋,
    of fun i j => PowerSeries.mk fun k => digit A i k j,
    Matrix.ext fun i j => PowerSeries.ext fun k => ?_, fun i j => ?_⟩
  · have low : ∀ m, coeff 0 (A m j) = 0 := fun m => X_pow_dvd_iff.1 (hA m j) 0 hl
    simp only [Matrix.map_apply, of_apply, coeff_dilate, coeff_mk, Matrix.add_apply, map_add, Matrix.mul_apply, map_sum,
      coeff_mul_range, sum_range_succ, Nat.sub_self, low, mul_zero, add_zero, one_pow, one_mul, Int.cast_neg]
    simp only [Finset.sum_range]
    rw [digit.eq_1 A i k j, Int.fract]; ring
  · have ones : NormLE (PowerSeries.mk fun _ => (1 : ℝ)) (1 / (1 - r)) := fun K => by
      simp only [coeff_mk, norm_one, one_mul]
      rw [le_div_iff₀ (sub_pos.2 Radius.lt_one), geom_sum_mul_neg]
      linarith [r_pow_pos K]
    refine ((normLE_X_pow l).mul ones).of_norm_le fun k => ?_
    rw [of_apply, coeff_mk, coeff_X_pow_mul', digit]
    split_ifs with hk
    · rw [coeff_mk, norm_one, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    · have low : ∀ m d, coeff (k - d) (A m j) = 0 := fun m d => X_pow_dvd_iff.1 (hA m j) _ (by omega)
      simp [low, X_pow_dvd_iff.1 (hA i j) k (by omega)]

theorem matrixConverges_scale_row (o : ι) {v : ℕ → Series} (hv : Converges atTop v 1) :
    MatrixConverges atTop (fun l => (diagonal fun k => if k = o then v l else 1).map (dilate 1)) 1 := fun i j => by
  simp only [Matrix.map_apply, diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact ⟨one_mem _, fun ε hε => (hv.near ε hε).mono fun l hl =>
      (normLE_dilate (θ := 1) hl (by simp)).cast (by simp) le_rfl⟩
  · rw [map_one]; exact converges_const (one_mem _)
  · rw [map_zero]; exact converges_const (zero_mem _)

theorem exists_rounding (o : ι) (n : ℕ) : ∃ l, n < l ∧ ∀ P : RealMatrix ι, LongWord l P →
    ∃ G : SeriesMatrix ι, G.det = 1 ∧ Close n (G.map (dilate 1)) P := by
  by_contra! h
  choose P hP far using fun l => h (l + n + 1) (by omega)
  choose G u hG small using fun l => exists_correction (Nat.le_add_left 1 _) (word_sub_one_dvd (hP l))
  have rounded (l) : (1 + G l).map (dilate 1) = (1 + u l) * P l := by
    rw [Matrix.map_add _ (map_add _), map_one_matrix, hG]; noncomm_ring
  have corrections : MatrixConverges atTop (fun l => 1 + u l) 1 := fun i j => ⟨MatrixIn.one i j, fun ε hε => by
    have pos : 0 < 1 - r := sub_pos.2 Radius.lt_one
    filter_upwards [r_pow_small (mul_pos hε pos)] with l hl
    refine (small l i j).cast (by simp) ?_
    rw [mul_one_div, div_le_iff₀ pos]
    exact (r_pow_anti (by omega)).trans hl.le⟩
  have dets : Converges atTop (fun l => (1 + G l).det) 1 := ⟨one_mem _, fun ε hε =>
    (corrections.det.near ε hε).mono fun l hl => normLE_of_dilate
      (hl.cast (by rw [map_sub, ← det_dilate, rounded, det_mul, (hP l).det, mul_one, det_one, map_one]) le_rfl)⟩
  obtain ⟨v, hv, inverse⟩ := converges_inverse dets
  obtain ⟨l, inverse, near⟩ := (inverse.and (((matrixConverges_scale_row o hv).mul_one corrections).near n)).exists
  refine far l ((diagonal fun k => if k = o then v l else 1) * (1 + G l)) ?_
    ⟨_, near, by rw [Matrix.map_mul, rounded, mul_assoc]⟩
  rw [det_mul, det_diagonal, Finset.prod_ite_eq', if_pos (mem_univ _), mul_comm, inverse]

theorem roundings_close (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ m, ∀ {G' G : SeriesMatrix ι} {P' P : RealMatrix ι}, G.det = 1 → P.det = 1 →
      Close m (G'.map (dilate 1)) P' → Close m P' P → Close m (G.map (dilate 1)) P → NearOne n (G' * G⁻¹) := by
  obtain ⟨m, product⟩ := near_triple (R := ℝ) ι n
  refine ⟨m, fun {G' G P' P} detG detP ⟨H', hH', rounded'⟩ ⟨E, hE, step⟩ ⟨H, hH, rounded⟩ => nearOne_of_dilate ?_⟩
  have quotient := nonsing_inv_mul_cancel_right G G' (detG ▸ isUnit_one)
  generalize G' * G⁻¹ = D at quotient ⊢
  have detH : 1 = H.det := by simpa only [det_dilate, detG, map_one, det_mul, detP, mul_one] using congrArg det rounded
  have square : D.map (dilate 1) * H = H' * E := by
    have : D.map (dilate 1) * H * P = H' * E * P := by
      rw [mul_assoc, ← rounded, ← Matrix.map_mul, quotient, rounded', step, mul_assoc]
    simpa only [mul_nonsing_inv_cancel_right P _ (detP ▸ isUnit_one)] using congrArg (· * P⁻¹) this
  have near := product H' E H hH' hE hH
  rwa [← square, mul_assoc, mul_adjugate, ← detH, one_smul, mul_one] at near

structure RoundingRule (m l : ℕ) (η : ℝ) (round : RealMatrix ι → SeriesMatrix ι) : Prop where
  integer : ∀ A : SeriesMatrix ι, round (A.map (dilate 1)) = A
  unit : ∀ {P}, LongWord l P → IsUnit (round P).det
  small : ∀ {P' P}, LongWord l P' → LongWord l P → Close m P' P → LimitOfWeight (round P' * (round P)⁻¹) η

theorem exists_roundingRule (o : ι) {η : ℝ} (hη : 0 < η) :
    ∃ (m l : ℕ) (round : RealMatrix ι → SeriesMatrix ι), m < l ∧ RoundingRule m l η round := by
  obtain ⟨n, light⟩ := small_word o hη
  obtain ⟨m, close⟩ := roundings_close ι n
  obtain ⟨l, hl, rounding⟩ := exists_rounding o m
  have choice (P : RealMatrix ι) : ∃ G : SeriesMatrix ι, (∀ A : SeriesMatrix ι, A.map (dilate 1) = P → G = A) ∧
      (LongWord l P → G.det = 1 ∧ Close m (G.map (dilate 1)) P) := by
    by_cases integer : ∃ A : SeriesMatrix ι, A.map (dilate 1) = P
    · obtain ⟨A, rfl⟩ := integer
      exact ⟨A, fun B h => Matrix.map_injective dilate_injective h.symm, fun hP =>
        ⟨dilate_injective (by rw [← det_dilate, hP.det, map_one]), .refl m _⟩⟩
    by_cases long : LongWord l P
    · exact (rounding P long).imp fun G hG => ⟨fun A h => absurd ⟨A, h⟩ integer, fun _ => hG⟩
    · exact ⟨1, fun A h => absurd ⟨A, h⟩ integer, fun h => absurd h long⟩
  choose round fixes rounds using choice
  have unit {P} (hP : LongWord l P) : IsUnit (round P).det := (rounds P hP).1 ▸ isUnit_one
  refine ⟨m, l, round, hl, fun A => fixes _ A rfl, unit, fun {P' P} hP' hP step => ?_⟩
  obtain ⟨one, rounded⟩ := rounds P hP
  obtain ⟨one', rounded'⟩ := rounds P' hP'
  refine light _ ?_ (close one hP.det rounded' step rounded)
  have := congrArg det (nonsing_inv_mul_cancel_right _ (round P') (unit hP))
  rwa [det_mul, one, one', mul_one] at this
end
end SC16.Rounding

-- Words/RelativeGroups/Symbols
namespace SC16.WordGroups
open Matrix
open scoped commutatorElement
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] [Fintype ι] [DecidableEq ι]
  {i j l : ι} {a b c : R} {φ : Matrix ι ι R → G} {f : R →+* R'}

def symbol (φ : Matrix ι ι R → G) (i j : ι) (a b : R) : G := ⁅φ (transvection i j a), φ (transvection j i b)⁆

theorem symbol_inv : (symbol φ i j a b)⁻¹ = symbol φ j i b a := commutatorElement_inv ..

theorem symbol_eq_one {p : R → Prop} (hk : Kills φ p) (hij : i ≠ j) (h : p a ∨ p b) : symbol φ i j a b = 1 := by
  rcases h with h | h
  · simp [symbol, hk i j a hij h]
  · simp [symbol, hk j i b hij.symm h]
variable (hφ : WordHom φ)
include hφ

theorem WordHom.commutator_eq (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    ⁅φ (transvection i j a), φ (transvection j l b)⁆ = φ (transvection i l (a * b)) := by
  rw [commutatorElement_def, hφ.steinberg hij hjl hil]; group
variable [ThreeIndices ι] (hk : Kills φ (f · = 0))
include hk

theorem WordHom.symbol_central (hij : i ≠ j) (hab : f (a * b) = 0) {Q : Matrix ι ι R} (hQ : InEL Q) :
    Commute (symbol φ i j a b) (φ Q) := by
  have hji := hij.symm
  have h := hφ.central (P := transvection i j a * (transvection j i b * (transvection i j (-a) * transvection j i (-b)))) f hk (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by
    rw [map_mul] at hab
    simp only [Matrix.map_mul, letter_map, map_neg]
    refine Matrix.ext fun k m => ?_
    simp only [letter_mul_apply, letter_apply, Matrix.one_apply, hij, hji, ite_true, ite_false, true_and, false_and]
    grind) hQ
  rwa [hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))), hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))), hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))), hφ.neg hij, hφ.neg hji,
    ← mul_assoc, ← mul_assoc] at h

theorem WordHom.symbol_cycle (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) (h : f (a * b * c) = 0) :
    symbol φ i l (a * b) c * symbol φ j i (b * c) a * symbol φ l j (c * a) b = 1 := by
  have term {i j l : ι} {a b c : R} (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) (h : f (a * b * c) = 0) :
      ⁅⁅φ (transvection i j a), φ (transvection j l b)⁆, φ (transvection j l b) * φ (transvection l i c) * (φ (transvection j l b))⁻¹⁆ = symbol φ i l (a * b) c := by
    have comm : Commute (φ (transvection i l (a * b))) (φ (transvection j i (b * c))) :=
      hφ.commute_of_not_opposite hk hli.symm hij.symm (fun e => hjl e.1.symm)
        (by rw [show a * b * (b * c) = a * b * c * b by ring, map_mul, h, zero_mul])
    rw [hφ.commutator_eq hij hjl hli.symm,
      mul_inv_eq_iff_eq_mul.1 (hφ.commutator_eq (a := b) (b := c) hjl hli hij.symm),
      ← mul_inv_eq_iff_eq_mul.2 (hφ.symbol_central hk hli.symm h (inEL_letter (a := b * c) hij.symm)).eq.symm]
    simp only [symbol, commutatorElement_def, _root_.mul_inv_rev, ← mul_assoc, comm.eq]
  rw [← term hij hjl hli h, ← term hjl hli hij (by rwa [← mul_rotate]), ← term hli hij hjl (by rwa [mul_rotate])]
  exact commutatorElement_commutatorElement_conj_mul ..

theorem WordHom.symbol_left (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) (h : f (a * b) = 0) :
    symbol φ l j a b = symbol φ i j a b := by
  have e := hφ.symbol_cycle (a := a) (b := b) (c := 1) hk hij hjl hli (by rwa [mul_one])
  rwa [symbol_eq_one hk hli.symm (.inl h), one_mul, one_mul, mul_one, mul_eq_one_iff_inv_eq, symbol_inv, eq_comm] at e

theorem WordHom.symbol_mul (hil : i ≠ l) (h : f (a * b * c) = 0) :
    symbol φ i l (a * b) c = symbol φ i l b (c * a) * symbol φ i l a (b * c) := by
  obtain ⟨j, hji, hjl⟩ := third i l
  have e := hφ.symbol_cycle hk hji.symm hjl hil.symm h
  rw [hφ.symbol_left hk hil.symm hji.symm hjl (a := b * c) (by rwa [← mul_rotate]), mul_assoc,
    mul_eq_one_iff_eq_inv] at e
  rw [e, _root_.mul_inv_rev, symbol_inv, symbol_inv,
    hφ.symbol_left hk hil hjl.symm hji (by rwa [← mul_assoc, ← mul_rotate])]

theorem WordHom.symbol_pow (hij : i ≠ j) {t : R} {k : ℕ} (h : f (t ^ (k + 1)) = 0) :
    symbol φ i j t (t ^ k) ^ (k + 1) = 1 := by
  have power (p n : ℕ) (e : p + n = k + 1) : symbol φ i j (t ^ p) (t ^ n) = symbol φ i j t (t ^ k) ^ p := by
    induction p generalizing n with
    | zero => rw [zero_add] at e; rw [e, symbol_eq_one hk hij (.inr h), pow_zero]
    | succ p ih =>
      rw [pow_succ, hφ.symbol_mul hk hij (by rwa [← pow_succ, ← pow_add, e]), ← pow_succ', ih (n + 1) (by omega),
        ← pow_add, show n + p = k by omega, pow_succ']
  rw [← power (k + 1) 0 rfl, symbol_eq_one hk hij (.inl h)]
end SC16.WordGroups

-- Words/Rotations
namespace SC16
open PowerSeries Matrix WordGroups
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j l : ι} {d : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {a b v : R}

theorem inEL_transfer (h : i ≠ j) : InEL (transfer i j a b v) := by unfold transfer; (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))

theorem map_transfer (f : R →+* R') : (transfer i j a b v).map f = transfer i j (f a) (f b) (f v) := by
  simp only [transfer, Matrix.map_mul, letter_map, map_neg, map_mul]

theorem transfer_eq_diagonal (h : i ≠ j) (hv : (1 - a * b) * v = 1) :
    transfer i j a b v = diagonal fun k => if k = i then v else if k = j then 1 - a * b else 1 := by
  refine Matrix.ext fun k m => ?_
  simp only [transfer, Matrix.mul_assoc, letter_mul_apply, letter_apply, diagonal_apply, h, h.symm, ite_true, ite_false,
    true_and, false_and]
  grind
end
variable [Radius] {P Q : Matrix ι ι 𝒮}

structure Closed (P : Matrix ι ι 𝒮) : Prop where
  word : InEL P
  lim : P.map 𝒮.lim = 1

theorem Closed.one : Closed (1 : Matrix ι ι 𝒮) := ⟨.one, map_one_matrix _⟩

theorem Closed.mul (hP : Closed P) (hQ : Closed Q) : Closed (P * Q) :=
  ⟨hP.word.mul hQ.word, by rw [Matrix.map_mul, hP.lim, hQ.lim, mul_one]⟩

theorem Closed.inv (h : Closed P) : Closed P⁻¹ := ⟨h.word.inv, by rw [map_inv_word _ h.word, h.lim, inv_one]⟩

theorem Closed.pow (h : Closed P) (n : ℕ) : Closed (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Closed.map_mod (h : Closed P) (k : ℕ) : P.map (𝒮.mod k) = 1 := by
  rw [← map_one_matrix (𝒮.mod k)]
  refine Matrix.ext fun i j => sub_eq_zero.1 ?_
  have same : 𝒮.lim (P i j) = 𝒮.lim ((1 : Matrix ι ι 𝒮) i j) := congrFun₂ (h.lim.trans (map_one_matrix 𝒮.lim).symm) i j
  rw [Matrix.map_apply, Matrix.map_apply, ← map_sub, 𝒮.mod_eq_zero, map_sub, same, sub_self]
  exact dvd_zero _

def 𝒮.star (d : ℕ) : 𝒮 := Classical.epsilon fun v => 𝒮.lim v = geomSeries (X ^ d)

theorem 𝒮.lim_star (hd : 1 ≤ d) : 𝒮.lim (𝒮.star d) = geomSeries (X ^ d) :=
  Classical.epsilon_spec (𝒮.exists_lift ((normLE_X_pow d).geomSeries (const_of_dvd dvd_rfl hd)
    (pow_lt_one₀ Radius.pos.le Radius.lt_one (by omega))).mem)

theorem 𝒮.mul_lim_star (hd : 1 ≤ d) : (1 - X ^ d) * 𝒮.lim (𝒮.star d) = 1 := by
  rw [𝒮.lim_star hd, mul_geomSeries (const_of_dvd dvd_rfl hd)]

def carry (i j : ι) (d : ℕ) : Matrix ι ι 𝒮 := transfer i j 1 (𝒮.t ^ d) (𝒮.star d)

def rotation (i j : ι) (d : ℕ) : Matrix ι ι 𝒮 := (carry i j d)⁻¹ * transfer i j 𝒮.t (𝒮.t ^ (d - 1)) (𝒮.star d)

def exchange (i j l : ι) (d : ℕ) : Matrix ι ι 𝒮 := carry l j d * carry j i d * carry i l d

theorem closed_rotation (hij : i ≠ j) (hd : 1 ≤ d) : Closed (rotation i j d) := by
  have w : InEL (carry i j d) := inEL_transfer hij
  have e : (X * X ^ (d - 1) : Series) = X ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have same : (transfer i j 𝒮.t (𝒮.t ^ (d - 1)) (𝒮.star d)).map 𝒮.lim = (carry i j d).map 𝒮.lim := by
    simp only [carry, map_transfer, map_pow, map_one, 𝒮.lim_t]
    rw [transfer_eq_diagonal hij (by rw [e, 𝒮.mul_lim_star hd]),
      transfer_eq_diagonal hij (by rw [one_mul, 𝒮.mul_lim_star hd]), e, one_mul]
  exact ⟨w.inv.mul (inEL_transfer hij),
    by rw [rotation, Matrix.map_mul, same, ← Matrix.map_mul, w.inv_mul, map_one_matrix]⟩

theorem rotation_eq_symbol {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G} {k : ℕ} (hφ : WordHom φ)
    (hk : Kills φ (𝒮.mod (k + 1) · = 0)) (hij : i ≠ j) : φ (rotation i j (k + 1)) = symbol φ i j 𝒮.t (𝒮.t ^ k) := by
  have hji := hij.symm
  have drop (a : 𝒮) : 𝒮.mod (k + 1) (a * 𝒮.star (k + 1) - a) = 0 :=
    𝒮.mod_eq_zero.2 ⟨𝒮.lim a * 𝒮.lim (𝒮.star (k + 1)), by
      rw [map_sub, map_mul]; linear_combination 𝒮.lim a * 𝒮.mul_lim_star (Nat.le_add_left 1 k)⟩
  have four (a b : 𝒮) : φ (transfer i j a b (𝒮.star (k + 1))) = symbol φ i j a b := by
    rw [transfer, hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))), hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))), hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))),
      hφ.neg hij, hφ.neg hji, hφ.congr hk hij (drop a), hφ.congr hk hji (drop b)]
    rfl
  rw [rotation, carry, hφ.mul (inEL_transfer hij).inv (inEL_transfer hij), hφ.inv (inEL_transfer hij), four, four,
    symbol_eq_one (b := 𝒮.t ^ (k + 1)) hk hij (.inr (𝒮.mod_eq_zero.2 (by simp))), inv_one, one_mul, Nat.add_sub_cancel]
end
end SC16

-- Words/Rounding/Grid
namespace SC16.Rounding
open PowerSeries Matrix Finset Filter Topology WordGroups
noncomputable section
variable [Radius] {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] {φ : Matrix ι ι 𝒮 → G} {P : Matrix ι ι 𝒮}
  {a : 𝒮} {i j : ι} {m l : ℕ} {ε : ℝ}

def FineEntry (l : ℕ) (a : 𝒮) : Prop := X ^ l ∣ 𝒮.lim a ∧ NormLE (𝒮.lim a) (r ^ l)

theorem cut_letter (hij : i ≠ j) (ha : X ^ l ∣ 𝒮.lim a) : WordWith (FineEntry l) (transvection i j a) := by
  let H : AddSubgroup 𝒮 :=
    { carrier := {a | WordWith (FineEntry l) (transvection i j a)}
      zero_mem' := by rw [Set.mem_ofPred_eq, transvection_zero]; exact .one
      add_mem' := fun h h' => by
        rw [Set.mem_ofPred_eq, ← transvection_mul_transvection_same _ _ hij]; exact WordWith.mul h h'
      neg_mem' := fun h => by
        rw [Set.mem_ofPred_eq, ← letter_inv hij]
        exact WordWith.inv' h fun a h => by rw [FineEntry, map_neg]; exact ⟨dvd_neg.2 h.1, h.2.neg⟩ }
  have head (K) : ∃ s ∈ H, 𝒮.lim s = truncate K (𝒮.lim a) := by
    induction K with
    | zero => exact ⟨0, zero_mem _, by simp [truncate]⟩
    | succ K ih =>
      obtain ⟨s, hs, e⟩ := ih
      rw [truncate_succ]
      by_cases low : K < l
      · exact ⟨s, hs, by simp [e, X_pow_dvd_iff.1 ha K low]⟩
      obtain ⟨t, ht⟩ := 𝒮.exists_lift (normLE_X_pow K).mem
      have monomial : t ∈ H := WordWith.letter hij (by
        rw [FineEntry, ht]; exact ⟨pow_dvd_pow _ (by omega), (normLE_X_pow K).mono (r_pow_anti (by omega))⟩)
      exact ⟨s + coeff K (𝒮.lim a) • t, add_mem hs (zsmul_mem monomial _), by simp [e, ht]⟩
  obtain ⟨K, late, small⟩ := ((eventually_ge_atTop l).and (a.lim_mem.choose_spec.tail (r_pow_pos l))).exists
  obtain ⟨s, hs, e⟩ := head K
  have tail : a - s ∈ H := WordWith.letter hij (by
    rw [FineEntry, map_sub, e]; exact ⟨(pow_dvd_pow _ late).trans (dvd_sub_truncate _ _), small⟩)
  have sum := add_mem tail hs
  rwa [sub_add_cancel] at sum

theorem cut_word (h : WordWith (· ∈ tIdeal l) P) : WordWith (FineEntry l) P := by
  induction h with
  | one => exact .one
  | step hij ha _ ih => exact (cut_letter hij (mem_tIdeal.1 ha)).mul ih

theorem longWord_dilate (h : WordWith (FineEntry l) P) (θ : ℝ) : LongWord l ((P.map 𝒮.lim).map (dilate θ)) :=
  h.map ((dilate θ).comp 𝒮.lim) fun _ ha => dvd_dilate ha.1 θ

theorem exists_value_on_limits (hφ : WordHom φ) (kills : ∀ P, WeightLE P ε → Closed P → φ P = 1) :
    ∃ value : SeriesMatrix ι → G, ∀ P, WeightLE P (ε / 2) → value (P.map 𝒮.lim) = φ P := by
  have choice (A : SeriesMatrix ι) : ∃ g, ∀ P, WeightLE P (ε / 2) → P.map 𝒮.lim = A → g = φ P := by
    by_cases hA : LimitOfWeight A (ε / 2)
    · obtain ⟨Q, hQ, rfl⟩ := hA
      refine ⟨φ Q, fun P hP same => inv_mul_eq_one.1 ?_⟩
      rw [← hφ.inv hQ.word, ← hφ.mul hQ.word.inv hP.word]
      refine kills _ ((hQ.inv.mul hP).mono (by linarith)) ⟨hQ.word.inv.mul hP.word, ?_⟩
      rw [Matrix.map_mul, same, ← Matrix.map_mul, hQ.word.inv_mul, map_one_matrix]
    · exact ⟨1, fun P hP e => absurd ⟨P, hP, e⟩ hA⟩
  choose value spec using choice
  exact ⟨value, fun P hP => spec _ P hP rfl⟩

structure Labelling (φ : Matrix ι ι 𝒮 → G) (m l : ℕ) (label : RealMatrix ι → RealMatrix ι → G) : Prop where
  lt : m < l
  triangle : ∀ {A B C}, LongWord l A → LongWord l B → LongWord l C → Close m A B → Close m B C →
    label A B * label B C = label A C
  letter : ∀ {i j a} {A : SeriesMatrix ι}, i ≠ j → FineEntry l a → IsUnit A.det →
    label ((transvection i j (𝒮.lim a) * A).map (dilate 1)) (A.map (dilate 1)) = φ (transvection i j a)

theorem exists_labelling (o : ι) (hε : 0 < ε) : ∃ m l, ∀ {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G}, WordHom φ →
    (∀ P, WeightLE P ε → Closed P → φ P = 1) → ∃ label, Labelling φ m l label := by
  obtain ⟨m, l₀, round, lt, rule⟩ := exists_roundingRule o (η := ε / 4) (by linarith)
  obtain ⟨l, le, small⟩ := ((eventually_ge_atTop l₀).and (r_pow_small (half_pos hε))).exists
  have long {A : RealMatrix ι} (h : LongWord l A) : LongWord l₀ A := h.mono fun _ => (pow_dvd_pow _ le).trans
  refine ⟨m, l, fun {G} _ φ hφ kills => ?_⟩
  obtain ⟨value, spec⟩ := exists_value_on_limits hφ kills
  refine ⟨fun A B => value (round A * (round B)⁻¹), by omega, fun hA hB hC AB BC => ?_, fun hij ha unit => ?_⟩
  · obtain ⟨P, hP, first⟩ := rule.small (long hA) (long hB) AB
    obtain ⟨Q, hQ, second⟩ := rule.small (long hB) (long hC) BC
    rw [← first, ← second, spec P (hP.mono (by linarith)), spec Q (hQ.mono (by linarith)), ← hφ.mul hP.word hQ.word,
      ← spec _ ((hP.mul hQ).mono (by linarith)), Matrix.map_mul, first, second, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ (rule.unit (long hB))]
  · rw [rule.integer, rule.integer, mul_nonsing_inv_cancel_right _ _ unit, ← letter_map,
      spec _ (.letter hij (ha.2.mono small.le))]
variable {label : RealMatrix ι → RealMatrix ι → G} {A : SeriesMatrix ι} {row : ℝ → G}

structure RowProducts (label : RealMatrix ι → RealMatrix ι → G) (A : SeriesMatrix ι) (row : ℝ → G) : Prop where
  bottom : row 0 = 1
  next : ∀ θ ∈ Set.Icc 0 1, ∀ᶠ θ' in 𝓝[Set.Icc 0 1] θ, row θ' = label (A.map (dilate θ')) (A.map (dilate θ)) * row θ
namespace Labelling
variable (h : Labelling φ m l label)
include h

theorem self {A : RealMatrix ι} (hA : LongWord l A) : label A A = 1 :=
  mul_eq_left.1 (h.triangle hA hA hA (.refl m A) (.refl m A))

theorem add_column (rows : RowProducts label A row) (hA : Word 𝒪 A) (long : ∀ θ, LongWord l (A.map (dilate θ)))
    (hij : i ≠ j) (ha : FineEntry l a) : RowProducts label (transvection i j (𝒮.lim a) * A)
      fun θ => label ((transvection i j (𝒮.lim a) * A).map (dilate θ)) (A.map (dilate θ)) * row θ where
  bottom := by
    simp only [Matrix.map_mul, letter_map, dilate_zero (const_of_dvd ha.1 (Nat.zero_lt_of_lt h.lt)), transvection_zero,
      one_mul, h.self (long 0), rows.bottom]
  next θ hθ := by
    have long' (θ) : LongWord l ((transvection i j (𝒮.lim a) * A).map (dilate θ)) := by
      rw [Matrix.map_mul, letter_map]; exact (long θ).step hij (dvd_dilate ha.1 θ)
    have small : NormLE (𝒮.lim a) (r ^ m) := ha.2.mono (r_pow_anti h.lt.le)
    filter_upwards [rows.next θ hθ, close_dilate hA hθ m, close_dilate (hA.step hij a.lim_mem) hθ m,
      self_mem_nhdsWithin] with θ' before left right hθ'
    rw [before, ← mul_assoc, ← mul_assoc, h.triangle (long' θ') (long θ') (long θ) (close_letter i j A small hθ') left,
      h.triangle (long' θ') (long' θ) (long θ) right (close_letter i j A small hθ)]

theorem exists_rows (hφ : WordHom φ) (hP : WordWith (FineEntry l) P) :
    ∃ row, RowProducts label (P.map 𝒮.lim) row ∧ row 1 = φ P := by
  induction hP with
  | one =>
    refine ⟨fun _ => 1, ⟨rfl, fun θ _ => .of_forall fun θ' => ?_⟩, hφ.one.symm⟩
    simp only [map_one_matrix, h.self .one, mul_one]
  | step hij ha hP ih =>
    obtain ⟨row, rows, top⟩ := ih
    have word : Word 𝒪 _ := hP.map 𝒮.lim fun a _ => a.lim_mem
    rw [Matrix.map_mul, letter_map]
    refine ⟨_, h.add_column rows word (longWord_dilate hP) hij ha, ?_⟩
    rw [h.letter hij ha word.unit, top, hφ.mul (inEL_letter hij) (inEL_of hP)]
end Labelling
end
end SC16.Rounding

-- Words
namespace SC16
open PowerSeries Matrix Finset Filter WordGroups
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι 𝒮}
abbrev NullWord (P : Matrix ι ι 𝒮) : Prop := WordWith (𝒮.lim · = 0) P

theorem null_lim (h : NullWord P) : P.map 𝒮.lim = 1 := by
  induction h with
  | one => exact map_one_matrix _
  | step _ ha _ ih => rw [Matrix.map_mul, letter_map, ha, ih, transvection_zero, mul_one]

theorem null_words_normal [ThreeIndices ι] : NormalWordGroup (NullWord (ι := ι)) where
  word := inEL_of
  one := .one
  mul := WordWith.mul
  inv h := h.inv' fun a ha => by rw [map_neg, ha, neg_zero]
  conj hP hQ := by
    induction hQ with
    | one => rw [mul_one, hP.mul_inv]; exact .one
    | step hij ha _ ih =>
      obtain ⟨x, y, hx, hy, rfl⟩ := null_is_product ha
      rw [conj_mul hP]
      exact ((suslin hP.mul_inv hij (RingHom.mem_ker.2 hx) (RingHom.mem_ker.2 hy)).mono
        fun _ => RingHom.mem_ker.1).mul ih

theorem null_weight {w : ℝ} (h : NullWord P) (hw : 0 ≤ w) : WeightLE P w := by
  induction h with
  | one => exact .one hw
  | step hij ha _ ih => exact ih.step hij (by rw [ha]; exact normLE_zero le_rfl) (zero_add w).le
section
variable [ThreeIndices ι] {K : Matrix ι ι 𝒮 → Prop} {i j i₀ j₀ : ι} {k : ℕ} {a b : 𝒮}

theorem closed_mem_first_level (hK : NormalWordGroup K) (hP : Closed P) : JoinEL K (tIdeal 1) P := by
  obtain ⟨G, _, φ, hφ, ker⟩ := (hK.joinEL (tIdeal 1)).exists_quotient
  let const : Series →+* 𝒮 := (Int.castRingHom 𝒮).comp constantCoeff
  have kills : Kills φ (· ∈ tIdeal 1) := fun i j a hij ha => (ker (inEL_letter hij)).2 (.letter hij ha)
  have same : φ P = φ ((P.map 𝒮.lim).map const) :=
    hφ.map_congr kills (RingHom.id 𝒮) (const.comp 𝒮.lim) sub_const_mem_tIdeal hP.word
  rw [← ker hP.word, same, hP.lim, map_one_matrix, hφ.one]

theorem opposite_letters_commute {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G} (hφ : WordHom φ)
    (kills : Kills φ (𝒮.mod (k + 1) · = 0)) (ne : i₀ ≠ j₀) (turn : φ (rotation i₀ j₀ (k + 1)) = 1)
    (hij : i ≠ j) (ha : a ∈ tIdeal 1) (hb : b ∈ tIdeal k) : Commute (φ (transvection i j a)) (φ (transvection j i b)) := by
  have one_pair := commutatorElement_eq_one_iff_commute.1 ((rotation_eq_symbol hφ kills ne).symm.trans turn)
  obtain ⟨x, hx⟩ := 𝒮.exists_cofactor (mem_tIdeal.1 ha)
  obtain ⟨y, hy⟩ := 𝒮.exists_cofactor (mem_tIdeal.1 hb)
  rw [hφ.congr (a := a) (b := 𝒮.t * x) kills hij (𝒮.mod_eq_zero.2 (by simp [hx])),
    hφ.congr (a := b) (b := 𝒮.t ^ k * y) kills hij.symm (𝒮.mod_eq_zero.2 (by simp [hy]))]
  refine hφ.commute_multiples kills ?_ (fun c => ⟨constantCoeff (𝒮.lim c), ?_⟩) ne one_pair hij
  · exact 𝒮.mod_mul_eq_zero (by simpa using t_pow_mem_tIdeal 1) (t_pow_mem_tIdeal k)
  · rw [← sub_mul]; exact 𝒮.mod_mul_eq_zero (sub_const_mem_tIdeal c) (t_pow_mem_tIdeal k)

theorem level_with_trivial_rotation (hK : NormalWordGroup K) (closed : ∀ {P}, K P → Closed P) (hk : 1 ≤ k) (ne : i ≠ j)
    (rotates : K (rotation i j (k + 1))) (deep : JoinEL K (tIdeal k) P) (hP : Closed P) :
    JoinEL K (tIdeal (k + 1)) P := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨G, _, φ, hφ, ker⟩ := (hK.joinEL (tIdeal (k + 1))).exists_quotient
  have killsK (P) (h : K P) : InEL P ∧ φ P = 1 := ⟨hK.word h, (ker (hK.word h)).2 (.base h)⟩
  have kills : Kills φ (𝒮.mod (k + 1) · = 0) := fun i j a hij ha =>
    (ker (inEL_letter hij)).2 (.letter hij (mem_tIdeal.2 (𝒮.mod_eq_zero.1 ha)))
  have layer : Layer φ (𝒮.mod (k + 1)) (tIdeal 1) (tIdeal k) :=
    { toWordHom := hφ
      kills := kills
      ker := fun P hP h =>
        ((ker hP).1 h).map_eq (fun P h => (closed h).map_mod _) fun a ha => 𝒮.mod_eq_zero.2 (mem_tIdeal.1 ha)
      le := fun h => mem_tIdeal.2 ((pow_dvd_pow X hk).trans (mem_tIdeal.1 h))
      mul_vanishes := 𝒮.mod_mul_eq_zero
      exists_int := fun c => ⟨_, sub_const_mem_tIdeal c⟩
      opposite := opposite_letters_commute hφ kills ne (killsK _ rotates).2 }
  exact (ker hP.word).1 (layer.eq_one_of_congruent killsK deep (hP.map_mod _))
end
open Rounding Topology in

theorem loops_can_be_filled [Nonempty ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ∀ {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G}, WordHom φ → (∀ P, WeightLE P ε → Closed P → φ P = 1) →
      ∀ {P}, WordWith (· ∈ tIdeal l) P → Closed P → φ P = 1 := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨m, l, labelled⟩ := exists_labelling o hε
  refine ⟨l, fun hφ kills P long closed => ?_⟩
  obtain ⟨label, labelling⟩ := labelled hφ kills
  obtain ⟨row, rows, top⟩ := labelling.exists_rows hφ (cut_word long)
  have constant (θ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ∀ᶠ θ' in 𝓝[Set.Icc 0 1] θ, row θ' = row θ := by
    simpa only [closed.lim, map_one_matrix, labelling.self .one, one_mul] using rows.next θ hθ
  rw [← top, ← rows.bottom]
  exact isPreconnected_Icc.induction₂ (fun θ θ' => row θ' = row θ) constant (by grind) (by grind) (by simp) (by simp)
end SC16

-- ClosedWords/Openness
namespace SC16.WordGroups
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {ι α : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι 𝒮} {l : Filter α}
  {f g : α → SeriesMatrix ι} {U V W : SeriesMatrix ι} {c w : ℝ}

structure ConvergesWithInverse (l : Filter α) (f : α → SeriesMatrix ι) (U : SeriesMatrix ι) : Prop where
  val : ∀ i j, Converges l (fun n => f n i j) (U i j)
  inv : ∀ i j, Converges l (fun n => (f n)⁻¹ i j) (U⁻¹ i j)

theorem ConvergesWithInverse.mul (h : ConvergesWithInverse l f U) (h' : ConvergesWithInverse l g V) :
    ConvergesWithInverse l (fun n => f n * g n) (U * V) := by
  constructor <;> intro i j <;> simp only [Matrix.mul_inv_rev, Matrix.mul_apply]
  · exact converges_sum fun k _ => (h.val i k).mul (h'.val k j)
  · exact converges_sum fun k _ => (h'.inv i k).mul (h.inv k j)

theorem convergesWithInverse_frame (h : Frame W) : ConvergesWithInverse l (fun _ => W) W :=
  ⟨fun i j => converges_const (h.mem i j), fun i j => converges_const (h.inv i j)⟩

theorem convergesWithInverse_word (h : InEL P) : ConvergesWithInverse atTop (fun n => P.map (𝒮.term n)) (P.map 𝒮.lim) :=
  ⟨fun i j => (P i j).conv, fun i j => by simp only [← map_inv_word _ h]; exact (P⁻¹ i j).conv⟩

theorem ConvergesWithInverse.nearlyNonneg (h : ConvergesWithInverse l f U) {B η : ℝ} {ω : ι → ℝ}
    (hU : NearlyNonneg B ω U) (hω : ∀ i, 0 ≤ ω i) (hη : 0 < η) :
    ∀ᶠ n in l, NearlyNonneg (B + η) (fun i => ω i + η) (f n) := by
  have all {p : ι → ι → α → Prop} (h : ∀ i j, ∀ᶠ n in l, p i j n) : ∀ᶠ n in l, ∀ i j, p i j n :=
    eventually_all.2 fun i => eventually_all.2 (h i)
  filter_upwards [all fun i j => (h.val i j).dvd 1,
    all fun i j => (h.inv i j).normLE (hU.inv i j) (lt_add_of_pos_right B hη),
    all fun i j => (h.val i j).near _ (mul_pos hη hη)] with n const inverse near
  refine ⟨hU.acyclic.congr fun i j => ?_, inverse, fun i j => ?_⟩
  · rw [← sub_eq_zero, ← map_sub]; exact const_of_dvd (const i j) le_rfl
  · have wrong := (near i j).positivePart.add (hU.positivePart i j)
    rw [Matrix.sub_apply, sub_add_sub_cancel] at wrong
    exact wrong.mono (by nlinarith [mul_nonneg (hω i) hη.le, mul_nonneg (hω j) hη.le])

theorem ConvergesWithInverse.safe (h : ConvergesWithInverse l f U) (h' : ConvergesWithInverse l g V) {x : α → Series}
    {z : Series} (hx : Converges l x z) (hs : Safe c U V z) : ∀ᶠ n in l, Safe c (f n) (g n) (x n) := by
  obtain ⟨B, ω, hB, hω, hc, letter, before, after⟩ := hs
  obtain ⟨η, hη, hc⟩ := safe_room hc
  filter_upwards [hx.normLE letter (lt_add_of_pos_right B hη), h.nearlyNonneg before hω hη, h'.nearlyNonneg after hω hη]
    with n letter before after
  exact ⟨B + η, _, by linarith, fun i => add_nonneg (hω i) hη.le, hc, letter, before, after⟩

theorem convergesWithInverse_light : ConvergesWithInverse light (fun P : Matrix ι ι 𝒮 => P.map 𝒮.lim) 1 := by
  have small : ∀ ε : ℝ, 0 < ε → ∃ w, 0 < w ∧ 2 * w ≤ 1 ∧ 2 * w ≤ ε := fun ε hε =>
    ⟨min 1 ε / 2, half_pos (lt_min one_pos hε), by linarith [min_le_left 1 ε], by linarith [min_le_right 1 ε]⟩
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact ⟨MatrixIn.one i j, fun ε hε =>
      (small ε hε).imp fun w ⟨pos, half, le⟩ => ⟨pos, fun P hP => (hP.near half i j).1.mono le⟩⟩
  · rw [inv_one]
    exact ⟨MatrixIn.one i j, fun ε hε =>
      (small ε hε).imp fun w ⟨pos, half, le⟩ => ⟨pos, fun P hP => (hP.near half i j).2.mono le⟩⟩

theorem small_words_safe (hW : Frame W) (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ ∀ (P Q : Matrix ι ι 𝒮) (z : Series),
    WeightLE P ε → WeightLE Q ε → NormLE z ε → Safe c (P.map 𝒮.lim * W) (Q.map 𝒮.lim * W) z := by
  obtain ⟨B, ω, hB, hω, hc, -, frame, -⟩ := hW.safe hW (zero_mem _) hc
  obtain ⟨η, hη, hc⟩ := safe_room hc
  obtain ⟨ε, hε, near⟩ :=
    (convergesWithInverse_light.mul (convergesWithInverse_frame hW)).nearlyNonneg (B := B) (by rwa [one_mul]) hω hη
  refine ⟨min ε 1, lt_min hε one_pos, fun P Q z hP hQ hz => ?_⟩
  exact ⟨B + η, _, by linarith, fun i => add_nonneg (hω i) hη.le, hc, hz.mono (by linarith [min_le_right ε 1]),
    near P (hP.mono (min_le_left _ _)), near Q (hQ.mono (min_le_left _ _))⟩
end
end SC16.WordGroups

-- ClosedWords/Preserving
namespace SC16
open PowerSeries Matrix Finset Filter WordGroups
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι 𝒮} {U U' U'' W : SeriesMatrix ι} {c : ℝ}
  {Y : SeriesMatrix ι → SeriesMatrix ι → Prop} {i j : ι} {a : 𝒮}

def OnTerms (Y : SeriesMatrix ι → SeriesMatrix ι → Prop) (P Q : Matrix ι ι 𝒮) : Prop :=
  ∀ᶠ n in atTop, Y (P.map (𝒮.term n)) (Q.map (𝒮.term n))

theorem word_term (h : InEL P) (n : ℕ) : Word polys (P.map (𝒮.term n)) := h.map _ fun a _ => a.term_mem n

structure Preserves (Y : SeriesMatrix ι → SeriesMatrix ι → Prop) (W U U' : SeriesMatrix ι)
    (P : Matrix ι ι 𝒮) : Prop where
  word : InEL P
  eq : P.map 𝒮.lim * U = U'
  keep : ∀ g : Matrix ι ι 𝒮, InEL g → g.map 𝒮.lim * W = U → (OnTerms Y (P * g) 1 ↔ OnTerms Y g 1)

theorem Preserves.one : Preserves Y W U U 1 := ⟨.one, by rw [map_one_matrix, one_mul], fun _ _ _ => by rw [one_mul]⟩

theorem Preserves.mul (h : Preserves Y W U' U'' P) (h' : Preserves Y W U U' Q) : Preserves Y W U U'' (P * Q) :=
  ⟨h.word.mul h'.word, by rw [Matrix.map_mul, mul_assoc, h'.eq, h.eq], fun g hg e => by
    rw [mul_assoc, h.keep _ (h'.word.mul hg) (by rw [Matrix.map_mul, mul_assoc, e, h'.eq]), h'.keep g hg e]⟩

theorem Preserves.inv (h : Preserves Y W U U' P) : Preserves Y W U' U P⁻¹ := by
  have back : P⁻¹.map 𝒮.lim * U' = U := by
    rw [← h.eq, ← mul_assoc, ← Matrix.map_mul, h.word.inv_mul, map_one_matrix, one_mul]
  refine ⟨h.word.inv, back, fun g hg e => ?_⟩
  rw [← h.keep _ (h.word.inv.mul hg) (by rw [Matrix.map_mul, mul_assoc, e, back]), ← mul_assoc, h.word.mul_inv, one_mul]
variable (hY : KeptBySafeSteps c W Y) (hW : Frame W)
include hY hW

theorem safe_letter_preserves (hs : SafeStep c i j (𝒮.lim a) U U') : Preserves Y W U U' (transvection i j a) := by
  refine ⟨inEL_letter hs.ne, by rw [letter_map, hs.eq], fun g hg e => ?_⟩
  have before := (convergesWithInverse_word hg).mul (convergesWithInverse_frame hW)
  have after := (convergesWithInverse_word (inEL_letter (a := a) hs.ne)).mul before
  have terms := before.safe (c := c) after a.conv (by rw [e, letter_map, ← hs.eq]; exact hs.safe)
  refine eventually_congr (terms.mono fun n safe => ?_)
  rw [letter_map] at safe
  rw [Matrix.map_mul, letter_map, map_one_matrix]
  exact hY.row _ _ _ _ _ (word_term hg n) .one hs.ne (a.term_mem n) (by rwa [mul_one])

theorem safe_step_lifts {x : Series} (hs : SafeStep c i j x U U') :
    ∃ a, 𝒮.lim a = x ∧ Preserves Y W U U' (transvection i j a) := by
  obtain ⟨a, rfl⟩ := 𝒮.exists_lift hs.mem
  exact ⟨a, rfl, safe_letter_preserves hY hW hs⟩

theorem safe_walk_lifts (h : SafeWalk c U U') : ∃ P, Preserves Y W U U' P := by
  induction h with
  | refl => exact ⟨1, .one⟩
  | tail _ hs ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨i, j, z, hs⟩ := hs
    obtain ⟨a, -, ha⟩ := safe_step_lifts hY hW hs
    exact ⟨_, ha.mul hP⟩
end
end SC16

-- ClosedWords
namespace SC16
open PowerSeries Matrix Finset Filter WordGroups
open Function (update)
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι 𝒮} {i j : ι} {d : ℕ}

structure ContainsSmallLoops (K : Matrix ι ι 𝒮 → Prop) : Prop extends WordGroup K where
  closed : ∀ {P}, K P → Closed P
  small : ∀ᶠ P in light, Closed P → K P

def Rotates (K : Matrix ι ι 𝒮 → Prop) (d : ℕ) : Prop := ∃ i j, i ≠ j ∧ K (rotation i j d)
namespace ContainsSmallLoops
variable {K : Matrix ι ι 𝒮 → Prop} (hK : ContainsSmallLoops K)
include hK

theorem null (h : NullWord P) : K P :=
  let ⟨_, hε, small⟩ := hK.small; small P (null_weight h hε.le) ⟨inEL_of h, null_lim h⟩
variable [ThreeIndices ι]

theorem normal : NormalWordGroup K := ⟨hK.toWordGroup, fun {P Q} hP hQ => by
  obtain ⟨G, _, φ, hφ, ker⟩ := (null_words_normal (ι := ι)).exists_quotient
  have word := hK.word hQ
  have kills : Kills φ (𝒮.lim · = 0) := fun i j a hij ha => (ker (inEL_letter hij)).2 (.letter hij ha)
  have central : Commute (φ Q) (φ P) := hφ.central 𝒮.lim kills word (hK.closed hQ).lim hP
  have commutator : NullWord (P * Q * P⁻¹ * Q⁻¹) := (ker (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done)))).1 (by
    rw [hφ.mul (by (focus ((repeat' with_reducible first | assumption | apply WordWith.one | apply WordWith.mul | apply WordWith.inv | apply inEL_letter | exact Ne.symm ‹_› | exact inEL_of ‹_›); done))) word.inv, hφ.conj hP word, hφ.inv word, ← central.eq]; simp)
  simpa only [nonsing_inv_mul_cancel_right _ _ word.unit] using hK.mul (hK.null commutator) hQ⟩

theorem remove_conjugations {G : Type} [Group G] {φ : Matrix ι ι 𝒮 → G} (hφ : WordHom φ) (kills : ∀ {P}, K P → φ P = 1)
    {k l : ℕ} (half : l + l ≤ k) (deep : JoinEL K (tIdeal k) P) : ∃ L, WordWith (· ∈ tIdeal l) L ∧ φ P = φ L := by
  have words := hK.normal.joinEL (tIdeal k)
  induction deep with
  | base h => exact ⟨1, .one, by rw [hφ.one, kills h]⟩
  | mul hP hQ ih ih' =>
    obtain ⟨L, hL, e⟩ := ih
    obtain ⟨L', hL', e'⟩ := ih'
    exact ⟨_, hL.mul hL', by rw [hφ.mul (words.word hP) (words.word hQ), e, e', hφ.mul (inEL_of hL) (inEL_of hL')]⟩
  | @conj P i j a hP hij ha =>
    obtain ⟨x, hx⟩ := 𝒮.exists_cofactor ((pow_dvd_pow X half).trans (mem_tIdeal.1 ha))
    have same : φ (transvection i j a) = φ (transvection i j (𝒮.t ^ l * (x * 𝒮.t ^ l))) :=
      hφ.congr (p := (𝒮.lim · = 0)) (fun i j a hij ha => kills (hK.null (.letter hij ha))) hij
        (by simp only [map_sub, map_mul, map_pow, hx, 𝒮.lim_t]; ring)
    refine ⟨_, suslin hP.mul_inv hij (t_pow_mem_tIdeal l) (Ideal.mul_mem_left _ x (t_pow_mem_tIdeal l)), ?_⟩
    rw [hφ.conj hP (inEL_letter hij), hφ.conj hP (inEL_letter hij), same]
variable [Nonempty ι]

theorem high_level : ∀ᶠ k in atTop, ∀ P, JoinEL K (tIdeal k) P → Closed P → K P := by
  obtain ⟨ε, hε, small⟩ := hK.small
  obtain ⟨l, filled⟩ := loops_can_be_filled (ι := ι) hε
  refine eventually_atTop.2 ⟨l + l, fun k hk P deep hP => ?_⟩
  obtain ⟨G, _, φ, hφ, ker⟩ := hK.normal.exists_quotient
  obtain ⟨L, long, same⟩ := hK.remove_conjugations hφ (fun h => (ker (hK.word h)).2 h) hk deep
  have limits : P.map 𝒮.lim = L.map 𝒮.lim :=
    hφ.map_eq (fun P hP h => (hK.closed ((ker hP).1 h)).lim) hP.word (inEL_of long) same
  rw [← ker hP.word, same]
  exact filled hφ (fun P light closed => (ker closed.word).2 (small P light closed)) long
    ⟨inEL_of long, limits.symm.trans hP.lim⟩

theorem level {k : ℕ} (hk : 1 ≤ k) (rotates : ∀ d, k < d → Rotates K d) (deep : JoinEL K (tIdeal k) P)
    (hP : Closed P) : K P := by
  have deeper : ∀ n, k ≤ n → JoinEL K (tIdeal n) P := Nat.le_induction deep fun n hn ih =>
    let ⟨_, _, hij, h⟩ := rotates (n + 1) (by omega)
    level_with_trivial_rotation hK.normal hK.closed (by omega) hij h ih hP
  obtain ⟨n, hn, high⟩ := ((eventually_ge_atTop k).and hK.high_level).exists
  exact high P (deeper n hn) hP

theorem all_closed (rotates : ∀ d, 2 ≤ d → Rotates K d) (hP : Closed P) : K P :=
  hK.level le_rfl rotates (closed_mem_first_level hK.normal hP) hP

theorem full_turn (hij : i ≠ j) (hd : 1 ≤ d) (rotates : ∀ n, d < n → Rotates K n) : K (rotation i j d ^ d) := by
  have closed := closed_rotation hij hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨G, _, φ, hφ, ker⟩ := (hK.normal.joinEL (tIdeal (k + 1))).exists_quotient
  have kills : Kills φ (𝒮.mod (k + 1) · = 0) := fun i j a hij ha =>
    (ker (inEL_letter hij)).2 (.letter hij (mem_tIdeal.2 (𝒮.mod_eq_zero.1 ha)))
  refine hK.level hd rotates ((ker (closed.pow _).word).1 ?_) (closed.pow _)
  rw [hφ.pow closed.word, rotation_eq_symbol hφ kills hij]
  exact hφ.symbol_pow kills hij (𝒮.mod_eq_zero.2 (by simp))
end ContainsSmallLoops

theorem Frame.closed_of_fixes {W : SeriesMatrix ι} (hW : Frame W) (hP : InEL P) (fixes : P.map 𝒮.lim * W = W) :
    Closed P :=
  ⟨hP, by rw [← mul_nonsing_inv_cancel_right W (P.map 𝒮.lim) hW.acyclic.unit, fixes, hW.acyclic.mul_inv]⟩
open Walks
variable {W U : SeriesMatrix ι} {c : ℝ} {Y : SeriesMatrix ι → SeriesMatrix ι → Prop} {x : ι → Series}
  (hY : KeptBySafeSteps c W Y) (hW : Frame W) (hc : 0 < c)
include hY hW hc

theorem small_loops_preserve : ContainsSmallLoops (Preserves Y W W W) where
  word := Preserves.word
  one := .one
  mul := Preserves.mul
  inv := Preserves.inv
  closed h := hW.closed_of_fixes h.word h.eq
  small := by
    obtain ⟨ε, hε, safe⟩ := small_words_safe hW hc
    have light (P : Matrix ι ι 𝒮) (w) (h : WeightLE P w) (hw : w ≤ ε) : Preserves Y W W (P.map 𝒮.lim * W) P := by
      induction h with
      | one _ => rw [map_one_matrix, one_mul]; exact .one
      | @step i j a P u v w hij ha hP sum ih =>
        have before : v ≤ ε := by linarith [ha.nonneg]
        have letter : u ≤ ε := by linarith [hP.nonneg]
        refine (safe_letter_preserves hY hW ⟨hij, by rw [Matrix.map_mul, letter_map, mul_assoc], ?_⟩).mul (ih before)
        exact safe _ _ _ (hP.mono before) (hP.step hij ha (sum.trans hw)) (ha.mono letter)
    exact ⟨ε, hε, fun P h closed => by simpa only [closed.lim, one_mul] using light P ε h le_rfl⟩

theorem transfer_preserves {a b : 𝒮} {p n : ℕ} (ha : 𝒮.lim a = X ^ p) (hb : 𝒮.lim b = X ^ n) (hn : 1 ≤ n)
    (hd : p + n = d) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hi : x i = X ^ d) (hj : x j = 0) :
    Preserves Y W (diagonalGraph x) (diagonalGraph (x ∘ Equiv.swap i j)) (transfer i j a b (𝒮.star d)) := by
  obtain ⟨_, _, _, step₁, step₂, step₃, step₄⟩ := five_matrices hc hx hij hj (X_pow_nonneg p) (pos_X_pow hn) pos_zero
    (pow_mem X_mem_𝒪 p) (pow_mem X_mem_𝒪 n) (by rw [hi, zero_add, ← pow_add, hd])
  have swapped : update (update x i 0) j (X ^ d) = x ∘ Equiv.swap i j := funext fun k => by
    simp only [Function.update_apply, Function.comp, Equiv.swap_apply_def]; grind
  simp only [remainder, hi, sub_zero, geomSeries_zero, mul_one, swapped] at step₁ step₃ step₄
  rw [← 𝒮.lim_star (d := d) (by omega)] at step₁ step₄
  simp only [← ha, ← hb, ← map_mul, ← map_neg] at step₁ step₂ step₃ step₄
  exact (((safe_letter_preserves hY hW step₄).mul (safe_letter_preserves hY hW step₃)).mul
    (safe_letter_preserves hY hW step₂)).mul (safe_letter_preserves hY hW step₁)

theorem carry_preserves (hd : 1 ≤ d) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hi : x i = X ^ d) (hj : x j = 0) :
    Preserves Y W (diagonalGraph x) (diagonalGraph (x ∘ Equiv.swap i j)) (carry i j d) :=
  transfer_preserves hY hW hc (p := 0) (by simp) (by simp) hd (zero_add d) hx hij hi hj
variable [ThreeIndices ι]

theorem preserves_of_walk (walk : SafeWalk c W U) (h : Preserves Y W U U P) : Preserves Y W W W P := by
  obtain ⟨T, hT⟩ := safe_walk_lifts hY hW walk
  have := (small_loops_preserve hY hW hc).normal.conj hT.word (hT.inv.mul (h.mul hT))
  rwa [mul_nonsing_inv_cancel_left _ _ hT.word.unit, mul_nonsing_inv_cancel_right _ _ hT.word.unit] at this

theorem rotation_preserves (hd : 2 ≤ d) (h : HasOrbit c W d) : Rotates (Preserves Y W W W) d := by
  obtain ⟨x, i, j, walk, hx, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, preserves_of_walk hY hW hc walk ((carry_preserves hY hW hc (by omega) hx hij hi hj).inv.mul
    (transfer_preserves hY hW hc (p := 1) (n := d - 1) (by simp) (by simp) (by omega) (by omega) hx hij hi hj))⟩

theorem exchange_preserves (hd : 1 ≤ d) (h : HasTwoOrbits c W d) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ Preserves Y W W W (exchange i j l d) := by
  obtain ⟨x, i, j, l, walk, hx, hij, hil, hjl, hi, hj, hl⟩ := h
  have first := carry_preserves hY hW hc hd hx hil hi hl
  have second := carry_preserves (x := x ∘ Equiv.swap i l) hY hW hc hd (fun _ => hx _) hij.symm
    (by simp [Equiv.swap_apply_def, hij.symm, hjl, hj]) (by simpa using hl)
  have third := carry_preserves (x := (x ∘ Equiv.swap i l) ∘ Equiv.swap j i) hY hW hc hd (fun _ => hx _) hjl.symm
    (by simp [Equiv.swap_apply_def, hil.symm, hjl.symm, hi]) (by simpa using hl)
  rw [show ((x ∘ Equiv.swap i l) ∘ Equiv.swap j i) ∘ Equiv.swap l j = x from funext fun k => by
    simp only [Function.comp, Equiv.swap_apply_def]; grind] at third
  exact ⟨i, j, l, hij, hil, hjl, preserves_of_walk hY hW hc walk ((third.mul second).mul first)⟩
end
end SC16

-- Reduction/Stabilizer
namespace SC16.WordGroups
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {P Q P' Q' : Matrix ι ι 𝒮} {W : SeriesMatrix ι}
  {c : ℝ} {Y : SeriesMatrix ι → SeriesMatrix ι → Prop} {i j z : ι} {a : 𝒮}

theorem word_const {P : SeriesMatrix ι} (h : Word polys P) :
    ∃ P' : Matrix ι ι 𝒮, InEL P' ∧ P'.map 𝒮.lim = P ∧ ∀ n, P'.map (𝒮.term n) = P := by
  induction h with
  | one => exact ⟨1, .one, map_one_matrix _, fun _ => map_one_matrix _⟩
  | step hij ha _ ih =>
    obtain ⟨P', word, limit, terms⟩ := ih
    obtain ⟨a, limit', terms'⟩ := 𝒮.exists_const ha
    exact ⟨_, word.step (a := a) hij trivial, by rw [Matrix.map_mul, letter_map, limit, limit'],
      fun n => by rw [Matrix.map_mul, letter_map, terms, terms']⟩

def IsolatedVertex (W : SeriesMatrix ι) (z : ι) : Prop :=
  ∀ i, W z i = (1 : SeriesMatrix ι) z i ∧ W i z = (1 : SeriesMatrix ι) i z

structure ConstantLift (V : Matrix ι ι 𝒮) (W : SeriesMatrix ι) (z : ι) : Prop where
  lim : V.map 𝒮.lim = W
  term : ∀ n, V.map (𝒮.term n) = W
  row : ∀ i, V z i = if z = i then 1 else 0
  col : ∀ i, V i z = if i = z then 1 else 0

theorem exists_constantLift (hp : MatrixIn polys W) (hz : IsolatedVertex W z) : ∃ V, ConstantLift V W z := by
  obtain ⟨V, limit, terms⟩ : ∃ V : Matrix ι ι 𝒮, V.map 𝒮.lim = W ∧ ∀ n, V.map (𝒮.term n) = W := by
    choose V limit terms using fun i j => 𝒮.exists_const (hp i j)
    exact ⟨V, Matrix.ext limit, fun n => Matrix.ext fun i j => terms i j n⟩
  have entry (i j) (h : W i j = (1 : SeriesMatrix ι) i j) : V i j = if i = j then 1 else 0 := by
    have image (f : 𝒮 →+* Series) (e : V.map f = W) : f (V i j) = f (if i = j then 1 else 0) :=
      (congrFun₂ e i j).trans (h.trans (congrFun₂ (map_one_matrix f) i j).symm)
    exact 𝒮.ext (fun n => image _ (terms n)) (image _ limit)
  exact ⟨V, limit, terms, fun i => entry z i (hz i).1, fun i => entry i z (hz i).2⟩

structure FixingPair (Y : SeriesMatrix ι → SeriesMatrix ι → Prop) (W : SeriesMatrix ι) (P Q : Matrix ι ι 𝒮) : Prop where
  left : InEL P
  right : InEL Q
  eq : P.map 𝒮.lim * W * Q.map 𝒮.lim = W
  keep : ∀ g h : Matrix ι ι 𝒮, InEL g → InEL h → (OnTerms Y (g * P) (Q * h) ↔ OnTerms Y g h)

theorem FixingPair.one : FixingPair Y W 1 1 :=
  ⟨.one, .one, by rw [map_one_matrix, one_mul, mul_one], fun _ _ _ _ => by rw [one_mul, mul_one]⟩

theorem FixingPair.mul (h : FixingPair Y W P Q) (h' : FixingPair Y W P' Q') : FixingPair Y W (P' * P) (Q * Q') := by
  refine ⟨h'.left.mul h.left, h.right.mul h'.right, ?_, fun g k hg hk => ?_⟩
  · calc _ = P'.map 𝒮.lim * (P.map 𝒮.lim * W * Q.map 𝒮.lim) * Q'.map 𝒮.lim := by simp only [Matrix.map_mul, mul_assoc]
      _ = W := by rw [h.eq, h'.eq]
  · rw [← mul_assoc, mul_assoc Q, h.keep _ _ (hg.mul h'.left) (h'.right.mul hk), h'.keep _ _ hg hk]
section
variable (hY : KeptBySafeSteps c W Y)
include hY

theorem fixingPair_shear {V : Matrix ι ι 𝒮} (hV : ConstantLift V W z) (v w : ι → 𝒮)
    (left : ∀ i, (V *ᵥ v) i = 0 ∨ w i = 0) (right : ∀ i, v i = 0 ∨ (w ᵥ* V) i = 0) :
    FixingPair Y W (shear (V *ᵥ v) w) (shear v (-(w ᵥ* V))) := by
  have first : shear (V *ᵥ v) w = 1 + V * vecMulVec v w := by rw [mul_vecMulVec, shear]
  have second : (1 + vecMulVec v w * V) * shear v (-(w ᵥ* V)) = 1 := by
    rw [vecMulVec_mul]; exact shear_mul_neg (dot_of_disjoint right)
  have pass : shear (V *ᵥ v) w * V = V * (1 + vecMulVec v w * V) := by
    rw [first, add_mul, mul_add, one_mul, mul_one, mul_assoc]
  refine ⟨shear_word left fun _ _ => trivial,
    shear_word (fun i => (right i).imp id neg_eq_zero.2) fun _ _ => trivial,
    by rw [← hV.lim, ← Matrix.map_mul, ← Matrix.map_mul, pass, mul_assoc, second, mul_one],
    fun g h hg hh => eventually_congr (.of_forall fun n => ?_)⟩
  have polynomial (A : Matrix ι ι 𝒮) : MatrixIn polys (A.map (𝒮.term n)) := fun i j => (A i j).term_mem n
  have inverse := congrArg (·.map (𝒮.term n)) second
  simp only [first, Matrix.map_mul, Matrix.map_add _ (map_add (𝒮.term n)), map_one_matrix, hV.term] at inverse ⊢
  exact hY.fix _ _ _ _ (word_term hg n) (word_term hh n) (polynomial _) (polynomial _) (mul_eq_one_comm.1 inverse)

theorem fixingPair_column {V : Matrix ι ι 𝒮} (hV : ConstantLift V W z) (hi : i ≠ z) (a : 𝒮) :
    ∃ P₀, FixingPair Y W P₀ (transvection i z a) := by
  have row : Pi.single z (-a) ᵥ* V = -Pi.single z a := by ext k; rw [vecMul, single_dotProduct, hV.row]; (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
  have pair := fixingPair_shear hY hV (Pi.single i 1) (Pi.single z (-a))
    (fun k => by by_cases hk : k = z <;> simp [hk, hV.row, hi.symm]) fun k => by rw [row]; (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply, Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;> grind (splits := 30) (ematch := 0))
  rw [row, neg_neg, ← letter_eq_shear] at pair
  exact ⟨_, pair⟩
variable (hW : Frame W)
include hW

theorem fixingPair_row {V : Matrix ι ι 𝒮} (hV : ConstantLift V W z) (hz : IsolatedVertex W z) (hj : z ≠ j) (a : 𝒮) :
    ∃ P₀ N, NullWord N ∧ FixingPair Y W P₀ (transvection z j a * N) := by
  have no_path : W⁻¹ j z = 0 := by
    simpa [Matrix.mul_apply, fun i => (hz i).2, Matrix.one_apply, hj.symm] using congrFun₂ hW.acyclic.inv_mul j z
  have lift (k) : ∃ y : 𝒮, 𝒮.lim y = -𝒮.lim a * W⁻¹ j k ∧ (k = z → y = 0) := by
    by_cases hk : k = z
    · exact ⟨0, by simp [hk, no_path], fun _ => rfl⟩
    · exact (𝒮.exists_lift (mul_mem (neg_mem a.lim_mem) (hW.inv j k))).imp fun y h => ⟨h, fun e => absurd e hk⟩
  choose y hy zero using lift
  have corner : (y ᵥ* V) z = 0 := by simp [vecMul, dotProduct, hV.col, zero z rfl]
  have limit (k) : 𝒮.lim ((y ᵥ* V) k) = -𝒮.lim a * (1 : SeriesMatrix ι) j k := by
    rw [RingHom.map_vecMul, hV.lim, ← hW.acyclic.inv_mul]
    simp only [vecMul, dotProduct, Function.comp, hy, Matrix.mul_apply, mul_sum, mul_assoc]
  have error : NullWord (shear (Pi.single z 1) (-(y ᵥ* V) - Pi.single j a)) :=
    shear_word (fun k => by by_cases hk : k = z <;> simp [hk, corner, hj]) fun i k => by
      by_cases hk : k = j
      · simp [limit, hk]
      · simp [limit, hk, Ne.symm hk]
  have pair := fixingPair_shear hY hV (Pi.single z 1) y
    (fun k => by by_cases hk : k = z <;> simp [hk, hV.col, zero z rfl])
    fun k => by by_cases hk : k = z <;> simp [hk, corner]
  rw [← add_sub_cancel (Pi.single j a) (-(y ᵥ* V)), shear_add_right (by simp [hj]), ← letter_eq_shear] at pair
  exact ⟨_, _, error, pair⟩

theorem stabilizer [ThreeIndices ι] (hp : MatrixIn polys W) (hz : IsolatedVertex W z) (hQ : InEL Q) :
    ∃ P₀ Q₀, FixingPair Y W P₀ Q₀ ∧ NullWord (Q₀ * Q) := by
  obtain ⟨V, hV⟩ := exists_constantLift hp hz
  obtain ⟨G, _, φ, hφ, ker⟩ := (null_words_normal (ι := ι)).exists_quotient
  let Second (g : G) : Prop := ∃ P₀ Q₀, FixingPair Y W P₀ Q₀ ∧ φ Q₀ = g
  have mul {g h} : Second g → Second h → Second (g * h) := fun ⟨_, _, h, e⟩ ⟨_, _, h', e'⟩ =>
    ⟨_, _, h.mul h', by rw [hφ.mul h.right h'.right, e, e']⟩
  have column {i} (hi : i ≠ z) (a) : Second (φ (transvection i z a)) :=
    let ⟨_, pair⟩ := fixingPair_column hY hV hi a; ⟨_, _, pair, rfl⟩
  have row {j} (hj : z ≠ j) (a) : Second (φ (transvection z j a)) :=
    let ⟨_, _, null, pair⟩ := fixingPair_row hY hW hV hz hj a
    ⟨_, _, pair, by rw [hφ.mul (inEL_letter hj) (inEL_of null), (ker (inEL_of null)).2 null, mul_one]⟩
  have letter {i j} (hij : i ≠ j) (a) : Second (φ (transvection i j a)) := by
    by_cases hi : i = z
    · rw [hi] at hij ⊢; exact row hij a
    by_cases hj : z = j
    · rw [← hj]; exact column hi a
    have commutator := mul (mul (mul (column hi a) (row hj 1)) (column hi (-a))) (row hj (-1))
    rw [hφ.steinberg hi hj hij, hφ.neg hi, hφ.neg hj] at commutator
    simpa only [← mul_assoc, mul_inv_cancel_right, mul_one] using commutator
  have all {Q} (h : InEL Q) : Second (φ Q) := by
    induction h with
    | one => exact ⟨1, 1, .one, rfl⟩
    | step hij _ hQ ih => rw [hφ.mul (inEL_letter hij) hQ]; exact mul (letter hij _) ih
  obtain ⟨P₀, Q₀, pair, e⟩ := all hQ.inv
  exact ⟨P₀, Q₀, pair, (ker (pair.right.mul hQ)).1 (by rw [hφ.mul pair.right hQ, e, hφ.inv hQ, inv_mul_cancel])⟩

theorem null_words_on_right (hc : 0 < c) (hP : InEL P) (hF : Frame (P.map 𝒮.lim * W)) (hQ : NullWord Q)
    (hQ' : NullWord Q') : OnTerms Y P (Q' * Q) ↔ OnTerms Y P Q' := by
  induction hQ generalizing Q' with
  | one => rw [mul_one]
  | @step i j a Q hij ha _ ih =>
    rw [← mul_assoc, ih (hQ'.mul (.letter hij ha))]
    have before := ((convergesWithInverse_word hP).mul (convergesWithInverse_frame hW)).mul
      (convergesWithInverse_word (inEL_of hQ'))
    have after := before.mul (convergesWithInverse_word (inEL_letter (a := a) hij))
    have terms := before.safe (c := c) after a.conv
      (by rw [null_lim hQ', letter_map, ha, transvection_zero, mul_one, mul_one]; exact hF.safe hF (zero_mem _) hc)
    refine eventually_congr (terms.mono fun n safe => ?_)
    rw [letter_map] at safe
    rw [Matrix.map_mul, letter_map]
    exact hY.col _ _ _ _ _ (word_term hP n) (word_term (inEL_of hQ') n) hij (a.term_mem n) safe
end
end
end SC16.WordGroups

-- Reduction/RelatedHubs
namespace SC16
open PowerSeries Matrix Finset Filter WordGroups Signed Walks
variable {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {D E : Hub ι}
  {m m' : Matrix τ (Option ι) Series} {o : ℕ → ℕ} {q : ℕ} {c : ℝ} {f : Series}

theorem padCols_optionMap_twice {μ : Type} [Fintype μ] [DecidableEq μ] (e : ι ↪ κ) (g : κ ↪ μ)
    (m : Matrix τ ι Series) :
    padCols g.optionMap (padCols e.optionMap (offHub m)) = padCols (e.trans g).optionMap (offHub m) := by
  rw [padCols_offHub, padCols_offHub, padCols_offHub, padCols_padCols]

theorem HubRelated.enlarge (h : HubRelated D m E m') (g : ι ↪ κ) :
    HubRelated (D.pad g) (padCols g.optionMap m) (E.pad g) (padCols g.optionMap m') := by
  obtain ⟨P, Q, x, y, hP, hQ, hx, hy, e, marks⟩ := h
  refine ⟨_, _, _, _, hP.pad g, hQ.pad g, hx.padVec g, hy.padVec g, by rw [e, Hub.pad_hubMove, Hub.pad_act], ?_⟩
  have satellites : onSatellites (pad g Q) = pad g.optionMap (onSatellites Q) := by
    simp only [onSatellites, pad_bordered, padVec, mulVec_zero]
  rw [satellites, padCols_mul_pad, padCols_mul_hubCol, Hub.mat_pad]
  exact marks.pad g.optionMap

theorem HubRelated.exists_words (h : HubRelated D m E m') : ∃ P Q, Word polys P ∧ Word polys Q ∧ E.W = P * D.W * Q := by
  obtain ⟨P, Q, x, y, hP, hQ, -, -, rfl, -⟩ := h
  exact ⟨P, Q, hP, hQ, by simp only [Hub.hubMove, Hub.act]⟩

theorem Matched.same_firstReturns {E : Hub κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series} (h : Matched D m E m')
    (hD : Plain D.W) (hE : Plain E.W) : E.firstReturns = D.firstReturns := by
  obtain ⟨ν, _, _, e, e', P, Q, x, y, hP, hQ, -, -, related, -⟩ := h
  have unit : IsUnit ((D.pad e).act P Q).W.det := by
    simp only [Hub.act, Hub.pad_W, det_mul, hP.det, hQ.det, one_mul, mul_one]; exact (hD.pad e).acyclic.unit
  rw [← Hub.firstReturns_pad hE.acyclic.unit e', related, Hub.firstReturns_hubMove unit, Hub.firstReturns_act hP hQ,
    Hub.firstReturns_pad hD.acyclic.unit]
variable [Radius]

theorem MatrixIn.inv_of_words {W P Q : SeriesMatrix ι} (h : MatrixIn 𝒪 W⁻¹) (hP : Word polys P) (hQ : Word polys Q) :
    MatrixIn 𝒪 (P * W * Q)⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]; exact hQ.inv.matrixIn.to𝒪.mul (h.mul hP.inv.matrixIn.to𝒪)

theorem Matched.paths_converge {E : Hub κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series} (h : Matched D m E m')
    (hD : Plain D.W) (hE : Plain E.W) (converges : MatrixIn 𝒪 D.W⁻¹) : MatrixIn 𝒪 E.W⁻¹ := fun i j => by
  obtain ⟨ν, _, _, e, e', related⟩ := h
  obtain ⟨P, Q, hP, hQ, words⟩ := related.exists_words
  rw [Hub.pad_W, Hub.pad_W] at words
  rw [← pad_apply e' E.W⁻¹, ← pad_inv hE.acyclic.unit, words]
  exact MatrixIn.inv_of_words (by rw [pad_inv hD.acyclic.unit]; exact converges.pad e) hP hQ _ _

structure AdmissibleHub (f : Series) (D : Hub ι) (mark : Matrix τ (Option ι) Series) : Prop where
  firstReturns : D.firstReturns = f
  polynomial : D.IsPolynomial
  mark_polys : MatrixIn polys mark
  plain : Plain D.W
  converges : MatrixIn 𝒪 D.W⁻¹

theorem AdmissibleHub.frame (h : AdmissibleHub f D m) : Frame D.W :=
  ⟨h.plain.polys.to𝒪, h.plain.nonneg, h.plain.acyclic, h.converges⟩

theorem AdmissibleHub.enlarge (h : AdmissibleHub f D m) (g : ι ↪ κ) :
    AdmissibleHub f (D.pad g) (padCols g.optionMap m) where
  firstReturns := (Hub.firstReturns_pad h.plain.acyclic.unit g).trans h.firstReturns
  polynomial := h.polynomial.pad g
  mark_polys := h.mark_polys.padCols _
  plain := by rw [Hub.pad_W]; exact h.plain.pad g
  converges := by rw [Hub.pad_W, pad_inv h.plain.acyclic.unit]; exact h.converges.pad g

theorem AdmissibleHub.kept (h : AdmissibleHub f D m) (room : Room f) (target : Set (Marked τ)) :
    KeptBySafeSteps room.c D.W fun P Q => signedClass room (D.act P Q) (m * onSatellites Q) = target :=
  class_kept room h.polynomial h.firstReturns h.mark_polys target

structure OrbitsWithinReach (c : ℝ) (W : SeriesMatrix ι) (o : ℕ → ℕ) (q : ℕ) : Prop where
  one : ∀ d, 1 ≤ d → 0 < o d → HasOrbit c W d
  two : ∀ d, 1 ≤ d → d ≤ q → 2 ≤ o d → HasTwoOrbits c W d

theorem HubRelated.exists_space (h : HubRelated D m E m') (hD : AdmissibleHub f D m) (hE : Plain E.W) (hc : 0 < c)
    (holds : HoldsOrbits D.W o q) : ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (g : ι ↪ ν) (z : ν),
      ThreeIndices ν ∧ IsolatedVertex (D.pad g).W z ∧ SafeWalk c (D.pad g).W (E.pad g).W ∧
      OrbitsWithinReach c (D.pad g).W o q := by
  obtain ⟨P, Q, hP, hQ, words⟩ := h.exists_words
  have ⟨_, v, _⟩ := holds
  obtain ⟨s, three, walk, one, two⟩ := ((eventually_ge_atTop 3).and <|
    (satellites_joined hc hP hQ hD.plain (words ▸ hE) hD.converges v).and
      (orbits_are_reached hc hD.plain hD.converges holds)).exists
  simp only [Hub.pad_W, words]
  refine ⟨ι ⊕ Fin s, inferInstance, inferInstance, .inl, .inr ⟨0, by omega⟩,
    ⟨ENat.exists_ne_ne_of_three_le (by rw [ENat.card_eq_coe_fintype_card]; norm_cast; simp; omega)⟩,
    fun i => ?_, walk, one, two⟩
  exact ⟨pad_out_left .inl D.W (fun _ => Sum.inl_ne_inr) i, pad_out_right .inl D.W (fun _ => Sum.inl_ne_inr) i⟩
end SC16

-- Reduction
namespace SC16
open PowerSeries Matrix Finset Filter WordGroups Signed Walks
variable {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {o : ℕ → ℕ} {q : ℕ}

theorem close_the_words [Radius] [ThreeIndices ι] {Y : SeriesMatrix ι → SeriesMatrix ι → Prop} {W P Q : SeriesMatrix ι}
    {c : ℝ} {z : ι} (hY : KeptBySafeSteps c W Y) (hc : 0 < c) (hW : Frame W) (polynomial : MatrixIn polys W)
    (hz : IsolatedVertex W z) (hP : Word polys P) (hQ : Word polys Q) (graph : Plain (P * W * Q))
    (walk : SafeWalk c W (P * W * Q)) : ∃ U, Closed U ∧ (OnTerms Y U 1 ↔ Y P Q) := by
  have hW' : Frame (P * W * Q) := ⟨graph.polys.to𝒪, graph.nonneg, graph.acyclic, hW.inv.inv_of_words hP hQ⟩
  obtain ⟨P', wordP, limP, termsP⟩ := word_const hP
  obtain ⟨Q', wordQ, limQ, termsQ⟩ := word_const hQ
  obtain ⟨P₀, Q₀, fixing, null⟩ := stabilizer hY hW polynomial hz wordQ
  have out := wordP.mul fixing.left
  have arrives : (P' * P₀).map 𝒮.lim * W = P * W * Q := calc
    _ = (P' * P₀).map 𝒮.lim * W * (Q₀ * Q').map 𝒮.lim := by rw [null_lim null, mul_one]
    _ = P * (P₀.map 𝒮.lim * W * Q₀.map 𝒮.lim) * Q := by simp only [Matrix.map_mul, limP, limQ, mul_assoc]
    _ = _ := by rw [fixing.eq]
  obtain ⟨T, back⟩ := safe_walk_lifts hY hW walk.symm
  refine ⟨T * (P' * P₀), hW.closed_of_fixes (back.word.mul out) ?_, ?_⟩
  · rw [Matrix.map_mul, mul_assoc, arrives, back.eq]
  calc OnTerms Y (T * (P' * P₀)) 1
    _ ↔ OnTerms Y (P' * P₀) 1 := back.keep _ out arrives
    _ ↔ OnTerms Y (P' * P₀) (Q₀ * Q') := by
      rw [← null_words_on_right hY hW hc out (by rwa [arrives]) null .one, one_mul]
    _ ↔ OnTerms Y P' Q' := fixing.keep _ _ wordP wordQ
    _ ↔ Y P Q := by simp only [OnTerms, termsP, termsQ, Filter.eventually_const]

theorem HubRelated.exists_closed_word [Radius] [ThreeIndices ι] {D E : Hub ι} {m m' : Matrix τ (Option ι) Series}
    {f : Series} {z : ι} (h : HubRelated D m E m') (room : Room f) (hD : AdmissibleHub f D m) (hE : Plain E.W)
    (hz : IsolatedVertex D.W z) (walk : SafeWalk room.c D.W E.W) :
    ∃ U, Closed U ∧ ∀ᶠ n in atTop, signedClass room (D.act (U.map (𝒮.term n)) 1) m = signedClass room E m' := by
  obtain ⟨P, Q, x, y, hP, hQ, hx, hy, related, marks⟩ := h
  have words : E.W = P * D.W * Q := by simp only [related, Hub.hubMove, Hub.act]
  have arrives : signedClass room (D.act P Q) (m * onSatellites Q) = signedClass room E m' := by
    rw [← class_congr room marks, related, class_hubMove room _ _ hx hy]
  rw [words] at hE walk
  obtain ⟨U, closed, same⟩ :=
    close_the_words (hD.kept room (signedClass room E m')) room.c_pos hD.frame hD.plain.polys hz hP hQ hE walk
  exact ⟨U, closed, by simpa only [OnTerms, map_one_matrix, onSatellites_one, Matrix.mul_one] using same.2 arrives⟩

structure ClosedRoute [Radius] (ι : Type) [Fintype ι] [DecidableEq ι] (start finish : Set (Marked τ)) (o : ℕ → ℕ)
    (q : ℕ) where
  hub : Hub ι
  mark : Matrix τ (Option ι) Series
  word : Matrix ι ι 𝒮
  {f : Series}
  room : Room f
  admissible : AdmissibleHub f hub mark
  reach : OrbitsWithinReach room.c hub.W o q
  closed : Closed word
  starts : signedClass room hub mark = start
  arrives : ∀ᶠ n in atTop, signedClass room (hub.act (word.map (𝒮.term n)) 1) mark = finish

def HasClosedRoute (start finish : Set (Marked τ)) (o : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ (_ : Radius) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
    ThreeIndices ι ∧ Nonempty ι ∧ Nonempty (ClosedRoute ι start finish o q)

theorem closedRoute_of_matched {D : Hub ι} {E : Hub κ} {m : Matrix τ ι Series} {m' : Matrix τ κ Series}
    (hD : RichHub D) (hE : RichHub E) (matched : Matched D m E m') (hm : MatrixIn polys (offHub m))
    (holds : HoldsOrbits D.W o q) :
    HasClosedRoute (chainClass D.mat (offHub m)) (chainClass E.mat (offHub m')) o q := by
  obtain ⟨_, converges, large⟩ := exists_radius hD
  obtain ⟨room⟩ := exists_room hD.firstReturns_nonneg hD.firstReturns_const hD.firstReturns large
  have returnsE := matched.same_firstReturns hD.W hE.W
  have convergesE := matched.paths_converge hD.W hE.W converges
  obtain ⟨_, _, _, e, e', related⟩ := matched
  rw [← padCols_offHub, ← padCols_offHub] at related
  have admissible := AdmissibleHub.enlarge ⟨rfl, hD.isPolynomial, hm, hD.W, converges⟩ e
  have plainE : Plain (E.pad e').W := by rw [Hub.pad_W]; exact hE.W.pad e'
  obtain ⟨ν, _, _, g, z, three, isolated, walk, reach⟩ := related.exists_space (o := o) (q := q) admissible plainE
    room.c_pos (by rw [Hub.pad_W]; exact holds.pad hD.W.acyclic e)
  obtain ⟨U, closed, arrives⟩ := (related.enlarge g).exists_closed_word room (admissible.enlarge g)
    (by rw [Hub.pad_W]; exact plainE.pad g) isolated walk
  refine ⟨_, ν, _, _, three, ⟨z⟩,
    ⟨⟨_, _, U, room, admissible.enlarge g, reach, closed, ?_, arrives.mono fun n h => ?_⟩⟩⟩
  · rw [Hub.pad_pad, padCols_optionMap_twice, class_of_richHub room _ hD rfl converges]
  · rw [h, Hub.pad_pad, padCols_optionMap_twice, class_of_richHub room _ hE returnsE convergesE]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}

theorem exists_closedRoute (hA : Mixing A) (hB : Mixing B) (hR : IsPositiveEquivalence A B R) (q : ℕ) :
    HasClosedRoute (chainClass (presentationOf A) 1) (chainClass (presentationOf B) (toSeries R)) (orbits A) q := by
  obtain ⟨_, _, _, _, _, _, D, E, m, m', hD, hE, chainA, chainB, matched, holds⟩ := matched_hubs hA hB hR q
  rw [chainA.class_eq, chainB.class_eq]
  exact closedRoute_of_matched hD hE matched (chainA.matrixIn.1 .one) holds
namespace ClosedRoute
variable [Radius] {start finish : Set (Marked τ)} (ρ : ClosedRoute ι start finish o q) {d : ℕ}

def Harmless : Matrix ι ι 𝒮 → Prop :=
  Preserves (fun P Q => signedClass ρ.room (ρ.hub.act P Q) (ρ.mark * onSatellites Q) = finish) ρ.hub.W ρ.hub.W ρ.hub.W

theorem small_loops : ContainsSmallLoops ρ.Harmless :=
  small_loops_preserve (ρ.admissible.kept _ finish) ρ.admissible.frame ρ.room.c_pos

theorem rotates [ThreeIndices ι] (hd : 2 ≤ d) (h : 0 < o d) : Rotates ρ.Harmless d :=
  rotation_preserves (ρ.admissible.kept _ finish) ρ.admissible.frame ρ.room.c_pos hd (ρ.reach.one d (by omega) h)

theorem exchanges [ThreeIndices ι] (hd : 1 ≤ d) (hq : d ≤ q) (h : 2 ≤ o d) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ρ.Harmless (exchange i j l d) :=
  exchange_preserves (ρ.admissible.kept _ finish) ρ.admissible.frame ρ.room.c_pos hd (ρ.reach.two d hd hq h)

theorem start_eq_finish (h : ρ.Harmless ρ.word) : start = finish := by
  have same := Preserves.keep h 1 .one (by rw [map_one_matrix, one_mul])
  simp only [OnTerms, Matrix.mul_one, map_one_matrix, onSatellites_one, Hub.act_one, ρ.starts,
    Filter.eventually_const] at same
  exact same.1 ρ.arrives
end ClosedRoute

theorem realizable_of_all_periods (hA : Mixing A) (hB : Mixing B) (hR : IsPositiveEquivalence A B R)
    (periods : ∀ k, 2 ≤ k → 0 < orbits A k) : RealizableBySteps A B R := by
  obtain ⟨_, ν, _, _, _, _, ⟨route⟩⟩ := exists_closedRoute hA hB hR 0
  have harmless := route.small_loops.all_closed (fun d hd => route.rotates hd (periods d hd)) route.closed
  exact realizable_of_chain hA.nonneg hB.nonneg hR.isEquivalence.AR
    (chain_of_class_eq (plain_presentationOf hB.nonneg).presentation (route.start_eq_finish harmless))
end SC16

-- Shared/LinearAlgebra
section
open Module Submodule Finset
namespace Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_linearIndependent_span_eq (S : Submodule K V) [FiniteDimensional K S] {d : ℕ}
    (hd : finrank K S = d) : ∃ b : Fin d → V, LinearIndependent K b ∧ span K (Set.range b) = S := by
  let b := finBasisOfFinrankEq K S hd
  refine ⟨S.subtype ∘ b, b.linearIndependent.map' _ S.ker_subtype, ?_⟩
  rw [Set.range_comp, ← map_span, b.span_eq, map_subtype_top]
end Submodule
namespace Matrix
variable {n ι o m K R : Type*} [Fintype n] [Field K] [CommRing R]
section
variable [DecidableEq n]

theorem det_updateRow_eq_sum (A : Matrix n n R) (i : n) (v : n → R) :
    det (A.updateRow i v) = ∑ j, v j * A.adjugate j i := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  exact sum_congr rfl fun j _ => mul_comm _ _
end

theorem rank_eq_card_height_iff_surjective [Fintype m] {A : Matrix m n K} :
    A.rank = Fintype.card m ↔ Function.Surjective A.mulVec := by
  rw [← coe_mulVecLin, ← LinearMap.range_eq_top, rank, ← finrank_fintype_fun_eq_card K]
  exact ⟨eq_top_of_finrank_eq, fun h => by rw [h, finrank_top]⟩

theorem range_mulVecLin_mul_le [Fintype o] (A : Matrix m n K) (B : Matrix n o K) :
    LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin :=
  mulVecLin_mul A B ▸ LinearMap.range_comp_le_range _ _

theorem range_mulVecLin_le_iff [Fintype o] {A : Matrix m n K} {B : Matrix m o K} :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔ ∃ X : Matrix n o K, B = A * X := by
  refine ⟨fun h => ?_, fun ⟨X, h⟩ => h ▸ range_mulVecLin_mul_le A X⟩
  have : ∀ j, ∃ x, A *ᵥ x = B.col j := fun j => h (B.range_mulVecLin ▸ subset_span ⟨j, rfl⟩)
  choose x hx using this
  exact ⟨of fun k j => x j k, ext fun i j => (congrFun (hx j) i).symm⟩

theorem rank_eq_card_height_iff_exists_right_inverse [Fintype m] [DecidableEq m] {A : Matrix m n K} :
    A.rank = Fintype.card m ↔ ∃ B : Matrix n m K, A * B = 1 := by
  refine ⟨fun h => ?_, fun ⟨B, h⟩ => A.rank_le_card_height.antisymm ?_⟩
  · exact (range_mulVecLin_le_iff.1 fun v _ => rank_eq_card_height_iff_surjective.1 h v).imp fun _ => Eq.symm
  · simpa only [h, rank_one] using rank_mul_le_left A B

theorem rank_eq_card_width_iff_exists_left_inverse [Fintype m] [DecidableEq n] {A : Matrix m n K} :
    A.rank = Fintype.card n ↔ ∃ B : Matrix n m K, B * A = 1 := by
  rw [← rank_transpose, rank_eq_card_height_iff_exists_right_inverse]
  constructor <;> exact fun ⟨B, h⟩ => ⟨Bᵀ, by simpa using congrArg transpose h⟩

theorem rank_le_card_iff_exists_mul [Fintype ι] {A : Matrix m n K} :
    A.rank ≤ Fintype.card ι ↔ ∃ (B : Matrix m ι K) (C : Matrix ι n K), A = B * C := by
  refine ⟨fun h => ?_, fun ⟨B, C, h⟩ => h ▸ (rank_mul_le_left B C).trans B.rank_le_card_width⟩
  obtain ⟨b, -, hb⟩ := (LinearMap.range A.mulVecLin).exists_linearIndependent_span_eq (d := A.rank) rfl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
  refine ⟨(of (Function.extend e b 0))ᵀ, range_mulVecLin_le_iff.1 ?_⟩
  rw [← hb, range_mulVecLin]
  exact span_mono (Set.range_subset_iff.2 fun k => ⟨e k, e.injective.extend_apply b 0 k⟩)

theorem rank_le_iff_exists_mul {A : Matrix m n K} {r : ℕ} :
    A.rank ≤ r ↔ ∃ (B : Matrix m (Fin r) K) (C : Matrix (Fin r) n K), A = B * C := by
  rw [← rank_le_card_iff_exists_mul, Fintype.card_fin]

theorem exists_rank_factorization {A : Matrix m n K} {r : ℕ} (h : A.rank = r) :
    ∃ (B : Matrix m (Fin r) K) (C : Matrix (Fin r) n K), A = B * C ∧ B.rank = r ∧ C.rank = r := by
  obtain ⟨B, C, rfl⟩ := rank_le_iff_exists_mul.1 h.le
  exact ⟨B, C, rfl, (B.rank_le_card_width.trans_eq (Fintype.card_fin r)).antisymm (h.ge.trans (rank_mul_le_left B C)),
    (C.rank_le_card_height.trans_eq (Fintype.card_fin r)).antisymm (h.ge.trans (rank_mul_le_right B C))⟩

theorem trace_eq_rank_of_mul_self {A : Matrix n n K} (hA : A * A = A) : A.trace = A.rank := by
  generalize h : A.rank = r
  obtain ⟨B, C, rfl, hB, hC⟩ := exists_rank_factorization h
  obtain ⟨B', hB⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (hB.trans (Fintype.card_fin r).symm)
  obtain ⟨C', hC⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (hC.trans (Fintype.card_fin r).symm)
  have : B' * B * (C * B) * (C * C') = B' * B * (C * C') := by
    simpa only [Matrix.mul_assoc] using congrArg (B' * · * C') hA
  rw [hB, hC, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at this
  rw [trace_mul_comm, this, trace_one, Fintype.card_fin]
end Matrix
end

-- Periods/Determinant
namespace SC16.Periods
open Matrix Finset Polynomial
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem derivative_det (N : Matrix ι ι ℤ[X]) : derivative N.det = ∑ i, ∑ j, derivative (N i j) * N.adjugate j i := by
  have expand (N : Matrix ι ι ℤ[X]) : N.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℤ[X]) * ∏ i, N i (σ i) :=
    (det_transpose N).symm.trans (det_apply' _)
  refine Eq.trans ?_ (sum_congr rfl fun i _ => det_updateRow_eq_sum N i fun j => derivative (N i j))
  simp only [expand, map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add, derivative_prod_finset,
    Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => congrArg _ ?_
  rw [← prod_erase_mul _ _ (mem_univ i), updateRow_self]
  exact congrArg (· * _) (prod_congr rfl fun j hj => by rw [updateRow_ne (ne_of_mem_erase hj)])
variable (M : Matrix ι ι ℤ)

def pencil : Matrix ι ι ℤ[X] := 1 - (X : ℤ[X]) • M.map C

def adjugateCoeff (k : ℕ) : Matrix ι ι ℤ := of fun i j => ((pencil M).adjugate i j).coeff k

theorem coeff_charpolyRev_zero : M.charpolyRev.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, eval_charpolyRev]

theorem adjugate_entry (i j : ι) :
    (pencil M).adjugate i j = (if i = j then M.charpolyRev else 0) + X * ∑ l, C (M i l) * (pencil M).adjugate l j := by
  have : (1 - (X : ℤ[X]) • M.map C) * (pencil M).adjugate = _ := mul_adjugate (pencil M)
  rw [sub_mul, one_mul, sub_eq_iff_eq_add, Matrix.smul_mul] at this
  refine (congrFun₂ this i j).trans (congrArg₂ (· + ·) (?_ : M.charpolyRev * (1 : Matrix ι ι ℤ[X]) i j = _) rfl)
  rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]

theorem adjugateCoeff_zero : adjugateCoeff M 0 = 1 := by
  ext i j
  rw [adjugateCoeff, of_apply, adjugate_entry, coeff_add, coeff_X_mul_zero]
  by_cases h : i = j <;> simp [h, Matrix.one_apply, coeff_charpolyRev_zero]

theorem adjugateCoeff_succ (k : ℕ) :
    adjugateCoeff M (k + 1) = M.charpolyRev.coeff (k + 1) • 1 + M * adjugateCoeff M k := by
  ext i j
  rw [adjugateCoeff, of_apply, adjugate_entry, coeff_add, coeff_X_mul, finsetSum_coeff, Matrix.add_apply,
    Matrix.smul_apply]
  by_cases h : i = j <;> simp [h, Matrix.one_apply, Matrix.mul_apply, adjugateCoeff]

theorem newton (k : ℕ) : M.charpolyRev.coeff (k + 1) * (k + 1) + (M ^ (k + 1)).trace +
    ∑ j ∈ range k, M.charpolyRev.coeff (j + 1) * (M ^ (k - j)).trace = 0 := by
  have jacobi : M.charpolyRev.coeff (k + 1) * (k + 1) = -(M * adjugateCoeff M k).trace := by
    have slope (i j) : derivative (pencil M i j) = -C (M i j) := by by_cases h : i = j <;> simp [pencil, h]
    rw [← coeff_derivative, charpolyRev, ← pencil, derivative_det]
    simp only [slope, finsetSum_coeff, neg_mul, coeff_neg, coeff_C_mul, sum_neg_distrib]; rfl
  have expand : M * adjugateCoeff M k = M ^ (k + 1) + ∑ j ∈ range k, M.charpolyRev.coeff (j + 1) • M ^ (k - j) := by
    clear jacobi
    induction k with
    | zero => simp [adjugateCoeff_zero]
    | succ k ih =>
      rw [adjugateCoeff_succ, ih, sum_range_succ, mul_add, mul_add, ← pow_succ', Finset.mul_sum, Matrix.mul_smul,
        mul_one, Nat.add_sub_cancel_left, pow_one, add_comm, add_assoc]
      congr 2
      exact sum_congr rfl fun j hj => by rw [Matrix.mul_smul, ← pow_succ', Nat.sub_add_comm (mem_range.1 hj).le]
  simp only [jacobi, expand, trace_add, trace_sum, trace_smul, smul_eq_mul]
  ring

theorem charpolyRev_eq_iff_traces (N : Matrix κ κ ℤ) :
    M.charpolyRev = N.charpolyRev ↔ ∀ k, 0 < k → (M ^ k).trace = (N ^ k).trace := by
  have step (k : ℕ) (coeffs : ∀ j ≤ k, M.charpolyRev.coeff j = N.charpolyRev.coeff j)
      (traces : ∀ j ≤ k, 0 < j → (M ^ j).trace = (N ^ j).trace) :
      M.charpolyRev.coeff (k + 1) * (k + 1) + (M ^ (k + 1)).trace =
        N.charpolyRev.coeff (k + 1) * (k + 1) + (N ^ (k + 1)).trace := by
    have := newton M k
    rw [sum_congr rfl fun j hj => by have := mem_range.1 hj; rw [coeffs _ this, traces _ (by omega) (by omega)],
      ← newton N k] at this
    exact add_right_cancel this
  refine ⟨fun h k => ?_, fun h => Polynomial.ext fun k => ?_⟩ <;> induction k using Nat.caseStrongRecOn
  · simp
  · rename_i k ih
    exact fun _ => by simpa [h] using step k (fun _ _ => by rw [h]) ih
  · rw [coeff_charpolyRev_zero, coeff_charpolyRev_zero]
  · rename_i k ih
    have := step k ih fun j _ => h j
    rw [h _ k.succ_pos, add_left_inj] at this
    exact mul_right_cancel₀ (by omega) this

theorem charpolyRev_eq_linear_iff (d : ℤ) : M.charpolyRev = 1 - C d * X ↔ ∀ k, 0 < k → (M ^ k).trace = d ^ k := by
  have det : (diagonal fun _ : Fin 1 => d).charpolyRev = 1 - C d * X := by simp [charpolyRev, mul_comm]
  simp [← det, charpolyRev_eq_iff_traces, diagonal_pow, -eq_intCast, -det_unique]

theorem exists_pow_succ_eq {d : ℤ} (h : ∀ k, 0 < k → (M ^ k).trace = d ^ k) : ∃ k, 0 < k ∧ M ^ (k + 1) = d • M ^ k := by
  rw [← charpolyRev_eq_linear_iff] at h
  have formula (k : ℕ) : adjugateCoeff M (k + 1) = M ^ (k + 1) - d • M ^ k := by
    induction k with
    | zero => rw [adjugateCoeff_succ, adjugateCoeff_zero, h]; simp [coeff_one, neg_add_eq_sub]
    | succ k ih =>
      rw [adjugateCoeff_succ, ih, h, mul_sub, Matrix.mul_smul, ← pow_succ', ← pow_succ']
      simp [coeff_one, coeff_X, -coeff_mul_X]
  obtain ⟨k, pos, large⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun p : ι × ι =>
    Filter.eventually_gt_atTop ((pencil M).adjugate p.1 p.2).natDegree)).exists
  refine ⟨k, pos, sub_eq_zero.1 ((formula k).symm.trans (Matrix.ext fun i j => ?_))⟩
  exact coeff_eq_zero_of_natDegree_lt ((large (i, j)).trans k.lt_succ_self)

theorem rank_one {P : Matrix ι ι ℤ} {c : ℤ} (hc : c ≠ 0) (square : P * P = c • P) (trace : P.trace = c) {i : ι}
    (hi : P i i ≠ 0) (j k : ι) : P i i * P j k = P j i * P i k := by
  let Q : Matrix ι ι ℚ := of fun j k => P j k / c
  have idempotent : Q * Q = Q := by
    ext j k
    have entry : ∑ l, (P j l * P l k : ℚ) = c * P j k := mod_cast congrFun₂ square j k
    simp [Q, Matrix.mul_apply, div_mul_div_comm, ← sum_div, entry, mul_div_mul_left, hc]
  have one : Q.trace = 1 := by
    have diagonal : ∑ j, (P j j : ℚ) = c := mod_cast trace
    simp [Q, Matrix.trace, ← sum_div, diagonal, hc]
  rw [trace_eq_rank_of_mul_self idempotent, Nat.cast_eq_one] at one
  obtain ⟨u, v, product, -⟩ := exists_rank_factorization one
  have entry (j k) : (P j k : ℚ) = u j 0 * v 0 k * c := by
    simpa [Q, Matrix.mul_apply, div_eq_iff, hc] using congrFun₂ product j k
  qify
  simp only [entry]; ring
end
end SC16.Periods

-- Corollaries/FirstReturns
namespace SC16
variable {ι : Type} {A : Matrix ι ι ℕ} {k : ℕ} {o : ι}

theorem exists_leastPeriod_of_cycle (pos : 0 < k) (p : ℕ → Edge ι) (valid : ∀ i < k, (p i).num < A (p i).src (p i).tgt)
    (path : ∀ i, i + 1 < k → (p i).tgt = (p (i + 1)).src) (closed : (p (k - 1)).tgt = (p 0).src)
    (once : ∀ i, 0 < i → i < k → p i ≠ p 0) : ∃ x ∈ edgeShift A, leastPeriod x = k := by
  refine ⟨fun i => p (i % k).toNat, fun i => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i (b := k) (by omega))
    have := Int.emod_lt_of_pos i (b := k) (by omega)
    dsimp only
    rw [← Int.emod_add_emod, hr]
    refine ⟨valid r (by omega), ?_⟩
    obtain rfl | ne := eq_or_ne k (r + 1)
    · simpa using closed
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact path r (by omega)
  · have divides : leastPeriod (fun i => p (i % k).toNat) ∣ k := Periods.periodic_natCast_iff.1 fun i => by simp
    have period := Periods.periodic_leastPeriod (fun i => p (i % k).toNat) 0
    generalize leastPeriod _ = j at divides period
    refine (Nat.le_of_dvd pos divides).eq_of_not_lt fun lt => once j (Nat.pos_of_dvd_of_pos divides pos) lt ?_
    simpa [Int.emod_eq_of_lt (Int.natCast_nonneg j) (Int.ofNat_lt.2 lt)] using period

theorem all_periods_of_loop {w : ι} {a b c : ℕ} (loop : a < A o o) (out : b < A o w) (back : c < A w o)
    (distinct : w ≠ o ∨ a ≠ b ∧ c ≠ b) (k : ℕ) (hk : 2 ≤ k) : ∃ x ∈ edgeShift A, leastPeriod x = k := by
  apply exists_leastPeriod_of_cycle (by omega)
    (fun i => if i = 0 then ⟨o, w, b⟩ else if i = 1 then ⟨w, o, c⟩ else ⟨o, o, a⟩) <;> grind
variable [Fintype ι] [DecidableEq ι]

def firstArrival (A : Matrix ι ι ℕ) (o : ι) : ℕ → ι → Bool
  | 0, v => 0 < A v o
  | k + 1, v => ∃ w, 0 < A v w ∧ w ≠ o ∧ firstArrival A o k w

theorem exists_path_of_firstArrival {v : ι} (h : firstArrival A o k v) :
    ∃ p : ℕ → ι, p 0 = v ∧ p (k + 1) = o ∧ (∀ i ≤ k, 0 < A (p i) (p (i + 1))) ∧ ∀ i < k, p (i + 1) ≠ o := by
  induction k generalizing v with
  | zero => exact ⟨fun i => if i = 0 then v else o, by simpa [firstArrival] using h⟩
  | succ k ih =>
    obtain ⟨w, edge, ne, h⟩ := of_decide_eq_true h
    obtain ⟨p, rfl, last, edges, avoids⟩ := ih h
    exact ⟨fun | 0 => v | i + 1 => p i, rfl, last, fun | 0, _ => edge | i + 1, _ => edges i (by omega),
      fun | 0, _ => ne | i + 1, _ => avoids i (by omega)⟩

theorem exists_leastPeriod_of_firstArrival (h : firstArrival A o k o) :
    ∃ x ∈ edgeShift A, leastPeriod x = k + 1 := by
  obtain ⟨p, first, last, edges, avoids⟩ := exists_path_of_firstArrival h
  exact exists_leastPeriod_of_cycle k.succ_pos (fun i => ⟨p i, p (i + 1), 0⟩) (fun i _ => edges i (by omega))
    (fun _ _ => rfl) (last.trans first.symm)
    fun | i + 1, _, _, e => avoids i (by omega) ((congrArg Edge.src e).trans first)

theorem firstArrival_mono {n : ℕ} (later : ∀ v, firstArrival A o n v → firstArrival A o (n + 1) v) (hk : n ≤ k) {v : ι}
    (h : firstArrival A o n v) : firstArrival A o k v := by
  have always : ∀ k, n ≤ k → ∀ v, firstArrival A o k v → firstArrival A o (k + 1) v :=
    Nat.le_induction later fun k _ ih v h =>
      let ⟨w, edge, ne, h⟩ := of_decide_eq_true h; decide_eq_true ⟨w, edge, ne, ih w h⟩
  exact Nat.le_induction (P := fun k _ => firstArrival A o k v) h (fun k hk => always k hk v) k hk

theorem orbitCount_pos_of_check (o : ι) (n : ℕ) (returns : firstArrival A o n o)
    (later : ∀ v, firstArrival A o n v → firstArrival A o (n + 1) v) (k : ℕ) (hk : n < k) : 0 < orbitCount A k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  rw [orbitCount_pos A k.succ_pos]
  exact exists_leastPeriod_of_firstArrival (firstArrival_mono later (by omega) returns)
end SC16

-- Corollaries/FullShift
namespace SC16.FullShifts
open Matrix Finset
variable {ι : Type} {d : ℕ}

def rose (d : ℕ) : Matrix (Fin 1) (Fin 1) ℕ := of fun _ _ => d

theorem rose_periods (hd : 2 ≤ d) : ∀ k, 2 ≤ k → ∃ x ∈ edgeShift (rose d), leastPeriod x = k :=
  all_periods_of_loop (o := 0) (w := 0) (a := 1) (b := 0) (c := 1) hd (show 0 < d by omega) hd (by simp)
variable [Fintype ι]

theorem exists_column_mul_row {M : Matrix ι ι ℤ} (hM : Nonneg M) {i : ι} (pivot : M i i ≠ 0)
    (minors : ∀ j k, M i i * M j k = M j i * M i k) :
    ∃ u v : ι → ℤ, (∀ j, 0 ≤ u j ∧ 0 ≤ v j) ∧ ∀ j k, M j k = u j * v k := by
  obtain ⟨z, hz⟩ := univ.gcd_eq_sum_mul (M i)
  choose v hv using fun k => gcd_dvd (f := M i) (mem_univ k)
  set g := univ.gcd (M i)
  have g_pos : 0 < g :=
    (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd).lt_of_ne' (left_ne_zero_of_mul (hv i ▸ pivot))
  have column (j) : M i i * (M *ᵥ z) j = M j i * g := by
    simp only [hz, mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
    exact sum_congr rfl fun k _ => by rw [minors]
  refine ⟨M *ᵥ z, v, fun j => ⟨?_, ?_⟩, fun j k => mul_left_cancel₀ pivot ?_⟩
  · exact nonneg_of_mul_nonneg_right (column j ▸ mul_nonneg (hM j i) g_pos.le) ((hM i i).lt_of_ne' pivot)
  · exact nonneg_of_mul_nonneg_right (hv j ▸ hM i j) g_pos
  · rw [minors, ← mul_assoc, column, hv k, mul_assoc]
variable [DecidableEq ι]

theorem exists_eigenvectors {A : Matrix ι ι ℤ} (hA : Nonneg A) (hd : 0 < d)
    (traces : ∀ k, 0 < k → (A ^ k).trace = (d : ℤ) ^ k) :
    ∃ (l : ℕ) (u v : ι → ℤ), 0 < l ∧ (∀ j, 0 ≤ u j ∧ 0 ≤ v j) ∧ (∀ j k, (A ^ l) j k = u j * v k) ∧
      A *ᵥ u = (d : ℤ) • u ∧ v ᵥ* A = (d : ℤ) • v := by
  obtain ⟨l, hl, next⟩ := Periods.exists_pow_succ_eq A traces
  have later (n : ℕ) : A ^ n * A ^ l = (d : ℤ) ^ n • A ^ l := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, ← pow_succ', next, Matrix.mul_smul, ih, smul_smul, pow_succ']
  have ne : (d : ℤ) ^ l ≠ 0 := by positivity
  obtain ⟨i, -, pivot⟩ := exists_ne_zero_of_sum_ne_zero (f := fun i => (A ^ l) i i) ((traces l hl).trans_ne ne)
  obtain ⟨u, v, nonneg, power⟩ :=
    exists_column_mul_row (hA.pow l) pivot (Periods.rank_one ne (later l) (traces l hl) pivot)
  obtain ⟨ui, vi⟩ := mul_ne_zero_iff.1 (power i i ▸ pivot)
  refine ⟨l, u, v, hl, nonneg, power, funext fun k => mul_right_cancel₀ vi ?_, funext fun k => mul_left_cancel₀ ui ?_⟩
  · have column : ∑ j, A k j * (A ^ l) j i = d * (A ^ l) k i := congrFun₂ ((pow_succ' A l).symm.trans next) k i
    simp only [power, ← mul_assoc, ← Finset.sum_mul] at column
    exact column
  · have row : ∑ j, (A ^ l) i j * A j k = d * (A ^ l) i k := congrFun₂ ((pow_succ A l).symm.trans next) i k
    simp only [power, mul_assoc, ← Finset.mul_sum] at row
    exact row.trans (mul_left_comm ..)

theorem exists_edge_pow {A : Matrix ι ι ℤ} (hA : Nonneg A) (succ : ∀ i, ∃ j, A i j ≠ 0) (l : ℕ) (i : ι) :
    ∃ j, 0 < (A ^ l) i j := by
  induction l with
  | zero => exact ⟨i, by simp⟩
  | succ l ih =>
    obtain ⟨j, pos⟩ := ih
    obtain ⟨k, edge⟩ := succ j
    exact ⟨k, pow_succ A l ▸ (mul_pos pos ((hA j k).lt_of_ne' edge)).trans_le ((hA.pow l).le_mul hA i j k)⟩

theorem equivalent_rose {A : Matrix ι ι ℕ} (hd : 0 < d) (traces : ∀ k, 0 < k → (toInt A ^ k).trace = (d : ℤ) ^ k)
    (succ : ∀ i, ∃ j, A i j ≠ 0) (pred : ∀ j, ∃ i, A i j ≠ 0) :
    Primitive A ∧ ∃ R, IsPositiveEquivalence (toInt (rose d)) (toInt A) R := by
  obtain ⟨l, u, v, hl, nonneg, power, hu, hv⟩ := exists_eigenvectors (nonneg_toInt A) hd traces
  have positive (j k) : 0 < (A ^ l) j k := by
    obtain ⟨_, out⟩ := exists_edge_pow (nonneg_toInt A) (by simpa using succ) l j
    obtain ⟨_, into⟩ := exists_edge_pow (nonneg_toInt A).transpose (by simpa using pred) l k
    rw [power] at out
    rw [← transpose_pow, transpose_apply, power] at into
    have := mul_ne_zero (left_ne_zero_of_mul out.ne') (right_ne_zero_of_mul into.ne')
    rw [← power, ← toInt_pow, toInt_apply] at this
    omega
  refine ⟨primitive_iff.2 ⟨l, hl, positive⟩, of fun _ k => v k, of fun j _ => u j, l, ⟨?_, ?_, ?_, ?_⟩,
    fun _ k => (nonneg k).2, fun j _ => (nonneg j).1⟩
  · ext i k; rw [Matrix.mul_apply, Fin.sum_univ_one]; exact (congrFun hv k).symm
  · ext j i; exact (congrFun hu j).trans ((mul_comm ..).trans (Fin.sum_univ_one fun _ => u j * d).symm)
  · ext i j
    rw [show toInt (rose d) = diagonal fun _ => (d : ℤ) by ext i j; simp [rose, Subsingleton.elim i j], diagonal_pow,
      Subsingleton.elim i j, diagonal_apply_eq, Pi.pow_apply, ← traces l hl]
    exact sum_congr rfl fun k _ => (mul_comm ..).trans (power k k).symm
  · ext j k; rw [Matrix.mul_apply, Fin.sum_univ_one]; exact (power j k).symm
end SC16.FullShifts

namespace SC16
open FullShifts Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

-- 若有零行，将其作为一个矩形分解中的零行，交换因子就删去了该顶点。

theorem cutRow (A : Matrix ι ι ℕ) (i : ι) (h : ∀ j, A i j = 0) :
    ∃ (R : Matrix ι {j // j ≠ i} ℕ) (S : Matrix {j // j ≠ i} ι ℕ), R * S = A := by
  refine ⟨of fun j k => if j = k.val then 1 else 0, of fun k j => A k.val j, ?_⟩
  ext j k
  by_cases e : j = i
  · subst j
    simp [Matrix.mul_apply, h, fun a : {j // j ≠ i} => Ne.symm a.property]
  · let x : {j // j ≠ i} := ⟨j,e⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [x]
    · intro y _ ne
      have n : j ≠ y.val := fun eq => ne (Subtype.ext eq.symm)
      simp [n]
    · simp


theorem reduceSize (A : Matrix ι ι ℕ)
    (h : ¬ ((∀ i, ∃ j, A i j ≠ 0) ∧ (∀ j, ∃ i, A i j ≠ 0))) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (B : Matrix κ κ ℕ) (R : Matrix ι κ ℤ),
      Fintype.card κ < Fintype.card ι ∧ PositiveSteps (toInt A) (toInt B) R := by
  suffices ∃ (i : ι) (R : Matrix ι {j // j ≠ i} ℕ) (S : Matrix {j // j ≠ i} ι ℕ), R * S = A by
    obtain ⟨i, R, S, rfl⟩ := this
    exact ⟨{j // j ≠ i}, inferInstance, inferInstance, S * R, toInt R,
      Fintype.card_subtype_lt (x := i) (fun ne => ne rfl),
      .step (toInt S) (nonneg_toInt R) (nonneg_toInt S) (toInt_mul ..).symm (toInt_mul ..).symm⟩
  rcases not_and_or.mp h with h | h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i,cutRow A i hi⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨R,S,eq⟩ := cutRow Aᵀ i hi
    exact ⟨i,Sᵀ,Rᵀ,by rw [← transpose_mul,eq,transpose_transpose]⟩

-- 单点双环有所有最小周期。删尽零行、零列后，迹条件给出本原矩阵和正移位等价。

theorem toRose (n : ℕ) (A : Matrix ι ι ℕ) (size : Fintype.card ι = n)
    (traces : ∀ k, 0 < k → (toInt A ^ k).trace = (2 : ℤ) ^ k) :
    ∃ R, PositiveSteps (toInt A) (toInt (rose 2)) R := by
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    by_cases essential : (∀ i, ∃ j, A i j ≠ 0) ∧ (∀ j, ∃ i, A i j ≠ 0)
    · obtain ⟨prim,R,e⟩ := equivalent_rose (d := 2) (by decide)
        (by simpa using traces) essential.1 essential.2
      have present (k : ℕ) (hk : 2 ≤ k) : 0 < orbitCount (rose 2) k :=
        (orbitCount_pos _ (by omega)).2 (rose_periods le_rfl k hk)
      have hA : Mixing (toInt A) := (mixing_toInt A).2 ⟨prim,infinite_of_long_orbits 2 (by
        rw [← orbits_toInt,← e.isEquivalence.orbits_eq (nonneg_toInt _) (nonneg_toInt _),orbits_toInt]
        exact present)⟩
      have hB : Mixing (toInt (rose 2)) := ⟨nonneg_toInt _,inferInstance,1,fun i j => by rw [pow_one]; exact le_rfl⟩
      obtain ⟨_,s⟩ := realizable_of_all_periods hB hA e (by rw [orbits_toInt]; exact present)
      obtain ⟨S,_,t,_⟩ := s.reverse
      exact ⟨S,t⟩
    · obtain ⟨κ,_,_,B,R,lt,step⟩ := reduceSize A essential
      obtain ⟨S,more⟩ := ih _ (lt.trans_eq size) B rfl
        (fun k hk => (step.isEquivalence.trace_eq hk).symm.trans (traces k hk))
      exact ⟨_,step.trans more⟩

open OMA.S_little_shift_equivalence_full_2_shift


theorem sumFin {n : ℕ} (f : Fin n → ℕ) : ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]


theorem mulFin {l m n : ℕ} (R : Matrix (Fin l) (Fin m) ℕ) (S : Matrix (Fin m) (Fin n) ℕ) :
    mul R S = (R * S : Matrix (Fin l) (Fin n) ℕ) := by
  funext i j
  exact sumFin _


theorem powFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (m : ℕ) : mpow A m = A ^ m := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ]
    exact (congrArg (fun B => mul B A) ih).trans (mulFin (A ^ m) A)


theorem join {l m n : ℕ} {A : Mat l l} {B : Mat m m} {C : Mat n n} (h : SSE A B) (g : SSE B C) : SSE A C := by
  induction h with
  | refl => exact g
  | step R S _ _ ih => exact .step R S _ (ih g)

-- 用任意有限编号表示链的中间矩阵，端点则保留原编号。

theorem encodeSteps {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}
    (h : PositiveSteps A B R) {m n : ℕ} (e : Fin m ≃ ι) (f : Fin n ≃ κ) :
    SSE ((toNat A).submatrix e e) ((toNat B).submatrix f f) := by
  induction h generalizing m n with
  | @step α β _ _ _ _ A B R S hR hS a b =>
    subst A B
    obtain ⟨U,rfl⟩ := Nonneg.exists_nat hR
    obtain ⟨V,rfl⟩ := Nonneg.exists_nat hS
    rw [← toInt_mul,← toInt_mul,toNat_toInt,toNat_toInt]
    have h := SSE.step (U.submatrix e f) (V.submatrix f e) _ (SSE.refl _)
    rw [mulFin,mulFin,submatrix_mul_equiv,submatrix_mul_equiv] at h
    exact h
  | @trans α β γ _ _ _ _ _ _ _ _ _ _ _ _ _ ih jh =>
    exact join (ih e (Fintype.equivFin β).symm) (jh (Fintype.equivFin β).symm f)

end SC16


theorem OMA.solution : type_of% @OMA.S_little_shift_equivalence_full_2_shift.main := by
  intro n A h
  let M : Matrix (Fin n) (Fin n) ℕ := Matrix.of A
  have traces (k : ℕ) (hk : 0 < k) : (SC16.toInt M ^ k).trace = (2 : ℤ) ^ k := by
    have nat : (M ^ k).trace = 2 ^ k := by
      have t := h k hk
      change OMA.S_little_shift_equivalence_full_2_shift.tr (OMA.S_little_shift_equivalence_full_2_shift.mpow M k) = _ at t
      rw [SC16.powFin] at t
      exact (SC16.sumFin (fun i => (M ^ k) i i)).symm.trans t
    rw [← SC16.toInt_pow]
    simp only [Matrix.trace,Matrix.diag_apply,SC16.toInt_apply,← Nat.cast_sum]
    exact_mod_cast nat
  obtain ⟨_,steps⟩ := SC16.toRose _ M rfl traces
  exact SC16.encodeSteps steps (Equiv.refl _) (Equiv.refl _)
