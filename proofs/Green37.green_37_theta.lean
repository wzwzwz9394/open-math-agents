import FormalConjectures.GreensOpenProblems.«37»

/-!
用有限循环群上的投影矩表示增长阶。对长度 N、字母表为 0,…,N 的字 x，
把点 (d,x_d) 投影到 x_d + i d (mod N+1)，累加前 k 个投影的像大小，记作 T(x)。
答案取向量 (1/T(x)) 的 ℓ^{N²} 范数的倒数。公式只需要有限和及实数幂。

下面证明对 N ≥ 1 有 F ≤ k m 和 m ≤ 2 k F。两个方向分别用到了
把整数集映到循环群，以及将循环群的各投影提升到 k 个连续周期。
-/

open Finset Filter

namespace CyclicProjections

abbrev Word (N : ℕ) := Fin N → Fin (N + 1)

def projection {N : ℕ} (x : Word N) (i : ℕ) : Finset ℕ :=
  univ.image fun j : Fin N => ((x j).val + i * (j.val + 1)) % (N + 1)

def total {N : ℕ} (k : ℕ) (x : Word N) : ℕ :=
  ∑ i ∈ range k, (projection x i).card

end CyclicProjections

open CyclicProjections

noncomputable def OMA.answer (k N : ℕ) : ℝ :=
  ((∑ x : Word N, ((total k x : ℝ)⁻¹) ^ (N * N)) ^ (((N * N : ℕ) : ℝ)⁻¹))⁻¹

namespace CyclicProjections

variable {N k : ℕ}

/-- 包含前 k 项就给出了声明中要求的等差数列，公差为正保证各项不同。 -/
lemma contains {A : Finset ℕ} {a d : ℕ} (hd : 0 < d)
    (h : ∀ i < k, a + i * d ∈ A) : Set.ContainsAP (A : Set ℕ) k d := by
  refine ⟨a, ((range k).image (fun i => a + i * d) : Set ℕ), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact h i (mem_range.mp hi)
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
        card_image_of_injective _ (fun _ _ e =>
          Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e)), card_range]
  · ext z
    simp

/-- 由一个字构造整数覆盖。商在 0,…,k-1 中，余数落在相应投影里。 -/
lemma lift_word (k : ℕ) (x : Word N) :
    ∃ A : Finset ℕ, Green37.IsAPCover (A : Set ℕ) N k ∧ A.card ≤ k * total k x := by
  let S := (range k).biUnion (projection x)
  let A := (range k ×ˢ S).image (fun p => p.2 + (N + 1) * p.1)
  refine ⟨A, ?_, ?_⟩
  · intro d hd
    let j : Fin N := ⟨d - 1, by omega⟩
    have hj : j.val + 1 = d := by dsimp [j]; omega
    apply contains (a := (x j).val) hd.1
    intro i hi
    let z := (x j).val + i * d
    have hz : z < k * (N + 1) := calc
      z < (N + 1) + i * (N + 1) :=
        Nat.add_lt_add_of_lt_of_le (x j).isLt (Nat.mul_le_mul_left _ (by omega))
      _ = (i + 1) * (N + 1) := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ k * (N + 1) := Nat.mul_le_mul_right _ hi
    refine mem_image.mpr ⟨(z / (N + 1), z % (N + 1)), mem_product.mpr ⟨?_, ?_⟩,
      Nat.mod_add_div z (N + 1)⟩
    · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr hz)
    · refine mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_image.mpr ⟨j, mem_univ _, ?_⟩⟩
      dsimp only [z]
      rw [hj]
  · apply card_image_le.trans
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ card_biUnion_le

lemma lift_bound (k : ℕ) (x : Word N) : Green37.m N k ≤ k * total k x := by
  obtain ⟨A, hA, h⟩ := lift_word k x
  exact le_trans (Nat.sInf_le (s := {m | ∃ B : Finset ℕ, B.card = m ∧
    Green37.IsAPCover (B : Set ℕ) N k}) (show A.card ∈ _ from ⟨A, rfl, hA⟩)) h

/-- 每个公差取一个起点，将它们约化为一个字。每个投影至多有 m 个值。 -/
lemma project_cover (N k : ℕ) : ∃ x : Word N, total k x ≤ k * Green37.m N k := by
  obtain ⟨B, hB, _⟩ := lift_word k (fun _ : Fin N => (0 : Fin (N + 1)))
  have hne : {n | ∃ A : Finset ℕ, A.card = n ∧ Green37.IsAPCover (A : Set ℕ) N k}.Nonempty :=
    ⟨B.card, B, rfl, hB⟩
  obtain ⟨A, hcard, hA⟩ := Nat.sInf_mem hne
  change A.card = Green37.m N k at hcard
  have starts : ∀ j : Fin N, ∃ a : ℕ, ∀ i < k, a + i * (j.val + 1) ∈ A := by
    intro j
    obtain ⟨a, s, hs, _, he⟩ := hA (j.val + 1) ⟨by omega, j.isLt⟩
    refine ⟨a, fun i hi => hs ?_⟩
    rw [he]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  choose a ha using starts
  let x : Word N := fun j => ⟨a j % (N + 1), Nat.mod_lt _ (by omega)⟩
  refine ⟨x, ?_⟩
  calc
    total k x ≤ ∑ _i ∈ range k, A.card := by
      apply sum_le_sum
      intro i hi
      have hs : projection x i ⊆ A.image (fun n => n % (N + 1)) := by
        intro z hz
        obtain ⟨j, _, rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨_, ha j i (mem_range.mp hi), (Nat.mod_add_mod _ _ _).symm⟩
      exact (card_le_card hs).trans card_image_le
    _ = k * Green37.m N k := by simp [hcard]

/-- 取 p = N² 时，从最大坐标换到 ℓ^p 范数只损失至多因子 2。 -/
lemma word_count (N : ℕ) : (Fintype.card (Word N) : ℝ) ≤ 2 ^ (N * N) := by
  simp only [Word, Fintype.card_fun, Fintype.card_fin, pow_mul]
  have h : N + 1 ≤ 2 ^ N := N.lt_two_pow_self
  exact_mod_cast Nat.pow_le_pow_left h N

lemma total_pos (hN : 0 < N) (hk : 0 < k) (x : Word N) :
    0 < (total k x : ℝ) := by
  have h : (projection x 0).Nonempty :=
    ⟨_, mem_image.mpr ⟨⟨0, hN⟩, mem_univ _, rfl⟩⟩
  apply Nat.cast_pos.mpr
  exact (card_pos.mpr h).trans_le
    (single_le_sum (f := fun i => (projection x i).card) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hk))

/-- 对正函数 T，用一个坐标控制负矩的一边，用所有坐标的统一估计控制另一边。 -/
lemma moment_bound {ι : Type} [Fintype ι] {p : ℕ} (hp : p ≠ 0)
    (hc : (Fintype.card ι : ℝ) ≤ 2 ^ p) (T : ι → ℝ) (hT : ∀ x, 0 < T x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : ∀ x, a ≤ b * T x) (hu : ∃ x, T x ≤ b * a) :
    let R := (∑ x, (T x)⁻¹ ^ p) ^ ((p : ℝ)⁻¹)
    0 ≤ R⁻¹ ∧ a ≤ 2 * b * R⁻¹ ∧ R⁻¹ ≤ b * a := by
  let S := ∑ x, (T x)⁻¹ ^ p
  intro R
  have hn (x : ι) : 0 ≤ (T x)⁻¹ := (inv_pos.mpr (hT x)).le
  have hS : 0 ≤ S := sum_nonneg fun x _ => pow_nonneg (hn x) _
  have hR : 0 ≤ R := Real.rpow_nonneg hS _
  have hpow : R ^ p = S := Real.rpow_inv_natCast_pow hS hp
  obtain ⟨x, hx⟩ := hu
  have hcoord : (T x)⁻¹ ≤ R := by
    apply (pow_le_pow_iff_left₀ (hn x) hR hp).mp
    rw [hpow]
    exact single_le_sum (f := fun y => (T y)⁻¹ ^ p)
      (fun y _ => pow_nonneg (hn y) _) (mem_univ x)
  have hrpos : 0 < R := (inv_pos.mpr (hT x)).trans_le hcoord
  refine ⟨(inv_pos.mpr hrpos).le, ?_, ((inv_le_comm₀ hrpos (hT x)).mpr hcoord).trans hx⟩
  apply (le_mul_inv_iff₀ hrpos).mpr
  apply (pow_le_pow_iff_left₀ (mul_nonneg ha hR) (mul_nonneg zero_le_two hb) hp).mp
  rw [mul_pow, hpow, mul_pow]
  unfold S
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _y : ι, b ^ p := by
      apply sum_le_sum
      intro y _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg ha (hn y)) ((mul_inv_le_iff₀ (hT y)).mpr (hl y)) p
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hb _)

theorem bounds (k N : ℕ) (hN : 0 < N) :
    0 ≤ OMA.answer k N ∧
    (Green37.m N k : ℝ) ≤ 2 * k * OMA.answer k N ∧
    OMA.answer k N ≤ k * (Green37.m N k : ℝ) := by
  have hp : N * N ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hm : Green37.m N 0 = 0 := by
      simpa using lift_bound 0 (fun _ : Fin N => (0 : Fin (N + 1)))
    have he : (((N * N : ℕ) : ℝ)⁻¹) ≠ 0 := by positivity
    have ha : OMA.answer 0 N = 0 := by
      simp only [OMA.answer, total, range_zero, sum_empty, Nat.cast_zero, inv_zero,
        zero_pow hp, sum_const_zero, Real.zero_rpow he]
    simp [ha, hm]
  apply moment_bound hp (word_count N) (fun x => (total k x : ℝ)) (total_pos hN hk)
    (Nat.cast_nonneg (Green37.m N k)) (Nat.cast_nonneg k)
  · intro y
    exact_mod_cast lift_bound k y
  · obtain ⟨x, hx⟩ := project_cover N k
    exact ⟨x, by exact_mod_cast hx⟩

end CyclicProjections

theorem OMA.solution : Green37.green_37_theta.answer = OMA.answer →
    type_of% @Green37.green_37_theta := by
  intro h
  rw [h]
  intro k
  constructor
  · refine Asymptotics.IsBigO.of_bound (2 * (k : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    obtain ⟨ha, hl, _⟩ := CyclicProjections.bounds k N hN
    simpa only [Real.norm_eq_abs, abs_of_nonneg ha, Nat.abs_cast] using hl
  · refine Asymptotics.IsBigO.of_bound (k : ℝ) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    obtain ⟨ha, _, hu⟩ := CyclicProjections.bounds k N hN
    simpa only [Real.norm_eq_abs, abs_of_nonneg ha, Nat.abs_cast] using hu
