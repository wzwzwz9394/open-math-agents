import FormalConjectures.GreensOpenProblems.«97»

/-!
# 用三重二项式容斥给出显式有限和

每个求和变量是一组列标号或对角线标号。固定三组标号后，各行独立地贡献一个
行和，所得乘积只需 O(n²) 次算术运算。三层求和一共至多有 2^(5n) 项。
下文证明这个公式在每个 n 上精确成立，因而也给出形式化题目所要求的渐近等价。
这个有限和并未给出描述主项增长率的简单解析表达式。
-/

open Finset

namespace LineSieve

/-- 在 m 个标号中选出 k 个时的容斥系数。 -/
def weight (n m k : ℕ) : ℤ :=
  if k ≤ n then (-1 : ℤ) ^ (n - k) * (Nat.choose (m - k) (n - k) : ℤ) else 0

variable {α : Type} [DecidableEq α]

def sieve (n : ℕ) (d : Finset α) (F : Finset α → ℤ) : ℤ :=
  ∑ t ∈ d.powerset, weight n d.card t.card * F t

def bit (t : Finset α) (x : α) : ℤ := if x ∈ t then 1 else 0

/-- 固定一个 n 元集 s，在它的所有子集上做容斥，恰好保留像集等于 s 的项。 -/
private theorem cancel (a s : Finset α) :
    (∑ t ∈ s.powerset, if a ⊆ t then (-1 : ℤ) ^ (s.card - t.card) else 0) =
       if a = s then 1 else 0 := by
  by_cases h : a ⊆ s
  · rw [← sum_filter]
    calc
      _ = ∑ u ∈ (s \ a).powerset, (-1 : ℤ) ^ u.card := by
        refine sum_bij' (fun t _ ↦ s \ t) (fun u _ ↦ s \ u) ?_ ?_ ?_ ?_ ?_
        · intro t ht
          exact mem_powerset.mpr (sdiff_subset_sdiff_right s (mem_filter.mp ht).2)
        · intro u hu
          refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, ?_⟩
          have hu' := mem_powerset.mp hu
          rw [← Finset.sdiff_sdiff_eq_self h]
          exact sdiff_subset_sdiff_right s hu'
        · exact fun _ ht ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp ht).1)
        · exact fun _ hu ↦ Finset.sdiff_sdiff_eq_self ((mem_powerset.mp hu).trans sdiff_subset)
        · intro t ht
          rw [card_sdiff_of_subset (mem_powerset.mp (mem_filter.mp ht).1)]
      _ = _ := by
        rw [sum_powerset_neg_one_pow_card]
        refine if_congr (sdiff_eq_empty_iff_subset.trans ?_) rfl rfl
        exact ⟨fun h' ↦ Subset.antisymm h h', by rintro rfl; exact h⟩
  · have hne : a ≠ s := fun e ↦ h (by rw [e])
    rw [if_neg hne]
    exact sum_eq_zero fun t ht ↦ if_neg fun hat ↦ h (hat.trans (mem_powerset.mp ht))

/-- 合并不同 n 元集中相同的子集，得到只依赖于基数的二项式系数。 -/
private theorem weight_eq (n : ℕ) {t d : Finset α} (ht : t ⊆ d) :
    weight n d.card t.card =
      ∑ s ∈ d.powersetCard n, if t ⊆ s then (-1 : ℤ) ^ (n - t.card) else 0 := by
  unfold weight
  by_cases h : t.card ≤ n
  · rw [if_pos h, ← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_powersetCard_subset t d n ht h, mul_comm]
  · rw [if_neg h]
    exact (sum_eq_zero fun s hs ↦ if_neg fun hts ↦
      h ((card_le_card hts).trans_eq (mem_powersetCard.mp hs).2)).symm

private theorem sieve_subset (n : ℕ) {a d : Finset α} (ha : a ⊆ d) :
    sieve n d (fun t ↦ if a ⊆ t then 1 else 0) = if a.card = n then 1 else 0 := by
  calc
    _ = ∑ s ∈ d.powersetCard n, ∑ t ∈ d.powerset,
          if t ⊆ s then (if a ⊆ t then (-1 : ℤ) ^ (n - t.card) else 0) else 0 := by
        rw [sieve, sum_comm]
        refine sum_congr rfl fun t ht ↦ ?_
        rw [weight_eq n (mem_powerset.mp ht), sum_mul]
        exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp
    _ = ∑ s ∈ d.powersetCard n, if a = s then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun s hs ↦ ?_
        obtain ⟨hsd, hsn⟩ := mem_powersetCard.mp hs
        have he : d.powerset.filter (fun t ↦ t ⊆ s) = s.powerset := by
          ext t
          simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
          exact fun h ↦ h.trans hsd
        rw [← sum_filter, he, ← hsn, cancel]
    _ = _ := by rw [sum_ite_eq]; simp [mem_powersetCard, ha]

private theorem sieve_bit {n : ℕ} (d : Finset α) (f : Fin n → α) (hf : ∀ i, f i ∈ d) :
    sieve n d (fun t ↦ ∏ i, bit t (f i)) =
      if Function.Injective f then 1 else 0 := by
  have ha : univ.image f ⊆ d := image_subset_iff.mpr fun i _ ↦ hf i
  have hp (t : Finset α) : (∏ i, bit t (f i)) =
      if univ.image f ⊆ t then (1 : ℤ) else 0 := by
    unfold bit
    rw [Finset.prod_boole]
    by_cases h : univ.image f ⊆ t
    · rw [if_pos (image_subset_iff.mp h), if_pos h]
    · rw [if_neg (mt image_subset_iff.mpr h), if_neg h]
  have hi : (univ.image f).card = n ↔ Function.Injective f := by
    simpa using (card_image_iff (s := univ) (f := f))
  simp_rw [hp]
  rw [sieve_subset n ha]
  exact if_congr hi rfl rfl

omit [DecidableEq α]

private theorem sieve_sum {β : Type} [Fintype β] (n : ℕ) (d : Finset α)
    (F : Finset α → β → ℤ) :
    sieve n d (fun t ↦ ∑ b, F t b) = ∑ b, sieve n d (fun t ↦ F t b) := by
  simp only [sieve, mul_sum]
  rw [sum_comm]

private theorem sieve_mul (n : ℕ) (d : Finset α) (F : Finset α → ℤ) (z : ℤ) :
    sieve n d (fun t ↦ F t * z) = sieve n d F * z := by
  simp only [sieve, sum_mul, mul_assoc]

private theorem mul_sieve (n : ℕ) (d : Finset α) (z : ℤ) (F : Finset α → ℤ) :
    sieve n d (fun t ↦ z * F t) = z * sieve n d F := by
  simp only [sieve, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end LineSieve

open LineSieve

/-- 依次对列、差对角线、和对角线作二项式加权求和。 -/
noncomputable def OMA.answer : ℕ → ℝ := fun n ↦
  ((sieve n (univ : Finset (Fin n)) fun a ↦
      sieve n (Ico (-(n : ℤ)) (n : ℤ)) fun b ↦
        sieve n (Ico (0 : ℤ) (2 * n)) fun c ↦
          ∏ i : Fin n, ∑ j : Fin n,
            bit a j * bit b ((j.val : ℤ) - i.val) * bit c ((j.val : ℤ) + i.val)) : ℤ)

namespace LineSieve

private def distinctLines {n : ℕ} (f : Fin n → Fin n) : Prop :=
  Function.Injective f ∧
  Function.Injective (fun i ↦ ((f i).val : ℤ) - (i.val : ℤ)) ∧
  Function.Injective (fun i ↦ ((f i).val : ℤ) + (i.val : ℤ))

private instance {n : ℕ} : DecidablePred (distinctLines (n := n)) := fun f ↦ by
  unfold distinctLines
  infer_instance

private theorem count_eq (n : ℕ) :
    (univ.filter (distinctLines (n := n))).card = Green97.numQueens n := by
  symm
  unfold Green97.numQueens
  refine card_bij (fun σ _ ↦ (σ : Fin n → Fin n)) ?_ ?_ ?_
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, σ.injective, (mem_filter.mp hσ).2⟩
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    obtain ⟨hinj, hd⟩ := (mem_filter.mp hf).2
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),
      mem_filter.mpr ⟨mem_univ _, hd⟩, rfl⟩

/-- 展开行和的乘积后，对每个函数分别应用三次容斥。 -/
private theorem exact_formula (n : ℕ) : OMA.answer n = (Green97.numQueens n : ℝ) := by
  unfold OMA.answer
  rw [← count_eq, ← Int.cast_natCast (R := ℝ)]
  congr 1
  rw [natCast_card_filter]
  simp_rw [Fintype.prod_sum, sieve_sum, prod_mul_distrib]
  refine sum_congr rfl fun f _ ↦ ?_
  have hb : ∀ i : Fin n, ((f i).val : ℤ) - i.val ∈ Ico (-(n : ℤ)) (n : ℤ) :=
    fun i ↦ mem_Ico.mpr (by omega)
  have hc : ∀ i : Fin n, ((f i).val : ℤ) + i.val ∈ Ico (0 : ℤ) (2 * n) :=
    fun i ↦ mem_Ico.mpr (by omega)
  simp only [mul_sieve, sieve_mul, sieve_bit _ _ hc, sieve_bit _ _ hb,
    sieve_bit univ f (fun i ↦ mem_univ _)]
  unfold distinctLines
  split_ifs <;> simp_all

end LineSieve

theorem OMA.solution : Green97.green_97.answer = OMA.answer → type_of% @Green97.green_97 := by
  intro h
  rw [h]
  exact Filter.EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun n ↦
    (LineSieve.exact_formula n).symm)
