import FormalConjectures.ErdosProblems.«148»

/-!
用显式整数乘积给出逐项精确公式。先限制可能出现的最大分母，再用两个
不同的位权记录项数与通分后的分子。公式只用有限乘积和自然数运算。
它不主张给出双对数增长率的首项常数。
-/

open Finset

namespace UnitFractionProduct

/-- 若剩余的倒数和乘以 d 是整数，最小分母至多是 Kd。
消去这一项后，新的 Kd 至多为原来的平方。 -/
private lemma denominator_bound (K r : ℕ) (hr : r ≤ K)
    (s : Finset ℕ) (hs : s.card = r) (hs0 : 0 ∉ s)
    (d : ℕ) (hd : 0 < d) (a : ℤ)
    (ha : (d : ℚ) * (∑ n ∈ s, (1 : ℚ) / n) = a) :
    ∀ x ∈ s, x ≤ (K * d) ^ (2 ^ (r - 1)) := by
  induction r generalizing s d a with
  | zero =>
    simp [card_eq_zero.mp hs]
  | succ r ih =>
    have hne : s.Nonempty := card_pos.mp (by omega)
    let m := s.min' hne
    have hm : m ∈ s := min'_mem _ _
    have hp : ∀ n ∈ s, 0 < n := fun n hn =>
      Nat.pos_of_ne_zero (fun e => hs0 (e ▸ hn))
    have hm0 := hp m hm
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hm0
    have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
    have hsum : 0 < ∑ n ∈ s, (1 : ℚ) / n :=
      sum_pos (fun n hn => one_div_pos.mpr (by exact_mod_cast hp n hn)) hne
    have ha0 : (0 : ℤ) < a := by
      have : (0 : ℚ) < a := ha ▸ mul_pos hdQ hsum
      exact_mod_cast this
    have ha1 : (1 : ℚ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
    have hub : (∑ n ∈ s, (1 : ℚ) / n) ≤ (K : ℚ) / m := by
      calc
        _ ≤ ∑ _n ∈ s, (1 : ℚ) / m :=
          sum_le_sum fun n hn => one_div_le_one_div_of_le hmQ
            (by exact_mod_cast (show m ≤ n from min'_le _ _ hn))
        _ = (s.card : ℚ) / m := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hs.le.trans hr) hmQ.le
    have hmK : m ≤ K * d := by
      have h : (1 : ℚ) ≤ (K : ℚ) * d / m := by
        calc
          _ ≤ (a : ℚ) := ha1
          _ = _ := ha.symm
          _ ≤ (d : ℚ) * (K / (m : ℚ)) := mul_le_mul_of_nonneg_left hub hdQ.le
          _ = _ := by ring
      rw [le_div_iff₀ hmQ, one_mul] at h
      exact_mod_cast h
    intro x hx
    by_cases hxm : x = m
    · subst x
      exact hmK.trans (Nat.le_self_pow (by positivity) _)
    have he : x ∈ s.erase m := mem_erase.mpr ⟨hxm, hx⟩
    have hc : (s.erase m).card = r := by rw [card_erase_of_mem hm, hs, Nat.succ_sub_one]
    have hr0 : 0 < r := hc ▸ card_pos.mpr ⟨x, he⟩
    have hres : ((d * m : ℕ) : ℚ) * (∑ n ∈ s.erase m, (1 : ℚ) / n) =
        ((a * m - d : ℤ) : ℚ) := by
      rw [← add_sum_erase _ (fun n : ℕ => (1 : ℚ) / n) hm] at ha
      push_cast
      rw [← ha]
      field_simp
      ring
    have hnext := ih (by omega) (s.erase m) hc
      (fun h => hs0 (mem_of_mem_erase h)) (d * m) (Nat.mul_pos hd hm0)
      (a * m - d) hres x he
    have hsquare : K * (d * m) ≤ (K * d) ^ 2 := by
      rw [← mul_assoc, sq]
      exact Nat.mul_le_mul_left _ hmK
    refine hnext.trans ((Nat.pow_le_pow_left hsquare _).trans ?_)
    rw [← pow_mul, Nat.succ_sub_one, ← pow_succ', Nat.sub_add_cancel hr0]

/-- 底数大于项数时，幂之和的第 t 位恰为指数 t 的重数。 -/
private lemma read_digit {ι : Type} (s : Finset ι) (f : ι → ℕ) (b t : ℕ)
    (hb : s.card < b) (ht : 0 < t) :
    (∑ i ∈ s, b ^ f i) / b ^ t % b = (s.filter fun i => f i = t).card := by
  let mid := s.filter fun i => f i = t
  let other := s.filter fun i => ¬ f i = t
  let low := other.filter fun i => f i < t
  let high := other.filter fun i => ¬ f i < t
  have hb0 : 0 < b := by omega
  have hmid : mid.card < b := lt_of_le_of_lt (card_filter_le _ _) hb
  have hlow : low.card < b :=
    lt_of_le_of_lt ((card_filter_le _ _).trans (card_filter_le _ _)) hb
  have hl : (∑ i ∈ low, b ^ f i) < b ^ t := by
    calc
      _ ≤ ∑ _i ∈ low, b ^ (t - 1) := by
        apply sum_le_sum
        intro i hi
        have h := (mem_filter.mp hi).2
        exact Nat.pow_le_pow_right hb0 (by omega)
      _ = low.card * b ^ (t - 1) := by simp
      _ < b * b ^ (t - 1) := Nat.mul_lt_mul_of_pos_right hlow (by positivity)
      _ = b ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  have hh : b ^ (t + 1) ∣ ∑ i ∈ high, b ^ f i := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hi', hi₂⟩ := mem_filter.mp hi
    have hi₁ := (mem_filter.mp hi').2
    exact pow_dvd_pow b (by omega)
  obtain ⟨q, hq⟩ := hh
  have hm : (∑ i ∈ mid, b ^ f i) = b ^ t * mid.card := by
    calc
      _ = ∑ _i ∈ mid, b ^ t :=
        sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = _ := by simp [mul_comm]
  have hsplit : (∑ i ∈ s, b ^ f i) =
      (∑ i ∈ low, b ^ f i) + b ^ t * (mid.card + b * q) := by
    rw [← sum_filter_add_sum_filter_not s (fun i => f i = t) (fun i => b ^ f i)]
    change (∑ i ∈ mid, b ^ f i) + (∑ i ∈ other, b ^ f i) = _
    rw [← sum_filter_add_sum_filter_not other (fun i => f i < t) (fun i => b ^ f i)]
    change (∑ i ∈ mid, b ^ f i) + ((∑ i ∈ low, b ^ f i) + (∑ i ∈ high, b ^ f i)) = _
    rw [hm, hq, pow_succ, mul_add, ← mul_assoc, add_left_comm]
  rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid]

/-- 通分后每项至多为 D，因此宽度 (N + 2)D 可以将项数与分子分开。 -/
private lemma weight_eq (N k : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 N) :
    let D := N.factorial
    let W := (N + 2) * D
    (∑ n ∈ s, (W + D / n)) = k * W + D ↔
      s.card = k ∧ (∑ n ∈ s, (1 : ℚ) / n) = 1 := by
  intro D W
  have hD : 0 < D := Nat.factorial_pos _
  have hW : 0 < W := by unfold W; positivity
  have hDW : D < W := by
    unfold W
    rw [Nat.succ_mul]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.succ_pos N) hD)
  have hc : s.card ≤ N := by simpa [Nat.card_Icc] using card_le_card hs
  have hsmall : (∑ n ∈ s, D / n) < W := by
    calc
      _ ≤ ∑ _n ∈ s, D := sum_le_sum fun _ _ => Nat.div_le_self _ _
      _ = s.card * D := by simp
      _ < (N + 2) * D := Nat.mul_lt_mul_of_pos_right (by omega) hD
  have hrat : ((∑ n ∈ s, D / n : ℕ) : ℚ) =
      (D : ℚ) * (∑ n ∈ s, (1 : ℚ) / n) := by
    rw [Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (hs hn)
    rw [Nat.cast_div (Nat.dvd_factorial hn₁ hn₂) (by positivity : (n : ℚ) ≠ 0),
      ← mul_div_assoc, mul_one]
  have hiff : (∑ n ∈ s, D / n) = D ↔ (∑ n ∈ s, (1 : ℚ) / n) = 1 := by
    rw [← Nat.cast_inj (R := ℚ), hrat]
    exact mul_eq_left₀ (by positivity : (D : ℚ) ≠ 0)
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← hiff]
  constructor
  · intro h
    have h' := congrArg (· / W) h
    rw [add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hsmall,
      add_comm (k * W), Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hDW] at h'
    simp only [zero_add] at h'
    exact ⟨h', by rw [h'] at h; exact Nat.add_left_cancel h⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

end UnitFractionProduct

/-- 取整数乘积在 B 进制下的第 kW + D 位，个位编号为 0。 -/
noncomputable def OMA.answer (k : ℕ) : ℝ :=
  let N := k ^ (2 ^ (k - 1))
  let D := N.factorial
  let W := (N + 2) * D
  let B := 2 ^ N + 1
  (((∏ n ∈ Icc 1 N, (1 + B ^ (W + D / n))) / B ^ (k * W + D) % B : ℕ) : ℝ)

namespace UnitFractionProduct

/-- 对每个 k 都成立的乘积公式，包含 k = 0 的情形。 -/
theorem product_formula (k : ℕ) : (Erdos148.F k : ℝ) = OMA.answer k := by
  let N := k ^ (2 ^ (k - 1))
  let D := N.factorial
  let W := (N + 2) * D
  let B := 2 ^ N + 1
  let t := k * W + D
  let u := Icc 1 N
  let w := fun n : ℕ => W + D / n
  have hset : {s : Finset ℕ | s.card = k ∧ 0 ∉ s ∧ (∑ n ∈ s, (1 : ℚ) / n) = 1} =
      ↑(u.powerset.filter fun s => (∑ n ∈ s, w n) = t) := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hc, h0, hsum⟩
      have hs : s ⊆ u := by
        intro n hn
        refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun e => h0 (e ▸ hn)), ?_⟩
        simpa only [mul_one] using denominator_bound k k le_rfl s hc h0 1
          (by decide) 1 (by rw [hsum]; norm_num) n hn
      exact ⟨hs, (weight_eq N k s hs).mpr ⟨hc, hsum⟩⟩
    · rintro ⟨hs, hw⟩
      obtain ⟨hc, hsum⟩ := (weight_eq N k s hs).mp hw
      exact ⟨hc, fun h => Nat.not_succ_le_zero 0 (mem_Icc.mp (hs h)).1, hsum⟩
  have hb : u.powerset.card < B := by
    simp [u, B, Nat.card_Icc]
  have ht : 0 < t := Nat.add_pos_right _ (Nat.factorial_pos N)
  rw [Erdos148.F, hset, Set.ncard_coe_finset]
  change _ = (((∏ n ∈ u, (1 + B ^ w n)) / B ^ t % B : ℕ) : ℝ)
  rw [prod_one_add]
  simp_rw [prod_pow_eq_pow_sum]
  rw [read_digit u.powerset (fun s => ∑ n ∈ s, w n) B t hb ht]

end UnitFractionProduct

theorem OMA.solution : Erdos148.erdos_148.answer = OMA.answer → type_of% @Erdos148.erdos_148 := by
  intro h
  rw [h]
  rw [funext UnitFractionProduct.product_formula]
