import OMAStatements.S_finance_cds_clearing_hardness_point

namespace OMA.S_finance_cds_clearing_hardness_point

variable {n : ℕ} {r s : Fin n → ℚ} {x y : Fin n → ℕ}

private def InBox (r : Fin n → ℚ) : Prop :=
  ∀ i, 27 / 100 ≤ r i ∧ r i ≤ 73 / 100

private def Budget (N : Network n) : Prop :=
  ∀ i, N.cash i < 46 / 100 * liabilities N (fun _ => 27 / 100) i →
    (∑ k, max 0 (73 / 100 * (∑ j, N.cds j i k) - N.debt k i)) ≤
      liabilities N (fun _ => 73 / 100) i

private lemma liabilities_anti (N : Network n) (hrs : r ≤ s) (i : Fin n) :
    liabilities N s i ≤ liabilities N r i := by
  refine Finset.sum_le_sum fun j _ => add_le_add le_rfl ?_
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (sub_le_sub_left (hrs k) 1) (N.cds_nonneg i j k)

private lemma cash_le_assets (N : Network n) (hr : InBox r) (i : Fin n) :
    N.cash i ≤ assets N r i := by
  have hp : ∀ j, 0 ≤ r j := fun j => le_trans (by norm_num) (hr j).1
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => add_nonneg
    (mul_nonneg (hp k) (N.debt_nonneg k i)) (mul_nonneg ?_ ?_))
  · linarith [(hr k).2]
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (N.cds_nonneg j i k)

private lemma recovery_nonneg (N : Network n) (hr : InBox r) (i : Fin n) :
    0 ≤ recovery N r i := by
  unfold recovery
  split
  · next h => exact le_min zero_le_one (div_nonneg
      ((N.cash_nonneg i).trans (cash_le_assets N hr i)) h.le)
  · exact zero_le_one

private lemma recovery_le_one (N : Network n) (r : Fin n → ℚ) (i : Fin n) :
    recovery N r i ≤ 1 := by
  unfold recovery
  split
  · exact min_le_left _ _
  · exact le_rfl

-- 同一参考银行的普通债务可以抵消一部分 CDS 收款的减少。
private lemma payment_loss (a b d u v c : ℚ) (hab : a ≤ b)
    (ha : 27 / 100 ≤ a) (hb : b ≤ 73 / 100) (huv : u ≤ v) (huc : u ≤ c) :
    a * d + (1 - a) * u ≤
      b * d + (1 - b) * v + 46 / 100 * max 0 (c - d) := by
  have h₁ := mul_le_mul_of_nonneg_left huv (show 0 ≤ 1 - b by linarith)
  have h₂ : (b - a) * (u - d) ≤ 46 / 100 * max 0 (c - d) :=
    calc
      _ ≤ (b - a) * max 0 (c - d) := mul_le_mul_of_nonneg_left
        ((sub_le_sub_right huc d).trans (le_max_right _ _)) (sub_nonneg.mpr hab)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (le_max_left _ _)
  linarith only [h₁, h₂]

private lemma assets_loss (N : Network n) (hr : InBox r) (hs : InBox s)
    (hrs : r ≤ s) (i : Fin n) :
    assets N r i ≤ assets N s i +
      46 / 100 * ∑ k, max 0 (73 / 100 * (∑ j, N.cds j i k) - N.debt k i) := by
  unfold assets
  rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ =>
    payment_loss _ _ _ _ _ _ (hrs k) (hr k).1 (hs k).2 ?_ ?_)
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrs j) (N.cds_nonneg j i k)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hr j).2 (N.cds_nonneg j i k)

-- 只需比较任意两个有序状态，无需假定整个清算映射单调。
private lemma recovery_loss (N : Network n) (hN : Budget N) (hr : InBox r)
    (hs : InBox s) (hrs : r ≤ s) (i : Fin n) :
    recovery N r i ≤ recovery N s i + 46 / 100 ∨ 46 / 100 ≤ recovery N s i := by
  by_cases hls : 0 < liabilities N s i
  · have hL := liabilities_anti N hrs i
    have hlr := hls.trans_le hL
    by_cases hc : N.cash i < 46 / 100 * liabilities N (fun _ => 27 / 100) i
    · left
      have hcap := (hN i hc).trans (liabilities_anti N
        (show r ≤ (fun _ => 73 / 100) from fun j => (hr j).2) i)
      have ha : assets N r i ≤ assets N s i + 46 / 100 * liabilities N r i :=
        (assets_loss N hr hs hrs i).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcap (by norm_num)))
      have hdiv : assets N r i / liabilities N r i ≤
          assets N s i / liabilities N r i + 46 / 100 := by
        apply (div_le_iff₀ hlr).2
        rw [add_mul, div_mul_cancel₀ _ hlr.ne']
        exact ha
      have hm := div_le_div_of_nonneg_left
        ((N.cash_nonneg i).trans (cash_le_assets N hs i)) hls hL
      rw [recovery, if_pos hlr, recovery, if_pos hls, ← min_add_add_right]
      exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right (by norm_num)))
        ((min_le_right _ _).trans (hdiv.trans (add_le_add hm le_rfl)))
    · have hu := liabilities_anti N
        (show (fun _ => 27 / 100) ≤ s from fun j => (hs j).1) i
      have hfloor : 46 / 100 ≤ recovery N s i := by
        rw [recovery, if_pos hls]
        refine le_min (by norm_num) ((le_div_iff₀ hls).2 ?_)
        exact (mul_le_mul_of_nonneg_left hu (by norm_num)).trans
          ((le_of_not_gt hc).trans (cash_le_assets N hs i))
      exact Or.inr hfloor
  · right
    rw [recovery, if_neg hls]
    norm_num

private lemma rate_mono (h : x ≤ y) : rate x ≤ rate y := by
  intro i
  unfold rate
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i)) (by norm_num))

private lemma rate_box (h : ∀ i, x i ≤ 6) : InBox (rate x) := by
  intro i
  have hc : (x i : ℚ) ≤ 6 := by exact_mod_cast h i
  have hp : (0 : ℚ) ≤ x i := Nat.cast_nonneg _
  unfold rate
  constructor <;> linarith

private lemma step_increases (N : Network n) (x : Fin n → ℕ) : x ≤ step N x := by
  intro i
  unfold step
  split
  · exact Nat.le_succ _
  · exact le_rfl

private lemma step_bound (N : Network n) (hx : ∀ i, x i ≤ 6) : ∀ i, step N x i ≤ 6 := by
  intro i
  have := hx i
  unfold step
  split <;> omega

private lemma iter_bound (N : Network n) (t : ℕ) :
    ∀ i, (step N)^[t] (fun _ => 0) i ≤ 6 := by
  induction t with
  | zero => exact fun _ => Nat.zero_le _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact step_bound N ih

private lemma step_progress (N : Network n) (z : Fin n → ℕ) (hn : step N z ≠ z) :
    (∑ i, z i) < ∑ i, step N z i := by
  refine Finset.sum_lt_sum (fun i _ => step_increases N z i) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (step_increases N z i) (Ne.symm hi)⟩

-- 只要尚未稳定，所有档位之和就至少等于已执行的轮数。
private lemma iter_progress (N : Network n) (t : ℕ) :
    let z := (step N)^[t] (fun _ => 0)
    step N z ≠ z → t < ∑ i, step N z i := by
  induction t with
  | zero =>
    intro z hn
    have hs := step_progress N z hn
    exact lt_of_le_of_lt (Nat.zero_le _) hs
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    let x := (step N)^[t] (fun _ => 0)
    intro z hn
    have hn' : step N x ≠ x := by
      intro he
      exact hn (congrArg (step N) he)
    have hp : t < ∑ i, z i := ih hn'
    have hs := step_progress N z hn
    exact lt_of_le_of_lt (Nat.succ_le_of_lt hp) hs

private lemma stable (N : Network n) :
    let z := (step N)^[6 * n] (fun _ => 0)
    step N z = z := by
  intro z
  by_contra hn
  have hp : 6 * n < ∑ i, step N z i := iter_progress N (6 * n) hn
  have hb : (∑ i, step N z i) ≤ ∑ _i : Fin n, (6 : ℕ) :=
    Finset.sum_le_sum fun i _ => step_bound N (iter_bound N (6 * n)) i
  have : 6 * n < n * 6 := by simpa using hp.trans_le hb
  omega

-- 对每次上调，直接控制此后任意更高档位向量下的误差，避免逐轮累积损失。
private lemma safe_above (N : Network n) (hN : Budget N) (t : ℕ) :
    let z := (step N)^[t] (fun _ => 0)
    ∀ y : Fin n → ℕ, z ≤ y → (∀ j, y j ≤ 6) →
      ∀ i, rate z i ≤ recovery N (rate y) i + 27 / 100 := by
  induction t with
  | zero =>
    intro z y _ hy i
    have hz : rate z i = 27 / 100 := by simp [z, rate]
    rw [hz]
    exact le_add_of_nonneg_left (recovery_nonneg N (rate_box hy) i)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    let x := (step N)^[t] (fun _ => 0)
    intro z y hzy hy i
    have hxy : x ≤ y := (step_increases N x).trans hzy
    by_cases hu : x i < 6 ∧ rate x i + 27 / 100 < recovery N (rate x) i
    · have hz : z i = x i + 1 := if_pos hu
      have hjump : rate z i = rate x i + 23 / 300 := by
        unfold rate
        rw [hz, Nat.cast_add, Nat.cast_one]
        ring
      have hbox : InBox (rate x) := rate_box (iter_bound N t)
      rcases recovery_loss N hN hbox (rate_box hy) (rate_mono hxy) i with hd | hf
      · linarith only [hd, hjump, hu.2]
      · have hhi := (rate_box (show ∀ j, z j ≤ 6 from fun j => (hzy j).trans (hy j)) i).2
        linarith only [hhi, hf]
    · have hz : z i = x i := if_neg hu
      have he : rate z i = rate x i := by unfold rate; rw [hz]
      rw [he]
      exact ih y hxy hy i

private lemma safe_below (N : Network n) (hx : ∀ j, x j ≤ 6) (he : step N x = x)
    (i : Fin n) : recovery N (rate x) i ≤ rate x i + 27 / 100 := by
  by_cases hi : x i < 6
  · by_contra! h
    have hh : step N x i = x i + 1 := if_pos ⟨hi, h⟩
    rw [he] at hh
    omega
  · have heq : x i = 6 := le_antisymm (hx i) (le_of_not_gt hi)
    apply (recovery_le_one N (rate x) i).trans
    norm_num [rate, heq]

end OMA.S_finance_cds_clearing_hardness_point

open OMA.S_finance_cds_clearing_hardness_point

theorem OMA.solution : type_of% @OMA.S_finance_cds_clearing_hardness_point.main := by
  intro n N hN
  let z := (step N)^[6 * n] (fun _ => 0)
  intro r i
  have hb : ∀ j, z j ≤ 6 := iter_bound N (6 * n)
  have hr : 27 / 100 ≤ r i ∧ r i ≤ 73 / 100 := rate_box hb i
  have hu : r i ≤ recovery N r i + 27 / 100 :=
    safe_above N hN (6 * n) z le_rfl hb i
  have hl : recovery N r i ≤ r i + 27 / 100 := safe_below N hb (stable N) i
  exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
