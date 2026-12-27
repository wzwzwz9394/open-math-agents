import OMAReductions.R_oeis_a051699_R1
import Mathlib

-- Reduction oeis-a051699.R1.H2.R1 of step oeis-a051699.R1.H2
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/125013

/-!
# A tail bound for the squared half gaps from prime-free windows

Use two conjectural upper estimates on the frequency of empty windows
starting at arbitrary integers. For widths beyond the fourth power of
the binary logarithm, the numerator may lose another squared logarithm.

In a gap of half length h > L, each of the first h starts admits every
length from floor(L/2)+1 to h. These rectangles are disjoint in the
start coordinate. Bertrand's postulate lets us include the unfinished
gap in the very same counting argument. Summing the reciprocal weights
gives an O(n) estimate for all long gaps together. A short final gap
costs only O(log⁴ n).
-/

namespace OMA.R_oeis_a051699_R1_H2_R1

open Filter Finset Asymptotics
open scoped Topology

/-- An empty-window estimate in the intermediate range. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let L := (Nat.log 2 n)^2
    ∀ H ∈ Ioc (L/2) (L^2),
      (((range (2*n)).filter fun x => (Ioc x (x+H)).filter Nat.Prime = ∅).card : ℝ) ≤
        C * n * L / ((H:ℝ)*(H+1))

/-- A weaker estimate for longer intervals. -/
def H2 : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    let L := (Nat.log 2 n)^2
    ∀ H ∈ Ioc (L^2) (2*n),
      (((range (2*n)).filter fun x => (Ioc x (x+H)).filter Nat.Prime = ∅).card : ℝ) ≤
        D * n * (L:ℝ)^2 / ((H:ℝ)*(H+1))

lemma rectangle (p q L B : ℕ) (hp : p < q) (hb : q ≤ B)
    (gap : ∀ t : ℕ, p < t → t < q → ¬ t.Prime) :
    let h := (q-p)/2
    let F := fun x : ℕ => ∑ H ∈ Ioc (L/2) B,
      if (Ioc x (x+H)).filter Nat.Prime = ∅ then (1:ℝ) else 0
    (if L < h then (h:ℝ)^2 else 0) ≤ 2 * ∑ x ∈ Ico p q, F x := by
  intro h F
  have hn (x : ℕ) : 0 ≤ F x := sum_nonneg fun _ _ => by split <;> norm_num
  split
  · rename_i hl
    have hq : p + 2*h ≤ q := by unfold h; omega
    have hF (x : ℕ) (hx : x ∈ Ico p (p+h)) : ((h-L/2:ℕ):ℝ) ≤ F x := by
      unfold F
      rw [sum_boole]
      have hs : Ioc (L/2) h ⊆ ((Ioc (L/2) B).filter fun H =>
          (Ioc x (x+H)).filter Nat.Prime = ∅) := by
        intro H hH
        obtain ⟨ha,hh⟩ := mem_Ioc.mp hH
        obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,by omega⟩,?_⟩
        rw [eq_empty_iff_forall_notMem]
        intro t ht
        obtain ⟨ht,htp⟩ := mem_filter.mp ht
        obtain ⟨ht1,ht2⟩ := mem_Ioc.mp ht
        exact gap t (by omega) (by omega) htp
      simpa only [Nat.card_Ioc] using (Nat.cast_le (α := ℝ)).mpr (card_le_card hs)
    have hh : (h:ℝ) ≤ 2 * ((h-L/2:ℕ):ℝ) := by
      exact_mod_cast (show h ≤ 2*(h-L/2) by omega)
    calc
      _ ≤ 2 * ∑ _x ∈ Ico p (p+h), ((h-L/2:ℕ):ℝ) := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]
        nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg h)]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_le_sum hF).trans
        (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega))
          (fun x _ _ => hn x))) (by norm_num)
  · exact mul_nonneg (by norm_num) (sum_nonneg fun x _ => hn x)

lemma sweep (k L B : ℕ) (hk : Nat.nth Nat.Prime k ≤ B) :
    let p := Nat.nth Nat.Prime
    let h := fun j => (p (j+1) - p j) / 2
    (∑ j ∈ range k, if L < h j then (h j:ℝ)^2 else 0) ≤
      2 * ∑ H ∈ Ioc (L/2) B,
        (((range B).filter fun x => (Ioc x (x+H)).filter Nat.Prime = ∅).card : ℝ) := by
  intro p h
  let F := fun x : ℕ => ∑ H ∈ Ioc (L/2) B,
    if (Ioc x (x+H)).filter Nat.Prime = ∅ then (1:ℝ) else 0
  have hn (x : ℕ) : 0 ≤ F x := sum_nonneg fun _ _ => by split <;> norm_num
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have bound (m : ℕ) (hB : p m ≤ B) :
      (∑ j ∈ range m, if L < h j then (h j:ℝ)^2 else 0) ≤
        2 * ∑ x ∈ range (p m), F x := by
    induction m with
    | zero =>
      rw [sum_range_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hn _)
    | succ j ih =>
      have hl := hm (Nat.lt_succ_self j)
      have gap (t : ℕ) (ha : p j < t) (hb : t < p (j+1)) (ht : t.Prime) : False :=
        (not_le_of_gt ha) (Nat.le_nth_of_lt_nth_succ hb ht)
      rw [sum_range_succ,← sum_range_add_sum_Ico F hl.le,mul_add]
      exact add_le_add (ih (hl.le.trans hB)) (rectangle _ _ L B hl hB gap)
  apply (bound k hk).trans
  simp only [← sum_boole]
  rw [sum_comm (s := Ioc (L/2) B)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hk) (fun x _ _ => hn x)) (by norm_num)

lemma endpoint (n : ℕ) (hn : 2 ≤ n) : Nat.nth Nat.Prime n.primeCounting ≤ 2*n := by
  obtain ⟨p,hp,hnp,hb⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have h : n.primeCounting ≤ Nat.count Nat.Prime p :=
    Nat.count_monotone Nat.Prime (show n+1 ≤ p from hnp)
  have he := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h
  rw [Nat.nth_count hp] at he
  exact he.trans hb

lemma reciprocal (a b : ℕ) :
    (∑ H ∈ Ioc a b, 1 / ((H:ℝ)*(H+1))) ≤ 1 / ((a:ℝ)+1) := by
  by_cases hab : a ≤ b
  · have hs : Ioc a b = Ico (a+1) (b+1) := by
      ext k
      simp only [mem_Ioc,mem_Ico]
      omega
    let f := fun k : ℕ => -(1/(k:ℝ))
    rw [hs]
    calc
      _ = ∑ H ∈ Ico (a+1) (b+1), (f (H+1) - f H) := by
        refine sum_congr rfl fun H hH => ?_
        have hh : 0 < H := by have := (mem_Ico.mp hH).1; omega
        unfold f
        rw [Nat.cast_succ]
        field_simp
        ring
      _ ≤ _ := by
        rw [sum_Ico_sub f (Nat.succ_le_succ hab)]
        unfold f
        simp only [Nat.cast_succ]
        linarith [show (0:ℝ) ≤ 1/((b:ℝ)+1) by positivity]
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hab),sum_empty]
    positivity

lemma series_bound (a b : ℕ) (A : ℝ) (hA : 0 ≤ A) (V : ℕ → ℝ)
    (h : ∀ H ∈ Ioc a b, V H ≤ A / ((H:ℝ)*(H+1))) :
    (∑ H ∈ Ioc a b, V H) ≤ A / ((a:ℝ)+1) := by
  calc
    _ ≤ ∑ H ∈ Ioc a b, A * (1 / ((H:ℝ)*(H+1))) :=
      sum_le_sum fun H hH => by simpa only [mul_one_div] using h H hH
    _ ≤ _ := by
      rw [← mul_sum]
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (reciprocal a b) hA

lemma both_scales (L B n : ℕ) (C D : ℝ) (hc : 0 < C) (hd : 0 < D)
    (V : ℕ → ℝ) (hv : ∀ H, 0 ≤ V H)
    (h₁ : ∀ H ∈ Ioc (L/2) (L^2), V H ≤ C * n * L / ((H:ℝ)*(H+1)))
    (h₂ : ∀ H ∈ Ioc (L^2) B, V H ≤ D * n * (L:ℝ)^2 / ((H:ℝ)*(H+1))) :
    (∑ H ∈ Ioc (L/2) B, V H) ≤ (2*C+D)*n := by
  have hs : Ioc (L/2) B ⊆ Ioc (L/2) (L^2) ∪ Ioc (L^2) B := by
    intro H hH
    simp only [mem_Ioc,mem_union] at *
    omega
  have hj : Disjoint (Ioc (L/2) (L^2)) (Ioc (L^2) B) := by
    rw [disjoint_left]
    intro H ha hb
    exact not_lt_of_ge (mem_Ioc.mp ha).2 (mem_Ioc.mp hb).1
  refine (sum_le_sum_of_subset_of_nonneg hs (fun H _ _ => hv H)).trans ?_
  rw [sum_union hj,add_mul]
  apply add_le_add
  · apply (series_bound (L/2) (L^2) (C*n*L) (by positivity) V h₁).trans
    rw [div_le_iff₀ (by positivity)]
    have hL : (L:ℝ) ≤ 2 * ((↑(L/2:ℕ):ℝ) + 1) := by
      exact_mod_cast (show L ≤ 2*(L/2+1) by omega)
    linarith [mul_le_mul_of_nonneg_left hL (by positivity : (0:ℝ) ≤ C*n)]
  · apply (series_bound (L^2) B (D*n*(L:ℝ)^2) (by positivity) V h₂).trans
    rw [div_le_iff₀ (by positivity),Nat.cast_pow]
    linarith [show (0:ℝ) ≤ D*n by positivity]

lemma include_final (h : ℕ → ℕ) (k L : ℕ) :
    (h k : ℝ)^2 + (∑ j ∈ range k, if L < h j then (h j:ℝ)^2 else 0) ≤
    (L:ℝ)^2 + ∑ j ∈ range (k+1), if L < h j then (h j:ℝ)^2 else 0 := by
  rw [sum_range_succ]
  split
  · linarith [sq_nonneg (L:ℝ)]
  · rename_i hn
    have hl : (h k:ℝ) ≤ L := by exact_mod_cast (le_of_not_gt hn)
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (h k)) hl 2]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379395
lemma log_power (k : ℕ) (c s : ℝ) (hs : 0 < s) :
    Tendsto (fun x : ℕ => (c * Real.log x)^k / (x:ℝ)^s) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c^k)
  simpa only [Function.comp_def,Pi.div_apply,Real.rpow_natCast,mul_zero,mul_pow,
    mul_div_assoc] using h

lemma small_endpoint :
    ∀ᶠ n : ℕ in atTop, (↑((Nat.log 2 n)^2):ℝ)^2 ≤ n := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := log_power 4 (1/Real.log 2) 1 (by norm_num)
  simp only [Real.rpow_one] at h
  filter_upwards [eventually_gt_atTop 1,
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hs
  have hp := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 n))
    (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast hp)
  rw [Real.log_pow] at hh
  have hb : (Nat.log 2 n:ℝ) ≤ 1 / Real.log 2 * Real.log n := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hl]
    exact hh
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < n),one_mul] at hs
  rw [Nat.cast_pow,← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hb 4).trans hs.le

/-- A linear upper bound, including the entire gap that crosses the endpoint. -/
lemma linear_bound (h₁ : H1) (h₂ : H2) :
    let p := Nat.nth Nat.Prime
    let h := fun j => (p (j+1) - p j) / 2
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      1 + (h (n.primeCounting-1):ℝ)^2 +
        (∑ j ∈ range (n.primeCounting-1),
          if (Nat.log 2 n)^2 < h j then (h j:ℝ)^2 else 0) ≤ A * n := by
  intro p h
  obtain ⟨C,hc,hC⟩ := h₁
  obtain ⟨D,hd,hD⟩ := h₂
  refine ⟨2+2*(2*C+D),by positivity,?_⟩
  filter_upwards [hC,hD,small_endpoint,eventually_ge_atTop 2] with n hcn hdn he hn
  let L := (Nat.log 2 n)^2
  let V := fun H : ℕ =>
    (((range (2*n)).filter fun x => (Ioc x (x+H)).filter Nat.Prime = ∅).card : ℝ)
  have hv := both_scales L (2*n) n C D hc hd V (fun _ => Nat.cast_nonneg _) hcn hdn
  have hs := sweep n.primeCounting L (2*n) (endpoint n hn)
  have hπ : 1 ≤ n.primeCounting :=
    le_trans (by decide : 1 ≤ Nat.primeCounting 2) (Nat.monotone_primeCounting hn)
  have hf := include_final h (n.primeCounting-1) L
  rw [Nat.sub_add_cancel hπ] at hf
  have hh : (∑ j ∈ range n.primeCounting, if L < h j then (h j:ℝ)^2 else 0) ≤
      2 * ((2*C+D)*n) := hs.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  rw [add_assoc]
  apply (add_le_add_right hf 1).trans
  apply (add_le_add_right (add_le_add he hh) 1).trans
  linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]

theorem main : H1 → H2 → OMA.R_oeis_a051699_R1.H2 := by
  intro h₁ h₂
  obtain ⟨A,hA,ha⟩ := linear_bound h₁ h₂
  unfold OMA.R_oeis_a051699_R1.H2
  rw [isLittleO_iff]
  intro ε hε
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ha,ht.eventually (eventually_ge_atTop (A/ε))] with n hn hl
  have he : A ≤ Real.log n * ε := (div_le_iff₀ hε).mp hl
  have hx := Real.log_natCast_nonneg n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg _,abs_of_nonneg (by positivity : (0:ℝ) ≤ n*Real.log n)]
  · exact hn.trans (by linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)])
  · exact add_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> positivity)
end OMA.R_oeis_a051699_R1_H2_R1
