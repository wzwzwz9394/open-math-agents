import OMAStatements.S_arxiv_2505_04543
import Mathlib

/-!
Adapted under the MIT License from 1337isnot1337/solved-conjectures
(https://github.com/1337isnot1337/solved-conjectures, commit addcbdd4017deebb156054e853da7d482a78dd1d,
lean/Conjectures/PCFResult.lean and its 200 transitive dependencies, MIT License).
Copyright (c) 2026 1337isnot1337/solved-conjectures contributors.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, subject to the MIT License notice.
Single-file Lean 4.33.1 proof bridging PCF.conjecture7 to OMA.S_arxiv_2505_04543.main.
-/

-- === Conjectures.PCFDefs ===
section
namespace PCF
open Finset
variable {V C : Type}
structure Simple (N : V → Finset V) : Prop where
  symm : ∀ {x y}, y ∈ N x → x ∈ N y
  loopless : ∀ x, x ∉ N x
structure Proper (N : V → Finset V) (A : V → Finset C) (f : V → Option C) : Prop where
  listed : ∀ x c, f x = some c → c ∈ A x
  diff : ∀ x y c, y ∈ N x → f x = some c → f y ≠ some c
variable [DecidableEq V] [DecidableEq C]
def singles (f : V → Option C) (S : Finset V) :=
  S.filter fun x => f x ≠ none ∧ ∀ y ∈ S, f y = f x → y = x
def holes (f : V → Option C) (S : Finset V) :=
  S.filter fun x => f x = none
def nonsingles (f : V → Option C) (S : Finset V) :=
  S \ (holes f S ∪ singles f S)
def incidence (T : Finset (Finset V)) (x : V) := T.filter fun S => x ∈ S
structure Data (N : V → Finset V) (A : V → Finset C) (T B : Finset (Finset V))
    (Q L M : ℕ) (K ξ : ℝ) : Prop where
  simple : Simple N
  degree : ∀ x, (N x).card ≤ Q
  lists : ∀ x, (A x).card = Q
  tests : ∀ S ∈ T, K * Real.log Q ≤ (S.card:ℝ) ∧ S.card ≤ Q
  test_inc : ∀ x, (incidence T x).card ≤ Q
  small : ∀ S ∈ B, S.card ≤ L
  small_inc : ∀ x, (incidence B x).card ≤ M
  size : L ≤ Q
  count : M ≤ Q
  budget : (M:ℝ) * (L:ℝ)^3 ≤ ξ * (Q:ℝ)^2
structure Good (N : V → Finset V) (A : V → Finset C) (T B : Finset (Finset V))
    (γ : ℝ) (f : V → Option C) : Prop where
  proper : Proper N A f
  small : ∀ S ∈ B, (nonsingles f S).card ≤ 2
  tests : ∀ S ∈ T, ((holes f S).card:ℝ) + γ * S.card ≤ (singles f S).card
def Partial (γ ξ K : ℝ) (Q₀ : ℕ) : Prop :=
  ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (N : V → Finset V) (A : V → Finset C) (T B : Finset (Finset V)) (Q L M : ℕ),
    Q₀ ≤ Q → Data N A T B Q L M K ξ → ∃ f, Good N A T B γ f
end PCF
end

-- === Conjectures.CliqueFreePackingSampling ===
section
namespace CliqueFreePacking.Sampling
open Finset Real
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {p w : I → ℝ} {D c L : ℝ}
def law (p : I → ℝ) (ω : I → Bool) : ℝ :=
  ∏ i, if ω i then p i else 1 - p i
omit [DecidableEq I] in
theorem law_nonneg (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (ω : I → Bool) :
    0 ≤ law p ω := by
  apply prod_nonneg
  intro i _
  split
  · exact hp i
  · exact sub_nonneg.mpr (hp' i)
private theorem factor (g : I → Bool → ℝ) :
    (∑ ω : I → Bool, ∏ i, g i (ω i)) = ∏ i, (g i true + g i false) := by
  rw [← Fintype.prod_sum g]
  simp only [Fintype.sum_bool]
theorem law_sum (p : I → ℝ) : ∑ ω, law p ω = 1 := by
  simpa [law] using factor (fun i b => if b then p i else 1 - p i)
def loss (w : I → ℝ) (ω : I → Bool) : ℝ :=
  ∑ i, if ω i then w i else 0
private theorem exp_chord {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    exp x ≤ 1 + (exp 1 - 1) * x := by
  have he := convexOn_exp.2 (Set.mem_univ 1) (Set.mem_univ 0) h (sub_nonneg.mpr h')
    (show x + (1-x) = 1 by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, exp_zero] at he
  linarith
private theorem moment (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D) (hd : ∀ i, D * w i ≤ 1) :
    ∑ ω, law p ω * exp (D * loss w ω) ≤ exp ((exp 1 - 1) * D * ∑ i, w i * p i) := by
  let g (i : I) (b : Bool) :=
    (if b then p i else 1 - p i) * exp (D * if b then w i else 0)
  have he (ω : I → Bool) : law p ω * exp (D * loss w ω) = ∏ i, g i (ω i) := by
    rw [law, loss, mul_sum, exp_sum, ← prod_mul_distrib]
  simp_rw [he]
  rw [factor g, mul_sum, exp_sum]
  simp only [g, Bool.false_eq_true, ↓reduceIte, mul_zero, exp_zero, mul_one]
  apply prod_le_prod
  · exact fun i _ => add_nonneg (mul_nonneg (hp i) (exp_pos _).le) (sub_nonneg.mpr (hp' i))
  intro i _
  apply le_trans _ (add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left (exp_chord (mul_nonneg hD (hw i)) (hd i)) (hp i)]
theorem loss_tail (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D) (hd : ∀ i, D * w i ≤ 1) (t : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => t < loss w ω), law p ω ≤
      exp (D * ((exp 1 - 1) * (∑ i, w i * p i) - t)) := by
  rw [mul_sub, exp_sub, le_div_iff₀ (exp_pos _), sum_mul]
  calc
    _ ≤ ∑ ω ∈ univ.filter (fun ω => t < loss w ω), law p ω * exp (D * loss w ω) := by
      refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
        (law_nonneg hp hp' ω)
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hω).2.le hD
    _ ≤ ∑ ω, law p ω * exp (D * loss w ω) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun ω _ _ => mul_nonneg (law_nonneg hp hp' ω) (exp_pos _).le)
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm D]
      exact moment hp hp' hw hD hd
theorem loss_bound (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D) (hd : ∀ i, D * w i ≤ 1)
    (hm : ∑ i, w i * p i ≤ c / 4) :
    ∑ ω ∈ univ.filter (fun ω => c / 2 < loss w ω), law p ω ≤
      exp (-(3 - exp 1) * c * D / 4) := by
  refine (loss_tail hp hp' hw hD hd _).trans (exp_le_exp.mpr ?_)
  have he : 0 ≤ exp 1 - 1 := by linarith [add_one_le_exp 1]
  linarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hD he)]
theorem law_independent (p : I → ℝ) (S : Finset I) (A B : Finset (I → Bool))
    (hA : ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → ω ∈ A → ω' ∈ A)
    (hB : ∀ ω ω', (∀ i ∉ S, ω i = ω' i) → ω ∈ B → ω' ∈ B) :
    ∑ ω ∈ A ∩ B, law p ω = (∑ ω ∈ A, law p ω) * ∑ ω ∈ B, law p ω := by
  let swap (z : (I → Bool) × (I → Bool)) :=
    (fun i => if i ∈ S then z.1 i else z.2 i, fun i => if i ∈ S then z.2 i else z.1 i)
  have inv (z) : swap (swap z) = z := by
    ext i <;> by_cases hi : i ∈ S <;> simp [swap, hi]
  have hmul (U V : Finset (I → Bool)) :
      (∑ ω ∈ U, law p ω) * ∑ ω ∈ V, law p ω =
      ∑ z ∈ U ×ˢ V, law p z.1 * law p z.2 := by
    rw [sum_product, sum_mul_sum]
  rw [← mul_one (∑ ω ∈ A ∩ B, law p ω), ← law_sum p, hmul, hmul]
  refine sum_bij' (fun z _ => swap z) (fun z _ => swap z) ?_ ?_ (fun z _ => inv z)
    (fun z _ => inv z) ?_
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp (mem_product.mp hz).1
    exact mem_product.mpr ⟨hA _ _ (fun i hi => by simp [swap, hi]) ha,
      hB _ _ (fun i hi => by simp [swap, hi]) hb⟩
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_inter.mpr ⟨hA _ _ (fun i hi => by simp [swap, hi]) ha,
      hB _ _ (fun i hi => by simp [swap, hi]) hb⟩, mem_univ _⟩
  intro z _
  unfold law
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [swap, hi, mul_comm]
theorem empty_exact (p : I → ℝ) (X : Finset I) :
    ∑ ω ∈ univ.filter (fun ω : I → Bool => ∀ i ∈ X, ω i = false), law p ω =
      ∏ i ∈ X, (1 - p i) := by
  let g (i : I) (b : Bool) := if b then (if i ∈ X then 0 else p i) else 1 - p i
  have he (ω : I → Bool) :
      (if ∀ i ∈ X, ω i = false then law p ω else 0) = ∏ i, g i (ω i) := by
    by_cases h : ∀ i ∈ X, ω i = false
    · rw [if_pos h, law]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ X
      · simp [g, h i hi]
      · simp [g, hi]
    rw [if_neg h]
    push Not at h
    obtain ⟨i,hi,hb⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [g, hi, hb])).symm
  have hh (i) : g i true + g i false = if i ∈ X then 1 - p i else 1 := by
    by_cases hi : i ∈ X <;> simp [g, hi]
  rw [sum_filter]
  simp_rw [he]
  rw [factor g]
  simp_rw [hh]
  rw [← prod_filter, filter_mem_eq_of_subset (subset_univ X)]
theorem empty_bound (p : I → ℝ) (hp' : ∀ i, p i ≤ 1) (X : Finset I) :
    ∑ ω ∈ univ.filter (fun ω : I → Bool => ∀ i ∈ X, ω i = false), law p ω ≤
      exp (-(∑ i ∈ X, p i)) := by
  rw [empty_exact, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod (fun i _ => sub_nonneg.mpr (hp' i)) fun i _ => ?_
  linarith [add_one_le_exp (-p i)]
theorem empty_rectangle (X : Finset I) (h : ℕ) (hL : 0 ≤ L)
    (hp' : ∀ i, L * w i ≤ 1) (hm : c * h / 2 ≤ ∑ i ∈ X, w i) :
    ∑ ω ∈ univ.filter (fun ω : I → Bool => ∀ i ∈ X, ω i = false), law (fun i => L * w i) ω ≤
      exp (-L * c * h / 2) := by
  refine (empty_bound _ hp' X).trans (exp_le_exp.mpr ?_)
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hm hL]
theorem empty_rectangle_exposed (X : Finset I) (E : Finset (I → Bool))
    (hE : ∀ ω ω', (∀ i ∉ X, ω i = ω' i) → ω ∈ E → ω' ∈ E)
    (h : ℕ) (hL : 0 ≤ L) (hw : ∀ i, 0 ≤ w i)
    (hp' : ∀ i, L * w i ≤ 1) (hm : c * h / 2 ≤ ∑ i ∈ X, w i) :
    ∑ ω ∈ (univ.filter (fun ω : I → Bool => ∀ i ∈ X, ω i = false)) ∩ E, law (fun i => L * w i) ω ≤
      exp (-L * c * h / 2) * ∑ ω ∈ E, law (fun i => L * w i) ω := by
  rw [law_independent _ X _ E _ hE]
  · exact mul_le_mul_of_nonneg_right (empty_rectangle X h hL hp' hm)
      (sum_nonneg fun ω _ => law_nonneg (fun i => mul_nonneg hL (hw i)) hp' ω)
  intro ω ω' hω h
  exact mem_filter.mpr ⟨mem_univ _, fun i hi => (hω i hi).symm.trans ((mem_filter.mp h).2 i hi)⟩
section Resource
variable {A : Type*} (s : Finset A) (N : A → Finset I) (v : A → ℝ)
def neighborLoss (ω : I → Bool) : ℝ :=
  ∑ a ∈ s, v a * ∑ i ∈ N a, if ω i then (1 : ℝ) else 0
private def coefficient (i : I) := ∑ a ∈ s.filter (fun a => i ∈ N a), v a
private theorem regroup (g : I → ℝ) :
    ∑ i, coefficient s N v i * g i = ∑ a ∈ s, v a * ∑ i ∈ N a, g i := by
  simp_rw [coefficient, sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, filter_mem_eq_of_subset (subset_univ (N a)), mul_sum]
private theorem regroup_loss (ω : I → Bool) :
    loss (coefficient s N v) ω = neighborLoss s N v ω := by
  simpa [loss, neighborLoss, mul_ite] using regroup s N v (fun i => if ω i then 1 else 0)
theorem neighbor_loss_bound (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hv : ∀ a ∈ s, 0 ≤ v a) (hD : 0 ≤ D) (hd : ∀ a ∈ s, D * v a ≤ 1)
    (matching : ∀ a ∈ s, ∀ b ∈ s, ∀ i ∈ N a, i ∈ N b → a = b)
    (hm : ∑ a ∈ s, v a * ∑ i ∈ N a, p i ≤ c / 4) :
    ∑ ω ∈ univ.filter (fun ω => c / 2 < neighborLoss s N v ω), law p ω ≤
      exp (-(3 - exp 1) * c * D / 4) := by
  simp_rw [← regroup_loss]
  refine loss_bound hp hp' (fun i => sum_nonneg fun a ha => hv a (mem_filter.mp ha).1)
    hD ?_ ((regroup s N v p).trans_le hm)
  intro i
  unfold coefficient
  by_cases h : (s.filter fun a => i ∈ N a).Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨hs,hi⟩ := mem_filter.mp ha
    rw [sum_eq_single_of_mem a ha]
    · exact hd a hs
    intro b hb hne
    obtain ⟨hb',hi'⟩ := mem_filter.mp hb
    exact (hne (matching b hb' a hs i hi' hi)).elim
  simp [not_nonempty_iff_eq_empty.mp h]
def unavailable (ω : I → Bool) : ℝ :=
  ∑ a ∈ s.filter (fun a => ∃ i ∈ N a, ω i = true), v a
omit [Fintype I] [DecidableEq I] in
theorem unavailable_le (hv : ∀ a ∈ s, 0 ≤ v a) (ω : I → Bool) :
    unavailable s N v ω ≤ neighborLoss s N v ω := by
  rw [unavailable, sum_filter, neighborLoss]
  refine sum_le_sum fun a ha => ?_
  have h0 (i : I) (_ : i ∈ N a) : (0 : ℝ) ≤ if ω i then (1 : ℝ) else 0 := by
    split <;> norm_num
  split
  · rename_i h
    obtain ⟨i,hi,hb⟩ := h
    have hh := single_le_sum h0 hi
    rw [if_pos hb] at hh
    exact le_mul_of_one_le_right (hv a ha) hh
  exact mul_nonneg (hv a ha) (sum_nonneg h0)
end Resource
theorem resource_loss_bound (s : Finset I) (N : I → Finset I)
    (hw : ∀ i, 0 ≤ w i) (hL : 0 ≤ L) (hp' : ∀ i, L * w i ≤ 1)
    (hD : 0 ≤ D) (hd : ∀ a ∈ s, D * w a ≤ 1)
    (matching : ∀ a ∈ s, ∀ b ∈ s, ∀ i ∈ N a, i ∈ N b → a = b)
    (hm : L * ∑ a ∈ s, w a * ∑ i ∈ N a, w i ≤ c / 4) :
    ∑ ω ∈ univ.filter (fun ω => c / 2 < unavailable s N w ω), law (fun i => L * w i) ω ≤
      exp (-(3 - exp 1) * c * D / 4) := by
  have hp (i) := mul_nonneg hL (hw i)
  have hv (i) (_ : i ∈ s) := hw i
  have he : ∑ a ∈ s, w a * ∑ i ∈ N a, L * w i ≤ c / 4 := by
    refine le_trans (le_of_eq ?_) hm
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, mul_left_comm]
  refine le_trans ?_ (neighbor_loss_bound s N w hp hp' hv hD hd matching he)
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => law_nonneg hp hp' ω)
  exact monotone_filter_right _ (fun ω _ h => lt_of_lt_of_le h (unavailable_le s N w hv ω))
end
end CliqueFreePacking.Sampling
end

-- === Conjectures.CliqueFreePackingEntropy ===
section
namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section
def charge (m : ℝ) := m * log m - m + 1
def entropy (k x : ℝ) :=
  if x ≤ 1/k then 0 else x * log (k*x) - x + 1/k
def slope (k x : ℝ) := if x ≤ 1/k then 0 else log (k*x)
variable {k x m c : ℝ}
theorem charge_nonneg (hm : 0 ≤ m) : 0 ≤ charge m := by
  rcases hm.eq_or_lt with h|h
  · simp [charge,← h]
  have t := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) hm
  rw [mul_sub,mul_one,mul_inv_cancel₀ h.ne'] at t
  unfold charge
  linarith
theorem charge_upper (hm : 0 ≤ m) : charge m ≤ (m-1)^2 := by
  rcases hm.eq_or_lt with h|h
  · simp [charge,← h]
  unfold charge
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) hm]
private theorem full_nonneg (hk : 0 < k) (hx : 0 ≤ x) :
    0 ≤ x * log (k*x) - x + 1/k := by
  have h := charge_nonneg (mul_nonneg hk.le hx)
  apply le_of_mul_le_mul_left _ hk
  rw [mul_zero,mul_add,mul_div_cancel₀ _ hk.ne']
  unfold charge at h
  linarith
theorem entropy_nonneg (hk : 0 < k) (hx : 0 ≤ x) : 0 ≤ entropy k x := by
  unfold entropy
  split
  · exact le_rfl
  exact full_nonneg hk hx
theorem slope_nonneg (hk : 0 < k) (x : ℝ) : 0 ≤ slope k x := by
  unfold slope
  split
  · exact le_rfl
  next h =>
    apply log_nonneg
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp (le_of_not_ge h)
theorem entropy_scale (hk : 0 < k) (hx : 0 ≤ x) (hc : 1 ≤ c) :
    entropy k (c*x) ≤ c * entropy k x + c*x*log c := by
  have hc' := zero_lt_one.trans_le hc
  by_cases hy : c*x ≤ 1/k
  · rw [entropy,if_pos hy]
    exact add_nonneg (mul_nonneg hc'.le (entropy_nonneg hk hx))
      (mul_nonneg (mul_nonneg hc'.le hx) (log_nonneg hc))
  have hy' := lt_of_not_ge hy
  have hx' := pos_of_mul_pos_right ((by positivity : 0 < 1/k).trans hy') hc'.le
  rw [entropy,if_neg hy,entropy,show k*(c*x) = c*(k*x) by ring,
    log_mul hc'.ne' (mul_pos hk hx').ne']
  split
  next h =>
    have hsmall : k*x ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hk).mp h
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc'.le hx)
      (log_nonpos (mul_nonneg hk.le hx) hsmall)]
  next =>
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 1/k by positivity)]
theorem entropy_multiplier (hk : 0 < k) (hx : 0 < x) (hm : 0 ≤ m) :
    entropy k (x*m) ≤ entropy k x + slope k x * x * (m-1) + x * charge m := by
  by_cases small : x ≤ 1/k
  · rw [entropy,entropy,slope,if_pos small,if_pos small]
    split
    · linarith [mul_nonneg hx.le (charge_nonneg hm)]
    next h =>
      have large := lt_of_not_ge h
      have hm' := pos_of_mul_pos_right ((by positivity : 0 < 1/k).trans large) hx.le
      have hsmall : k*x ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hk).mp small
      have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (mul_pos hk hx))
        (mul_nonneg hx.le hm)
      have hpen := mul_le_mul_of_nonpos_right large.le (sub_nonpos.mpr hsmall)
      rw [mul_sub (1/k),one_div,← mul_assoc,inv_mul_cancel₀ hk.ne'] at hpen
      rw [show k*(x*m) = k*x*m by ring,log_mul (mul_pos hk hx).ne' hm'.ne',charge,one_div]
      linarith
  have eq : entropy k x + slope k x * x * (m-1) + x * charge m =
      x*m * log (k*(x*m)) - x*m + 1/k := by
    rw [entropy,slope,if_neg small,if_neg small,charge]
    rcases hm.eq_or_lt with h|h
    · rw [← h]; ring
    rw [show k*(x*m) = k*x*m by ring,log_mul (mul_pos hk hx).ne' h.ne']
    ring
  rw [eq,entropy]
  split
  · exact full_nonneg hk (mul_nonneg hx.le hm)
  exact le_rfl
def mean {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) := ∑ ω, w ω * f ω
section Adjustment
variable {Ω : Type*} [Fintype Ω] {w M : Ω → ℝ} {L : ℝ}
theorem mean_entropy (hk : 0 < k) (hx : 0 < x) (hc : 1 ≤ c)
    (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hm : ∀ ω, 0 ≤ M ω) (hm' : mean w M ≤ 1)
    (hcst : mean w (fun ω => charge (M ω)) ≤ L) :
    mean w (fun ω => entropy k (c*(x*M ω))) ≤ c*(entropy k x + x*(L+log c)) := by
  let z := slope k x * x
  have hz : 0 ≤ z := mul_nonneg (slope_nonneg hk _) hx.le
  have hc' := zero_lt_one.trans_le hc
  have hlog := log_nonneg hc
  calc
    _ ≤ ∑ ω, (w ω * (c*(entropy k x-z)) + w ω*M ω*(c*z+c*x*log c) +
        w ω * charge (M ω) * (c*x)) := by
      refine sum_le_sum fun ω _ => ?_
      have h := (entropy_scale hk (mul_nonneg hx.le (hm ω)) hc).trans
        (add_le_add (mul_le_mul_of_nonneg_left (entropy_multiplier hk hx (hm ω)) hc'.le) le_rfl)
      exact (mul_le_mul_of_nonneg_left h (hw ω)).trans_eq (by unfold z; ring)
    _ = c*(entropy k x-z) + mean w M*(c*z+c*x*log c) +
        mean w (fun ω => charge (M ω)) * (c*x) := by
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,hw',one_mul]
      rfl
    _ ≤ c*(entropy k x-z) + 1*(c*z+c*x*log c) + L*(c*x) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm' (by positivity)))
        (mul_le_mul_of_nonneg_right hcst (by positivity))
    _ = _ := by ring
end Adjustment
section Proposals
variable {I : Type*} {q : I → ℝ} {θ s : ℝ}
def idleMass (q : I → ℝ) (A : Finset I) := ∏ i ∈ A, (1-q i)
theorem idle_bounds (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) (A : Finset I) :
    let s := ∑ i ∈ A, q i
    1-s ≤ idleMass q A ∧ idleMass q A ≤ 1-s+s^2 ∧
    0 ≤ idleMass q A ∧ idleMass q A ≤ 1 := by
  induction A using Finset.induction_on with
  | empty => simp [idleMass]
  | @insert i A hi ih =>
    obtain ⟨lo,up,hp,ht⟩ := ih
    have hs := sum_nonneg (s:=A) (fun j _ => hq j)
    have h₁ := mul_le_mul_of_nonneg_left lo (hq i)
    have h₂ := mul_le_mul_of_nonneg_left ht (hq i)
    dsimp only
    rw [sum_insert hi,show idleMass q (insert i A) = (1-q i)*idleMass q A by
      unfold idleMass; rw [prod_insert hi]]
    refine ⟨by linarith,?_,mul_nonneg (sub_nonneg.mpr (hq' i)) hp,?_⟩
    · nlinarith [mul_nonneg (hq i) hs]
    · linarith [mul_nonneg (hq i) hp]
private theorem log_error (h' : s ≤ 1/2) :
    -log (1-s) ≤ s + 2*s^2 := by
  have hs : 0 < 1-s := by linarith
  have hdiv : 1/(1-s) ≤ 1+s+2*s^2 := by
    rw [div_le_iff₀ hs]
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-2*s by linarith)]
  rw [one_div] at hdiv
  linarith [one_sub_inv_le_log_of_pos hs]
theorem proposal_scale (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    {U N : Finset I} (hU : ∑ i ∈ U, q i = θ) (hN : ∑ i ∈ N, q i = s)
    (ht : θ ≤ 1/2) (hs : s ≤ 1/2) :
    let c := (idleMass q N * (1-θ)^2)⁻¹
    1 ≤ c ∧ log c ≤ s + 2*θ + 2*s^2 + 4*θ^2 ∧
    (1-θ) * idleMass q U * idleMass q N * c ≤ 1+2*θ^2 := by
  have hθ : 0 ≤ θ := by rw [← hU]; exact sum_nonneg (fun i _ => hq i)
  have h₁ : 0 < 1-θ := by linarith
  have h₂ : 0 < 1-s := by linarith
  obtain ⟨_,u,_⟩ := idle_bounds hq hq' U
  obtain ⟨lo,_,_,hi⟩ := idle_bounds hq hq' N
  rw [hU] at u
  rw [hN] at lo
  have hn := h₂.trans_le lo
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply (one_le_inv₀ (by positivity)).mpr
    exact (mul_le_of_le_one_left (sq_nonneg _) hi).trans (by nlinarith)
  · rw [log_inv,log_mul hn.ne' (by positivity),log_pow,Nat.cast_ofNat]
    linarith [log_le_log h₂ lo,log_error hs,log_error ht]
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have hu : idleMass q U ≤ (1+2*θ^2)*(1-θ) := by
      nlinarith [mul_nonneg (sq_nonneg θ) (show 0 ≤ 1-2*θ by linarith)]
    linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg h₁.le hn.le)]
end Proposals
section Cell
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    {w M : Ω → ℝ} {q : I → ℝ} {θ s L : ℝ}
def quiet (A : Finset I) (ω : I → Bool) := ∀ i ∈ A, ω i = false
theorem quiet_mean (q : I → ℝ) {U N : Finset I} (hd : Disjoint U N) (v : ℝ) :
    mean (law q) (fun ω => if quiet U ω ∧ quiet N ω then v else 0) =
      idleMass q U * idleMass q N * v := by
  have eq : (univ.filter fun ω : I → Bool => quiet U ω ∧ quiet N ω) =
      (univ.filter fun ω : I → Bool => ∀ i ∈ U ∪ N, ω i = false) := by
    ext ω
    constructor
    · exact fun h => mem_filter.mpr ⟨mem_univ _,Finset.forall_mem_union.mpr (mem_filter.mp h).2⟩
    exact fun h => mem_filter.mpr ⟨mem_univ _,Finset.forall_mem_union.mp (mem_filter.mp h).2⟩
  simp only [mean,mul_ite,mul_zero,← sum_filter,← sum_mul]
  rw [eq,empty_exact,prod_union hd]
  rfl
def provisional (k θ x : ℝ) (w M : Ω → ℝ) (q : I → ℝ) (U N : Finset I) :=
  let c := (idleMass q N * (1-θ)^2)⁻¹
  mean w fun z => mean (law q) fun ω =>
    if quiet U ω ∧ quiet N ω then entropy k (c*(x*M z)) else 0
theorem provisional_entropy (hk : 0 < k) (hx : 0 < x)
    (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hm : ∀ ω, 0 ≤ M ω) (hm' : mean w M ≤ 1)
    (hcst : mean w (fun ω => charge (M ω)) ≤ L)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    {U N : Finset I} (hd : Disjoint U N) (hU : ∑ i ∈ U, q i = θ) (hN : ∑ i ∈ N, q i = s)
    (ht : θ ≤ 1/2) (hs : s ≤ 1/2) :
    (1-θ)*provisional k θ x w M q U N ≤
      (1+2*θ^2)*(entropy k x + x*(L + (s + 2*θ + 2*s^2 + 4*θ^2))) := by
  let c := (idleMass q N * (1-θ)^2)⁻¹
  obtain ⟨hc,hlog,mass⟩ := proposal_scale hq hq' hU hN ht hs
  have hA := mean_entropy hk hx hc hw hw' hm hm' hcst
  have hP : 0 ≤ (1-θ) * idleMass q U * idleMass q N :=
    mul_nonneg (mul_nonneg (by linarith) (idle_bounds hq hq' U).2.2.1)
      (idle_bounds hq hq' N).2.2.1
  have hL : 0 ≤ L := le_trans (sum_nonneg fun ω _ =>
    mul_nonneg (hw ω) (charge_nonneg (hm ω))) hcst
  have cost : 0 ≤ entropy k x + x*(L + log c) :=
    add_nonneg (entropy_nonneg hk hx.le) (mul_nonneg hx.le (add_nonneg hL (log_nonneg hc)))
  calc
    _ = (1-θ)*idleMass q U*idleMass q N *
        mean w (fun z => entropy k (c*(x*M z))) := by
      unfold provisional
      simp_rw [quiet_mean q hd]
      simp only [mean,mul_sum]
      exact sum_congr rfl fun _ _ => by unfold c; ring
    _ ≤ (1-θ)*idleMass q U*idleMass q N * (c*(entropy k x + x*(L + log c))) :=
      mul_le_mul_of_nonneg_left hA hP
    _ ≤ (1+2*θ^2)*(entropy k x + x*(L + log c)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right mass cost
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) hx.le)) (by positivity)
end Cell
end
end CliqueFreePacking.Drift
end

-- === Conjectures.CliqueFreePackingConcentration ===
section
namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] {p c : I → ℝ} {t : ℝ} {f : (I → Bool) → ℝ}
def Oscillation (c : I → ℝ) (f : (I → Bool) → ℝ) : Prop :=
  ∀ i (ω ω' : I → Bool), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i
private def put (i : I) (b : Bool) (ω : I → Bool) : I → Bool :=
  fun j => if j = i then b else ω j
private def smooth (p : I → ℝ) (i : I) (f : (I → Bool) → ℝ) (ω : I → Bool) :=
  p i * f (put i true ω) + (1-p i)*f (put i false ω)
private theorem put_twice (i : I) (a b : Bool) (ω : I → Bool) :
    put i a (put i b ω) = put i a ω := by
  ext j
  by_cases h : j = i <;> simp [put,h]
private theorem smooth_osc (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (i : I) : Oscillation c (smooth p i f) := by
  intro j ω ω' hagree
  have step (b : Bool) := h j (put i b ω) (put i b ω') (by
    intro a ha
    simp only [put,hagree a ha])
  obtain ⟨a,a'⟩ := abs_le.mp (step true)
  obtain ⟨b,b'⟩ := abs_le.mp (step false)
  have hq := sub_nonneg.mpr (hp' i)
  unfold smooth
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a (hp i),mul_le_mul_of_nonneg_left b hq]
  linarith only [mul_le_mul_of_nonneg_left a' (hp i),mul_le_mul_of_nonneg_left b' hq]
variable [Fintype I]
private theorem double_sum (i : I) (g : (I → Bool) → ℝ) :
    2*(∑ ω, g ω) = ∑ ω, (g (put i true ω) + g (put i false ω)) := by
  let flip := fun ω : I → Bool => put i (!ω i) ω
  have inv (ω) : flip (flip ω) = ω := by
    ext j
    by_cases h : j = i <;> simp [flip,put,h]
  have eq : ∑ ω, g ω = ∑ ω, g (flip ω) := by
    refine sum_bij' (fun ω _ => flip ω) (fun ω _ => flip ω)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun ω _ => inv ω) (fun ω _ => inv ω) ?_
    intro ω _
    rw [inv]
  rw [two_mul]
  calc
    _ = (∑ ω, g ω) + ∑ ω, g (flip ω) := congrArg ((∑ ω, g ω) + ·) eq
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      have back : put i (ω i) ω = ω := by
        ext j
        by_cases h : j = i <;> simp [put,h]
      unfold flip
      cases h : ω i <;> rw [h] at back <;> simp [back,add_comm]
private theorem law_put (p : I → ℝ) (i : I) (b : Bool) (ω : I → Bool) :
    law p (put i b ω) = (if b then p i else 1 - p i) *
      ∏ j ∈ univ.erase i, (if ω j then p j else 1 - p j) := by
  unfold law
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [put]
  exact prod_congr rfl fun j hj => by simp [put,(mem_erase.mp hj).1]
private theorem mean_smooth (p : I → ℝ) (i : I) (f : (I → Bool) → ℝ) :
    mean (law p) (smooth p i f) = mean (law p) f := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  unfold mean
  rw [double_sum i,double_sum i (fun ω => law p ω * f ω)]
  refine sum_congr rfl fun ω _ => ?_
  simp only [law_put,smooth,put_twice,Bool.false_eq_true,↓reduceIte]
  ring
private theorem quadratic {u : ℝ} (hu : |u| ≤ 1) :
    exp u ≤ 1 + u + u^2 := by
  linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le hu)).2]
private theorem two_point {r a b d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ht : 0 ≤ t) (hd : |a-b| ≤ d) (hsmall : t*d ≤ 1) :
    r*exp (t*a) + (1-r)*exp (t*b) ≤
      exp (t^2*(r*d^2)) * exp (t*(r*a+(1-r)*b)) := by
  let u := t*(a-b)
  let s := t*(r*a+(1-r)*b)
  have hu : |u| ≤ t*d := by
    rw [show u = t*(a-b) from rfl,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hd ht
  have hu' := hu.trans hsmall
  have hs := sub_nonneg.mpr hr'
  have left : |(1-r)*u| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hr] : 1-r ≤ 1)).trans hu'
  have right : |-(r*u)| ≤ 1 := by
    rw [abs_neg,abs_mul,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans hu'
  have hvar : (1-r)*u^2 ≤ (t*d)^2 := by
    refine (mul_le_of_le_one_left (sq_nonneg u) (by linarith only [hr] : 1-r ≤ 1)).trans ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h : r * exp ((1-r)*u) + (1-r)*exp (-(r*u)) ≤ exp (t^2*(r*d^2)) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (quadratic left) hr)
      (mul_le_mul_of_nonneg_left (quadratic right) hs)).trans ?_
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left hvar hr]
  have ea : exp (t*a) = exp ((1-r)*u) * exp s := by
    rw [← exp_add]
    unfold u s
    congr 1
    ring
  have eb : exp (t*b) = exp (-(r*u)) * exp s := by
    rw [← exp_add]
    unfold u s
    congr 1
    ring
  rw [ea,eb,← mul_assoc r _ (exp s),← mul_assoc (1-r) _ (exp s),← add_mul]
  exact mul_le_mul_of_nonneg_right h (exp_pos s).le
private theorem smooth_exp (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1) (i : I) :
    mean (law p) (fun ω => exp (t*f ω)) ≤
      exp (t^2*(p i*(c i)^2)) * mean (law p) (fun ω => exp (t*smooth p i f ω)) := by
  rw [← mean_smooth p i (fun ω => exp (t*f ω))]
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (law_nonneg hp hp' ω)
  exact two_point (hp i) (hp' i) ht
    (h i (put i true ω) (put i false ω) (fun j hj => by simp [put,hj])) (hs i)
private theorem bits_mgf (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1)
    (S : Finset I) (locality : ∀ ω ω' : I → Bool, (∀ i ∈ S, ω i = ω' i) → f ω = f ω') :
    mean (law p) (fun ω => exp (t*f ω)) ≤
      exp (t*mean (law p) f + t^2*∑ i ∈ S, p i*(c i)^2) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    let a := f (fun _ => false)
    have eq : f = fun _ => a := funext fun ω => locality ω _ (by simp)
    rw [eq]
    simp only [mean,← sum_mul,law_sum,one_mul,sum_empty,mul_zero,add_zero,le_refl]
  | @insert i S hi ih =>
    have loc (ω ω' : I → Bool) (hag : ∀ j ∈ S, ω j = ω' j) :
        smooth p i f ω = smooth p i f ω' := by
      have step (b : Bool) : f (put i b ω) = f (put i b ω') := by
        apply locality
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simp [put]
        simp only [put,hag j hj]
      unfold smooth
      rw [step,step]
    refine (smooth_exp hp hp' h ht hs i).trans ?_
    have h' := ih (smooth_osc hp hp' h i) loc
    refine (mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans ?_
    rw [mean_smooth,← exp_add,sum_insert hi]
    exact le_of_eq (congrArg exp (by ring))
theorem bounded_mgf (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1) :
    mean (law p) (fun ω => exp (t*f ω)) ≤
      exp (t*mean (law p) f + t^2*∑ i, p i*(c i)^2) :=
  bits_mgf hp hp' h ht hs univ fun _ _ ha =>
    congrArg f (funext fun i => ha i (mem_univ i))
theorem bounded_upper_tail (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1) (r : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => mean (law p) f + r < f ω), law p ω ≤
      exp (t^2*(∑ i, p i*(c i)^2) - t*r) := by
  let m := mean (law p) f
  rw [show t^2*(∑ i, p i*(c i)^2)-t*r =
    t*m + t^2*(∑ i, p i*(c i)^2) - t*(m+r) by ring,
    exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  calc
    _ ≤ ∑ ω ∈ univ.filter (fun ω => m+r < f ω), law p ω * exp (t*f ω) := by
      refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
        (law_nonneg hp hp' ω)
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hω).2.le ht
    _ ≤ ∑ ω, law p ω * exp (t*f ω) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun ω _ _ => mul_nonneg (law_nonneg hp hp' ω) (exp_pos _).le)
    _ ≤ _ := bounded_mgf hp hp' h ht hs
theorem bounded_tail (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1) (r : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => r < |f ω - mean (law p) f|), law p ω ≤
      2 * exp (t^2*(∑ i, p i*(c i)^2) - t*r) := by
  let g := fun ω => -f ω
  have hg : Oscillation c g := by
    intro i ω ω' ha
    rw [show g ω - g ω' = -(f ω - f ω') by unfold g; ring,abs_neg]
    exact h i ω ω' ha
  have mg : mean (law p) g = -mean (law p) f := by simp [mean,g]
  let A := univ.filter (fun ω => mean (law p) f + r < f ω)
  let B := univ.filter (fun ω => mean (law p) g + r < g ω)
  have sub : univ.filter (fun ω => r < |f ω - mean (law p) f|) ⊆ A ∪ B := by
    intro ω hω
    rcases lt_abs.mp (mem_filter.mp hω).2 with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by linarith only [he]⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [mg]
    unfold g
    linarith only [he]
  have hi : 0 ≤ ∑ ω ∈ A ∩ B, law p ω := sum_nonneg fun ω _ => law_nonneg hp hp' ω
  rw [two_mul]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun ω _ _ => law_nonneg hp hp' ω)).trans ?_
  refine (le_add_of_nonneg_right hi).trans ?_
  rw [sum_union_inter]
  exact add_le_add (bounded_upper_tail hp hp' h ht hs r) (bounded_upper_tail hp hp' hg ht hs r)
theorem sparse_tail (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) {C S r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hc : ∀ i, c i ≤ C) (hs : ∑ i, p i * c i ≤ S) :
    ∑ ω ∈ univ.filter (fun ω => r < |f ω - mean (law p) f|), law p ω ≤
      2 * exp (-(r^2 / (4*C*(S+r)))) := by
  have hn (i) : 0 ≤ c i := (abs_nonneg _).trans
    (h i (fun _ => false) (fun _ => false) (fun _ _ => rfl))
  have hS := (sum_nonneg fun i _ => mul_nonneg (hp i) (hn i)).trans hs
  have hv : ∑ i, p i * (c i)^2 ≤ C*S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hC.le)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sq,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc i) (hn i)) (hp i)
  let t := r/(2*C*(S+r))
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ (i) : t*c i ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hc i) ht).trans ?_
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hC.le hS,mul_pos hC hr]
  have h₂ : t*(∑ i, p i * (c i)^2) ≤ r/2 := by
    refine (mul_le_mul_of_nonneg_left hv ht).trans ?_
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hC.le (sq_nonneg r)]
  refine (bounded_tail hp hp' h ht h₁ r).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  have he : -(r^2 / (4*C*(S+r))) = -(t*r/2) := by
    unfold t
    rw [div_mul_eq_mul_div,div_div,sq r,show 2*C*(S+r)*2 = 4*C*(S+r) by ring]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h₂ ht]
end
end CliqueFreePacking.Drift
end

-- === Conjectures.CliqueFreePackingSharpConcentration ===
section
namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
noncomputable section
variable {A I S : Type} {π : S → ℝ} {q : I → ℝ}
def groupLaw [Fintype A] (π : S → ℝ) (ω : A → S) := ∏ a, π (ω a)
def trialLaw [Fintype A] [Fintype I] (π : S → ℝ) (q : I → ℝ)
    (ω : (A → S) × (I → Bool)) := groupLaw π ω.1 * law q ω.2
theorem groupLaw_nonneg [Fintype A] (h0 : ∀ s, 0 ≤ π s) (ω : A → S) :
    0 ≤ groupLaw π ω := prod_nonneg fun _ _ => h0 _
theorem trialLaw_nonneg [Fintype A] [Fintype I] (h0 : ∀ s, 0 ≤ π s)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) (ω : (A → S) × (I → Bool)) :
    0 ≤ trialLaw π q ω := mul_nonneg (groupLaw_nonneg h0 _) (law_nonneg hq hq' _)
variable [Fintype A] [DecidableEq A] [Fintype S]
theorem groupLaw_sum (h1 : ∑ s, π s = 1) :
    ∑ ω : A → S, groupLaw π ω = 1 := by
  unfold groupLaw
  rw [← Fintype.prod_sum (fun _ : A => π)]
  simp [h1]
theorem groupLaw_product (π : S → ℝ) (f : A → S → ℝ) :
    mean (groupLaw π) (fun ω => ∏ a, f a (ω a)) = ∏ a, mean π (f a) := by
  simp only [mean,groupLaw,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun a s => π s * f a s)).symm
theorem groupLaw_at (h1 : ∑ s, π s = 1) (a : A) (f : S → ℝ) :
    mean (groupLaw π) (fun ω => f (ω a)) = mean π f := by
  let g (i : A) (s : S) := if i = a then f s else 1
  have e (ω : A → S) : (∏ i, g i (ω i)) = f (ω a) := by simp [g]
  have e' (i : A) : mean π (g i) = if i = a then mean π f else 1 := by
    by_cases hi : i = a <;> simp [g,hi,mean,h1]
  simpa only [e,e',prod_ite_eq',mem_univ,ite_true] using groupLaw_product π g
variable [Fintype I] [DecidableEq I]
theorem trialLaw_sum (h1 : ∑ s, π s = 1) (q : I → ℝ) :
    ∑ ω : (A → S) × (I → Bool), trialLaw π q ω = 1 := by
  simp only [Fintype.sum_prod_type,trialLaw,← mul_sum,law_sum,mul_one,groupLaw_sum h1]
theorem trialLaw_mean (π : S → ℝ) (q : I → ℝ) (f : (A → S) × (I → Bool) → ℝ) :
    mean (trialLaw π q) f =
      mean (groupLaw π) (fun σ => mean (law q) (fun ω => f (σ,ω))) := by
  simp only [mean,Fintype.sum_prod_type,trialLaw,mul_sum,mul_assoc]
theorem trialLaw_mul (π : S → ℝ) (q : I → ℝ) (f : (A → S) → ℝ)
    (g : (I → Bool) → ℝ) :
    mean (trialLaw π q) (fun ω => f ω.1 * g ω.2) = mean (groupLaw π) f * mean (law q) g := by
  rw [trialLaw_mean]
  unfold mean
  simp_rw [mul_left_comm (law q _) (f _),← mul_sum,← mul_assoc,← sum_mul]
end
end CliqueFreePacking.Sharp
end

-- === Conjectures.CliqueFreePackingSharpFreedman ===
section
namespace CliqueFreePacking.Sharp
open Finset Real Sampling Drift
noncomputable section
variable {S A : Type} [Fintype S] {p : S → ℝ} {t : ℝ}
theorem mean_change (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    {f g : S → ℝ} {d : ℝ} (h : ∀ s, |f s - g s| ≤ d) :
    |mean p f - mean p g| ≤ d := by
  unfold mean
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s:=univ) (g:=fun s => p s*d) fun s _ => ?_).trans_eq ?_
  · rw [← mul_sub,abs_mul,abs_of_nonneg (hp s)]
    exact mul_le_mul_of_nonneg_left (h s) (hp s)
  rw [← sum_mul,hs,one_mul]
private theorem centered (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    {f : S → ℝ} {d : ℝ} (h : ∀ i j, |f i - f j| ≤ d) (ht : 0 ≤ t) (hd : t*d ≤ 1) :
    mean p (fun i => exp (t*f i)) ≤ exp (t^2*d^2) * exp (t*mean p f) := by
  let u (i : S) := t*(f i-mean p f)
  have b (i : S) : |u i| ≤ t*d := by
    have m := mean_change (f:=fun _ => f i) hp hs (h i)
    rw [show mean p (fun _ => f i) = f i by rw [mean,← sum_mul,hs,one_mul]] at m
    rw [show u i = _ from rfl,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left m ht
  have z : mean p u = 0 := by
    simp only [mean,u,mul_left_comm (p _) t,← mul_sum,mul_sub,sum_sub_distrib,
      ← sum_mul,hs,one_mul,sub_self]
  have e (i : S) : exp (u i) ≤ 1 + u i + t^2*d^2 := by
    have le := (abs_le.mp (abs_exp_sub_one_sub_id_le ((b i).trans hd))).2
    have hh := pow_le_pow_left₀ (abs_nonneg _) (b i) 2
    rw [sq_abs,mul_pow] at hh
    linarith
  have m : mean p (fun i => exp (u i)) ≤ exp (t^2*d^2) := by
    refine (sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (e i) (hp i)).trans ?_
    unfold mean at z
    simp only [mul_add,mul_one,sum_add_distrib,z,← sum_mul,hs,one_mul,add_zero]
    rw [add_comm]
    exact add_one_le_exp _
  have fac (i : S) : exp (t*f i) = exp (u i)*exp (t*mean p f) := by
    rw [← exp_add,show u i + t*mean p f = t*f i by unfold u; ring]
  simp only [mean,fac,← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right m (exp_pos _).le
def Changes (c : A → ℝ) (f : (A → S) → ℝ) : Prop :=
  ∀ a (ω ω' : A → S), (∀ j, j ≠ a → ω j = ω' j) → |f ω - f ω'| ≤ c a
variable [DecidableEq A] {c : A → ℝ} {f : (A → S) → ℝ}
private def smooth (p : S → ℝ) (a : A) (f : (A → S) → ℝ) (ω : A → S) :=
  mean p fun s => f (Function.update ω a s)
private theorem change_smooth (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (h : Changes c f) (a : A) : Changes c (smooth p a f) := by
  intro i ω ω' eq
  refine mean_change hp hs fun s => h i _ _ fun j hj => ?_
  by_cases e : j = a
  · simp [e]
  simp [Function.update_of_ne e,eq j hj]
variable [Fintype A]
private theorem mean_smooth (hs : ∑ s, p s = 1) (a : A) (f : (A → S) → ℝ) :
    mean (groupLaw p) (smooth p a f) = mean (groupLaw p) f := by
  let swap : (A → S) × S → (A → S) × S := fun z => (Function.update z.1 a z.2,z.1 a)
  have inv : Function.Involutive swap := by
    intro z
    simp [swap]
  let g (z : (A → S) × S) := groupLaw p z.1 * (p z.2 * f z.1)
  have e (ω : A → S) (s : S) :
      groupLaw p ω * (p s * f (Function.update ω a s)) = g (swap (ω,s)) := by
    have prod : (∏ j ∈ univ.erase a, p (Function.update ω a s j)) =
        ∏ j ∈ univ.erase a, p (ω j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    simp only [g,swap,groupLaw,← mul_prod_erase _ _ (mem_univ a),prod,Function.update_self]
    ring
  have total := Equiv.sum_comp (inv.toPerm) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at total
  change (∑ ω, ∑ s, g (swap (ω,s))) = ∑ ω, ∑ s, g (ω,s) at total
  simp only [← e] at total
  simpa only [g,mean,smooth,← mul_sum,← sum_mul,hs,one_mul] using total
private theorem group_expose (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (h : Changes c f) (ht : 0 ≤ t) (hd : ∀ a, t*c a ≤ 1) (a : A) :
    mean (groupLaw p) (fun ω => exp (t*f ω)) ≤
      exp (t^2*(c a)^2) * mean (groupLaw p) (fun ω => exp (t*smooth p a f ω)) := by
  rw [← mean_smooth hs a (fun ω => exp (t*f ω))]
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (groupLaw_nonneg hp ω)
  exact centered (f:=fun s => f (Function.update ω a s)) hp hs
    (fun _ _ => h a _ _ fun j hj => by simp [Function.update_of_ne hj]) ht (hd a)
private theorem group_moment [Nonempty S] (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (h : Changes c f) (ht : 0 ≤ t) (hd : ∀ a, t*c a ≤ 1)
    (T : Finset A) (locality : ∀ ω ω', (∀ a ∈ T, ω a = ω' a) → f ω = f ω') :
    mean (groupLaw p) (fun ω => exp (t*f ω)) ≤
      exp (t*mean (groupLaw p) f + t^2*∑ a ∈ T, (c a)^2) := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨s⟩ := ‹Nonempty S›
    have e : f = fun _ => f (fun _ => s) := funext fun _ => locality _ _ (by simp)
    rw [e]
    simp only [mean,← sum_mul,groupLaw_sum hs,one_mul,sum_empty,mul_zero,add_zero,le_refl]
  | @insert a T ha ih =>
    have local' (ω ω' : A → S) (eq : ∀ i ∈ T, ω i = ω' i) :
        smooth p a f ω = smooth p a f ω' := by
      unfold smooth
      refine congrArg (mean p) (funext fun s => locality _ _ fun i hi => ?_)
      by_cases e : i = a
      · simp [e]
      simp [Function.update_of_ne e,eq i ((mem_insert.mp hi).resolve_left e)]
    refine (group_expose hp hs h ht hd a).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (change_smooth hp hs h a) local') (exp_pos _).le).trans ?_
    rw [← exp_add,mean_smooth hs,sum_insert ha]
    exact le_of_eq (congrArg exp (by ring))
theorem group_mgf [Nonempty S] (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (h : Changes c f) (ht : 0 ≤ t) (hd : ∀ a, t*c a ≤ 1) :
    mean (groupLaw p) (fun ω => exp (t*f ω)) ≤
      exp (t*mean (groupLaw p) f + t^2*∑ a, (c a)^2) :=
  group_moment hp hs h ht hd univ fun _ _ eq =>
    congrArg f (funext fun i => eq i (mem_univ _))
end
end CliqueFreePacking.Sharp
end

-- === Conjectures.PCFProb ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {S T : Type} [Fintype S] [Fintype T]
def uni (_s : S) : ℝ := (Fintype.card S : ℝ)⁻¹
def avg (f : S → ℝ) := mean uni f
def prob (E : S → Prop) := avg fun s => if E s then 1 else 0
theorem uni_nonneg (s : S) : 0 ≤ uni s := by unfold uni; positivity
theorem uni_sum [Nonempty S] : ∑ s : S, uni s = 1 := by
  have h : (Fintype.card S : ℝ) ≠ 0 := by positivity
  simp [uni, h]
theorem avg_eq (f : S → ℝ) : avg f = (Fintype.card S : ℝ)⁻¹ * ∑ s, f s := by
  simp only [avg, mean, uni, mul_sum]
theorem avg_const [Nonempty S] (a : ℝ) : avg (fun _ : S => a) = a := by
  unfold avg mean
  rw [← sum_mul, uni_sum, one_mul]
theorem avg_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (uni_nonneg s)
theorem avg_add (f g : S → ℝ) : avg (fun s => f s + g s) = avg f + avg g := by
  simp only [avg, mean, mul_add, sum_add_distrib]
theorem avg_mul (a : ℝ) (f : S → ℝ) : avg (fun s => a * f s) = a * avg f := by
  simp only [avg, mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem avg_neg (f : S → ℝ) : avg (fun s => -f s) = -avg f := by
  simp only [avg, mean, mul_neg, sum_neg_distrib]
theorem avg_sum {ι : Type} (U : Finset ι) (f : ι → S → ℝ) :
    avg (fun s => ∑ i ∈ U, f i s) = ∑ i ∈ U, avg (f i) := by
  simp only [avg, mean, mul_sum]
  rw [sum_comm]
theorem avg_equiv (e : S ≃ T) (f : T → ℝ) : avg (fun s => f (e s)) = avg f := by
  rw [avg_eq, avg_eq, Fintype.card_congr e, Equiv.sum_comp e f]
theorem avg_prod (f : S × T → ℝ) : avg f = avg (fun s => avg (fun t => f (s,t))) := by
  simp only [avg_eq, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← mul_sum]
  rw [mul_inv, mul_assoc]
theorem prob_mono {E F : S → Prop} (h : ∀ s, E s → F s) : prob E ≤ prob F := by
  apply avg_mono
  intro s
  by_cases hs : E s
  · simp [hs, h s hs]
  simp [hs]; split <;> norm_num
theorem prob_nonneg (E : S → Prop) : 0 ≤ prob E := by
  exact sum_nonneg fun s _ => mul_nonneg (uni_nonneg s) (by dsimp; split <;> norm_num)
theorem prob_le_one [Nonempty S] (E : S → Prop) : prob E ≤ 1 := by
  calc
    _ ≤ avg (fun _ : S => 1) := avg_mono fun s => by split <;> norm_num
    _ = _ := avg_const _
theorem prob_bind (E : S × T → Prop) :
    prob E = avg (fun s => prob (fun t => E (s,t))) :=
  avg_prod _
end
end PCF
end

-- === Conjectures.PCFProbUnion ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {S T : Type} [Fintype S] [Fintype T]
theorem prob_or (E F : S → Prop) :
    prob (fun s => E s ∨ F s) ≤ prob E + prob F := by
  unfold prob
  rw [← avg_add]
  apply avg_mono
  intro s
  by_cases h : E s <;> by_cases k : F s <;> simp [h,k]
theorem prob_exists {ι : Type} (U : Finset ι) (E : ι → S → Prop) :
    prob (fun s => ∃ i ∈ U, E i s) ≤ ∑ i ∈ U, prob (E i) := by
  unfold prob
  rw [← avg_sum]
  apply avg_mono
  intro s
  dsimp only
  split
  · next h =>
    obtain ⟨i,hi,e⟩ := h
    apply le_trans _ (single_le_sum (f:=fun j => if E j s then (1:ℝ) else 0)
      (fun j _ => by split <;> norm_num) hi)
    simp [e]
  · exact sum_nonneg fun j _ => by split <;> norm_num
theorem prob_condition [Nonempty S] [Nonempty T] (E : S × T → Prop) (B : S → Prop)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s, ¬ B s → prob (fun t => E (s,t)) ≤ b) :
    prob E ≤ prob B + b := by
  rw [prob_bind]
  calc
    _ ≤ avg (fun s => (if B s then 1 else 0) + b) := by
      apply avg_mono
      intro s
      by_cases e : B s
      · simp only [e, ite_true]
        exact (prob_le_one _).trans (le_add_of_nonneg_right hb)
      · simpa only [e, ite_false, zero_add] using h s e
    _ = _ := by rw [avg_add, avg_const]; rfl
theorem prob_equiv (e : S ≃ T) (E : T → Prop) :
    prob (fun s => E (e s)) = prob E := avg_equiv e (fun t => if E t then 1 else 0)
end
end PCF
end

-- === Conjectures.PCFProbSplit ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
def mix (S : Finset V) (u v : V → W) (x : V) := if x ∈ S then v x else u x
theorem avg_mix (S : Finset V) (f : (V → W) → ℝ) [Nonempty W] :
    avg (fun u => avg (fun v => f (mix S u v))) = avg f := by
  let swap (z : (V → W) × (V → W)) := (mix S z.1 z.2,mix S z.2 z.1)
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext x <;> by_cases h : x ∈ S <;> simp [swap,mix,h]
  have e := avg_equiv inv.toPerm (fun z => f z.1)
  rw [avg_prod, avg_prod (fun z : (V → W) × (V → W) => f z.1)] at e
  simp only [avg_const] at e
  exact e
theorem prob_mix (S : Finset V) (E : (V → W) → Prop) [Nonempty W] :
    prob (fun z : (V → W) × (V → W) => E (mix S z.1 z.2)) = prob E := by
  rw [prob_bind]
  exact avg_mix S (fun u => if E u then 1 else 0)
theorem prob_split [Nonempty W] (S : Finset V) (E B : (V → W) → Prop) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ u, ¬ B u →
      prob (fun v : V → W => E (fun x => if x ∈ S then v x else u x)) ≤ b) :
    prob E ≤ prob B + b := by
  rw [← prob_mix S E]
  exact prob_condition _ B hb h
end
end PCF
end

-- === Conjectures.CliqueFreePacking ===
section
namespace CliqueFreePacking
open Finset
open scoped Classical
noncomputable section
section Weights
variable {I J : Type*} {R X : Finset I} {C Y : Finset J} {τ ξ : ℝ}
def mass (w : I → J → ℝ) (X : Finset I) (Y : Finset J) :=
  ∑ i ∈ X, ∑ j ∈ Y, w i j
private theorem transpose (w : I → J → ℝ) (X : Finset I) (Y : Finset J) :
    mass (fun j i => w i j) Y X = mass w X Y := sum_comm
private theorem cut_bound {m x y δ z : ℝ} (hm : 0 < m) (hx : x ≤ m)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hs : x + y ≤ m)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hz : x - x*y/m - δ*x ≤ z) :
    (1-2*δ)*(x-y) ≤ z ∧ (1/2-δ)*x ≤ z := by
  have h₁ : x*y/m ≤ y := by
    rw [div_le_iff₀ hm, mul_comm y]
    exact mul_le_mul_of_nonneg_right hx hy
  have h₂ : 2*(x*y/m) ≤ x := by
    rw [← mul_div_assoc, div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left (show 2*y ≤ m by linarith) (hy.trans hyx)]
  constructor
  · refine (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ x)
      (show 0 ≤ 1-2*δ by linarith)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h₂ hd]
  · linarith
private theorem by_rows (w : I → J → ℝ) (hsq : R.card = C.card)
    (hτ : 0 ≤ τ + ξ) (hδ : τ + ξ ≤ 1/2)
    (rows : ∀ i ∈ R, 1-τ ≤ ∑ j ∈ C, w i j)
    (upper : ∀ S ⊆ R, ∀ T ⊆ C, mass w S T ≤
      (S.card:ℝ)*T.card/R.card + ξ * max (S.card:ℝ) T.card)
    (hX : X ⊆ R) (hY : Y ⊆ C) (big : R.card < X.card + Y.card)
    (short : X.card ≤ Y.card) :
    (1-2*(τ+ξ))*((X.card:ℝ)+Y.card-R.card) ≤ mass w X Y ∧
      (1/2-(τ+ξ))*(X.card:ℝ) ≤ mass w X Y := by
  have hx := card_le_card hX
  have hy := card_le_card hY
  have hs : (C \ Y).card + X.card ≤ R.card := by rw [card_sdiff_of_subset hY]; omega
  have ht : (C \ Y).card ≤ X.card := by rw [card_sdiff_of_subset hY]; omega
  have hu := upper X hX (C \ Y) sdiff_subset
  rw [max_eq_left (Nat.cast_le.mpr ht)] at hu
  have ht' : (X.card:ℝ)*(1-τ) ≤ mass w X C := by
    simpa only [mass, sum_const, nsmul_eq_mul] using sum_le_sum (s:=X) (fun i hi => rows i (hX hi))
  have he : mass w X (C \ Y) + mass w X Y = mass w X C := by
    unfold mass
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => sum_sdiff hY)
  have hxy : (X.card:ℝ)+Y.card-R.card = X.card - ((C \ Y).card:ℝ) := by
    rw [card_sdiff_of_subset hY, Nat.cast_sub hy, hsq]
    ring
  rw [hxy]
  apply cut_bound (m := R.card) (by exact_mod_cast (show 0 < R.card by omega))
    (Nat.cast_le.mpr hx) (Nat.cast_nonneg _) (Nat.cast_le.mpr ht)
    (by rw [add_comm]; exact_mod_cast hs) hτ hδ
  linarith
theorem rectangle_bounds (w : I → J → ℝ) (hsq : R.card = C.card)
    (hτ : 0 ≤ τ + ξ) (hδ : τ + ξ ≤ 1/2)
    (rows : ∀ i ∈ R, 1-τ ≤ ∑ j ∈ C, w i j)
    (cols : ∀ j ∈ C, 1-τ ≤ ∑ i ∈ R, w i j)
    (upper : ∀ S ⊆ R, ∀ T ⊆ C, mass w S T ≤
      (S.card:ℝ)*T.card/R.card + ξ * max (S.card:ℝ) T.card)
    (hX : X ⊆ R) (hY : Y ⊆ C) (big : R.card < X.card + Y.card) :
    (1-2*(τ+ξ))*((X.card:ℝ)+Y.card-R.card) ≤ mass w X Y ∧
      (1/2-(τ+ξ))*min (X.card:ℝ) Y.card ≤ mass w X Y := by
  rcases le_total X.card Y.card with h|h
  · rw [min_eq_left (Nat.cast_le.mpr h)]
    exact by_rows w hsq hτ hδ rows upper hX hY big h
  · rw [min_eq_right (Nat.cast_le.mpr h), add_comm (X.card:ℝ), hsq, ← transpose w]
    apply by_rows _ hsq.symm hτ hδ cols _ hY hX (by omega) h
    intro T ht S hs
    rw [transpose w, mul_comm (T.card:ℝ), max_comm, ← hsq]
    exact upper S hs T ht
end Weights
section Completion
variable {V B : Type*} {k : ℕ}
structure Board (k : ℕ) (V : Type*) where
  part : Finset V
  size : part.card = k
  rows : Finset (Fin k)
  cols : Finset V
  inside : cols ⊆ part
  square : cols.card = rows.card
  old : {i : Fin k // i ∉ rows} ↪ V
  prior : ∀ i, old i ∈ part ∧ old i ∉ cols
  retained : Fin k → V → Prop
namespace Board
variable (D : Board k V)
def Allowed (i : Fin k) (v : V) : Prop :=
  if h : i ∈ D.rows then v ∈ D.cols ∧ D.retained i v else v = D.old ⟨i,h⟩
def Hits : Prop :=
  ∀ X ⊆ D.rows, ∀ Y ⊆ D.cols, X.card + Y.card = D.rows.card + 1 →
    ∃ i ∈ X, ∃ v ∈ Y, D.retained i v
theorem match_rows (hh : D.Hits) :
    ∃ g : D.rows ↪ V, ∀ i, g i ∈ D.cols ∧ D.retained i.val (g i) := by
  let choices (i : D.rows) := D.cols.filter (D.retained i.val)
  have hall : ∀ U : Finset D.rows, U.card ≤ (U.biUnion choices).card := by
    intro U
    by_contra! h
    let X := U.image (fun i => i.val)
    have hx : X ⊆ D.rows := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    have he : X.card = U.card := card_image_of_injective _ Subtype.val_injective
    have hy : U.biUnion choices ⊆ D.cols := by
      intro v hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hi).1
    have hn : D.rows.card + 1 - X.card ≤ (D.cols \ U.biUnion choices).card := by
      rw [card_sdiff_of_subset hy, D.square]
      omega
    obtain ⟨Y,hY,hy'⟩ := exists_subset_card_eq hn
    have hs := card_le_card hx
    obtain ⟨i,hi,v,hv,hit⟩ := hh X hx Y (Subset.trans hY sdiff_subset) (by omega)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hc,hnc⟩ := mem_sdiff.mp (hY hv)
    exact hnc (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hc,hit⟩⟩)
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  exact ⟨⟨g,hg⟩, fun i => mem_filter.mp (hg' i)⟩
theorem complete (hh : D.Hits) :
    ∃ f : Fin k ↪ V, (∀ i, D.Allowed i (f i)) ∧
      (∀ i : {i : Fin k // i ∉ D.rows}, f i.val = D.old i) ∧ (∀ v, v ∈ D.part ↔ ∃ i, f i = v) := by
  obtain ⟨g,hg⟩ := D.match_rows hh
  let f (i : Fin k) := if h : i ∈ D.rows then g ⟨i,h⟩ else D.old ⟨i,h⟩
  have hf : Function.Injective f := by
    intro i j he
    unfold f at he
    by_cases hi : i ∈ D.rows <;> by_cases hj : j ∈ D.rows
    · rw [dif_pos hi, dif_pos hj] at he
      exact congrArg Subtype.val (g.injective he)
    · rw [dif_pos hi, dif_neg hj] at he
      exact ((D.prior ⟨j,hj⟩).2 (he ▸ (hg ⟨i,hi⟩).1)).elim
    · rw [dif_neg hi, dif_pos hj] at he
      exact ((D.prior ⟨i,hi⟩).2 (he.symm ▸ (hg ⟨j,hj⟩).1)).elim
    · rw [dif_neg hi, dif_neg hj] at he
      exact congrArg Subtype.val (D.old.injective he)
  have covers : univ.image f = D.part := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      unfold f
      split
      · exact D.inside (hg _).1
      · exact (D.prior _).1
    · rw [card_image_of_injective _ hf, D.size, card_univ, Fintype.card_fin]
  refine ⟨⟨f,hf⟩,?_,?_,?_⟩
  · intro i
    change D.Allowed i (f i)
    by_cases hi : i ∈ D.rows
    · rw [Allowed, dif_pos hi, show f i = g ⟨i,hi⟩ from dif_pos hi]
      exact hg _
    · rw [Allowed, dif_neg hi]
      exact dif_neg hi
  · intro i
    exact dif_neg i.property
  · intro v
    change v ∈ D.part ↔ ∃ i, f i = v
    rw [← covers]
    simp
end Board
theorem independent_transversals (G : SimpleGraph V) (D : B → Board k V)
    (parts : ∀ v, ∃! b, v ∈ (D b).part)
    (hits : ∀ b, (D b).Hits)
    (compatible : ∀ b c, b ≠ c → ∀ i v u, (D b).Allowed i v → (D c).Allowed i u →
      ¬ G.Adj v u) :
    ∃ T : Fin k → Set V, (∀ v, ∃! i, v ∈ T i) ∧
      (∀ i b, ∃! v, v ∈ T i ∧ v ∈ (D b).part) ∧
      (∀ i, (T i).Pairwise fun v u => ¬ G.Adj v u) ∧
      ∀ b i, (D b).old i ∈ T i.val := by
  choose f ok prior covers using fun b => (D b).complete (hits b)
  have inside (b : B) (i : Fin k) : f b i ∈ (D b).part :=
    (covers b _).mpr ⟨i,rfl⟩
  refine ⟨fun i => Set.range (fun b => f b i),?_,?_,?_,?_⟩
  · intro v
    obtain ⟨b,hb,uniq⟩ := parts v
    obtain ⟨i,hi⟩ := (covers b _).mp hb
    refine ⟨i,⟨b,hi⟩,?_⟩
    rintro j ⟨c,hc⟩
    have eq := uniq c (hc ▸ inside c j)
    subst c
    exact (f b).injective (hc.trans hi.symm)
  · intro i b
    refine ⟨f b i,⟨⟨b,rfl⟩,inside b i⟩,?_⟩
    rintro v ⟨⟨c,rfl⟩,hb⟩
    have eq := (parts _).unique (inside c i) hb
    rw [eq]
  · rintro i _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ hne
    exact compatible b c (fun e => hne (congrArg (fun a => f a i) e)) i _ _ (ok b i) (ok c i)
  · exact fun b i => ⟨b,prior b i⟩
end Completion
end
end CliqueFreePacking
end

-- === Conjectures.CliqueFreePackingLocal ===
section
namespace CliqueFreePacking
namespace Sampling
open Finset
open scoped Classical
noncomputable section
variable {B Ω V : Type*} [Fintype Ω] {p : Ω → ℝ} {ok : B → Ω → Prop}
def avoid (ok : B → Ω → Prop) (S : Finset B) : Finset Ω :=
  univ.filter fun ω => ∀ i ∈ S, ok i ω
def bad (ok : B → Ω → Prop) (i : B) : Finset Ω :=
  univ.filter fun ω => ¬ok i ω
abbrev prob (p : Ω → ℝ) (A : Finset Ω) := ∑ ω ∈ A, p ω
variable {x : ℝ} {S : Finset B}
private theorem extend (hx : x ≤ 1)
    (step : ∀ T ⊂ S, ∀ i ∈ S, i ∉ T →
      (1-x) * prob p (avoid ok T) ≤ prob p (avoid ok (insert i T)))
    (A T : Finset B) (hd : Disjoint A T) (hs : A ∪ T ⊆ S) :
    (1-x)^A.card * prob p (avoid ok T) ≤ prob p (avoid ok (A ∪ T)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    obtain ⟨hat,haT⟩ := Finset.disjoint_insert_left.mp hd
    rw [Finset.insert_union] at hs ⊢
    obtain ⟨has,hsub⟩ := Finset.insert_subset_iff.mp hs
    have han : a ∉ A ∪ T := by simp [ha,hat]
    have hlt : A ∪ T ⊂ S := ⟨hsub,fun h => han (h has)⟩
    rw [card_insert_of_notMem ha, pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih haT hsub) (sub_nonneg.mpr hx)).trans
      (step _ hlt _ has han)
theorem local_step (hp : ∀ ω, 0 ≤ p ω) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (N : B → Finset B) (d : ℕ) (degree : ∀ i, (N i).card ≤ d)
    (rare : ∀ i T, i ∉ T → Disjoint T (N i) →
      prob p (bad ok i ∩ avoid ok T) ≤ x * (1-x)^d * prob p (avoid ok T))
    (S : Finset B) (i : B) (hi : i ∉ S) :
    (1-x) * prob p (avoid ok S) ≤ prob p (avoid ok (insert i S)) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let T := S \ N i
    let A := S ∩ N i
    have ht : T ⊆ S := sdiff_subset
    have he : A ∪ T = S := by
      ext j
      simp only [A,T,mem_union,mem_inter,mem_sdiff]
      tauto
    have hd : Disjoint A T := Finset.disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h').2 (mem_inter.mp h).2
    have step : ∀ U ⊂ S, ∀ j ∈ S, j ∉ U →
        (1-x) * prob p (avoid ok U) ≤ prob p (avoid ok (insert j U)) :=
      fun U hu j _ hj => ih U hu j hj
    have lower := extend hx' step A T hd he.subset
    rw [he] at lower
    have hpow : (1-x)^d ≤ (1-x)^A.card :=
      pow_le_pow_of_le_one (sub_nonneg.mpr hx') (by linarith)
        ((card_le_card (show A ⊆ N i from inter_subset_right)).trans (degree i))
    have hpos : 0 ≤ prob p (avoid ok T) := sum_nonneg fun ω _ => hp ω
    have hdist : Disjoint T (N i) :=
      Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
    have sub : bad ok i ∩ avoid ok S ⊆ bad ok i ∩ avoid ok T := by
      intro ω h
      obtain ⟨hb,hg⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨hb,mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp hg).2 j (ht hj)⟩⟩
    have hbad : prob p (bad ok i ∩ avoid ok S) ≤ x * prob p (avoid ok S) := by
      calc
        _ ≤ prob p (bad ok i ∩ avoid ok T) :=
          sum_le_sum_of_subset_of_nonneg sub (fun ω _ _ => hp ω)
        _ ≤ x * (1-x)^d * prob p (avoid ok T) := rare i T (fun h => hi (ht h)) hdist
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow hpos).trans lower) hx
    have diff : avoid ok S \ (bad ok i ∩ avoid ok S) = avoid ok (insert i S) := by
      ext ω
      simp only [avoid,bad,mem_sdiff,mem_inter,mem_filter,mem_univ,true_and,forall_mem_insert]
      tauto
    have hsum := sum_sdiff (show bad ok i ∩ avoid ok S ⊆ avoid ok S from inter_subset_right)
      (f := p)
    rw [diff] at hsum
    unfold prob at *
    linarith
theorem mem_avoid {ω : Ω} : ω ∈ avoid ok S ↔ ∀ i ∈ S, ok i ω := by
  simp only [avoid,mem_filter,mem_univ,true_and]
theorem simultaneous [Fintype B] (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (hx : 0 ≤ x) (hx' : x < 1) (N : B → Finset B) (d : ℕ) (degree : ∀ i, (N i).card ≤ d)
    (rare : ∀ i T, i ∉ T → Disjoint T (N i) →
      prob p (bad ok i ∩ avoid ok T) ≤ x * (1-x)^d * prob p (avoid ok T)) :
    ∃ ω, ∀ i, ok i ω := by
  have h := extend (p:=p) (ok:=ok) (S:=univ) hx'.le
    (fun U _ i _ hi => local_step hp hx hx'.le N d degree rare U i hi)
    univ ∅ (by simp) (subset_univ _)
  rw [union_empty,show avoid ok ∅ = univ by simp [avoid], show prob p univ = 1 from ht, mul_one] at h
  have hpos := (pow_pos (sub_pos.mpr hx') _).trans_le h
  have hn : (avoid ok univ).Nonempty := by
    by_contra he
    simp [prob,not_nonempty_iff_eq_empty.mp he] at hpos
  obtain ⟨ω,hω⟩ := hn
  exact ⟨ω,fun i => (mem_avoid.mp hω) i (mem_univ i)⟩
theorem symmetric [Fintype B] (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (N : B → Finset B) (d : ℕ) (degree : ∀ i, (N i).card ≤ d)
    (ind : ∀ i T, i ∉ T → Disjoint T (N i) →
      prob p (bad ok i ∩ avoid ok T) = prob p (bad ok i) * prob p (avoid ok T))
    (rare : ∀ i, 4 * ((d:ℝ)+1) * prob p (bad ok i) ≤ 1) :
    ∃ ω, ∀ i, ok i ω := by
  let x : ℝ := 1 / (2 * (d+1:ℝ))
  have hx : 0 ≤ x := by unfold x; positivity
  have ht' : 2 * ((d:ℝ)+1) * x = 1 := by unfold x; field_simp
  have hn : 0 ≤ (d:ℝ) * x := by positivity
  have hx' : x < 1 := by linarith
  apply simultaneous hp ht hx hx' N d degree
  intro i T hi hd
  rw [ind i T hi hd]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ prob p (avoid ok T) from sum_nonneg fun ω _ => hp ω)
  have hl : prob p (bad ok i) ≤ x * (1/2) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * ((d:ℝ)+1) by positivity)
    linarith [rare i]
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) d
  rw [sub_eq_add_neg]
  exact hl.trans (mul_le_mul_of_nonneg_left (by linarith) hx)
variable {k : ℕ}
def sampled (D : Board k V) (keep : Fin k → V → Prop) : Board k V :=
  { D with retained := keep }
def successful (D : B → Board k V) (keep : Ω → B → Fin k → V → Prop) (i : B) (ω : Ω) :=
  (sampled (D i) (keep ω i)).Hits
theorem completion [Fintype B] (G : SimpleGraph V) (D : B → Board k V)
    (parts : ∀ v, ∃! b, v ∈ (D b).part)
    (keep : Ω → B → Fin k → V → Prop) (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (N : B → Finset B) (d : ℕ) (degree : ∀ i, (N i).card ≤ d)
    (ind : ∀ i T, i ∉ T → Disjoint T (N i) →
      prob p (bad (successful D keep) i ∩ avoid (successful D keep) T) =
        prob p (bad (successful D keep) i) * prob p (avoid (successful D keep) T))
    (rare : ∀ i, 4 * ((d:ℝ)+1) * prob p (bad (successful D keep) i) ≤ 1)
    (compatible : ∀ ω b c, b ≠ c → ∀ i v u,
      (sampled (D b) (keep ω b)).Allowed i v →
      (sampled (D c) (keep ω c)).Allowed i u → ¬ G.Adj v u) :
    ∃ T : Fin k → Set V, (∀ v, ∃! i, v ∈ T i) ∧
      (∀ i b, ∃! v, v ∈ T i ∧ v ∈ (D b).part) ∧
      (∀ i, (T i).Pairwise fun v u => ¬ G.Adj v u) ∧
      ∀ b i, (D b).old i ∈ T i.val := by
  obtain ⟨ω,hω⟩ := symmetric hp ht N d degree ind rare
  exact independent_transversals G (fun b => sampled (D b) (keep ω b)) parts hω (compatible ω)
end
end Sampling
end CliqueFreePacking
end

-- === Conjectures.PCFProbLocal ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype V] [Fintype W] [Nonempty W] [DecidableEq V]
def Reads (S : Finset V) (E : (V → W) → Prop) :=
  ∀ u v, (∀ x ∈ S, u x = v x) → (E u ↔ E v)
theorem prob_separate {S : Finset V} {E F : (V → W) → Prop}
    (hE : Reads S E) (hF : ∀ u v, (∀ x ∉ S, u x = v x) → (F u ↔ F v)) :
    prob (fun ω => E ω ∧ F ω) = prob E * prob F := by
  rw [← prob_mix S,prob_bind]
  have h (u : V → W) :
      prob (fun v => E (mix S u v) ∧ F (mix S u v)) =
      prob E * (if F u then 1 else 0) := by
    have e (v) : (E (mix S u v) ∧ F (mix S u v)) ↔ E v ∧ F u :=
      and_congr (hE _ _ fun x hx => by simp [mix,hx]) (hF _ _ fun x hx => by simp [mix,hx])
    by_cases f : F u
    · simp only [e,f,and_true,ite_true,mul_one]
    simp [e,f,prob,avg_const]
  simp only [h,avg_mul]
  rfl
theorem prob_indep {S T : Finset V} {E F : (V → W) → Prop}
    (hE : Reads S E) (hF : Reads T F) (hd : Disjoint S T) :
    prob (fun ω => E ω ∧ F ω) = prob E * prob F :=
  prob_separate hE fun u v h => hF u v fun x hx => h x fun e => disjoint_left.mp hd e hx
theorem prob_all_indep {ι : Type} (U : Finset ι) (S : ι → Finset V)
    (E : ι → (V → W) → Prop) (loc : ∀ i ∈ U, Reads (S i) (E i))
    (hd : Set.PairwiseDisjoint ↑U S) :
    prob (fun ω => ∀ i ∈ U, E i ω) = ∏ i ∈ U, prob (E i) := by
  induction U using Finset.induction_on with
  | empty => simp [prob,avg_const]
  | @insert i T hi ih =>
    have sub : (T : Set ι) ⊆ ↑(insert i T) := fun _ h => mem_insert_of_mem h
    have l := loc i (mem_insert_self _ _)
    simp only [forall_mem_insert,prod_insert hi]
    rw [prob_separate l,ih (fun j hj => loc j (sub hj)) (fun _ ha _ hb => hd (sub ha) (sub hb))]
    intro u v h
    refine forall_congr' fun j => forall_congr' fun hj => loc j (sub hj) u v fun x hx => h x ?_
    exact fun e => disjoint_left.mp (hd (mem_insert_self _ _) (sub hj)
      (by rintro rfl; contradiction)) e hx
end
end PCF
end

-- === Conjectures.PCFProbExp ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]
theorem group_uni : groupLaw (A:=V) (uni (S:=S)) = uni := by
  funext ω
  simp [groupLaw,uni]
theorem avg_exp [Nonempty S] {c : V → ℝ} {f : (V → S) → ℝ} {t : ℝ}
    (h : Changes c f) (ht : 0 ≤ t) (hd : ∀ a, t*c a ≤ 1) :
    avg (fun ω => exp (t*f ω)) ≤ exp (t*avg f + t^2*∑ a, (c a)^2) := by
  simpa only [group_uni, avg] using group_mgf uni_nonneg uni_sum h ht hd
theorem prob_markov (f : S → ℝ) (hf : ∀ s, 0 ≤ f s) {b : ℝ} (E : S → Prop)
    (h : ∀ s, E s → b ≤ f s) : b * prob E ≤ avg f := by
  unfold prob
  rw [← avg_mul]
  apply avg_mono
  intro s
  by_cases e : E s
  · simpa only [e,ite_true,mul_one] using h s e
  · simpa only [e,ite_false,mul_zero] using hf s
theorem prob_exp {f : S → ℝ} {t b d : ℝ} (ht : 0 ≤ t)
    (h : avg (fun s => exp (t * f s)) ≤ exp (t * avg f + d)) :
    prob (fun s => avg f + b < f s) ≤ exp (d - t * b) := by
  apply le_of_mul_le_mul_left _ (exp_pos (t*(avg f + b)))
  rw [← exp_add, show t*(avg f+b) + (d - t*b) = t*avg f+d by ring]
  refine le_trans (prob_markov _ (fun s => (exp_pos _).le) _ ?_) h
  intro s e
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt e) ht)
end
end PCF
end

-- === Conjectures.PCFProbTail ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [Nonempty W]
  {δ : ℝ}
theorem prob_upper (f : (V → W) → ℝ) (S : Finset V)
    (hf : Changes (fun x => if x ∈ S then 2 else 0) f)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (n : ℕ) (hn : S.card ≤ n) :
    prob (fun ω => avg f + δ*n < f ω) ≤ exp (-(δ^2/16)*n) := by
  have ht : 0 ≤ δ/8 := by positivity
  refine (prob_exp (b:=δ*n) ht (avg_exp hf ht ?_)).trans (exp_le_exp.mpr ?_)
  · intro x
    split <;> linarith
  · have e : (∑ x : V, (if x ∈ S then (2:ℝ) else 0)^2) = (S.card:ℝ)*4 := by
      norm_num [ite_pow]
    rw [e]
    have h : (S.card:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg δ)]
theorem prob_lower (f : (V → W) → ℝ) (S : Finset V)
    (hf : Changes (fun x => if x ∈ S then 2 else 0) f)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (n : ℕ) (hn : S.card ≤ n) :
    prob (fun ω => f ω < avg f - δ*n) ≤ exp (-(δ^2/16)*n) := by
  have hg : Changes (fun x => if x ∈ S then 2 else 0) (fun ω => -f ω) := by
    intro x u v h
    rw [neg_sub_neg]
    exact hf x v u fun i hi => (h i hi).symm
  refine (prob_mono ?_).trans (prob_upper _ S hg hδ hδ' n hn)
  intro ω h
  rw [avg_neg]
  linarith
end
end PCF
end

-- === Conjectures.PCFPick ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] {S T : Finset D} {w : Equiv.Perm D} {x : D}
def rankAt (w : Equiv.Perm D) (x : D) := Fintype.equivFin D (w x)
theorem rank_inj (w : Equiv.Perm D) : Function.Injective (rankAt w) :=
  (Fintype.equivFin D).injective.comp w.injective
def pick (S : Finset D) (w : Equiv.Perm D) : Option D :=
  if h : S.Nonempty then some (S.exists_min_image (rankAt w) h).choose else none
theorem pick_none : pick S w = none ↔ S = ∅ := by
  unfold pick
  split
  · next h => simp [h.ne_empty]
  · next h => simp [not_nonempty_iff_eq_empty.mp h]
theorem pick_some : pick S w = some x ↔ x ∈ S ∧ ∀ y ∈ S, rankAt w x ≤ rankAt w y := by
  unfold pick
  split
  · next h =>
    obtain ⟨hm,hl⟩ := (S.exists_min_image (rankAt w) h).choose_spec
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ And.intro hm hl,fun g =>
      rank_inj w (le_antisymm (hl x g.1) (g.2 _ hm))⟩
  · next h => simp [not_nonempty_iff_eq_empty.mp h]
theorem pick_mem (h : pick S w = some x) : x ∈ S := (pick_some.mp h).1
theorem pick_subset (sub : T ⊆ S) (h : pick S w = some x) (hx : x ∈ T) :
    pick T w = some x :=
  pick_some.mpr ⟨hx,fun y hy => (pick_some.mp h).2 y (sub hy)⟩
theorem pick_exists (h : S.Nonempty) (w : Equiv.Perm D) : ∃ x ∈ S, pick S w = some x := by
  cases e : pick S w with
  | none => exact False.elim (h.ne_empty (pick_none.mp e))
  | some x => exact ⟨x,pick_mem e,rfl⟩
end
end PCF
end

-- === Conjectures.PCFPickSwap ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] {S T : Finset D} {w : Equiv.Perm D} {x y : D}
def reorder (e : Equiv.Perm D) : Equiv.Perm (Equiv.Perm D) where
  toFun w := e.trans w
  invFun w := e.symm.trans w
  left_inv w := by ext; simp
  right_inv w := by ext; simp
theorem pick_reorder (e : Equiv.Perm D) (h : ∀ i, i ∈ S ↔ e i ∈ T) :
    pick S (reorder e w) = some x ↔ pick T w = some (e x) := by
  rw [pick_some,pick_some,h]
  constructor
  · rintro ⟨hx,hl⟩
    refine ⟨hx,fun y hy => ?_⟩
    obtain ⟨z,rfl⟩ := e.surjective y
    exact hl z ((h z).mpr hy)
  · rintro ⟨hx,hl⟩
    exact ⟨hx,fun y hy => hl _ ((h y).mp hy)⟩
variable [DecidableEq D]
omit [Fintype D] in
theorem swap_mem (hx : x ∈ S) (hy : y ∈ S) (i : D) :
    i ∈ S ↔ Equiv.swap x y i ∈ S := by
  by_cases h : i = x
  · simp [h,hx,hy]
  by_cases k : i = y
  · simp [k,hx,hy]
  rw [Equiv.swap_apply_of_ne_of_ne h k]
theorem pick_equal (hx : x ∈ S) (hy : y ∈ S) :
    prob (fun w => pick S w = some x) = prob (fun w => pick S w = some y) := by
  rw [← prob_equiv (reorder (Equiv.swap x y)) (fun w => pick S w = some x)]
  simp only [pick_reorder _ (swap_mem hx hy),Equiv.swap_apply_left]
end
end PCF
end

-- === Conjectures.PCFPickEarly ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] {S : Finset D} {w : Equiv.Perm D} {x : D} {J : ℕ}
def earlier (S : Finset D) (w : Equiv.Perm D) (x : D) :=
  S.filter fun y => rankAt w y < rankAt w x
def early (S : Finset D) (J : ℕ) (w : Equiv.Perm D) :=
  S.filter fun x => (earlier S w x).card < J
theorem early_size (S : Finset D) (J : ℕ) (w : Equiv.Perm D) : (early S J w).card ≤ J := by
  classical
  by_cases h : (early S J w).Nonempty
  · obtain ⟨x,hx,le⟩ := (early S J w).exists_max_image (rankAt w) h
    have sub : early S J w ⊆ insert x (earlier S w x) := by
      intro y hy
      rcases (le y hy).eq_or_lt with e|lt
      · exact mem_insert.mpr (Or.inl (rank_inj w e))
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨(mem_filter.mp hy).1,lt⟩))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (mem_filter.mp hx).2)
  simp [not_nonempty_iff_eq_empty.mp h]
theorem earlier_size (e : Equiv.Perm D) (h : ∀ i, i ∈ S ↔ e i ∈ S) :
    (earlier S (reorder e w) x).card = (earlier S w (e x)).card := by
  refine card_bij' (fun i _ => e i) (fun i _ => e.symm i) ?_ ?_
    (fun i _ => e.symm_apply_apply i) (fun i _ => e.apply_symm_apply i)
  · intro i hi
    exact mem_filter.mpr ⟨(h i).mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  · intro i hi
    have g := (mem_filter.mp hi).2
    apply mem_filter.mpr
    rw [h, e.apply_symm_apply]
    refine ⟨(mem_filter.mp hi).1,?_⟩
    change rankAt w (e (e.symm i)) < rankAt w (e x)
    rwa [e.apply_symm_apply]
end
end PCF
end

-- === Conjectures.PCFPickProb ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {S T : Finset D} {x : D}
theorem pick_prob (hx : x ∈ S) :
    prob (fun w => pick S w = some x) = (S.card:ℝ)⁻¹ := by
  have h (w : Equiv.Perm D) : (∑ y ∈ S, @ite ℝ (pick S w = some y) (Classical.propDecidable _) 1 0) = 1 := by
    obtain ⟨z,hz,e⟩ := pick_exists ⟨x,hx⟩ w
    simp [e,hz]
  have eq : (∑ y ∈ S, prob (fun w => pick S w = some y)) = 1 := by
    unfold prob
    rw [← avg_sum]
    exact (congrArg avg (funext h)).trans (avg_const 1)
  rw [sum_congr rfl (fun y hy => pick_equal hy hx),sum_const,nsmul_eq_mul] at eq
  exact (inv_eq_of_mul_eq_one_right eq).symm
theorem pick_sub_prob (sub : T ⊆ S) :
    prob (fun w => ∃ x ∈ T, pick S w = some x) ≤ (T.card:ℝ) / S.card := by
  refine (prob_exists T (fun x w => pick S w = some x)).trans_eq ?_
  rw [sum_congr rfl (fun x hx => pick_prob (sub hx))]
  simp [div_eq_mul_inv]
theorem pick_mismatch (S T : Finset D) (hs : S.Nonempty) :
    prob (fun w => pick S w ≠ pick T w) ≤
      (((S \ T).card:ℝ) + (T \ S).card) / S.card := by
  · have h (w) (hne : pick S w ≠ pick T w) :
        ∃ x ∈ (S \ T) ∪ (T \ S), pick (S ∪ T) w = some x := by
      obtain ⟨x,hx,e⟩ := pick_exists (hs.mono (subset_union_left (s₂:=T))) w
      refine ⟨x,?_,e⟩
      simp only [mem_union,mem_sdiff]
      rcases mem_union.mp hx with hx|hx
      · exact Or.inl ⟨hx,fun hy => hne ((pick_subset subset_union_left e hx).trans
          (pick_subset subset_union_right e hy).symm)⟩
      · exact Or.inr ⟨hx,fun hy => hne ((pick_subset subset_union_left e hy).trans
          (pick_subset subset_union_right e hx).symm)⟩
    have sub : (S \ T) ∪ (T \ S) ⊆ S ∪ T :=
      union_subset_union sdiff_subset sdiff_subset
    refine (prob_mono h).trans ((pick_sub_prob sub).trans ?_)
    refine div_le_div₀ (by positivity) ?_ ?_ ?_
    · exact_mod_cast card_union_le (S \ T) (T \ S)
    · exact_mod_cast card_pos.mpr hs
    · exact_mod_cast card_le_card (show S ⊆ S ∪ T from subset_union_left)
end
end PCF
end

-- === Conjectures.PCFPickCard ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {D Ω : Type} [Fintype Ω] [Fintype D] [DecidableEq D] {S : Finset D}
  {x y : D} {J : ℕ}
omit [Fintype D] [DecidableEq D] in
theorem avg_filter (U : Finset D) (P : Ω → D → Prop) [∀ ω, DecidablePred (P ω)] :
    avg (fun ω => ((U.filter (P ω)).card:ℝ)) = ∑ i ∈ U, prob (fun ω => P ω i) := by
  unfold prob
  rw [← avg_sum]
  congr 1
  funext ω
  calc
    _ = ∑ i ∈ U.filter (P ω), (1:ℝ) := by simp
    _ = _ := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : P ω i <;> simp [h]
theorem early_equal (hx : x ∈ S) (hy : y ∈ S) :
    prob (fun w => x ∈ early S J w) = prob (fun w => y ∈ early S J w) := by
  rw [← prob_equiv (reorder (Equiv.swap x y)) (fun w => x ∈ early S J w)]
  simp only [early,mem_filter,hx,hy,earlier_size _ (swap_mem hx hy),Equiv.swap_apply_left]
theorem early_prob (S : Finset D) (J : ℕ) (x : D) :
    prob (fun w => x ∈ early S J w) ≤ J / (S.card:ℝ) := by
  by_cases hx : x ∈ S
  · apply (le_div_iff₀' (show 0 < (S.card:ℝ) by exact_mod_cast card_pos.mpr ⟨x,hx⟩)).mpr
    have h := avg_filter S (fun w y => y ∈ early S J w)
    rw [sum_congr rfl (fun y hy => early_equal hy hx),sum_const,nsmul_eq_mul] at h
    rw [← h]
    refine le_trans (avg_mono ?_) (avg_const (S:=Equiv.Perm D) (J:ℝ)).le
    intro w
    exact_mod_cast (card_le_card (show S.filter (fun y => y ∈ early S J w) ⊆ early S J w
      from fun _ hy => (mem_filter.mp hy).2)).trans (early_size S J w)
  · have h : prob (fun w => x ∈ early S J w) = 0 := by
      simp [prob,early,hx,avg_const]
    rw [h]
    positivity
end
end PCF
end

-- === Conjectures.PCFErasePack ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {I V W : Type}
def pack (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (ω : V → W) :=
  U.powerset.filter fun F : Finset I => Set.PairwiseDisjoint ↑F S ∧ ∀ i ∈ F, E i ω
theorem pack_size {U F : Finset I} {S : I → Finset V} {E : I → (V → W) → Prop}
    {ω : V → W} (h : F ∈ pack U S E ω) :
    2 ^ F.card ≤ (pack U S E ω).card := by
  obtain ⟨m,d,p⟩ := mem_filter.mp h
  rw [← card_powerset]
  apply card_le_card
  intro G hG
  have sub := mem_powerset.mp hG
  exact mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp m)),
    fun _ ha _ hb => d (sub ha) (sub hb),fun i hi => p i (sub hi)⟩
theorem power_sum (U : Finset I) (a : ℝ) :
    ∑ F ∈ U.powerset, a ^ F.card = (1+a)^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_powerset_insert hi,ih,card_insert_of_notMem hi,pow_succ,mul_add,mul_one,
      ← ih,sum_mul]
    congr 1
    refine sum_congr rfl fun F hF => ?_
    rw [card_insert_of_notMem (fun e => hi (mem_powerset.mp hF e)),pow_succ]
variable [Fintype V] [Fintype W] [Nonempty W] [DecidableEq V]
theorem pack_avg (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (loc : ∀ i ∈ U, Reads (S i) (E i)) {a : ℝ} (ha : 0 ≤ a)
    (rare : ∀ i ∈ U, prob (E i) ≤ a) :
    avg (fun ω => ((pack U S E ω).card:ℝ)) ≤ exp (U.card*a) := by
  unfold pack
  rw [avg_filter]
  refine le_trans (b:=∑ F ∈ U.powerset, a ^ F.card) (sum_le_sum ?_) ?_
  · intro F hF
    have sub := mem_powerset.mp hF
    change prob (fun ω => Set.PairwiseDisjoint ↑F S ∧ ∀ i ∈ F, E i ω) ≤ _
    by_cases hd : Set.PairwiseDisjoint ↑F S
    · simp only [hd,true_and]
      rw [prob_all_indep F S E (fun i hi => loc i (sub hi)) hd]
      exact (prod_le_prod (fun _ _ => prob_nonneg _) (fun i hi =>
        rare i (sub hi))).trans_eq (prod_const _)
    · simp [hd,prob,avg_const,pow_nonneg ha]
  rw [power_sum,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp a]) _
end
end PCF
end

-- === Conjectures.PCFEraseTail ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {I V W : Type}
def packed (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (b : ℝ) (ω : V → W) : Prop :=
  ∃ F ∈ pack U S E ω, b < F.card
variable [Fintype V] [Fintype W] [Nonempty W] [DecidableEq V]
theorem packed_rare (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (loc : ∀ i ∈ U, Reads (S i) (E i)) {a b : ℝ} (ha : 0 ≤ a)
    (rare : ∀ i ∈ U, prob (E i) ≤ a) (budget : U.card*a ≤ b*log 2/2) :
    prob (packed U S E b) ≤ exp (-(b*log 2/2)) := by
  apply le_of_mul_le_mul_left _ (exp_pos (b * log 2))
  rw [← exp_add,show b*log 2 + -(b*log 2/2) = b*log 2/2 by ring]
  refine le_trans (prob_markov (fun ω => ((pack U S E ω).card:ℝ))
    (fun _ => Nat.cast_nonneg _) _ ?_) ((pack_avg U S E loc ha rare).trans
      (exp_le_exp.mpr budget))
  rintro ω ⟨F,hF,large⟩
  calc
    _ ≤ exp (F.card * log 2) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right large.le
      (log_nonneg (by norm_num)))
    _ = (2:ℝ)^F.card := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := by exact_mod_cast pack_size hF
omit [Fintype V] [Fintype W] [Nonempty W] [DecidableEq V] in
theorem packed_local (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (loc : ∀ i ∈ U, Reads (S i) (E i)) {L : Finset V} (sub : ∀ i ∈ U, S i ⊆ L)
    (b : ℝ) : Reads L (packed U S E b) := by
  intro u v eq
  have h : pack U S E u = pack U S E v := by
    refine filter_congr fun F hF => ?_
    apply and_congr Iff.rfl
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have m := mem_powerset.mp hF hi
    exact loc i m u v fun x hx => eq _ (sub i m hx)
  unfold packed
  rw [h]
end
end PCF
end

-- === Conjectures.PCFFirstDefs ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
def gaps (N : V → Finset V) (x : V) : Finset (V × V) :=
  (N x).offDiag.filter fun p => p.2 ∉ N p.1
def deficit (N : V → Finset V) (A : V → Finset C) (x : V) : ℝ :=
  ∑ y ∈ N x, ((A y \ A x).card : ℝ)
structure Rigid (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ) (x : V) : Prop where
  degree : (Q:ℝ) - (N x).card < a^2*Q
  lists : deficit N A x < a^2*(Q:ℝ)^2/4
  missing : ((gaps N x).card:ℝ) < 2*a^2*(Q:ℝ)^2
def Flexible (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ) (x : V) :=
  ¬ Rigid N A Q a x
end
end PCF
end

-- === Conjectures.PCFFirst ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq C]
def proposers (f : V → Option C) (S : Finset V) := S.filter fun x => f x ≠ none
def used (A : Finset C) (f : V → Option C) (S : Finset V) :=
  A.filter fun c => ∃ y ∈ S, f y = some c
def slack (A : Finset C) (f : V → Option C) (S : Finset V) :=
  ((proposers f S).card:ℝ) - (used A f S).card
def keep (N : V → Finset V) (f : V → Option C) (x : V) :=
  if ∀ y ∈ N x, f y ≠ f x then f x else none
def fiber (f : V → Option C) (S : Finset V) (c : C) := S.filter fun y => f y = some c
variable {N : V → Finset V} {A : V → Finset C} {f : V → Option C}
  {S : Finset V} {c : C} {x : V} {L : Finset C}
theorem keep_some : keep N f x = some c ↔ f x = some c ∧ ∀ y ∈ N x, f y ≠ some c := by
  unfold keep
  split
  · next h =>
    exact ⟨fun e => ⟨e,e ▸ h⟩,And.left⟩
  · next h =>
    exact iff_of_false (by simp) fun ⟨e,g⟩ => h (e.symm ▸ g)
theorem keep_proper (valid : ∀ x c, f x = some c → c ∈ A x) :
    Proper N A (keep N f) := by
  refine ⟨fun x c hc => valid x c (keep_some.mp hc).1, ?_⟩
  intro x y c hy hx h
  exact (keep_some.mp hx).2 y hy (keep_some.mp h).1
theorem proposers_keep (N : V → Finset V) (f : V → Option C) (S : Finset V) :
    proposers (keep N f) S ⊆ proposers f S := by
  intro x hx
  obtain ⟨hs,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs, fun e => hp (by simp [keep,e])⟩
theorem used_card_le (L : Finset C) (f : V → Option C) (S : Finset V) :
    (used L f S).card ≤ (proposers f S).card := by
  apply le_trans _ (card_image_le (s := proposers f S) (f := f))
  refine card_le_card_of_injOn some ?_ (fun _ _ _ _ h => Option.some.inj h)
  intro c hc
  obtain ⟨y,hy,e⟩ := (mem_filter.mp hc).2
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by simp [e]⟩,e⟩
theorem slack_nonneg (L : Finset C) (f : V → Option C) (S : Finset V) :
    0 ≤ slack L f S := sub_nonneg.mpr (by exact_mod_cast used_card_le L f S)
theorem mem_used : c ∈ used L f S ↔ c ∈ L ∧ (fiber f S c).Nonempty := by
  simp [used,fiber,Finset.Nonempty]
variable [Fintype C]
theorem sum_fiber (f : V → Option C) (S : Finset V) :
    ∑ c, (fiber f S c).card = (proposers f S).card := by
  have h := sum_card_fiberwise_eq_card_filter S (univ.image (@some C)) f
  rw [sum_image (fun _ _ _ _ e => Option.some.inj e)] at h
  refine h.trans (congrArg card ?_)
  ext x
  cases e : f x <;> simp [proposers,e]
theorem slack_sum (L : Finset C) (f : V → Option C) (S : Finset V) :
    slack L f S = ∑ c, (((fiber f S c).card:ℝ) -
      if c ∈ used L f S then 1 else 0) := by
  rw [sum_sub_distrib,← Nat.cast_sum,sum_fiber,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp [slack]
end
end PCF
end

-- === Conjectures.PCFFirstLaw ===
section
namespace PCF
open Finset CliqueFreePacking.Drift CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype W] [Nonempty W]
section
variable [Fintype V] [DecidableEq V]
theorem avg_coords (S : Finset V) (f : V → W → ℝ) :
    avg (fun ω : V → W => ∏ i ∈ S, f i (ω i)) = ∏ i ∈ S, avg (f i) := by
  let g (i : V) (w : W) := if i ∈ S then f i w else 1
  have hp (ω : V → W) : ∏ i, g i (ω i) = ∏ i ∈ S, f i (ω i) :=
    prod_ite_mem_eq S fun i => f i (ω i)
  have ha (i : V) : mean uni (g i) = if i ∈ S then avg (f i) else 1 := by
    change avg (g i) = _
    by_cases hi : i ∈ S <;> simp [g,hi,avg_const]
  have h := groupLaw_product uni g
  simp only [group_uni,hp,ha,prod_ite_mem_eq] at h
  exact h
theorem prob_all (S : Finset V) (P : V → W → Prop) :
    prob (fun ω : V → W => ∀ i ∈ S, P i (ω i)) = ∏ i ∈ S, prob (P i) := by
  refine Eq.trans ?_ (avg_coords S (fun i w => if P i w then 1 else 0))
  unfold prob
  congr 1
  funext ω
  rw [Finset.prod_boole]
  split <;> simp_all
theorem prob_coord (i : V) (P : W → Prop) :
    prob (fun ω : V → W => P (ω i)) = prob P := by
  simpa using prob_all {i} (fun _ => P)
end
def proposals (draw : V → W → Option C) (ω : V → W) := fun x => draw x (ω x)
structure FirstLaw (A : V → Finset C) (Q : ℕ) (α : ℝ) (draw : V → W → Option C) : Prop where
  pos : 0 < Q
  lists : ∀ x, (A x).card = Q
  valid : ∀ x w c, draw x w = some c → c ∈ A x
  atom : ∀ x c, c ∈ A x → prob (fun w => draw x w = some c) = α / Q
  attempt : ∀ x, prob (fun w => draw x w ≠ none) = α
variable {Q k : ℕ} {A : V → Finset C} [NeZero k]
def firstDraw (size : ∀ x, (A x).card = Q) (x : V) (w : Fin Q × Fin k) : Option C :=
  if w.2 = 0 then some (((A x).equivFinOfCardEq (size x)).symm w.1).val else none
theorem FirstLaw.uniform [NeZero Q] (size : ∀ x, (A x).card = Q) :
    FirstLaw A Q ((k:ℝ)⁻¹) (firstDraw (k:=k) size) := by
  refine ⟨NeZero.pos Q,size,?_,?_,?_⟩
  · intro x w c h
    unfold firstDraw at h
    split at h
    · rw [← Option.some.inj h]
      exact Subtype.property _
    · contradiction
  · intro x c hc
    let i := (A x).equivFinOfCardEq (size x) ⟨c,hc⟩
    have he (w : Fin Q × Fin k) : firstDraw size x w = some c ↔ w = (i,0) := by
      by_cases h : w.2 = 0
      · rw [firstDraw,if_pos h,Option.some.injEq,Prod.ext_iff]
        exact ⟨fun e => ⟨(Equiv.symm_apply_eq _).mp (Subtype.ext e),h⟩,
          fun e => congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr e.1)⟩
      · simp [firstDraw,h,Prod.ext_iff]
    simp only [prob,avg_eq,he]
    simp [div_eq_mul_inv,mul_comm]
  · intro x
    have he (w : Fin Q × Fin k) : firstDraw size x w ≠ none ↔ w.2 = 0 := by
      by_cases h : w.2 = 0 <;> simp [firstDraw,h]
    simp only [prob,avg_eq,he]
    rw [Fintype.sum_prod_type]
    have hQ : (Q:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne Q)
    simp [hQ]
end
end PCF
end

-- === Conjectures.PCFMask ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type}
abbrev Witness (V : Type) := (V × V) × (V × V)
def Distinct (t : Witness V) :=
  t.1.2 ≠ t.1.1 ∧ t.1.2 ≠ t.2.1 ∧ t.2.2 ≠ t.1.1 ∧ t.2.2 ≠ t.2.1 ∧ t.1.2 ≠ t.2.2
def hit (P : V → W → Finset C) (t : Witness V) (ω : V → W) : Prop :=
  (∃ c ∈ P t.1.1 (ω t.1.1), c ∈ P t.1.2 (ω t.1.2)) ∧
  (∃ c ∈ P t.2.1 (ω t.2.1), c ∈ P t.2.2 (ω t.2.2))
structure Mask [Fintype W] (P : V → W → Finset C) (Q J : ℕ) : Prop where
  size : ∀ x w, (P x w).card ≤ J
  atom : ∀ x c, prob (fun w => c ∈ P x w) ≤ J / (Q:ℝ)
variable [DecidableEq V]
def feet (t : Witness V) : Finset V := {t.1.1,t.1.2,t.2.1,t.2.2}
theorem feet_size (t : Witness V) : (feet t).card ≤ 4 := by
  unfold feet
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (card_insert_le _ _).trans (by simp)
theorem hit_local (P : V → W → Finset C) (t : Witness V) :
    Reads (feet t) (hit P t) := by
  intro u v eq
  unfold hit
  rw [eq t.1.1 (by simp [feet]),eq t.1.2 (by simp [feet]),eq t.2.1 (by simp [feet]),
    eq t.2.2 (by simp [feet])]
theorem mem_feet {x : V} {t : Witness V} :
    x ∈ feet t ↔ x = t.1.1 ∨ x = t.1.2 ∨ x = t.2.1 ∨ x = t.2.2 := by simp [feet]
end
end PCF
end

-- === Conjectures.PCFMaskHit ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype W] {P : V → W → Finset C} {Q J : ℕ}
theorem Mask.cross (p : Mask P Q J) (x y : V) (u : W) :
    prob (fun w => ∃ c ∈ P x u, c ∈ P y w) ≤ J^2 / (Q:ℝ) := by
  refine (prob_exists (P x u) (fun c w => c ∈ P y w)).trans ?_
  refine (sum_le_sum (fun c _ => p.atom y c)).trans ?_
  rw [sum_const,nsmul_eq_mul,sq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast p.size x u) (by positivity)) (by positivity)
variable [Fintype V] [DecidableEq V] [Nonempty W]
theorem Mask.two (p : Mask P Q J) (a b c d : V) (u : V → W) (h : b ≠ d) :
    prob (fun v : V → W =>
      (∃ z ∈ P a (u a), z ∈ P b (v b)) ∧
      (∃ z ∈ P c (u c), z ∈ P d (v d))) ≤ (J^2 / (Q:ℝ))^2 := by
  have r (i j : V) : Reads {j} (fun v : V → W => ∃ z ∈ P i (u i), z ∈ P j (v j)) := by
    intro v v' e
    dsimp only
    rw [e j (mem_singleton_self _)]
  rw [prob_indep (r a b) (r c d) (by simp [h]),sq (J^2 / (Q:ℝ))]
  have e (i j : V) :
      prob (fun v : V → W => ∃ z ∈ P i (u i), z ∈ P j (v j)) ≤ J^2 / (Q:ℝ) := by
    rw [prob_coord j (fun w => ∃ z ∈ P i (u i), z ∈ P j w)]
    exact p.cross i j (u i)
  exact mul_le_mul (e a b) (e c d) (prob_nonneg _) (by positivity)
theorem Mask.rare (p : Mask P Q J) (t : Witness V) (h : Distinct t) :
    prob (hit P t) ≤ (J^2 / (Q:ℝ))^2 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := t
  obtain ⟨hba,hbc,hda,hdc,hbd⟩ : b ≠ a ∧ b ≠ c ∧ d ≠ a ∧ d ≠ c ∧ b ≠ d := h
  rw [← prob_mix {b,d},prob_bind]
  refine le_trans (avg_mono ?_) (avg_const _).le
  intro u
  simpa [hit,mix,Ne.symm hba,Ne.symm hbc,Ne.symm hda,Ne.symm hdc] using p.two a b c d u hbd
end
end PCF
end

-- === Conjectures.PCFPickCost ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {A S : Finset D}
def skips (A S : Finset D) (w : Equiv.Perm D) :=
  A.filter fun y => ∀ z ∈ S, rankAt w y < rankAt w z
theorem skip_prob (hs : S.Nonempty) (y : D) :
    prob (fun w => ∀ z ∈ S, rankAt w y < rankAt w z) ≤ (S.card:ℝ)⁻¹ := by
  have h (w) (h : ∀ z ∈ S, rankAt w y < rankAt w z) : pick (insert y S) w = some y := by
    refine pick_some.mpr ⟨mem_insert_self _ _,fun z hz => ?_⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact le_rfl
    exact (h z hz).le
  refine (prob_mono h).trans ?_
  rw [pick_prob (mem_insert_self y S)]
  rw [← one_div, ← one_div (S.card:ℝ)]
  exact one_div_le_one_div_of_le (by exact_mod_cast card_pos.mpr hs : 0 < (S.card:ℝ))
    (by exact_mod_cast card_le_card (subset_insert y S) : (S.card:ℝ) ≤ (insert y S).card)
theorem skips_avg (A : Finset D) (hs : S.Nonempty) :
    avg (fun w => ((skips A S w).card:ℝ)) ≤ (A.card:ℝ) / S.card := by
  unfold skips
  rw [avg_filter]
  refine (sum_le_sum (fun i _ => skip_prob hs i)).trans_eq ?_
  simp [div_eq_mul_inv]
theorem pick_late (sub : S ⊆ A) (hs : S.Nonempty) (J : ℕ) :
    (J:ℝ) * prob (fun w => ∃ x, pick S w = some x ∧ x ∉ early A J w) ≤
      (A.card:ℝ) / S.card := by
  refine (prob_markov (fun w => ((skips A S w).card:ℝ)) (fun w => Nat.cast_nonneg _) _ ?_).trans (skips_avg A hs)
  rintro w ⟨x,hx,late⟩
  have g : J ≤ (earlier A w x).card :=
    le_of_not_gt fun e => late (mem_filter.mpr ⟨sub (pick_mem hx),e⟩)
  have sub' : earlier A w x ⊆ skips A S w := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,
      fun y hy => lt_of_lt_of_le (mem_filter.mp hz).2 ((pick_some.mp hx).2 y hy)⟩
  exact_mod_cast g.trans (card_le_card sub')
end
end PCF
end

-- === Conjectures.PCFVariation ===
section
namespace PCF
open Finset
open scoped Classical
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C] {f g : V → Option C} {S X : Finset V}
theorem singles_inj (f : V → Option C) (S : Finset V) :
    Set.InjOn f ↑(singles f S) := by
  intro i hi j hj e
  exact (mem_filter.mp hj).2.2 i (mem_filter.mp hi).1 e
theorem singles_loss (h : ∀ i ∈ S, i ∉ X → f i = g i) :
    (singles f S).card ≤ (singles g S).card + 2*X.card := by
  let U := singles f S \ (singles g S ∪ X)
  have sub : U.image f ⊆ X.image g := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨fi,ni⟩ := mem_sdiff.mp hi
    obtain ⟨si,ne,un⟩ := mem_filter.mp fi
    have e := h i si (fun m => ni (mem_union_right _ m))
    by_contra hn
    apply ni
    apply mem_union_left
    refine mem_filter.mpr ⟨si,e ▸ ne,fun j sj eq => ?_⟩
    have a := eq.trans e.symm
    have nj : j ∉ X := fun m => hn (mem_image.mpr ⟨j,m,a⟩)
    exact un _ sj ((h j sj nj).trans a)
  have hU : U.card ≤ X.card := by
    have inj : Set.InjOn f ↑U := (singles_inj f S).mono (show ↑U ⊆ (singles f S : Set V)
      from fun _ hi => (mem_sdiff.mp hi).1)
    rw [← card_image_of_injOn inj]
    exact (card_le_card sub).trans card_image_le
  have he : singles f S ⊆ U ∪ (singles g S ∪ X) := by
    intro i hi
    by_cases a : i ∈ singles g S ∪ X
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,a⟩)
  have e := (card_le_card he).trans (card_union_le _ _)
  have o := card_union_le (singles g S) X
  omega
end
end PCF
end

-- === Conjectures.PCFRound ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [DecidableEq C] {R : ℕ}
abbrev Tape (V C : Type) := V → Equiv.Perm (C ⊕ V)
def slot (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :=
  S.filter fun x => f x = none ∧ (σ x).val = i
def past (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :=
  S.filter fun x => f x = none ∧ (σ x).val < i
def left (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :=
  S.filter fun x => f x = none ∧ i ≤ (σ x).val
def spare (N : V → Finset V) (A : V → Finset C) (g : V → Option C) (x : V) :=
  A x \ used (A x) g (N x)
def liftSet (V : Type) (L : Finset C) : Finset (C ⊕ V) :=
  L.map ⟨Sum.inl,Sum.inl_injective⟩
variable [Fintype V] [Fintype C]
def select (L : Finset C) (w : Equiv.Perm (C ⊕ V)) : Option C :=
  (pick (liftSet V L) w).bind Sum.getLeft?
def bids (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (U : Finset V) (ω : Tape V C) [DecidableEq V] (x : V) :=
  if x ∈ U then select (spare N A g x) (ω x) else none
variable [DecidableEq V]
def updateRound (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (U : Finset V) (ω : Tape V C) (x : V) :=
  if x ∈ U then keep N (bids N A g U ω) x else g x
def stage (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (ω : Tape V C) : ℕ → V → Option C
  | 0 => f
  | i+1 => updateRound N A (stage N A f σ ω i) (slot f σ i univ) ω
end
end PCF
end

-- === Conjectures.PCFRoundPick ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq C] {L : Finset C}
    {w : Equiv.Perm (C ⊕ V)} {c : C}
omit [Fintype V] [Fintype C] [DecidableEq C] in
@[simp] theorem liftSet_card (V : Type) (L : Finset C) : (liftSet V L).card = L.card :=
  card_map _
omit [Fintype V] [Fintype C] [DecidableEq C] in
@[simp] theorem mem_liftSet : (Sum.inl c : C ⊕ V) ∈ liftSet V L ↔ c ∈ L := by
  simp [liftSet]
omit [Fintype V] [Fintype C] [DecidableEq C] in
@[simp] theorem out_liftSet (x : V) : Sum.inr x ∉ liftSet V L := by
  simp [liftSet]
omit [DecidableEq C] in
theorem pick_lift (L : Finset C) (w : Equiv.Perm (C ⊕ V)) :
    pick (liftSet V L) w = (select L w).map Sum.inl := by
  unfold select
  cases e : pick (liftSet V L) w with
  | none => rfl
  | some v =>
    cases v with
    | inl y => rfl
    | inr x => exact False.elim (out_liftSet _ (pick_mem e))
omit [DecidableEq C] in
theorem select_some : select L w = some c ↔ pick (liftSet V L) w = some (Sum.inl c) := by
  rw [pick_lift]
  cases select L w <;> simp
omit [DecidableEq C] in
theorem select_mem (e : select L w = some c) : c ∈ L :=
  mem_liftSet.mp (pick_mem (select_some.mp e))
omit [DecidableEq C] in
theorem select_nonempty (h : L.Nonempty) (w : Equiv.Perm (C ⊕ V)) : select L w ≠ none := by
  intro e
  have z := pick_lift L w
  rw [e,Option.map_none] at z
  have := liftSet_card V L
  rw [pick_none.mp z,card_empty] at this
  exact (card_pos.mpr h).ne this
theorem select_prob (V : Type) [Fintype V] [DecidableEq V] (hc : c ∈ L) :
    prob (fun w : Equiv.Perm (C ⊕ V) => select L w = some c) = (L.card:ℝ)⁻¹ := by
  simp only [select_some,pick_prob (mem_liftSet.mpr hc),liftSet_card]
end
end PCF
end

-- === Conjectures.PCFRoundStage ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
theorem stage_eq (h : x ∉ past f σ i univ) : stage N A f σ ω i x = f x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a : x ∉ slot f σ i univ := by
      intro e
      obtain ⟨u,z,v⟩ := mem_filter.mp e
      exact h (mem_filter.mpr ⟨u,z,by omega⟩)
    rw [stage,updateRound,if_neg a]
    exact ih fun e => h (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.1,
      Nat.lt_succ_of_lt (mem_filter.mp e).2.2⟩)
theorem stage_hole (h : x ∈ slot f σ i univ) : stage N A f σ ω i x = none := by
  obtain ⟨_,e,t⟩ := mem_filter.mp h
  rw [stage_eq, e]
  simp [past,t]
theorem stage_keeps (h : stage N A f σ ω i x ≠ none) (le : i ≤ j) :
    stage N A f σ ω j x = stage N A f σ ω i x := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    have a : x ∉ slot f σ j univ := fun hx => h (ih.symm.trans (stage_hole hx))
    rw [stage,updateRound,if_neg a,ih]
theorem stage_read (u v : Tape V C) (e : ∀ x ∈ past f σ i univ, u x = v x) :
    stage N A f σ u i = stage N A f σ v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have old : stage N A f σ u i = stage N A f σ v i :=
      ih fun x h => e x (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1,
        Nat.lt_succ_of_lt (mem_filter.mp h).2.2⟩)
    have b (g : V → Option C) : bids N A g (slot f σ i univ) u = bids N A g (slot f σ i univ) v := by
      funext x
      unfold bids
      split
      · next h =>
        obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
        rw [e x (mem_filter.mpr ⟨h₁,h₂,by omega⟩)]
      · rfl
    funext x
    rw [stage,stage,old,updateRound,updateRound,b]
end
end PCF
end

-- === Conjectures.PCFRoundValid ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
theorem bid_some (e : bids N A g U ω x = some c) :
    x ∈ U ∧ select (spare N A g x) (ω x) = some c := by
  by_cases h : x ∈ U
  · exact ⟨h,by simpa [bids,h] using e⟩
  simp [bids,h] at e
theorem bid_valid (e : bids N A g U ω x = some c) :
    c ∈ A x ∧ ∀ y ∈ N x, g y ≠ some c := by
  obtain ⟨m,fresh⟩ := mem_sdiff.mp (select_mem (bid_some e).2)
  exact ⟨m,fun y hy h => fresh (mem_filter.mpr ⟨m,y,hy,h⟩)⟩
theorem proper_round (simple : Simple N) (p : Proper N A g) (U : Finset V) (ω : Tape V C) :
    Proper N A (updateRound N A g U ω) := by
  constructor
  · intro x c e
    unfold updateRound at e
    split at e
    · exact (bid_valid (keep_some.mp e).1).1
    exact p.listed x c e
  intro x y c hy hx e
  unfold updateRound at hx e
  by_cases a : x ∈ U <;> by_cases b : y ∈ U
  · rw [if_pos a] at hx
    rw [if_pos b] at e
    exact (keep_some.mp hx).2 y hy (keep_some.mp e).1
  · rw [if_pos a] at hx
    rw [if_neg b] at e
    exact (bid_valid (keep_some.mp hx).1).2 y hy e
  · rw [if_neg a] at hx
    rw [if_pos b] at e
    exact (bid_valid (keep_some.mp e).1).2 x (simple.symm hy) hx
  rw [if_neg a] at hx
  rw [if_neg b] at e
  exact p.diff x y c hy hx e
theorem proper_stage (simple : Simple N) (p : Proper N A f) (σ : V → Fin R)
    (ω : Tape V C) (i : ℕ) : Proper N A (stage N A f σ ω i) := by
  induction i with
  | zero => exact p
  | succ i ih => exact proper_round simple ih _ _
end
end PCF
end

-- === Conjectures.PCFDrawBundle ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
abbrev Bundle (V C W : Type) (R : ℕ) := W × Fin R × Equiv.Perm (C ⊕ V)
def assemble (V C W : Type) (R : ℕ) :
    (((V → W) × (V → Fin R)) × Tape V C) ≃ (V → Bundle V C W R) where
  toFun z x := (z.1.1 x,z.1.2 x,z.2 x)
  invFun z := ((fun x => (z x).1,fun x => (z x).2.1),fun x => (z x).2.2)
  left_inv _ := rfl
  right_inv _ := rfl
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq C]
  {A : V → Finset C} {draw : V → W → Option C} {R J : ℕ}
def uniformMask (A : V → Finset C) (draw : V → W → Option C) (R J : ℕ)
    (x : V) (z : Bundle V C W R) : Finset C :=
  (draw x z.1).toFinset ∪
    (A x).filter fun c => Sum.inl c ∈ early (liftSet V (A x)) J z.2.2
theorem mem_uniformMask {x : V} {c : C} {z : Bundle V C W R} :
    c ∈ uniformMask A draw R J x z ↔ draw x z.1 = some c ∨
      Sum.inl c ∈ early (liftSet V (A x)) J z.2.2 := by
  rw [uniformMask,mem_union,Option.mem_toFinset,mem_filter]
  exact or_congr Iff.rfl ⟨And.right,fun h => ⟨mem_liftSet.mp (mem_filter.mp h).1,h⟩⟩
theorem uniformMask_size (A : V → Finset C) (draw : V → W → Option C) (R J : ℕ)
    (x : V) (z : Bundle V C W R) : (uniformMask A draw R J x z).card ≤ J+1 := by
  have one : (draw x z.1).toFinset.card ≤ 1 := by cases draw x z.1 <;> simp
  have rest : ((A x).filter fun c => Sum.inl c ∈ early (liftSet V (A x)) J z.2.2).card ≤ J := by
    apply le_trans _ (early_size (liftSet V (A x)) J z.2.2)
    apply card_le_card_of_injOn Sum.inl _ Sum.inl_injective.injOn
    intro c hi
    exact (mem_filter.mp hi).2
  exact (card_union_le _ _).trans ((Nat.add_le_add one rest).trans_eq (Nat.add_comm _ _))
end
end PCF
end

-- === Conjectures.PCFMaskCert ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V]
def incidents (x : V) (S : Finset V) := ({x} ×ˢ S) ∪ (S ×ˢ {x})
def touching (S : Finset V) (x : V) : Finset (Witness V) :=
  (incidents x S ×ˢ (S ×ˢ S)) ∪ ((S ×ˢ S) ×ˢ incidents x S)
def full (B : Finset (Finset V)) :=
  (B.biUnion fun S => (S ×ˢ S) ×ˢ (S ×ˢ S)).filter Distinct
def along (B : Finset (Finset V)) (T : Finset V) :=
  (full B).filter fun t => ∃ x ∈ T, x ∈ feet t
theorem mem_full {t : Witness V} {B : Finset (Finset V)} :
    t ∈ full B ↔ (∃ S ∈ B, feet t ⊆ S) ∧ Distinct t := by
  simp [full,feet,subset_iff,and_assoc]
theorem touching_size (S : Finset V) (x : V) :
    (touching S x).card ≤ 4*S.card^3 := by
  have a : (incidents x S).card ≤ 2*S.card := by
    refine (card_union_le _ _).trans ?_
    simp [two_mul]
  refine (card_union_le _ _).trans ?_
  simp only [card_product]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_left _ a)).trans_eq
    (by ring)
theorem touching_mem {S : Finset V} {t : Witness V} {x : V} (m : x ∈ feet t) (h : feet t ⊆ S) :
    t ∈ touching S x := by
  have a : t.1.1 ∈ S := h (by simp [feet])
  have b : t.1.2 ∈ S := h (by simp [feet])
  have c : t.2.1 ∈ S := h (by simp [feet])
  have d : t.2.2 ∈ S := h (by simp [feet])
  rcases mem_feet.mp m with rfl|rfl|rfl|rfl <;> simp only [touching,incidents,mem_union,mem_product,mem_singleton,a,b,c,d,true_and,and_true,or_true,true_or]
theorem along_size {B : Finset (Finset V)} {L M : ℕ}
    (small : ∀ S ∈ B, S.card ≤ L) (inc : ∀ x, (incidence B x).card ≤ M)
    (T : Finset V) : (along B T).card ≤ T.card * (M * (4*L^3)) := by
  have sub : along B T ⊆ T.biUnion (fun x =>
      (incidence B x).biUnion fun S => touching S x) := by
    intro t ht
    obtain ⟨h,x,hx,m⟩ := mem_filter.mp ht
    obtain ⟨S,hS,hs⟩ := (mem_full.mp h).1
    exact mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hS,hs m⟩,touching_mem m hs⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => M*(4*L^3)) ?_).trans_eq (by simp)
  intro x _
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => 4*L^3) ?_).trans ?_)
  · intro S hS
    exact (touching_size S x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (small S (mem_filter.mp hS).1) _))
  simpa using Nat.mul_le_mul_right (4*L^3) (inc x)
end
end PCF
end

-- === Conjectures.PCFEraseBad ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C] {f : V → Option C}
    {T : Finset V} {a : V}
def Same (f : V → Option C) (a b : V) : Prop :=
  ∃ c, f a = some c ∧ f b = some c
def doubleMatch (f : V → Option C) (t : Witness V) : Prop :=
  Same f t.1.1 t.1.2 ∧ Same f t.2.1 t.2.2
theorem partner (ha : a ∈ nonsingles f T) :
    a ∈ T ∧ ∃ b ∈ T, b ≠ a ∧ Same f a b := by
  obtain ⟨at',n⟩ := mem_sdiff.mp ha
  have e : f a ≠ none := fun h => n (mem_union_left _ (mem_filter.mpr ⟨at',h⟩))
  refine ⟨at',?_⟩
  by_contra h
  apply n
  refine mem_union_right _ (mem_filter.mpr ⟨at',e,fun b hbt eq => ?_⟩)
  by_contra ne
  apply h
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp e
  exact ⟨b,hbt,ne,c,hc,eq.trans hc⟩
theorem double_of_many (h : 2 < (nonsingles f T).card) :
    ∃ t, feet t ⊆ T ∧ Distinct t ∧ doubleMatch f t := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (nonsingles f T).card)
  obtain ⟨at',b,bt,ba,ab⟩ := partner ha
  have ns : ¬nonsingles f T ⊆ {a,b} := by
    intro e
    have l := (card_le_card e).trans (card_insert_le _ _)
    simp only [card_singleton] at l
    omega
  obtain ⟨c,hc,nc⟩ := not_subset.mp ns
  obtain ⟨ct,d,dt,dc,cd⟩ := partner hc
  simp only [mem_insert,mem_singleton,not_or] at nc
  obtain ⟨x,ax,bx⟩ := ab
  obtain ⟨y,cy,dy⟩ := cd
  have sub (t : Witness V) (ha : t.1.1 ∈ T) (hb : t.1.2 ∈ T) (hc : t.2.1 ∈ T) (hd : t.2.2 ∈ T) : feet t ⊆ T := by simp [feet,subset_iff,ha,hb,hc,hd]
  by_cases da : d = a
  · subst d
    refine ⟨((a,b),(a,c)),sub _ at' bt at' ct,?_,⟨x,ax,bx⟩,⟨y,dy,cy⟩⟩
    exact ⟨ba,ba,nc.1,nc.1,Ne.symm nc.2⟩
  by_cases db : d = b
  · subst d
    refine ⟨((b,a),(b,c)),sub _ bt at' bt ct,?_,⟨x,bx,ax⟩,⟨y,dy,cy⟩⟩
    exact ⟨Ne.symm ba,Ne.symm ba,nc.2,nc.2,Ne.symm nc.1⟩
  exact ⟨((a,b),(d,c)),sub _ at' bt dt ct,
    ⟨ba,Ne.symm db,nc.1,Ne.symm dc,Ne.symm nc.2⟩,⟨x,ax,bx⟩,⟨y,dy,cy⟩⟩
end
end PCF
end

-- === Conjectures.PCFMaskTail ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type} [DecidableEq V] [Fintype V] [Fintype W] [Nonempty W]
    {P : V → W → Finset C} {Q J L M : ℕ} {B : Finset (Finset V)} {ε ξ : ℝ}
def overload (B : Finset (Finset V)) (P : V → W → Finset C) (T : Finset V) (ε : ℝ) :=
  packed (along B T) feet (hit P) (ε*T.card)
theorem Mask.overload_bound (p : Mask P Q J) (pos : 0 < Q)
    (small : ∀ S ∈ B, S.card ≤ L) (inc : ∀ x, (incidence B x).card ≤ M)
    (budget : (M:ℝ)*L^3 ≤ ξ*Q^2) (scale : 8*ξ*J^4 ≤ ε*log 2)
    (T : Finset V) : prob (overload B P T ε) ≤ exp (-(ε*log 2/2)*T.card) := by
  rw [show -(ε*log 2/2)*T.card = -(ε*T.card*log 2/2) by ring]
  refine packed_rare _ _ _ (fun t _ => hit_local _ _) (a:=(J^2/(Q:ℝ))^2)
    (sq_nonneg _) (fun t ht => p.rare _ (mem_full.mp (mem_filter.mp ht).1).2) ?_
  have q : 0 < (Q:ℝ) := by exact_mod_cast pos
  have c : ((along B T).card:ℝ) ≤ T.card * (M * (4*(L:ℝ)^3)) := by
    exact_mod_cast along_size small inc T
  calc
    _ ≤ T.card * (M * (4*(L:ℝ)^3)) * (J^2/(Q:ℝ))^2 :=
      mul_le_mul_of_nonneg_right c (sq_nonneg _)
    _ = 4*T.card*((M:ℝ)*L^3)*(J^2/(Q:ℝ))^2 := by ring
    _ ≤ 4*T.card*(ξ*Q^2)*(J^2/(Q:ℝ))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left budget (by positivity)) (sq_nonneg _)
    _ = T.card / (2:ℝ) * (8*ξ*J^4) := by field_simp; ring
    _ ≤ T.card / (2:ℝ) * (ε*log 2) := mul_le_mul_of_nonneg_left scale (by positivity)
    _ = _ := by ring
end
end PCF
end

-- === Conjectures.PCFEraseCover ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type} [DecidableEq V] {B : Finset (Finset V)} {P : V → W → Finset C}
  {ω : V → W} {F : Finset (Witness V)} {T : Finset V} {ε : ℝ}
theorem mask_cover (B : Finset (Finset V)) (P : V → W → Finset C) (ω : V → W) :
    ∃ F ∈ pack (full B) feet (hit P) ω, ∀ t ∈ full B, hit P t ω →
      ∃ x ∈ feet t, x ∈ F.biUnion feet := by
  have ne : (pack (full B) feet (hit P) ω).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_,by simp⟩⟩
    intro i hi
    simp at hi
  obtain ⟨F,m,mx⟩ := exists_max_image _ card ne
  refine ⟨F,m,?_⟩
  intro t ht h
  by_contra! hn
  have out (s) (hs : s ∈ F) : Disjoint (feet t) (feet s) :=
    disjoint_left.mpr fun x e g => hn x e (mem_biUnion.mpr ⟨s,hs,g⟩)
  have nt : t ∉ F := fun f => disjoint_left.mp (out t f)
    (show t.1.1 ∈ feet t by simp [feet]) (by simp [feet])
  obtain ⟨s,d,p⟩ := mem_filter.mp m
  have f : insert t F ∈ pack (full B) feet (hit P) ω := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht (mem_powerset.mp s)),?_,
      by rw [forall_mem_insert]; exact ⟨h,p⟩⟩
    intro i hi j hj ne'
    rcases mem_insert.mp hi with ei|hi
    · subst i
      exact out j ((mem_insert.mp hj).resolve_left (Ne.symm ne'))
    rcases mem_insert.mp hj with ej|hj
    · subst j
      exact (out _ hi).symm
    · exact d hi hj ne'
  have l := mx _ f
  simp [card_insert_of_notMem nt] at l
theorem cover_size (h : F ∈ pack (full B) feet (hit P) ω) (g : ¬ overload B P T ε ω) :
    ((T ∩ F.biUnion feet).card:ℝ) ≤ 4*ε*T.card := by
  obtain ⟨s,d,p⟩ := mem_filter.mp h
  let G := F.filter fun t => ∃ x ∈ T, x ∈ feet t
  have sub : G ⊆ F := filter_subset _ _
  have m : G ∈ pack (along B T) feet (hit P) ω := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,fun _ ha _ hb => d (sub ha) (sub hb),
      fun i hi => p i (sub hi)⟩
    exact fun _ e => mem_filter.mpr ⟨mem_powerset.mp s (sub e),(mem_filter.mp e).2⟩
  have l : (G.card:ℝ) ≤ ε*T.card := le_of_not_gt fun e => g ⟨G,m,e⟩
  have a : T ∩ F.biUnion feet ⊆ G.biUnion feet := by
    intro x hx
    obtain ⟨t,ht,b⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,x,(mem_inter.mp hx).1,b⟩,b⟩
  have b := ((card_le_card a).trans card_biUnion_le).trans (sum_le_sum (fun t _ => feet_size t))
  simp only [sum_const,smul_eq_mul] at b
  have c : ((T ∩ F.biUnion feet).card:ℝ) ≤ G.card * (4:ℝ) := by exact_mod_cast b
  linarith
end
end PCF
end

-- === Conjectures.PCFErase ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type} [DecidableEq V] [DecidableEq C]
  {B : Finset (Finset V)} {P : V → W → Finset C} {ω : V → W}
  {F : Finset (Witness V)} {f g : V → Option C} {S : Finset V}
  {N : V → Finset V} {A : V → Finset C}
def dropAt (X : Finset V) (f : V → Option C) (x : V) := if x ∈ X then none else f x
omit [DecidableEq C] in
theorem dropAt_some {X : Finset V} {x : V} {c : C} :
    dropAt X f x = some c ↔ x ∉ X ∧ f x = some c := by
  by_cases h : x ∈ X <;> simp [dropAt,h]
omit [DecidableEq C] in
theorem Proper.dropAt (p : Proper N A f) (X : Finset V) : Proper N A (dropAt X f) :=
  ⟨fun x c e => p.listed x c (dropAt_some.mp e).2,
   fun x y c h e e' => p.diff x y c h (dropAt_some.mp e).2 (dropAt_some.mp e').2⟩
theorem erase_small (cover : ∀ t ∈ full B, hit P t ω → ∃ x ∈ feet t, x ∈ F.biUnion feet)
    (valid : ∀ x c, g x = some c → c ∈ P x (ω x) ∧ x ∉ F.biUnion feet)
    (hS : S ∈ B) : (nonsingles g S).card ≤ 2 := by
  by_contra! bad
  obtain ⟨t,h,hd,⟨c,e,f'⟩,⟨d,e',f''⟩⟩ := double_of_many bad
  obtain ⟨ca,a⟩ := valid _ _ e
  obtain ⟨cb,b⟩ := valid _ _ f'
  obtain ⟨cc,c'⟩ := valid _ _ e'
  obtain ⟨cd,d'⟩ := valid _ _ f''
  obtain ⟨x,hx,m⟩ := cover t (mem_full.mpr ⟨⟨S,hS,h⟩,hd⟩)
    ⟨⟨c,ca,cb⟩,⟨d,cc,cd⟩⟩
  rcases mem_feet.mp hx with rfl|rfl|rfl|rfl
  · exact a m
  · exact b m
  · exact c' m
  · exact d' m
theorem drop_loss (f : V → Option C) (S X : Finset V) :
    (singles f S).card ≤ (singles (dropAt X f) S).card + 2*(S ∩ X).card ∧
    (holes (dropAt X f) S).card ≤ (holes f S).card + (S ∩ X).card := by
  constructor
  · apply singles_loss
    intro x hx n
    simp [dropAt,show x ∉ X from fun h => n (mem_inter.mpr ⟨hx,h⟩)]
  refine le_trans (card_le_card ?_) (card_union_le (holes f S) (S ∩ X))
  intro x hx
  obtain ⟨m,h⟩ := mem_filter.mp hx
  by_cases e : x ∈ X
  · exact mem_union_right _ (mem_inter.mpr ⟨m,e⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨m,by simpa [dropAt,e] using h⟩)
end
end PCF
end

-- === Conjectures.PCFDiscardDefs ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C]
def lateAt (A : V → Finset C) (J : ℕ) (ω : Tape V C) (x : V) (c : C) : Prop :=
  Sum.inl c ∉ early (liftSet V (A x)) J (ω x)
def trouble (A : V → Finset C) (J : ℕ) (ω : Tape V C) (g : V → Option C) (U : Finset V) :=
  U.filter fun x => g x = none ∨ ∃ c, g x = some c ∧ lateAt A J ω x c
namespace Discard
structure Rates (ε : ℝ) (Q R J : ℕ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/1000
  order_pos : 0 < Q
  rounds_pos : 0 < R
  steps : 1/(R:ℝ) ≤ ε^4
  early : 8 ≤ ε^2*J
variable [DecidableEq V] [DecidableEq C]
structure Slot (ε : ℝ) (n Q R J : ℕ) (A L : V → Finset C)
    (B : V → Finset (Option C)) (S : Finset V) : Prop extends Rates ε Q R J where
  size : (S.card:ℝ) ≤ 3*n/R
  le : n ≤ Q
  lists : ∀ x ∈ S, (A x).card = Q
  sub : ∀ x ∈ S, L x ⊆ A x
  spare : ∀ x ∈ S, ε/2*Q ≤ ((L x).card:ℝ)
  outside : ∀ x ∈ S, ((B x).card:ℝ) ≤ 2*Q/R
def Lost (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) (ω : Tape V C) (x : V) : Prop :=
  (∃ c, select (L x) (ω x) = some c ∧ lateAt A J ω x c) ∨
    select (L x) (ω x) ∈ B x ∨
    ∃ y ∈ S.erase x, select (L y) (ω y) = select (L x) (ω x)
def losses (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) (ω : Tape V C) := S.filter (Lost A L B J S ω)
end Discard
end
end PCF
end

-- === Conjectures.PCFSchedule ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
noncomputable section
variable {V C : Type} {R : ℕ}
def Scheduled (f : V → Option C) (σ : V → Fin R) (S : Finset V) (n : ℕ) (δ : ℝ) :=
  ∀ i : ℕ, i < R → |((slot f σ i S).card:ℝ) - (holes f S).card / (R:ℝ)| ≤ δ*n/R
variable [DecidableEq V]
omit [DecidableEq V] in
theorem slot_filter (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    slot f σ i S = (holes f S).filter fun x => (σ x).val = i := by
  ext x
  simp [slot,holes,and_assoc]
private theorem slot_one (f : V → Option C) (u v : V → Fin R) (i : ℕ) (S : Finset V)
    (x : V) (e : ∀ j, j ≠ x → u j = v j) :
    ((slot f u i S).card:ℝ) - (slot f v i S).card ≤ if x ∈ S then 2 else 0 := by
  by_cases hx : x ∈ S
  · have sub : slot f u i S ⊆ insert x (slot f v i S) := by
      intro j hj
      by_cases h : j = x
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (by simpa only [slot,mem_filter,e j h] using hj)
    have hc := (card_le_card sub).trans (card_insert_le _ _)
    rw [if_pos hx,sub_le_iff_le_add']
    exact_mod_cast hc.trans (Nat.add_le_add_left (show 1 ≤ 2 by decide) _)
  · have sub : slot f u i S ⊆ slot f v i S := by
      intro j hj
      have h := ne_of_mem_of_not_mem (mem_filter.mp hj).1 hx
      simpa only [slot,mem_filter,e j h] using hj
    rw [if_neg hx]
    exact sub_nonpos.mpr (by exact_mod_cast card_le_card sub)
theorem slot_changes (f : V → Option C) (i : ℕ) (S : Finset V) :
    Changes (fun x => if x ∈ S then 2 else 0)
      (fun σ : V → Fin R => ((slot f σ i S).card:ℝ)) := by
  intro x u v e
  rw [abs_sub_le_iff]
  exact ⟨slot_one f u v i S x e,slot_one f v u i S x (fun j h => (e j h).symm)⟩
variable [Fintype V] [NeZero R]
theorem slot_avg (f : V → Option C) (i : ℕ) (hi : i < R) (S : Finset V) :
    avg (fun σ : V → Fin R => ((slot f σ i S).card:ℝ)) = (holes f S).card / (R:ℝ) := by
  have he (x : V) : prob (fun σ : V → Fin R => (σ x).val = i) = (R:ℝ)⁻¹ := by
    rw [prob_coord x (fun j : Fin R => j.val = i)]
    have he' (j : Fin R) : j.val = i ↔ j = ⟨i,hi⟩ := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp [prob,avg_eq,he']
  simp only [slot_filter]
  rw [avg_filter (holes f S) (fun (σ : V → Fin R) x => (σ x).val = i)]
  simp only [he,sum_const,nsmul_eq_mul,div_eq_mul_inv]
end
end PCF
end

-- === Conjectures.PCFScheduled ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V C : Type} [Fintype V] [DecidableEq V] {R : ℕ} [NeZero R]
theorem scheduled_tail (f : V → Option C) (S : Finset V) (n : ℕ) (hs : S.card ≤ 2*n)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    prob (fun σ : V → Fin R => ¬ Scheduled f σ S n δ) ≤
      2*R*exp (-((δ/(2*R))^2/16)*n) := by
  let cost := δ / (2*(R:ℝ))
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (NeZero.pos R)
  have hc : 0 < cost := by unfold cost; positivity
  have hc' : cost ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let E (i : ℕ) (σ : V → Fin R) :=
    δ*n/R < |((slot f σ i S).card:ℝ) - (holes f S).card / (R:ℝ)|
  refine (prob_mono ?_).trans ((prob_exists (range R) E).trans ?_)
  · intro σ h
    by_contra! hn
    exact h fun i hi => le_of_not_gt (hn i (mem_range.mpr hi))
  have term (i : ℕ) (hi : i ∈ range R) : prob (E i) ≤ 2*exp (-(cost^2/16)*n) := by
    let F (σ : V → Fin R) := ((slot f σ i S).card:ℝ)
    have hf : avg F = (holes f S).card / (R:ℝ) := slot_avg f i (mem_range.mp hi) S
    have he : cost*((2*n:ℕ):ℝ) = δ*n/R := by
      unfold cost
      push_cast
      ring
    have hu := prob_upper F S (slot_changes f i S) hc hc' (2*n) hs
    have hl := prob_lower F S (slot_changes f i S) hc hc' (2*n) hs
    refine (prob_mono ?_).trans ((prob_or _ _).trans ((add_le_add hu hl).trans ?_))
    · intro σ h
      change δ*n/R < |F σ - _| at h
      rw [hf,he]
      rcases lt_abs.mp h with h|h
      · left
        linarith
      · right
        linarith
    · rw [← two_mul]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      push_cast
      linarith only [mul_nonneg (sq_nonneg cost) (Nat.cast_nonneg (α:=ℝ) n)]
  refine (sum_le_sum term).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold cost
  exact le_of_eq (by ring)
end
end PCF
end

-- === Conjectures.PCFSlots ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} {R n : ℕ} {f : V → Option C} {σ : V → Fin R}
  {S : Finset V} {δ : ℝ}
theorem past_sum (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    (past f σ i S).card = ∑ j ∈ range i, (slot f σ j S).card := by
  simp only [slot_filter]
  rw [sum_card_fiberwise_eq_card_filter (holes f S) (range i) (fun x => (σ x).val)]
  congr 1
  ext x
  simp [past,holes,and_assoc]
theorem holes_proposers (f : V → Option C) (S : Finset V) :
    (holes f S).card + (proposers f S).card = S.card := by
  simpa only [holes,proposers,ne_eq] using card_filter_add_card_filter_not (s:=S)
    (p:=fun i => f i = none)
theorem past_left (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    (past f σ i S).card + (left f σ i S).card = (holes f S).card := by
  have e : past f σ i S = (holes f S).filter fun x => (σ x).val < i := by
    ext x
    simp [past,holes,and_assoc]
  have e' : left f σ i S = (holes f S).filter fun x => ¬ (σ x).val < i := by
    ext x
    simp [left,holes,and_assoc]
  rw [e,e']
  exact card_filter_add_card_filter_not _
theorem Scheduled.slot_bound (h : Scheduled f σ S n δ) (i : ℕ) (hi : i < R) :
    ((slot f σ i S).card:ℝ) ≤ ((S.card:ℝ) + δ*n)/R := by
  have hle : ((holes f S).card:ℝ) ≤ S.card :=
    by exact_mod_cast (card_le_card (filter_subset _ S) : (holes f S).card ≤ S.card)
  rw [add_div,add_comm]
  exact (sub_le_iff_le_add.mp (abs_le.mp (h i hi)).2).trans
    (add_le_add_right (div_le_div_of_nonneg_right hle (by positivity)) _)
theorem Scheduled.slot_upper (h : Scheduled f σ S n δ) (hn : S.card ≤ n)
    (hd : δ ≤ 1) (i : ℕ) (hi : i < R) :
    ((slot f σ i S).card:ℝ) ≤ 2*n/R := by
  refine (h.slot_bound i hi).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hs : (S.card:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hs,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n)]
theorem Scheduled.slot_upper' (h : Scheduled f σ S n δ) (hn : S.card ≤ 2*n)
    (hd : δ ≤ 1) (i : ℕ) (hi : i < R) :
    ((slot f σ i S).card:ℝ) ≤ 3*n/R := by
  refine (h.slot_bound i hi).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hs : (S.card:ℝ) ≤ 2*n := by exact_mod_cast hn
  linarith only [hs,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n)]
end
end PCF
end

-- === Conjectures.PCFLeft ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} {R n : ℕ} [NeZero R] {f : V → Option C} {σ : V → Fin R}
  {S : Finset V} {δ : ℝ}
theorem Scheduled.past (h : Scheduled f σ S n δ) (i : ℕ) (hi : i ≤ R) :
    |((PCF.past f σ i S).card:ℝ) - (i:ℝ)/R*(holes f S).card| ≤ δ*n := by
  have hR : 0 < (R:ℝ) := by exact_mod_cast (NeZero.pos R)
  have hn : 0 ≤ δ*n/(R:ℝ) := le_trans (abs_nonneg _) (h 0 (NeZero.pos R))
  have ht : (i:ℝ) ≤ R := by exact_mod_cast hi
  have he : ((PCF.past f σ i S).card:ℝ) - (i:ℝ)/R*(holes f S).card =
      ∑ j ∈ range i, (((slot f σ j S).card:ℝ) - (holes f S).card/(R:ℝ)) := by
    rw [past_sum,Nat.cast_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ ∑ j ∈ range i, |((slot f σ j S).card:ℝ) - (holes f S).card/(R:ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range i, δ*n/(R:ℝ) :=
      sum_le_sum fun j hj => h j ((mem_range.mp hj).trans_le hi)
    _ = (i:ℝ) * (δ*n/R) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (R:ℝ) * (δ*n/R) := mul_le_mul_of_nonneg_right ht hn
    _ = _ := by field_simp
theorem Scheduled.left (h : Scheduled f σ S n δ) (i : ℕ) (hi : i ≤ R) :
    |((PCF.left f σ i S).card:ℝ) - (1 - (i:ℝ)/R)*(holes f S).card| ≤ δ*n := by
  have eq : ((PCF.past f σ i S).card:ℝ) + (PCF.left f σ i S).card = (holes f S).card :=
    by exact_mod_cast past_left f σ i S
  rw [show ((PCF.left f σ i S).card:ℝ) - (1 - (i:ℝ)/R)*(holes f S).card =
    -(((PCF.past f σ i S).card:ℝ) - (i:ℝ)/R*(holes f S).card) by linarith only [eq],
    abs_neg]
  exact h.past i hi
theorem Scheduled.left_upper (h : Scheduled f σ S n δ) (hs : S.card ≤ n)
    (i : ℕ) (hi : i ≤ R) :
    ((PCF.left f σ i S).card:ℝ) ≤ (1 - (i:ℝ)/R + δ)*n := by
  have ht : (i:ℝ) ≤ R := by exact_mod_cast hi
  have hn : (1:ℝ) - i/(R:ℝ) ≥ 0 := sub_nonneg.mpr
    (div_le_one_of_le₀ ht (by positivity))
  have hc : ((holes f S).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_card (filter_subset _ S)).trans hs
  linarith only [(abs_le.mp (h.left i hi)).2,mul_le_mul_of_nonneg_left hc hn]
end
end PCF
end

-- === Conjectures.PCFEraseCount ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem past_left_union (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    holes f S ⊆ past f σ i S ∪ left f σ i S := by
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  rcases lt_or_ge (σ x).val i with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨m,e,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨m,e,h⟩)
theorem stage_holes (f : V → Option C) (σ : V → Fin R) (ω : Tape V C) (i J : ℕ) (S : Finset V) :
    (holes (stage N A f σ ω i) S).card ≤
    (trouble A J ω (stage N A f σ ω i) (past f σ i S)).card + (left f σ i S).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  have h : f x = none := by
    by_contra ne
    have n : x ∉ past f σ i univ := by simp [past,ne]
    exact ne ((stage_eq n).symm.trans e)
  rcases mem_union.mp (past_left_union f σ i S (mem_filter.mpr ⟨m,h⟩)) with p|l
  · exact mem_union_left _ (mem_filter.mpr ⟨p,Or.inl e⟩)
  exact mem_union_right _ l
variable {W : Type}
def outOfMask (P : V → W → Finset C) (u : V → W) (g : V → Option C) :=
  univ.filter fun x => ∃ c, g x = some c ∧ c ∉ P x (u x)
theorem mask_losses {P : V → W → Finset C} {u : V → W} {J : ℕ}
    (first : ∀ x c, f x = some c → c ∈ P x (u x))
    (early' : ∀ x c, ¬ lateAt A J ω x c → c ∈ P x (u x)) (S : Finset V) :
    S ∩ outOfMask P u (stage N A f σ ω i) ⊆
      trouble A J ω (stage N A f σ ω i) (past f σ i S) := by
  intro x hx
  obtain ⟨m,b⟩ := mem_inter.mp hx
  obtain ⟨c,e,n⟩ := (mem_filter.mp b).2
  have p : x ∈ past f σ i univ := by
    by_contra n'
    exact n (first _ _ ((stage_eq n').symm.trans e))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,(mem_filter.mp p).2⟩,
    Or.inr ⟨c,e,Classical.byContradiction fun a => n (early' x c a)⟩⟩
end
end PCF
end

-- === Conjectures.PCFEraseGood ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type} [DecidableEq V] [DecidableEq C] [Fintype V]
    {f : V → Option C} {P : V → W → Finset C} {u : V → W}
    {B T : Finset (Finset V)} {S : Finset V} {ε : ℝ}
    {N : V → Finset V} {A : V → Finset C}
structure Sufficient (P : V → W → Finset C) (u : V → W) (f : V → Option C)
    (S : Finset V) (ε : ℝ) : Prop where
  singles : 25*ε*S.card ≤ ((PCF.singles f S).card:ℝ)
  holes : ((PCF.holes f S).card:ℝ) ≤ 3*ε*S.card
  unused : ((S ∩ outOfMask P u f).card:ℝ) ≤ ε*S.card
theorem adequate_drop (h : Sufficient P u f S ε) (Y : Finset V)
    (y : ((S ∩ Y).card:ℝ) ≤ 4*ε*S.card) :
    let g := dropAt (outOfMask P u f ∪ Y) f
    ((holes g S).card:ℝ)+ε*S.card ≤ (singles g S).card := by
  let X := outOfMask P u f ∪ Y
  have b : ((S ∩ X).card:ℝ) ≤ 5*ε*S.card := by
    unfold X
    rw [inter_union_distrib_left]
    have c : (((S ∩ outOfMask P u f) ∪ (S ∩ Y)).card:ℝ) ≤
        (S ∩ outOfMask P u f).card + ((S ∩ Y).card:ℝ) := by exact_mod_cast card_union_le _ _
    linarith only [c,y,h.unused]
  obtain ⟨a,d⟩ := drop_loss f S X
  have l : ((singles f S).card:ℝ) ≤ (singles (dropAt X f) S).card + 2*((S ∩ X).card:ℝ) :=
    by exact_mod_cast a
  have m : ((holes (dropAt X f) S).card:ℝ) ≤ (holes f S).card + ((S ∩ X).card:ℝ) :=
    by exact_mod_cast d
  change ((holes (dropAt X f) S).card:ℝ)+ε*S.card ≤ (singles (dropAt X f) S).card
  linarith only [b,l,m,h.holes,h.singles]
theorem good_of_adequate (p : Proper N A f)
    (ok : ∀ S ∈ T, Sufficient P u f S ε ∧ ¬ overload B P S ε u) :
    ∃ g, Good N A T B ε g := by
  obtain ⟨F,hF,cover⟩ := mask_cover B P u
  refine ⟨_,p.dropAt (outOfMask P u f ∪ F.biUnion feet),?_,
    fun S hS => adequate_drop (ok S hS).1 _ (cover_size hF (ok S hS).2)⟩
  intro S hS
  apply erase_small cover _ hS
  intro x c e
  obtain ⟨hx,hc⟩ := dropAt_some.mp e
  refine ⟨?_,fun h => hx (mem_union_right _ h)⟩
  by_contra n
  exact hx (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,c,hc,n⟩))
end
end PCF
end

-- === Conjectures.PCFTestDefs ===
section
namespace PCF
open Finset
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}
def resultColor (N : V → Finset V) (A : V → Finset C) (draw : V → W → Option C)
    (r : ℕ) (u : V → Bundle V C W R) :=
  stage N A (keep N (proposals draw (fun x => (u x).1)))
    (fun x => (u x).2.1) (fun x => (u x).2.2) r
def badTest (N : V → Finset V) (A : V → Finset C) (B : Finset (Finset V))
    (draw : V → W → Option C) (r J : ℕ) (ε : ℝ) (S : Finset V) (u : V → Bundle V C W R) :=
  ¬ (Sufficient (uniformMask A draw R J) u (resultColor N A draw r u) S ε ∧
    ¬ overload B (uniformMask A draw R J) S ε u)
end
end PCF
end

-- === Conjectures.PCFScaleDefs ===
section
namespace PCF
open Real
structure Scale (a α ε : ℝ) (R q m r J : ℕ) : Prop where
  apos : 0 < a
  asmall : a ≤ 1/100
  tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000
  alpha : α ≤ a^2/32
  pos : 0 < ε
  small : ε ≤ α
  mesh : 1/(R:ℝ) ≤ ε^4
  early : 8 ≤ ε^2*J
  rpos : 0 < R
  qr : q ≤ r
  mr : m ≤ r
  rR : r ≤ R
  q_time : 1-(q:ℝ)/R = 1/10000
  m_time : 1-(m:ℝ)/R = α^3/1000
  r_time : 1-(r:ℝ)/R = ε
  blocks_end : 30*ε ≤ exp ((1+10*α)*(log ε - log (1/10000))) * (1/20)
  flex_end : 30*ε ≤ exp ((998/1000)*(log ε - log (α^3/1000))) *
    (exp ((1+10*α)*(log (α^3/1000) - log 1)) * (α/4))
end PCF
end

-- === Conjectures.PCFBound ===
section
namespace PCF
open Real
def TestBound (a α ε : ℝ) (R r J : ℕ) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∃ k : ℕ,
    ∀ {V C W : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      [Fintype W] [Nonempty W] [NeZero R] {N : V → Finset V} {A : V → Finset C}
      {T B : Finset (Finset V)} {Q L M : ℕ} {K ξ : ℝ} {draw : V → W → Option C},
      Data N A T B Q L M K ξ → FirstLaw A Q α draw → 1 ≤ a^2*Q →
      8*ξ*((J+1:ℕ):ℝ)^4 ≤ ε*log 2 →
      ∀ S ∈ T, prob (badTest (R:=R) N A B draw r J ε S) ≤ d*(Q:ℝ)^k*exp (-c*S.card)
end PCF
end

-- === Conjectures.PCFFull ===
section
namespace PCF
variable {V C W : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype W] {N : V → Finset V} {A : V → Finset C}
    {T B : Finset (Finset V)} {Q R r J : ℕ} {α ε : ℝ} {draw : V → W → Option C}
theorem FirstLaw.success (law : FirstLaw A Q α draw) (sn : Simple N)
    (u : V → Bundle V C W R)
    (ok : ∀ S ∈ T, ¬ badTest N A B draw r J ε S u) : ∃ f, Good N A T B ε f := by
  have valid : Proper N A (resultColor N A draw r u) :=
    proper_stage sn (keep_proper (fun x c e => law.valid x (u x).1 c e)) _ _ r
  exact good_of_adequate valid (P := uniformMask A draw R J) (u := u)
    (fun S hs => Classical.byContradiction (ok S hs))
open Real
theorem incidence_constant {ε : ℝ} (hp : 0 < ε) (J : ℕ) :
    ∃ ξ : ℝ, 0 < ξ ∧ 8*ξ*((J+1:ℕ):ℝ)^4 ≤ ε*log 2 := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  let b := ((J+1:ℕ):ℝ)^4
  have h : 0 < b := by unfold b; positivity
  refine ⟨ε*log 2/(8*b),by positivity,?_⟩
  change 8*(ε*log 2/(8*b))*b ≤ _
  exact le_of_eq (by field_simp)
theorem block_threshold {a : ℝ} (ha : 0 < a) (Q₀ : ℕ) :
    ∃ d : ℕ, ∀ Q : ℕ, d ≤ Q → Q₀ ≤ Q ∧ 0 < Q ∧ 1 ≤ a^2*Q := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/a^2)
  refine ⟨max Q₀ (n+1),fun Q hQ => ⟨by omega,by omega,?_⟩⟩
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  exact hn.trans (Nat.cast_le.mpr (by omega))
end PCF
end

-- === Conjectures.PCFReach ===
section
namespace PCF
open Finset
variable {V : Type} [DecidableEq V]
def near (N : V → Finset V) (B : Finset (Finset V)) (S : Finset V) :=
  S ∪ S.biUnion N ∪ S.biUnion (fun x => (incidence B x).biUnion id)
def reach (N : V → Finset V) (B : Finset (Finset V)) : ℕ → Finset V → Finset V
  | 0, S => S
  | r+1, S => near N B (reach N B r S)
theorem subset_near (N : V → Finset V) (B : Finset (Finset V)) (S : Finset V) :
    S ⊆ near N B S :=
  fun _ h => mem_union_left _ (mem_union_left _ h)
theorem near_mono (N : V → Finset V) (B : Finset (Finset V)) :
    Monotone (near N B) := by
  intro S T h
  exact union_subset_union (union_subset_union h (biUnion_subset_biUnion_of_subset_left _ h))
    (biUnion_subset_biUnion_of_subset_left _ h)
theorem reach_mono (N : V → Finset V) (B : Finset (Finset V)) (r : ℕ) :
    Monotone (reach N B r) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih => exact (near_mono N B).comp ih
theorem subset_reach (N : V → Finset V) (B : Finset (Finset V)) (r : ℕ) (S : Finset V) :
    S ⊆ reach N B r S := by
  induction r with
  | zero => exact Subset.rfl
  | succ r ih => exact ih.trans (subset_near _ _ _)
end PCF
end

-- === Conjectures.PCFLocalGraph ===
section
namespace PCF
open Finset
variable {V : Type} [DecidableEq V] {N : V → Finset V} {B : Finset (Finset V)}
  {S U : Finset V}
theorem reach_near (N : V → Finset V) (B : Finset (Finset V)) (r : ℕ) (S : Finset V) :
    reach N B r (near N B S) = near N B (reach N B r S) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [reach,ih,reach]
theorem near_overlap (simple : Simple N) (h : ¬ Disjoint S (near N B U)) :
    ¬ Disjoint (near N B S) U := by
  obtain ⟨x,hx,hu⟩ := not_disjoint_iff.mp h
  apply not_disjoint_iff.mpr
  rcases mem_union.mp hu with hu|hu
  · rcases mem_union.mp hu with hu|hu
    · exact ⟨x,subset_near N B S hx,hu⟩
    · obtain ⟨y,hy,he⟩ := mem_biUnion.mp hu
      exact ⟨y,mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,hx,simple.symm he⟩)),hy⟩
  · obtain ⟨y,hy,he⟩ := mem_biUnion.mp hu
    obtain ⟨D,hd,hxd⟩ := mem_biUnion.mp he
    obtain ⟨hb,hyd⟩ := mem_filter.mp hd
    exact ⟨y,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr
      ⟨D,mem_filter.mpr ⟨hb,hxd⟩,hyd⟩⟩),hy⟩
theorem reach_overlap (simple : Simple N) {r : ℕ} (h : ¬ Disjoint S (reach N B r U)) :
    ¬ Disjoint (reach N B r S) U := by
  induction r generalizing S with
  | zero => exact h
  | succ r ih =>
    rw [reach,← reach_near]
    exact ih (near_overlap simple h)
def dependencies (N : V → Finset V) (B T : Finset (Finset V)) (r : ℕ) (S : T) : Finset T :=
  univ.filter fun U => ¬ Disjoint (reach N B r S) (reach N B r U)
theorem dependency_incidence (simple : Simple N) (B T : Finset (Finset V))
    (r : ℕ) (S : T) {U : T} (h : U ∈ dependencies N B T r S) :
    U.val ∈ (reach N B r (reach N B r S)).biUnion (incidence T) := by
  obtain ⟨x,hx,hU⟩ := not_disjoint_iff.mp (reach_overlap simple (mem_filter.mp h).2)
  exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨U.property,hU⟩⟩
end PCF
end

-- === Conjectures.PCFTestNear ===
section
namespace PCF
open Finset
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}
omit [Fintype V] in
theorem test_neighbor (B : Finset (Finset V)) (hx : x ∈ S) (hy : y ∈ N x) :
    y ∈ near N B S :=
  mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hy⟩))
omit [Fintype V] [Fintype C] in
theorem keep_near {f g : V → Option C}
    (eq : ∀ x ∈ near N B S, f x = g x) (hx : x ∈ S) :
    keep N f x = keep N g x := by
  have fx := eq _ (subset_near _ _ _ hx)
  have h : (∀ y ∈ N x, f y ≠ f x) ↔ ∀ y ∈ N x, g y ≠ g x := by
    refine forall_congr' fun y => forall_congr' fun hy => ?_
    rw [fx,eq _ (test_neighbor B hx hy)]
  simp only [keep,h]
  rw [fx]
omit [Fintype V] [Fintype C] in
theorem spare_near (A : V → Finset C) {f g : V → Option C}
    (eq : ∀ x ∈ near N B S, f x = g x) (hx : x ∈ S) :
    spare N A f x = spare N A g x := by
  have e : used (A x) f (N x) = used (A x) g (N x) := by
    refine filter_congr fun c _ => ?_
    exact ⟨fun ⟨y,hy,fy⟩ => ⟨y,hy,(eq _ (test_neighbor B hx hy)).symm.trans fy⟩,
      fun ⟨y,hy,gy⟩ => ⟨y,hy,(eq _ (test_neighbor B hx hy)).trans gy⟩⟩
  rw [spare,spare,e]
omit [Fintype V] [Fintype C] in
theorem first_near (draw : V → W → Option C)
    (eq : ∀ x ∈ near N B S, u x = v x) (hx : x ∈ S) :
    keep N (proposals draw (fun x => (u x).1)) x =
      keep N (proposals draw (fun x => (v x).1)) x := by
  apply keep_near (B:=B) _ hx
  intro y hy
  simp [proposals,eq _ hy]
end
end PCF
end

-- === Conjectures.PCFTestMask ===
section
namespace PCF
open Finset
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}
omit [Fintype C] in
theorem Sufficient.transfer {P : V → W → Finset C} {u v : V → W}
    {f g : V → Option C} {ε : ℝ} (h : Sufficient P u f S ε)
    (eq : ∀ x ∈ S, u x = v x) (valid : ∀ x ∈ S, f x = g x) : Sufficient P v g S ε := by
  have a : PCF.singles f S = PCF.singles g S := by
    ext x
    simp only [PCF.singles,mem_filter]
    refine and_congr_right fun hx => ?_
    refine and_congr (by rw [valid _ hx]) (forall_congr' fun y => forall_congr' fun hy => ?_)
    rw [valid _ hx,valid _ hy]
  have b : PCF.holes f S = PCF.holes g S := by
    refine filter_congr fun x hx => ?_
    rw [valid _ hx]
  have c : S ∩ outOfMask P u f = S ∩ outOfMask P v g := by
    ext x
    by_cases hx : x ∈ S
    · simp only [mem_inter,outOfMask,mem_filter,valid _ hx,eq _ hx]
    simp [hx]
  exact ⟨by rw [← a]; exact h.singles,by rw [← b]; exact h.holes,by rw [← c]; exact h.unused⟩
omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem overload_reads (N : V → Finset V) (B : Finset (Finset V)) (S : Finset V)
    (P : V → W → Finset C) (ε : ℝ) : Reads (near N B S) (overload B P S ε) := by
  refine packed_local _ _ _ (fun _ _ => hit_local _ _) ?_ _
  intro t ht y hy
  obtain ⟨m,x,hx,hxt⟩ := mem_filter.mp ht
  obtain ⟨Z,hZ,sub⟩ := (mem_full.mp m).1
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,
    mem_biUnion.mpr ⟨Z,mem_filter.mpr ⟨hZ,sub hxt⟩,sub hy⟩⟩)
end
end PCF
end

-- === Conjectures.PCFTestStage ===
section
namespace PCF
open Finset
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}
theorem resultColor_reads (A : V → Finset C) (draw : V → W → Option C)
    (eq : ∀ x ∈ reach N B (2*r+1) S, u x = v x) (hx : x ∈ S) :
    resultColor N A draw r u x = resultColor N A draw r v x := by
  induction r generalizing S x with
  | zero => exact first_near draw (B:=B) eq hx
  | succ r ih =>
    let Z := near N B S
    let f (w : V → Bundle V C W R) := keep N (proposals draw (fun y => (w y).1))
    let U (w : V → Bundle V C W R) := slot (f w) (fun y => (w y).2.1) r univ
    let p (w : V → Bundle V C W R) :=
      bids N A (resultColor N A draw r w) (U w) (fun y => (w y).2.2)
    have eq' : ∀ y ∈ reach N B (2*r+1) (near N B Z), u y = v y := by
      unfold Z
      rw [reach_near,reach_near]
      rw [show 2*(r+1)+1 = 2*r+1+1+1 by omega,reach,reach] at eq
      exact eq
    have old : ∀ y ∈ near N B Z, resultColor N A draw r u y = resultColor N A draw r v y :=
      fun _ hy => ih eq' hy
    have e : ∀ y ∈ near N B Z, u y = v y := fun _ hy => eq' _ (subset_reach _ _ _ _ hy)
    have slot_eq (y : V) (hy : y ∈ Z) : y ∈ U u ↔ y ∈ U v := by
      have first : f u y = f v y := first_near draw e hy
      simp only [U,slot,mem_filter,first,e _ (subset_near _ _ _ hy)]
    have bid_eq (y : V) (hy : y ∈ Z) : p u y = p v y := by
      simp only [p,bids,slot_eq _ hy,spare_near A old hy,e _ (subset_near _ _ _ hy)]
    have here : x ∈ Z := subset_near _ _ _ hx
    change (if x ∈ U u then keep N (p u) x else resultColor N A draw r u x) =
      (if x ∈ U v then keep N (p v) x else resultColor N A draw r v x)
    simp only [slot_eq _ here,keep_near (B:=B) bid_eq hx,old _ (subset_near _ _ _ here)]
end
end PCF
end

-- === Conjectures.PCFTestReads ===
section
namespace PCF
open Finset
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}
theorem badTest_reads (N : V → Finset V) (A : V → Finset C) (B : Finset (Finset V))
    (draw : V → W → Option C) (R r J : ℕ) (ε : ℝ) (S : Finset V) :
    Reads (reach N B (2*r+1) S) (badTest (R:=R) N A B draw r J ε S) := by
  intro u v eq
  have same : ∀ x ∈ S, u x = v x := fun _ hx => eq _ (subset_reach _ _ _ _ hx)
  have first : ∀ x ∈ near N B S, u x = v x := by
    intro x hx
    apply eq
    rw [reach]
    exact near_mono N B (subset_reach _ _ _ _) hx
  have colors : ∀ x ∈ S, resultColor N A draw r u x = resultColor N A draw r v x :=
    fun _ hx => resultColor_reads A draw eq hx
  unfold badTest
  refine not_congr (and_congr ?_ (not_congr (overload_reads N B S _ ε u v first)))
  exact ⟨fun h => h.transfer same colors,
    fun h => h.transfer (fun x hx => (same x hx).symm) (fun x hx => (colors x hx).symm)⟩
end
end PCF
end

-- === Conjectures.PCFLocalBound ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] {N : V → Finset V}
  {A : V → Finset C} {B T : Finset (Finset V)} {Q L M : ℕ} {K ξ : ℝ}
theorem Data.near_card (h : Data N A T B Q L M K ξ) (hq : 2 ≤ Q) (S : Finset V) :
    (near N B S).card ≤ S.card * Q^3 := by
  have hs (x : V) : ((incidence B x).biUnion id).card ≤ Q^2 := by
    rw [sq]
    refine (card_biUnion_le_card_mul _ _ Q ?_).trans
      (Nat.mul_le_mul_right Q ((h.small_inc x).trans h.count))
    exact fun D hD => (h.small D (mem_filter.mp hD).1).trans h.size
  refine (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul S N Q (fun i _ => h.degree i)) _))
    (card_biUnion_le_card_mul _ _ (Q^2) (fun i _ => hs i))).trans ?_)
  have hp : 1 + Q + Q^2 ≤ Q^3 := by
    have h₂ : 1 + Q ≤ Q^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (Q^2) hq]
  exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul_left S.card hp)
theorem Data.reach_card (h : Data N A T B Q L M K ξ) (hq : 2 ≤ Q) (r : ℕ) (S : Finset V) :
    (reach N B r S).card ≤ S.card * Q^(3*r) := by
  induction r with
  | zero => simp [reach]
  | succ r ih =>
    rw [reach,Nat.mul_succ,pow_add,← mul_assoc]
    exact (h.near_card hq _).trans (Nat.mul_le_mul_right _ ih)
theorem Data.dependency_card (h : Data N A T B Q L M K ξ) (hq : 2 ≤ Q) (r : ℕ) (S : T) :
    (dependencies N B T r S).card ≤ Q^(6*r+2) := by
  let X := reach N B r (reach N B r S)
  have hc : (dependencies N B T r S).card ≤ (X.biUnion (incidence T)).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ e => Subtype.ext e)
    exact fun _ hu => dependency_incidence h.simple B T r S hu
  calc
    _ ≤ X.card * Q := hc.trans (card_biUnion_le_card_mul X _ Q (fun x _ => h.test_inc x))
    _ ≤ (S.val.card * Q^(3*r) * Q^(3*r)) * Q := Nat.mul_le_mul_right Q
      ((h.reach_card hq r _).trans (Nat.mul_le_mul_right _ (h.reach_card hq r _)))
    _ ≤ Q * Q^(3*r) * Q^(3*r) * Q := by
      have hs := (h.tests S.val S.property).2
      gcongr
    _ = Q^(6*r+2) := by
      rw [← pow_succ',← pow_add,← pow_succ]
      congr 1
      omega
end PCF
end

-- === Conjectures.PCFLocal ===
section
namespace PCF
open Finset CliqueFreePacking
open scoped Classical
noncomputable section
private theorem prob_member {Ω : Type} [Fintype Ω] (S : Finset Ω) :
    Sampling.prob uni S = prob (fun ω => ω ∈ S) := by
  unfold Sampling.prob prob avg Drift.mean
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  congr 1
  ext x
  simp
variable {V C W : Type} [DecidableEq V] [Fintype V] [Fintype W] [Nonempty W]
  {N : V → Finset V} {A : V → Finset C} {B T : Finset (Finset V)}
  {Q L M : ℕ} {K ξ : ℝ}
theorem Data.simultaneous (h : Data N A T B Q L M K ξ) (hq : 2 ≤ Q) (r : ℕ)
    (bad : Finset V → (V → W) → Prop)
    (loc : ∀ S ∈ T, Reads (reach N B r S) (bad S))
    (rare : ∀ S ∈ T, 4*((Q:ℝ)^(6*r+2)+1)*prob (bad S) ≤ 1) :
    ∃ ω, ∀ S ∈ T, ¬ bad S ω := by
  let ok (S : T) (ω : V → W) := ¬ bad S.val ω
  suffices ∃ ω, ∀ S : T, ok S ω by
    obtain ⟨ω,hω⟩ := this
    exact ⟨ω,fun S hS => hω ⟨S,hS⟩⟩
  refine Sampling.symmetric (ok:=ok) uni_nonneg uni_sum (dependencies N B T r)
    (Q^(6*r+2)) (h.dependency_card hq r) ?_ ?_
  · intro S U _ dis
    simp only [prob_member,mem_inter,Sampling.bad,mem_filter,mem_univ,true_and,ok,
      not_not,Sampling.mem_avoid]
    apply prob_separate (loc _ S.property)
    intro u v eq
    refine forall_congr' fun D => forall_congr' fun hd => not_congr
      (loc _ D.property u v fun x hx => eq x ?_)
    intro hs
    exact disjoint_left.mp dis hd (mem_filter.mpr ⟨mem_univ _,
      not_disjoint_iff.mpr ⟨x,hs,hx⟩⟩)
  · intro S
    simp only [prob_member,Sampling.bad,mem_filter,mem_univ,true_and,ok,not_not,Nat.cast_pow]
    exact rare _ S.property
end
end PCF
end

-- === Conjectures.PCFLocalLemma ===
section
namespace PCF
open Finset Real
noncomputable section
theorem local_scale {q s c d : ℝ} {m k : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hq : 1 ≤ q) (hbig : 8*d ≤ q)
    (hs : ((m+k+1:ℕ):ℝ)/c * log q ≤ s) :
    4*(q^m+1)*(d*q^k*exp (-c*s)) ≤ 1 := by
  have hp : 0 < q := by linarith
  have he : exp (-c*s) ≤ (q^(m+k+1))⁻¹ := by
    rw [neg_mul,exp_neg,← exp_log (pow_pos hp (m+k+1)),log_pow]
    apply (inv_le_inv₀ (exp_pos _) (exp_pos _)).mpr
    rw [exp_le_exp]
    rwa [div_mul_eq_mul_div,div_le_iff₀' hc] at hs
  calc
    _ = (4*(q^m+1)*d*q^k)*exp (-c*s) := by ring
    _ ≤ (4*(2*q^m)*d*q^k)*(q^(m+k+1))⁻¹ := by
      have hm : q^m + 1 ≤ 2*q^m := by linarith [one_le_pow₀ hq (n:=m)]
      gcongr
    _ = (8*d)*q^m*q^k*(q^(m+k+1))⁻¹ := by ring
    _ ≤ q*q^m*q^k*(q^(m+k+1))⁻¹ := by gcongr
    _ = 1 := by
      rw [mul_assoc q,pow_succ',pow_add,mul_inv_cancel₀]
      positivity
theorem simultaneous (r : ℕ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ Q₀ : ℕ,
    ∀ {V C W : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
      {T B : Finset (Finset V)} {Q L M : ℕ} {ξ : ℝ},
    Q₀ ≤ Q → Data N A T B Q L M K ξ →
    ∀ bad : Finset V → (V → W) → Prop,
      (∀ S ∈ T, Reads (reach N B r S) (bad S)) →
      (∀ S ∈ T, prob (bad S) ≤ d*(Q:ℝ)^k*exp (-c*S.card)) →
      ∃ ω, ∀ S ∈ T, ¬ bad S ω := by
  obtain ⟨n,hn⟩ := exists_nat_ge (8*d)
  refine ⟨((6*r+2+k+1:ℕ):ℝ)/c,by positivity,max 2 n,?_⟩
  intro V C W _ _ _ _ _ _ N A T B Q L M ξ hQ h bad loc p
  have hq := (le_max_left 2 n).trans hQ
  have hq' : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have he : 8*d ≤ Q := hn.trans (Nat.cast_le.mpr ((le_max_right 2 n).trans hQ))
  apply h.simultaneous hq r bad loc
  intro S hS
  exact (mul_le_mul_of_nonneg_left (p S hS) (by positivity)).trans
    (local_scale hc hd hq' he (h.tests S hS).1)
end
end PCF
end

-- === Conjectures.PCFFinal ===
section
namespace PCF
theorem TestBound.partial_lists {a ε : ℝ} {k R q m r J : ℕ}
    (h : TestBound a (k:ℝ)⁻¹ ε R r J)
    (s : Scale a (k:ℝ)⁻¹ ε R q m r J) (hk : 0 < k) :
    ∃ ξ K : ℝ, 0 < ξ ∧ 0 < K ∧ ∃ Q₀ : ℕ, Partial ε ξ K Q₀ := by
  obtain ⟨c,d,hc,hd,b,probability⟩ := h
  obtain ⟨K,hK,Q₀,choose⟩ := simultaneous (2*r+1) c d hc hd b
  obtain ⟨ξ,hξ,price⟩ := incidence_constant s.pos J
  obtain ⟨t,threshold⟩ := block_threshold s.apos Q₀
  refine ⟨ξ,K,hξ,hK,t,?_⟩
  intro V C _ _ _ _ N A T B Q L M large data
  obtain ⟨le,pos,cap⟩ := threshold Q large
  let _ : NeZero k := ⟨hk.ne'⟩
  let _ : NeZero R := ⟨s.rpos.ne'⟩
  let _ : NeZero Q := ⟨pos.ne'⟩
  have law := FirstLaw.uniform (k := k) data.lists
  let draw := firstDraw (k := k) data.lists
  obtain ⟨u,ok⟩ := choose le data (badTest (R:=R) N A B draw r J ε)
    (fun S _ => badTest_reads N A B draw R r J ε S)
    (probability data law cap price)
  exact law.success data.simple u ok
end PCF
end

-- === Conjectures.PCFCompleteOne ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
def palette (f : V → Option C) (S : Finset V) : Finset (Option C) := (S.image f).erase none
def addColor (f : V → Option C) (x : V) (c : C) : V → Option C :=
  Function.update f x (some c)
def Keeps (f g : V → Option C) : Prop := ∀ v, f v ≠ none → g v = f v
variable {N : V → Finset V} {A : V → Finset C} {f g : V → Option C}
  {x y : V} {c : C} {S : Finset V}
omit [DecidableEq C] in
@[simp] lemma add_self : addColor f x c x = some c := Function.update_self _ _ _
omit [DecidableEq C] in
lemma add_other (h : y ≠ x) : addColor f x c y = f y := Function.update_of_ne h _ _
omit [DecidableEq V] in
lemma palette_mem (hy : y ∈ S) (h : f y ≠ none) : f y ∈ palette f S :=
  mem_erase.mpr ⟨h,mem_image_of_mem _ hy⟩
omit [DecidableEq V] in
lemma palette_card (f : V → Option C) (S : Finset V) : (palette f S).card ≤ S.card :=
  (card_le_card (erase_subset _ _)).trans card_image_le
lemma available {L : Finset C} {D : Finset (Option C)} (h : D.card < L.card) :
    ∃ c ∈ L, some c ∉ D := by
  by_contra! hn
  have le := card_le_card_of_injOn some hn (fun _ _ _ _ e => Option.some.inj e)
  exact (not_lt_of_ge le) h
omit [DecidableEq C] in
lemma add_keeps (hx : f x = none) : Keeps f (addColor f x c) :=
  fun _ hy => add_other (fun eq => hy (eq ▸ hx))
lemma Proper.add (p : Proper N A f) (simple : Simple N)
    (hc : c ∈ A x) (free : some c ∉ palette f (N x)) : Proper N A (addColor f x c) := by
  have avoid (v : V) (hv : v ∈ N x) : addColor f x c v ≠ some c := by
    rw [add_other (show v ≠ x by intro e; subst v; exact simple.loopless _ hv)]
    intro eq
    exact free (mem_erase.mpr ⟨by simp,mem_image.mpr ⟨v,hv,eq⟩⟩)
  constructor
  · intro v a h
    by_cases e : v = x
    · subst v
      rw [add_self] at h
      exact Option.some.inj h ▸ hc
    rw [add_other e] at h
    exact p.listed _ _ h
  · intro v u a adj eq ne
    by_cases e : v = x
    · subst v
      rw [add_self] at eq
      exact avoid u adj (ne.trans eq.symm)
    by_cases e' : u = x
    · subst u
      rw [add_self] at ne
      exact avoid v (simple.symm adj) (eq.trans ne.symm)
    rw [add_other e] at eq
    rw [add_other e'] at ne
    exact p.diff _ _ _ adj eq ne
end PCF
end

-- === Conjectures.PCFCompleteSteps ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f : V → Option C}
  {R : (V → Option C) → Prop}
def CanFill (N : V → Finset V) (A : V → Finset C)
    (R : (V → Option C) → Prop) : Prop :=
  ∀ f, R f → ∀ x, f x = none → ∃ D : Finset (Option C),
    (N x).card + D.card < (A x).card ∧ ∀ c, some c ∉ D → R (addColor f x c)
theorem fill (sn : Simple N) (step : CanFill N A R)
    (s : Finset V) (pf : Proper N A f) (hf : R f) :
    ∃ g, Proper N A g ∧ R g ∧ Keeps f g ∧ ∀ x ∈ s, g x ≠ none := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,pf,hf,fun _ _ => rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨g,pg,hg,keep,full⟩ := ih
    by_cases hx : g x = none
    · obtain ⟨D,hD,next⟩ := step g hg x hx
      have cap : (palette g (N x) ∪ D).card < (A x).card :=
        lt_of_le_of_lt ((card_union_le _ _).trans
          (Nat.add_le_add_right (palette_card _ _) _)) hD
      obtain ⟨c,hc,free⟩ := available cap
      rw [mem_union,not_or] at free
      have stable : Keeps g (addColor g x c) := add_keeps hx
      refine ⟨_,pg.add sn hc free.1,next c free.2,?_,?_⟩
      · intro v hv
        rw [stable v (by rw [keep _ hv]; exact hv),keep _ hv]
      · intro v hv
        rcases mem_insert.mp hv with e|e
        · subst v
          simp
        rw [stable _ (full _ e)]
        exact full _ e
    · exact ⟨g,pg,hg,keep,fun v hv => (mem_insert.mp hv).elim (fun e => e ▸ hx) (full v)⟩
end PCF
end

-- === Conjectures.PCFCompleteExtension ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {f g : V → Option C} {S : Finset V} {x y : V} {c : C}
lemma single_mem : x ∈ singles f S ↔
    x ∈ S ∧ f x ≠ none ∧ ∀ y ∈ S, f y = f x → y = x := mem_filter
lemma single_survives (hx : f x = none) (hy : y ∈ singles f S)
    (safe : x ∈ S → some c ≠ f y) : y ∈ singles (addColor f x c) S := by
  obtain ⟨ys,p,u⟩ := single_mem.mp hy
  have ny : y ≠ x := fun e => p (e ▸ hx)
  rw [single_mem, add_other ny]
  refine ⟨ys,p,fun z zs eq => ?_⟩
  by_cases h : z = x
  · subst z
    exact (safe zs (by simpa using eq)).elim
  rw [add_other h] at eq
  exact u _ zs eq
lemma fresh_single (xs : x ∈ S) (free : some c ∉ palette f S) :
    x ∈ singles (addColor f x c) S := by
  rw [single_mem,add_self]
  refine ⟨xs,by simp,fun y ys e => ?_⟩
  by_contra ne
  rw [add_other ne] at e
  exact free (mem_erase.mpr ⟨by simp,mem_image.mpr ⟨y,ys,e⟩⟩)
lemma Keeps.budget (k : Keeps f g) (S : Finset V) :
    (singles f S).card ≤ (singles g S).card + (holes f S).card := by
  have loss : (singles f S \ singles g S).card ≤ ((holes f S).image g).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      obtain ⟨is,p,u⟩ := single_mem.mp a
      by_contra hn
      apply b
      rw [single_mem,k i p]
      refine ⟨is,p,fun j js eq => ?_⟩
      by_cases hj : f j = none
      · exact (hn (mem_image.mpr ⟨j, mem_filter.mpr ⟨js,hj⟩, eq⟩)).elim
      rw [k _ hj] at eq
      exact u _ js eq
    · intro i hi j hj e
      exact (single_mem.mp (mem_sdiff.mp hj).1).2.2 i
        (single_mem.mp (mem_sdiff.mp hi).1).1 e
  have sub : singles f S ⊆ singles g S ∪ (singles f S \ singles g S) := by
    intro i hi
    by_cases h : i ∈ singles g S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (loss.trans card_image_le) _))
theorem Keeps.test (k : Keeps f g) {γ : ℝ}
    (h : ((holes f S).card:ℝ) + γ*S.card ≤ (singles f S).card) :
    γ*S.card ≤ ((singles g S).card:ℝ) := by
  have e : ((singles f S).card:ℝ) ≤ (singles g S).card + (holes f S).card := by
    exact_mod_cast k.budget S
  linarith
end PCF
end

-- === Conjectures.PCFHighPalette ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C] {S : Finset V}
  {f : V → Option C} {x : V}
lemma repeated : x ∈ nonsingles f S ↔
    x ∈ S ∧ f x ≠ none ∧ ∃ y ∈ S, f y = f x ∧ y ≠ x := by
  rw [nonsingles, mem_sdiff,mem_union,holes,mem_filter,single_mem]
  by_cases a : x ∈ S <;> by_cases b : f x = none <;> simp [a,b]
theorem small_palette (h : (nonsingles f S).card ≤ 2) :
    (palette f S).card ≤ (singles f S).card + 1 := by
  have tiny : ((nonsingles f S).image f).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    by_contra ne
    obtain ⟨is,col,k,ks,eq,nk⟩ := repeated.mp hi
    have hk : k ∈ nonsingles f S :=
      repeated.mpr ⟨ks,by rwa [eq],i,is,eq.symm,nk.symm⟩
    have ij : i ≠ j := fun e => ne (congrArg f e)
    have kj : k ≠ j := fun e => ne (eq.symm.trans (congrArg f e))
    have sub : ({i,j,k} : Finset V) ⊆ nonsingles f S := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    have le := (card_le_card sub).trans h
    rw [card_insert_of_notMem (by simp [ij,nk.symm]),card_pair kj.symm] at le
    omega
  have sub : palette f S ⊆ (singles f S).image f ∪ (nonsingles f S).image f := by
    intro a ha
    obtain ⟨col,used⟩ := mem_erase.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp used
    by_cases hs : i ∈ singles f S
    · exact mem_union_left _ (mem_image_of_mem _ hs)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
      ⟨hi,by simp [holes,col,hs]⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le tiny))
def Protects (f : V → Option C) (S : Finset V) (h : ℕ) (P : (V → Option C) → Prop) :=
  ∃ D : Finset (Option C), D.card ≤ h ∧
    ∀ x c, f x = none → (x ∈ S → some c ∉ D) → P (addColor f x c)
lemma protect_singletons {h : ℕ} (enough : h ≤ (singles f S).card) :
    Protects f S h (fun g => h ≤ (singles g S).card) := by
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq enough
  refine ⟨U.image f,card_image_le.trans_eq size,?_⟩
  intro v c hv safe
  rw [← size]
  apply card_le_card
  intro i hi
  exact single_survives hv (sub hi) (fun a b => safe a (mem_image.mpr ⟨i,hi,b.symm⟩))
end PCF
end

-- === Conjectures.PCFHighFresh ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {f : V → Option C} {x : V} {c : C} {h : ℕ}
theorem fresh_subset (fresh : x ∈ S → some c ∉ palette f S) :
    nonsingles (addColor f x c) S ⊆ nonsingles f S := by
  intro i hi
  obtain ⟨is,col,j,js,eq,ne⟩ := repeated.mp hi
  have not_new (a b : V) (ha : a ∈ S) (hb : b ∈ S) (nab : b ≠ a)
      (same : addColor f x c b = addColor f x c a) : a ≠ x := by
    intro e
    subst a
    rw [add_self,add_other nab] at same
    exact fresh ha (mem_erase.mpr ⟨by simp,mem_image.mpr ⟨b,hb,same⟩⟩)
  have ix := not_new i j is js ne eq
  have jx := not_new j i js is ne.symm eq.symm
  rw [add_other ix] at col
  rw [add_other ix,add_other jx] at eq
  exact repeated.mpr ⟨is,col,j,js,eq,ne⟩
def Adequate (h : ℕ) (S : Finset V) (f : V → Option C) : Prop :=
  h ≤ (singles f S).card ∨ (nonsingles f S).card ≤ 2
theorem Adequate.protect (ok : Adequate h S f) : Protects f S h (Adequate h S) := by
  by_cases enough : h ≤ (singles f S).card
  · obtain ⟨D,hd,hd'⟩ := protect_singletons enough
    exact ⟨D,hd,fun i a hi ha => Or.inl (hd' i a hi ha)⟩
  have small := ok.resolve_left enough
  exact ⟨palette f S,(small_palette small).trans (by omega),
    fun _ _ _ free => Or.inr ((card_le_card (fresh_subset free)).trans small)⟩
theorem Adequate.finish (ok : Adequate h S f) (size : h+2 ≤ S.card) (full : ∀ x, f x ≠ none) :
    h ≤ (singles f S).card := by
  rcases ok with h|h
  · exact h
  have empty : holes f S = ∅ := by ext; simp [holes,full]
  rw [nonsingles,empty,empty_union,card_sdiff_of_subset (show singles f S ⊆ S from filter_subset _ _)] at h
  omega
end PCF
end

-- === Conjectures.PCFCompleteTotals ===
section
namespace PCF
open Finset
variable {V C : Type}
def Coloring (N : V → Finset V) (A : V → Finset C) (c : V → C) : Prop :=
  (∀ x, c x ∈ A x) ∧ ∀ x y, y ∈ N x → c x ≠ c y
variable {N : V → Finset V} {A : V → Finset C} {f : V → Option C}
theorem Proper.total (p : Proper N A f) (full : ∀ x, f x ≠ none) :
    ∃ c : V → C, Coloring N A c ∧ f = fun x => some (c x) := by
  have e (x : V) : ∃ a, f x = some a := by
    cases h : f x with
    | some a => exact ⟨a,rfl⟩
    | none => exact (full x h).elim
  choose c hc using e
  refine ⟨c, ⟨fun x => p.listed _ _ (hc x),?_⟩,funext hc⟩
  intro x y adj eq
  exact p.diff _ _ _ adj (hc x) ((hc y).trans (congrArg some eq.symm))
theorem Proper.enlarge {A' : V → Finset C} (p : Proper N A' f) (le : ∀ x, A' x ⊆ A x) :
    Proper N A f := ⟨fun x c h => le x (p.listed x c h),p.diff⟩
theorem reduce_lists (Q : ℕ) (size : ∀ x, Q ≤ (A x).card) :
    ∃ A' : V → Finset C, (∀ x, A' x ⊆ A x) ∧ ∀ x, (A' x).card = Q := by
  choose A' sub card using fun x => exists_subset_card_eq (size x)
  exact ⟨A',sub,card⟩
variable [DecidableEq V] [DecidableEq C]
def witnesses (c : V → C) (S : Finset V) := singles (fun x => some (c x)) S
theorem mem_witnesses {c : V → C} {S : Finset V} {x : V} :
    x ∈ witnesses c S ↔ x ∈ S ∧ ∀ y ∈ S, c y = c x → y = x := by
  simp [witnesses,single_mem]
theorem witness_colors (c : V → C) (S : Finset V) :
    ((witnesses c S).image c).card = (witnesses c S).card := by
  exact card_image_of_injOn (fun x hx y hy e =>
    (mem_witnesses.mp hy).2 x (mem_witnesses.mp hx).1 e)
def PCFColor (N : V → Finset V) (A : V → Finset C) (h : ℕ) (c : V → C) : Prop :=
  Coloring N A c ∧ ∀ v, min h (N v).card ≤ (witnesses c (N v)).card
end PCF
end

-- === Conjectures.PCFCompleteTests ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] {N S : V → Finset V}
theorem local_incidence (sn : Simple N) (sub : ∀ y, S y ⊆ N y)
    (U : Finset V) (x : V) :
    incidence (U.image S) x ⊆ ((N x) ∩ U).image S := by
  intro T h
  obtain ⟨hT,hx⟩ := mem_filter.mp h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hT
  exact mem_image.mpr ⟨v,mem_inter.mpr ⟨sn.symm (sub v hx),hv⟩,rfl⟩
theorem local_count (sn : Simple N) (sub : ∀ y, S y ⊆ N y)
    (U : Finset V) (x : V) : (incidence (U.image S) x).card ≤ (N x).card :=
  (card_le_card (local_incidence sn sub U x)).trans
    (card_image_le.trans (card_le_card inter_subset_left))
variable [Fintype V] [Fintype C] [DecidableEq C] {A : V → Finset C}
  {γ ξ K : ℝ} {Q₀ Q : ℕ}
theorem tests_only (partialLists : Partial γ ξ K Q₀) (hξ : 0 < ξ)
    (sn : Simple N) (hn : ∀ x, (N x).card ≤ Q) (hq : Q₀ ≤ Q)
    (ha : ∀ x, Q < (A x).card) (T : Finset (Finset V))
    (tests : ∀ S ∈ T, K * Real.log Q ≤ (S.card:ℝ) ∧ S.card ≤ Q)
    (inc : ∀ x, (incidence T x).card ≤ Q) :
    ∃ c : V → C, Coloring N A c ∧ ∀ S ∈ T, γ*S.card ≤ ((witnesses c S).card:ℝ) := by
  obtain ⟨A',sub,size⟩ := reduce_lists Q (fun x => (ha x).le)
  have data : Data N A' T ∅ Q 0 0 K ξ :=
    ⟨sn,hn,size,tests,inc,by simp,by simp [incidence],Nat.zero_le _,Nat.zero_le _,
      by simp; positivity⟩
  obtain ⟨f,hf⟩ := partialLists N A' T ∅ Q 0 0 hq data
  have step : CanFill N A (fun _ => True) := by
    intro g _ x _
    exact ⟨∅, by simpa using (hn x).trans_lt (ha x),fun _ _ => trivial⟩
  obtain ⟨g,pg,_,keep,full⟩ := fill sn step univ (hf.proper.enlarge sub) trivial
  obtain ⟨c,hc,rfl⟩ := pg.total (fun x => full x (mem_univ _))
  exact ⟨c,hc,fun S hs => keep.test (hf.tests S hs)⟩
end PCF
end

-- === Conjectures.PCFHighSmall ===
section
namespace PCF
open Finset
theorem union_bound {I D : Type} [DecidableEq D] {a : ℕ}
    (S : Finset I) (F : I → Finset D) (h : ∀ i ∈ S, (F i).card ≤ a) :
    (S.biUnion F).card ≤ a * S.card := by
  calc
    _ ≤ ∑ i ∈ S, (F i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, a := sum_le_sum h
    _ = a * S.card := by simp [Nat.mul_comm]
variable {V C : Type} [DecidableEq V] [DecidableEq C] {B T : Finset (Finset V)}
  {N : V → Finset V} {A : V → Finset C} {h : ℕ}
theorem small_step (budget : ∀ x, (N x).card + h*(incidence B x).card < (A x).card) :
    CanFill N A (fun f => ∀ S ∈ B, Adequate h S f) := by
  intro f ok x hole
  have ex := fun S hs => (ok S hs).protect
  unfold Protects at ex
  choose! D cap step using ex
  refine ⟨(incidence B x).biUnion D, ?_, ?_⟩
  · have le := union_bound (a := h) (incidence B x) D (fun S hs => cap S (mem_filter.mp hs).1)
    exact lt_of_le_of_lt (Nat.add_le_add_left le _) (budget x)
  · intro c hc S hs
    exact step S hs x c hole (fun hx hD => hc
      (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hs,hx⟩,hD⟩))
variable [Fintype V] [Fintype C] {Q L M Q₀ : ℕ} {K γ ξ : ℝ}
theorem Partial.complete (p : Partial γ ξ K Q₀) (sn : Simple N)
    (budget : ∀ x, (N x).card + h*(incidence B x).card ≤ Q)
    (lists : ∀ x, Q < (A x).card) (large : Q₀ ≤ Q)
    (tests : ∀ S ∈ T, K*Real.log Q ≤ S.card ∧ S.card ≤ Q)
    (cnt : ∀ x, (incidence T x).card ≤ Q)
    (small : ∀ S ∈ B, h+2 ≤ S.card ∧ S.card ≤ L)
    (inc : ∀ x, (incidence B x).card ≤ M)
    (size : L ≤ Q) (count : M ≤ Q) (cost : (M:ℝ)*L^3 ≤ ξ*Q^2) :
    ∃ c : V → C, Coloring N A c ∧
      (∀ S ∈ B, h ≤ (witnesses c S).card) ∧
      ∀ S ∈ T, γ*S.card ≤ ((witnesses c S).card:ℝ) := by
  obtain ⟨A',sub,card⟩ := reduce_lists Q (fun x => (lists x).le)
  obtain ⟨f,hf⟩ := p N A' T B Q L M large
    ⟨sn,fun x => (Nat.le_add_right _ _).trans (budget x),card,tests,cnt,
      fun S hs => (small S hs).2,inc,size,count,cost⟩
  obtain ⟨g,pg,ok,keep,full⟩ := fill sn
    (small_step (fun x => (budget x).trans_lt (lists x))) univ
    (hf.proper.enlarge sub) (fun S hs => Or.inr (hf.small S hs))
  obtain ⟨c,hc,rfl⟩ := pg.total (fun x => full x (mem_univ _))
  exact ⟨c,hc,fun S hs => (ok S hs).finish (small S hs).1 (fun x => full x (mem_univ _)),
    fun S hs => keep.test (hf.tests S hs)⟩
end PCF
end

-- === Conjectures.PCFHighSplit ===
section
namespace PCF
open Finset
variable {V : Type} [DecidableEq V]
def high [Fintype V] (N : V → Finset V) (Δ : ℕ) :=
  univ.filter fun v => Δ < 4*(N v).card
def front (N : V → Finset V) (X : Finset V) (v : V) := N v ∩ X
def exceptions (N : V → Finset V) (X : Finset V) (L : ℕ) :=
  X.filter fun v => (front N X v).card < L
def middle [Fintype V] (N : V → Finset V) (X : Finset V) (h L : ℕ) :=
  univ.filter fun v => v ∉ X ∧ h+2 ≤ (front N X v).card ∧ (front N X v).card < L
def largeSets [Fintype V] (N : V → Finset V) (X : Finset V) (L : ℕ) :=
  univ.filter fun v => L ≤ (front N X v).card
def targets (N : V → Finset V) (X : Finset V) (h : ℕ) (x v : V) :=
  if v ∈ X then {v}
  else if (front N X v).card ≤ h+1 then (front N X v).erase x else ∅
def aux (N : V → Finset V) (X : Finset V) (h : ℕ) (x : V) :=
  if x ∈ X then (N x).biUnion (targets N X h x) else ∅
variable {N : V → Finset V} {X : Finset V} {h : ℕ} {x y v : V}
theorem aux_original (hx : x ∈ X) (hy : y ∈ X) (adj : y ∈ N x) :
    y ∈ aux N X h x := by
  rw [aux,if_pos hx]
  exact mem_biUnion.mpr ⟨y,adj,by simp [targets,hy]⟩
theorem aux_clique (sn : Simple N) (hv : v ∉ X) (tiny : (front N X v).card ≤ h+1)
    (hx : x ∈ front N X v) (hy : y ∈ front N X v) (ne : y ≠ x) : y ∈ aux N X h x := by
  obtain ⟨xn,xx⟩ := mem_inter.mp hx
  rw [aux,if_pos xx]
  exact mem_biUnion.mpr ⟨v,sn.symm xn,by
    rw [targets,if_neg hv,if_pos tiny]
    exact mem_erase.mpr ⟨ne,hy⟩⟩
theorem aux_simple (sn : Simple N) (X : Finset V) (h : ℕ) : Simple (aux N X h) := by
  constructor
  · intro x y adj
    by_cases hx : x ∈ X
    · rw [aux,if_pos hx] at adj
      obtain ⟨v,hv,hy⟩ := mem_biUnion.mp adj
      by_cases H : v ∈ X
      · rw [targets,if_pos H,mem_singleton] at hy
        subst v
        exact aux_original H hx (sn.symm hv)
      rw [targets,if_neg H] at hy
      split at hy
      · exact aux_clique sn H (by assumption) (mem_erase.mp hy).2
          (mem_inter.mpr ⟨sn.symm hv,hx⟩) (mem_erase.mp hy).1.symm
      · contradiction
    simp [aux,hx] at adj
  · intro x adj
    by_cases hx : x ∈ X
    · rw [aux,if_pos hx] at adj
      obtain ⟨v,hv,hy⟩ := mem_biUnion.mp adj
      by_cases H : v ∈ X
      · rw [targets,if_pos H,mem_singleton] at hy
        subst v
        exact sn.loopless _ hv
      rw [targets,if_neg H] at hy
      split at hy <;> simp at hy
    simp [aux,hx] at adj
end PCF
end

-- === Conjectures.PCFHighAux ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] {N : V → Finset V} {X : Finset V} {h L : ℕ}
theorem aux_budget [Fintype V] (sn : Simple N) (hp : 1 ≤ h)
    (X : Finset V) (L : ℕ) (x : V) :
    (aux N X h x).card + h * (incidence ((middle N X h L).image (front N X)) x).card ≤
      h*(N x).card := by
  let M := middle N X h L
  have use := local_incidence sn (S := front N X) (fun _ => inter_subset_left) M x
  have c : (aux N X h x).card ≤ h*((N x) \ M).card := by
    by_cases hx : x ∈ X
    · rw [aux,if_pos hx]
      have sub : (N x).biUnion (targets N X h x) ⊆
          ((N x) \ M).biUnion (targets N X h x) := by
        intro y hy
        obtain ⟨v,hv,ht⟩ := mem_biUnion.mp hy
        refine mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨hv,?_⟩,ht⟩
        intro hm
        obtain ⟨low,n,_⟩ := (mem_filter.mp hm).2
        have no : ¬(front N X v).card ≤ h+1 := by omega
        simp [targets,low,no] at ht
      refine (card_le_card sub).trans (union_bound _ _ ?_)
      intro v hv
      have mem : x ∈ front N X v := mem_inter.mpr ⟨sn.symm (mem_sdiff.mp hv).1,hx⟩
      rw [targets]
      split
      · simpa using hp
      split
      · rw [card_erase_of_mem mem]
        omega
      · simp
    simp [aux,hx]
  calc
    _ ≤ h*((N x) \ M).card + h*((N x) ∩ M).card :=
      Nat.add_le_add c (Nat.mul_le_mul_left _ ((card_le_card use).trans card_image_le))
    _ = _ := by rw [← mul_add,card_sdiff_add_card_inter]
theorem clique_witnesses [DecidableEq C] {v : V} {c : V → C} {A : V → Finset C}
    (sn : Simple N) (low : v ∉ X) (tiny : (front N X v).card ≤ h+1)
    (ok : Coloring (aux N X h) A c) :
    (front N X v).card ≤ (witnesses c (front N X v)).card := by
  apply card_le_card
  intro i hi
  rw [mem_witnesses]
  exact ⟨hi,fun j hj eq => by
    by_contra ne
    exact ok.2 i j (aux_clique sn low tiny hi hj ne) eq.symm⟩
end PCF
end

-- === Conjectures.PCFHighColor ===
section
namespace PCF
open Finset
structure Limits (γ ξ K : ℝ) (Q₀ Δ h L : ℕ) : Prop where
  large : Q₀ ≤ h * Δ
  log : K * Real.log (h*Δ : ℕ) ≤ (L:ℝ)
  singletons : (h:ℝ) ≤ γ*L
  room : 8 * (L+h) ≤ Δ
  budget : (Δ:ℝ)*L^3 ≤ ξ*((h*Δ : ℕ):ℝ)^2
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C}
  {γ ξ K : ℝ} {Q₀ Δ h L : ℕ}
theorem Partial.high (p : Partial γ ξ K Q₀) (hg : 0 < γ)
    (sn : Simple N) (deg : ∀ x, (N x).card ≤ Δ) (hp : 1 ≤ h)
    (bounds : Limits γ ξ K Q₀ Δ h L)
    (lists : ∀ x, h*Δ < (A x).card) (X : Finset V) :
    ∃ c : V → C, Coloring (aux N X h) A c ∧
      ∀ v ∉ exceptions N X L, min h (front N X v).card ≤ (witnesses c (front N X v)).card := by
  let T := (largeSets N X L).image (front N X)
  let B := (middle N X h L).image (front N X)
  have d : Δ ≤ h*Δ := Nat.le_mul_of_pos_left _ hp
  have sub : ∀ v, front N X v ⊆ N v := fun _ => inter_subset_left
  have tests : ∀ S ∈ T, K*Real.log (h*Δ : ℕ) ≤ S.card ∧ S.card ≤ h*Δ := by
    intro S hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact ⟨bounds.log.trans (Nat.cast_le.mpr (mem_filter.mp hv).2),
      (card_le_card (sub v)).trans ((deg v).trans d)⟩
  have small : ∀ S ∈ B, h+2 ≤ S.card ∧ S.card ≤ L := by
    intro S hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact ⟨(mem_filter.mp hv).2.2.1,(mem_filter.mp hv).2.2.2.le⟩
  have budget (x : V) : (aux N X h x).card + h*(incidence B x).card ≤ h*Δ :=
    (aux_budget sn hp X L x).trans (Nat.mul_le_mul_left h (deg x))
  have room := bounds.room
  obtain ⟨c,ok,inter,big⟩ := p.complete (aux_simple sn X h) budget lists bounds.large tests
    (fun x => (local_count sn sub _ x).trans ((deg x).trans d)) small
    (fun x => (local_count sn sub _ x).trans (deg x)) (by omega) d bounds.budget
  refine ⟨c,ok,fun v hv => ?_⟩
  by_cases large : L ≤ (front N X v).card
  · have e := big _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ v,large⟩))
    exact (min_le_left _ _).trans (Nat.cast_le.mp
      (bounds.singletons.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr large) hg.le).trans e)))
  have low : v ∉ X := fun hX => hv (mem_filter.mpr ⟨hX,lt_of_not_ge large⟩)
  by_cases tiny : (front N X v).card ≤ h+1
  · exact (min_le_right _ _).trans (clique_witnesses sn low tiny ok)
  exact (min_le_left _ _).trans (inter _ (mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ v,low,by omega,lt_of_not_ge large⟩)))
end PCF
end

-- === Conjectures.PCFApplyScale ===
section
namespace PCF
open Real Filter
structure LogScale (ξ K d : ℝ) : Prop where
  large : 1 ≤ d
  room : 16*(2*K*log d+1) ≤ d
  budget : (2*K*log d+1)^3 ≤ ξ*d
theorem log_scale {ξ K : ℝ} (hξ : 0 < ξ) (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, LogScale ξ K d := by
  have r : (0:ℝ) < 1/4 := by norm_num
  have growth := (tendsto_rpow_atTop r).eventually (eventually_ge_atTop (max 4 (1/ξ)))
  have bound := ((isLittleO_log_rpow_atTop r).const_mul_left (2*K)).bound
    (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop 1,growth,bound] with d hd big est
  let u := d^(1/4:ℝ)
  have pos : 0 < d := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos pos _)] at est
  have lo : 4 ≤ u := (le_max_left _ _).trans big
  have size : 1 ≤ ξ*u := by
    rw [mul_comm]
    exact (div_le_iff₀ hξ).mp ((le_max_right _ _).trans big)
  have le : 2*K*log d+1 ≤ u := by
    have : 2*K*log d ≤ 1/2*u := (le_abs_self _).trans est
    linarith
  have power : u^4 = d := by
    rw [show u = d^(1/4:ℝ) from rfl,← Real.rpow_mul_natCast pos.le]
    norm_num
  have up : 0 < u := by linarith
  refine ⟨hd,?_,?_⟩
  · have aux : (4:ℝ)^3 ≤ u^3 := pow_le_pow_left₀ (by norm_num) lo 3
    nlinarith only [up,le,mul_le_mul_of_nonneg_right aux up.le,power]
  · have cubed : (2*K*log d+1)^3 ≤ u^3 :=
      pow_le_pow_left₀ (by have := Real.log_nonneg hd; positivity) le 3
    nlinarith only [cubed,mul_le_mul_of_nonneg_right size (pow_nonneg up.le 3),
      congrArg (fun x => ξ*x) power]
structure LinearScale (γ ξ d h : ℝ) : Prop where
  small : 16*h ≤ d
  room : 16*((1+1/γ)*h) ≤ d
  budget : ((1+1/γ)*h)^3 ≤ ξ*d*h^2
theorem linear_scale {γ ξ : ℝ} (hg : 0 < γ) (hξ : 0 < ξ) :
    ∃ b : ℝ, 0 < b ∧ ∀ d h : ℝ, 0 ≤ d → h ≤ b*d → LinearScale γ ξ d h := by
  let a := 1+1/γ
  have ha : 0 < a := by unfold a; positivity
  let b := min (1/16) (min (1/(16*a)) (ξ/a^3))
  have pos : 0 < b := by unfold b; positivity
  have one : b ≤ 1/16 := min_le_left _ _
  have two : b ≤ 1/(16*a) := (min_le_right _ _).trans (min_le_left _ _)
  have three : b ≤ ξ/a^3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,pos,fun d h hd hh => ?_⟩
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_right one hd]
  · have bd := (le_div_iff₀ (by positivity)).mp two
    change 16*(a*h) ≤ d
    nlinarith only [mul_le_mul_of_nonneg_right bd hd,mul_le_mul_of_nonneg_left hh ha.le]
  · have bd := (le_div_iff₀ (by positivity)).mp three
    have price : a^3*h ≤ ξ*d := by
      nlinarith only [mul_le_mul_of_nonneg_right bd hd,
        mul_le_mul_of_nonneg_left hh (pow_nonneg ha.le 3)]
    change (a*h)^3 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right price (sq_nonneg h)]
end PCF
end

-- === Conjectures.PCFApplyCutoff ===
section
namespace PCF
open Real
variable {γ ξ K : ℝ} {Q₀ Δ h : ℕ}
private theorem log_product (hK : 0 < K) (hp : 1 ≤ h) (small : 16*(h:ℝ) ≤ Δ) :
    K * log (h*Δ : ℕ) ≤ 2*K*log Δ := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have h2 : (h:ℝ) ≤ Δ := by linarith
  have ph : 0 < (h:ℝ) := by linarith
  have pd := ph.trans_le h2
  rw [Nat.cast_mul,log_mul ph.ne' pd.ne']
  nlinarith only [mul_le_mul_of_nonneg_left (log_le_log ph h2) hK.le]
theorem cutoff (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K)
    (d : Q₀ ≤ Δ) (hp : 1 ≤ h)
    (a : LogScale ξ K Δ) (b : LinearScale γ ξ Δ h) :
    ∃ L, Limits γ ξ K Q₀ Δ h L := by
  let m := max (2*K*log Δ) ((h:ℝ)/γ)
  let L := ⌈m⌉₊
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have hp' : (0:ℝ) ≤ h := by positivity
  have dp : (0:ℝ) ≤ Δ := by positivity
  have hlow : (h:ℝ)/γ ≤ m := le_max_right _ _
  have le : m ≤ L := Nat.le_ceil _
  have LT : (L:ℝ) < m+1 := Nat.ceil_lt_add_one ((div_nonneg hp' hg.le).trans hlow)
  have costs : 16*(L:ℝ) ≤ Δ ∧ (L:ℝ)^3 ≤ ξ*Δ*h^2 := by
    rcases le_total (2*K*log Δ) ((h:ℝ)/γ) with i|i
    · dsimp only [m] at LT
      rw [max_eq_right i] at LT
      have lim : (L:ℝ) ≤ (1+1/γ)*h := by
        rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
        linarith
      exact ⟨(mul_le_mul_of_nonneg_left lim (by norm_num : (0:ℝ) ≤ 16)).trans b.room,
        (pow_le_pow_left₀ (by positivity) lim 3).trans b.budget⟩
    dsimp only [m] at LT
    rw [max_eq_left i] at LT
    have one : (1:ℝ) ≤ (h:ℝ)^2 := by nlinarith
    exact ⟨(mul_le_mul_of_nonneg_left LT.le (by norm_num : (0:ℝ) ≤ 16)).trans a.room,
      (pow_le_pow_left₀ (by positivity) LT.le 3).trans
        (a.budget.trans (le_mul_of_one_le_right (mul_nonneg hξ.le dp) one))⟩
  refine ⟨L,d.trans (Nat.le_mul_of_pos_left _ hp),
    (log_product hK hp b.small).trans ((le_max_left _ _).trans le),?_,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hg).mp (hlow.trans le)
  · have room : 8*((L:ℝ)+h) ≤ Δ := by linarith only [costs.1,b.small]
    exact_mod_cast room
  rw [Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_left costs.2 dp]
end PCF
end

-- === Conjectures.PCFLowProtect ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {f : V → Option C} {P : Finset (Option C)} {h : ℕ}
def eligible (f : V → Option C) (S : Finset V) (P : Finset (Option C)) :=
  S.filter fun i => f i ≠ none ∧ f i ∉ P
def Protected (h : ℕ) (S : Finset V) (P : Finset (Option C)) (f : V → Option C) :=
  h ≤ (singles f S).card ∨ eligible f S P ⊆ singles f S
theorem Protected.protect (ok : Protected h S P f) : Protects f S h (Protected h S P) := by
  by_cases enough : h ≤ (singles f S).card
  · obtain ⟨D,hd,hd'⟩ := protect_singletons enough
    exact ⟨D,hd,fun i a hi ha => Or.inl (hd' i a hi ha)⟩
  have sub := ok.resolve_left enough
  refine ⟨(eligible f S P).image f,card_image_le.trans
    ((card_le_card sub).trans (by omega)),?_⟩
  intro x c hole free
  right
  intro i hi
  obtain ⟨is,col,out⟩ := mem_filter.mp hi
  by_cases e : i = x
  · subst i
    rw [add_self] at out
    apply fresh_single is
    intro used
    obtain ⟨j,hj,eq⟩ := mem_image.mp (mem_erase.mp used).2
    have em : j ∈ eligible f S P := mem_filter.mpr ⟨hj,by rw [eq]; simp [out]⟩
    exact free is (mem_image.mpr ⟨j,em,eq⟩)
  rw [add_other e] at col out
  have em : i ∈ eligible f S P := mem_filter.mpr ⟨is,col,out⟩
  exact single_survives hole (sub em)
    (fun hx eq => free hx (mem_image.mpr ⟨i,em,eq.symm⟩))
def initial (X : Finset V) (c : V → C) (i : V) : Option C :=
  if i ∈ X then some (c i) else none
variable {X : Finset V} {c : V → C} {N : V → Finset V} {A : V → Finset C}
omit [DecidableEq C] in
theorem initial_proper (ok : Coloring (aux N X h) A c) : Proper N A (initial X c) := by
  constructor
  · intro i a hi
    by_cases hx : i ∈ X
    · simp [initial,hx] at hi
      exact hi ▸ ok.1 i
    simp [initial,hx] at hi
  · intro i j a adj hi hj
    by_cases ix : i ∈ X
    · by_cases jx : j ∈ X
      · simp [initial,ix] at hi
        simp [initial,jx] at hj
        exact ok.2 _ _ (aux_original ix jx adj) (hi.trans hj.symm)
      simp [initial,jx] at hj
    simp [initial,ix] at hi
theorem initial_singles (X S : Finset V) (c : V → C) :
    singles (initial X c) S = witnesses c (S ∩ X) := by
  ext i
  rw [single_mem,mem_witnesses,mem_inter]
  by_cases ix : i ∈ X
  · simp only [initial,ix,ite_true,reduceCtorEq,ne_eq,not_false_eq_true,true_and,and_true]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro u j hj e
      exact u j (mem_inter.mp hj).1 (by simp [(mem_inter.mp hj).2,e])
    · intro u j hj e
      by_cases jx : j ∈ X
      · exact u j (mem_inter.mpr ⟨hj,jx⟩) (by simpa [jx] using e)
      simp [jx] at e
  simp [initial,ix]
end PCF
end

-- === Conjectures.PCFHallCount ===
section
namespace PCF
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : V → Finset V}
  {Δ L : ℕ} {Y : Finset V}
omit [Fintype V] in
theorem edge_count {I : Type} (A : Finset I) (D : I → Finset V) :
    ∑ i ∈ A, (D i).card = ∑ x ∈ A.biUnion D, (A.filter fun i => x ∈ D i).card := by
  have sub (i : I) (hi : i ∈ A) : (A.biUnion D).filter (fun x => x ∈ D i) = D i := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
  calc
    _ = ∑ i ∈ A, ∑ x ∈ A.biUnion D, if x ∈ D i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter,sub i hi]
      simp
    _ = _ := by rw [sum_comm]; simp
omit [DecidableEq V] in
theorem low_degree {x : V} (hx : x ∉ high N Δ) : 4*(N x).card ≤ Δ :=
  le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
theorem expansion (sn : Simple N) (pos : 0 < Δ)
    (D : ↥Y → Finset V) (sub : ∀ i, D i ⊆ N i.val \ high N Δ)
    (large : ∀ i, Δ ≤ 8*(D i).card) (A : Finset ↥Y) :
    A.card ≤ 2*(A.biUnion D).card := by
  have lower : A.card * Δ ≤ 8 * ∑ i ∈ A, (D i).card := by
    rw [mul_sum]
    simpa using sum_le_sum (s := A) (fun i _ => large i)
  rw [edge_count] at lower
  have upper : 4 * (∑ x ∈ A.biUnion D, (A.filter fun i => x ∈ D i).card)
      ≤ (A.biUnion D).card * Δ := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    have card : (A.filter fun i => x ∈ D i).card ≤ (N x).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro j hj
      exact sn.symm (mem_sdiff.mp (sub j (mem_filter.mp hj).2)).1
    exact (Nat.mul_le_mul_left 4 card).trans (low_degree (mem_sdiff.mp (sub i hi)).2)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_assoc]
  omega
theorem residual {h : ℕ} (room : 8*(L+h) ≤ Δ)
    (i : ↥(exceptions N (high N Δ) L)) (W : Finset V) (size : W.card ≤ h) :
    Δ ≤ 8*((N i.val \ high N Δ) \ W).card := by
  obtain ⟨large,small⟩ := mem_filter.mp i.property
  have hi := (mem_filter.mp large).2
  unfold front at small
  have eq := card_sdiff_add_card_inter (N i.val) (high N Δ)
  have eq' := card_sdiff_add_card_inter (N i.val \ high N Δ) W
  have sub : ((N i.val \ high N Δ) ∩ W).card ≤ W.card := card_le_card inter_subset_right
  omega
end PCF
end

-- === Conjectures.PCFHallMatch ===
section
namespace PCF
open Finset
variable {I V : Type} [Fintype I] [DecidableEq V]
theorem hall_two (D : I → Finset V)
    (expands : ∀ A : Finset I, A.card ≤ 2*(A.biUnion D).card) :
    ∃ f : I → V, (∀ i, f i ∈ D i) ∧ ∀ x, (univ.filter fun i => f i = x).card ≤ 2 := by
  let R := fun i => D i ×ˢ (univ : Finset (Fin 2))
  have hall (A : Finset I) : A.card ≤ (A.biUnion R).card := by
    have sub : (A.biUnion D) ×ˢ (univ : Finset (Fin 2)) ⊆ A.biUnion R := by
      intro q hq
      obtain ⟨hx,hy⟩ := mem_product.mp hq
      obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨hm,hy⟩⟩
    apply le_trans _ (card_le_card sub)
    simpa [card_product,mul_comm] using expands A
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  refine ⟨fun i => (g i).1,fun i => (mem_product.mp (mem i)).1,fun x => ?_⟩
  have count : (univ.filter fun i => (g i).1 = x).card ≤ (univ : Finset (Fin 2)).card := by
    apply card_le_card_of_injOn (fun i => (g i).2) (fun _ _ => mem_univ _)
    intro i hi j hj e
    exact inj (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)
  simpa using count
end PCF
end

-- === Conjectures.PCFHallRounds ===
section
namespace PCF
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : V → Finset V}
  {Δ L h : ℕ}
structure Designated (N : V → Finset V) (X Y : Finset V) (h : ℕ)
    (W : ↥Y → Finset V) : Prop where
  sub : ∀ i, W i ⊆ N i.val \ X
  size : ∀ i, (W i).card = h
  load : ∀ x, (univ.filter fun i => x ∈ W i).card ≤ 2*h
theorem designate (sn : Simple N) (pos : 0 < Δ) (room : 8*(L+h) ≤ Δ) :
    ∃ W, Designated N (high N Δ) (exceptions N (high N Δ) L) h W := by
  induction h with
  | zero =>
    refine ⟨fun _ => ∅,fun _ => empty_subset _,fun _ => card_empty,fun x => ?_⟩
    simp
  | succ t ih =>
    obtain ⟨W,hw⟩ := ih (by omega)
    let D := fun i : ↥(exceptions N (high N Δ) L) => (N i.val \ high N Δ) \ W i
    obtain ⟨f,hf,cap⟩ := hall_two D (expansion sn pos D
      (fun _ => sdiff_subset) (fun i => residual room i _ (by rw [hw.size]; omega)))
    refine ⟨fun i => insert (f i) (W i),fun i =>
      insert_subset (mem_sdiff.mp (hf i)).1 (hw.sub i),fun i => ?_,fun x => ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp (hf i)).2,hw.size]
    have sub : (univ.filter fun i => x ∈ insert (f i) (W i)) ⊆
        (univ.filter fun i => f i = x) ∪ (univ.filter fun i => x ∈ W i) := by
      intro i hi
      rcases mem_insert.mp (mem_filter.mp hi).2 with e|e
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (cap x) (hw.load x)).trans (by omega)))
end PCF
end

-- === Conjectures.PCFLowCost ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C] {N : V → Finset V}
  {A : V → Finset C} {X Y : Finset V} {W : ↥Y → Finset V}
  {P : V → Finset (Option C)} {h Δ L : ℕ}
structure Ready (N : V → Finset V) (X Y : Finset V) (h : ℕ) (W : ↥Y → Finset V)
    (P : V → Finset (Option C)) (f : V → Option C) : Prop where
  fixed : ∀ x ∈ X, f x ≠ none
  safe : ∀ v, Protected h (N v) (P v) f
  designated : ∀ i : ↥Y, ∀ x ∈ W i, f x ∉ P i.val
theorem low_cost {d : ℕ} (room : 8*(L+h) ≤ Δ) (pos : 1 ≤ h) (low : 4*d ≤ Δ) :
    d + (h*d + L*(2*h)) ≤ h*Δ := by
  have a := Nat.mul_le_mul_left h low
  have b := Nat.mul_le_mul_left h (show 8*L ≤ Δ by omega)
  have c := Nat.le_mul_of_pos_left d pos
  nlinarith
variable [Fintype V]
theorem low_step (sn : Simple N) (pos : 1 ≤ h) (room : 8*(L+h) ≤ Δ)
    (lists : ∀ x, h*Δ < (A x).card)
    (hw : Designated N (high N Δ) Y h W) (cap : ∀ v ∈ Y, (P v).card ≤ L) :
    CanFill N A (Ready N (high N Δ) Y h W P) := by
  intro f ok x hole
  have low := low_degree (N := N) (Δ := Δ) (x := x) (fun hx => ok.fixed x hx hole)
  have ex := fun v => (ok.safe v).protect
  unfold Protects at ex
  choose D size step using ex
  let J := univ.filter fun i : ↥Y => x ∈ W i
  refine ⟨(N x).biUnion D ∪ J.biUnion (fun i => P i.val),?_,?_⟩
  · have left := union_bound (N x) D (fun i _ => size i)
    have right := union_bound J (fun i => P i.val) (fun i _ => cap _ i.property)
    have sum := (card_union_le _ _).trans (Nat.add_le_add left
      (right.trans (Nat.mul_le_mul_left L (hw.load x))))
    exact ((Nat.add_le_add_left sum _).trans (low_cost room pos low)).trans_lt (lists x)
  intro c free
  rw [mem_union,not_or] at free
  refine ⟨?_,fun v => step v x c hole (fun hv hD =>
    free.1 (mem_biUnion.mpr ⟨v,sn.symm hv,hD⟩)),?_⟩
  · intro z hz
    rw [add_keeps hole z (ok.fixed z hz)]
    exact ok.fixed z hz
  intro i z hz
  by_cases ne : z = x
  · subst z
    rw [add_self]
    exact fun bad => free.2 (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,bad⟩)
  rw [add_other ne]
  exact ok.designated i z hz
end PCF
end

-- === Conjectures.PCFLowFinish ===
section
namespace PCF
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C] {N : V → Finset V}
  {A : V → Finset C} {X Y : Finset V} {W : ↥Y → Finset V}
  {f : V → Option C} {c : V → C} {h Δ L : ℕ}
def excluded (N : V → Finset V) (X Y : Finset V) (c : V → C) (i : V) :=
  if i ∈ Y then palette (initial X c) (N i) else ∅
theorem excluded_cap (N : V → Finset V) (X : Finset V) (c : V → C) (L : ℕ)
    (v : V) (hv : v ∈ exceptions N X L) :
    (excluded N X (exceptions N X L) c v).card ≤ L := by
  rw [excluded,if_pos hv]
  have sub : palette (initial X c) (N v) ⊆ (front N X v).image (initial X c) := by
    intro a ha
    obtain ⟨na,used⟩ := mem_erase.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp used
    have ix : i ∈ X := by
      by_contra hin
      exact na (if_neg hin)
    exact mem_image_of_mem _ (mem_inter.mpr ⟨hi,ix⟩)
  exact (card_le_card sub).trans (card_image_le.trans (mem_filter.mp hv).2.le)
theorem ready_initial (hw : Designated N X Y h W)
    (count : ∀ v ∉ Y, min h (front N X v).card ≤ (witnesses c (front N X v)).card) :
    Ready N X Y h W (excluded N X Y c) (initial X c) := by
  refine ⟨fun x hx => by simp [initial,hx],?_,?_⟩
  · intro v
    by_cases hv : v ∈ Y
    · right
      intro i hi
      obtain ⟨hn,col,out⟩ := mem_filter.mp hi
      rw [excluded,if_pos hv] at out
      exact (out (mem_erase.mpr ⟨col,mem_image_of_mem _ hn⟩)).elim
    have bound := count v hv
    unfold Protected
    rw [initial_singles]
    rcases min_le_iff.mp bound with large|all
    · exact Or.inl large
    right
    have sub : witnesses c (front N X v) ⊆ front N X v := filter_subset _ _
    rw [← front,eq_of_subset_of_card_le sub all]
    intro i hi
    obtain ⟨hn,col,_⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hn,by by_contra ne; exact col (if_neg ne)⟩
  intro i x hx
  have low := (mem_sdiff.mp (hw.sub i hx)).2
  simp [excluded,i.property,initial,low,palette]
theorem Ready.finish (hw : Designated N X Y h W)
    (ok : Ready N X Y h W (excluded N X Y c) f)
    (full : ∀ x, f x ≠ none) (v : V) :
    min h (N v).card ≤ (singles f (N v)).card := by
  rcases ok.safe v with enough|sub
  · exact (min_le_left _ _).trans enough
  apply le_trans _ (card_le_card sub)
  by_cases hv : v ∈ Y
  · let i : ↥Y := ⟨v,hv⟩
    apply (min_le_left _ _).trans
    rw [← hw.size i]
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨(mem_sdiff.mp (hw.sub i hx)).1,full x,ok.designated i x hx⟩
  apply (min_le_right _ _).trans
  exact card_le_card fun x hx => mem_filter.mpr ⟨hx,full x,by simp [excluded,hv]⟩
theorem finish [Fintype V] (sn : Simple N) (pos : 1 ≤ h) (room : 8*(L+h) ≤ Δ)
    (lists : ∀ x, h*Δ < (A x).card) (ok : Coloring (aux N (high N Δ) h) A c)
    (count : ∀ v ∉ exceptions N (high N Δ) L,
      min h (front N (high N Δ) v).card ≤ (witnesses c (front N (high N Δ) v)).card) :
    ∃ g, PCFColor N A h g := by
  obtain ⟨W,hw⟩ := designate sn (by omega : 0 < Δ) room
  obtain ⟨g,pg,hg,_,full⟩ := fill sn
    (low_step sn pos room lists hw (excluded_cap N (high N Δ) c L)) univ
    (initial_proper ok) (ready_initial hw count)
  obtain ⟨a,ha,rfl⟩ := pg.total (fun x => full x (mem_univ _))
  exact ⟨a,ha,hg.finish hw (fun x => full x (mem_univ _))⟩
end PCF
end

-- === Conjectures.PCFApplyUniform ===
section
namespace PCF
open Filter
variable {γ ξ K : ℝ} {Q₀ Δ h L : ℕ}
theorem uniform_cutoff (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K) (Q₀ : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∃ d : ℕ, Q₀ ≤ d ∧ ∀ Δ : ℕ, d ≤ Δ →
      ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ → ∃ L, Limits γ ξ K Q₀ Δ h L := by
  obtain ⟨b,hb,l⟩ := linear_scale hg hξ
  obtain ⟨s,hs⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (log_scale hξ hK))
  refine ⟨b,hb,max Q₀ s,le_max_left _ _,fun Δ hd h hp bound => ?_⟩
  exact cutoff hg hξ hK ((le_max_left _ _).trans hd) hp
    (hs Δ ((le_max_right _ _).trans hd)) (l _ _ (by positivity) bound)
theorem Partial.bounded {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {N : V → Finset V} {A : V → Finset C} (p : Partial γ ξ K Q₀) (hg : 0 < γ)
    (limits : Limits γ ξ K Q₀ Δ h L) (hp : 1 ≤ h) (sn : Simple N)
    (deg : ∀ x, (N x).card ≤ Δ) (lists : ∀ x, h*Δ < (A x).card) :
    ∃ c, PCFColor N A h c := by
  obtain ⟨c,hc,count⟩ := p.high hg sn deg hp limits lists (PCF.high N Δ)
  exact finish sn hp limits.room lists hc count
end PCF
end

-- === Conjectures.PCFApplyArbitrary ===
section
namespace PCF
variable {γ ξ K : ℝ} {Q₀ : ℕ}
theorem Partial.arbitrary (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K) :
    ∃ b : ℝ, 0 < b ∧ ∃ d : ℕ, ∀ Δ : ℕ, d ≤ Δ → ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ →
      ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
        (N : V → Finset V) (A : V → Finset C), Simple N →
        (∀ x, (N x).card ≤ Δ) → (∀ x, h*Δ < (A x).card) → ∃ c, PCFColor N A h c := by
  obtain ⟨b,hb,d,_,bound⟩ := uniform_cutoff hg hξ hK Q₀
  refine ⟨b,hb,d,?_⟩
  intro Δ hd h hp cap V C _ _ _ _ N A sn deg lists
  obtain ⟨L,hl⟩ := bound Δ hd h hp cap
  exact p.bounded hg hl hp sn deg lists
theorem Partial.fixed (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K)
    (h : ℕ) (hp : 1 ≤ h) :
    ∃ d : ℕ, ∀ Δ : ℕ, d ≤ Δ →
      ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
        (N : V → Finset V) (A : V → Finset C), Simple N →
        (∀ x, (N x).card ≤ Δ) → (∀ x, h*Δ < (A x).card) → ∃ c, PCFColor N A h c := by
  obtain ⟨b,hb,d,bound⟩ := p.arbitrary hg hξ hK
  refine ⟨max d ⌈(h:ℝ)/b⌉₊,?_⟩
  intro Δ hd V C _ _ _ _ N A
  have le : (h:ℝ)/b ≤ Δ := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hd))
  exact bound Δ ((le_max_left _ _).trans hd) h hp (by rw [mul_comm]; exact (div_le_iff₀ hb).mp le) N A
end PCF
end

-- === Conjectures.PCFApplyDegree ===
section
namespace PCF
open Finset
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {γ ξ K : ℝ} {Q₀ Δ : ℕ}
theorem Partial.large (p : Partial γ ξ K Q₀) (hξ : 0 < ξ) (hn : Simple N)
    (deg : ∀ x, (N x).card ≤ Δ) (high : Q₀ ≤ Δ) (lists : ∀ x, Δ < (A x).card) :
    ∃ c : V → C, Coloring N A c ∧ ∀ v, K * Real.log Δ ≤ ((N v).card:ℝ) →
      γ*(N v).card ≤ ((witnesses c (N v)).card:ℝ) := by
  classical
  let U := univ.filter fun v => K*Real.log Δ ≤ ((N v).card:ℝ)
  have tests : ∀ S ∈ U.image N, K * Real.log Δ ≤ (S.card:ℝ) ∧ S.card ≤ Δ := by
    intro S hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact ⟨(mem_filter.mp hv).2,deg v⟩
  obtain ⟨c,hc,h⟩ := tests_only p hξ hn deg high lists _ tests
    (fun x => (local_count hn (fun _ => Subset.rfl) U x).trans (deg x))
  exact ⟨c,hc,fun v hv => h _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hv⟩))⟩
end PCF
end

-- === Conjectures.PCFApplyMinimum ===
section
namespace PCF
open Finset Real
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {γ ξ K : ℝ} {Q₀ Δ δ : ℕ}
theorem Partial.minimum (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ)
    (sn : Simple N) (deg : ∀ x, (N x).card ≤ Δ) (high : Q₀ ≤ Δ)
    (lists : ∀ x, Δ < (A x).card) (low : ∀ x, δ ≤ (N x).card)
    (size : K*log Δ ≤ δ) :
    ∃ c, Coloring N A c ∧ ∀ h : ℕ, (h:ℝ) ≤ γ*δ → PCFColor N A h c := by
  obtain ⟨c,ok,bound⟩ := p.large hξ sn deg high lists
  refine ⟨c,ok,fun h hh => ⟨ok,fun v => ?_⟩⟩
  have vlow : (δ:ℝ) ≤ (N v).card := Nat.cast_le.mpr (low v)
  exact (min_le_left _ _).trans (Nat.cast_le.mp (hh.trans
    ((mul_le_mul_of_nonneg_left vlow hg.le).trans (bound v (size.trans vlow)))))
omit [Fintype C] in
theorem tiny_degree (sn : Simple N) (small : ∀ v, (N v).card ≤ 1)
    (lists : ∀ x, (N x).card < (A x).card) (h : ℕ) :
    ∃ c, PCFColor N A h c := by
  have step : CanFill N A (fun _ => True) :=
    fun _ _ x _ => ⟨∅,by simpa using lists x,fun _ _ => trivial⟩
  have empty : Proper N A (fun _ => none) :=
    ⟨by simp,by simp⟩
  obtain ⟨f,pf,_,_,full⟩ := fill sn step univ empty trivial
  obtain ⟨c,hc,rfl⟩ := pf.total (fun x => full x (mem_univ _))
  refine ⟨c,hc,fun v => (min_le_right _ _).trans (card_le_card ?_)⟩
  exact fun i hi => mem_witnesses.mpr ⟨hi,fun _ hj _ => card_le_one.mp (small v) _ hj _ hi⟩
theorem Partial.range (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K) :
    ∃ k : ℝ, 0 < k ∧ ∀ Δ h : ℕ, k*log Δ ≤ h →
      ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
      (N : V → Finset V) (A : V → Finset C), Simple N →
      (∀ x, (N x).card ≤ Δ) → (∀ x, Δ < (A x).card) →
      (∀ x, (h:ℝ) ≤ γ*(N x).card) → ∃ c, PCFColor N A h c := by
  let k := max (γ*K) ((γ*Q₀+1)/log 2)
  have left : γ*K ≤ k := le_max_left _ _
  have pos := (mul_pos hg hK).trans_le left
  refine ⟨k,pos,?_⟩
  intro d h hh V C _ _ _ _ N A sn deg lists bound
  have tiny := fun small => tiny_degree sn small
    (fun x => (deg x).trans_lt (lists x)) h
  by_cases hd : d ≤ 1
  · exact tiny (fun x => (deg x).trans hd)
  have d2 : (2:ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  have log2 := log_le_log (by norm_num : (0:ℝ) < 2) d2
  have plus : 0 < log 2 := log_pos (by norm_num)
  by_cases big : Q₀ ≤ d
  · obtain ⟨c,ok,large⟩ := p.large hξ sn deg big lists
    refine ⟨c,ok,fun x => ?_⟩
    have size : K*log d ≤ (N x).card := by
      apply le_of_mul_le_mul_left _ hg
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right left (plus.le.trans log2)).trans (hh.trans (bound x))
    exact (min_le_left _ _).trans (Nat.cast_le.mp ((bound x).trans (large x size)))
  apply tiny
  intro x
  have upper : ((N x).card:ℝ) ≤ Q₀ :=
    Nat.cast_le.mpr ((deg x).trans (le_of_not_ge big))
  have lower : γ*Q₀+1 ≤ k*log 2 := (div_le_iff₀ plus).mp (le_max_right _ _)
  exfalso
  linarith only [mul_le_mul_of_nonneg_left upper hg.le,bound x,hh,
    mul_le_mul_of_nonneg_left log2 pos.le,lower]
end PCF
end

-- === Conjectures.PCFApplyResults ===
section
namespace PCF
def Lists (b γ K : ℝ) (d : ℕ) : Prop :=
  ∀ Δ : ℕ, d ≤ Δ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) →
    ∀ {C : Type} [Fintype C] [DecidableEq C] (A : V → Finset C),
      (∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ → (∀ x, h*Δ < (A x).card) →
        ∃ c, PCFColor N A h c) ∧
      ((∀ x, Δ < (A x).card) → ∃ c, Coloring N A c ∧
        ∀ v, K * Real.log Δ ≤ ((N v).card:ℝ) → γ*(N v).card ≤ ((witnesses c (N v)).card:ℝ))
theorem Partial.lists {γ ξ K : ℝ} {Q₀ : ℕ}
    (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K) :
    ∃ b : ℝ, 0 < b ∧ ∃ d : ℕ, Lists b γ K d := by
  obtain ⟨b,hb,d,large,bound⟩ := uniform_cutoff hg hξ hK Q₀
  refine ⟨b,hb,d,?_⟩
  intro Δ hd V _ _ N sn deg C _ _ A
  refine ⟨?_,p.large hξ sn deg (large.trans hd)⟩
  intro h pos cap sizes
  obtain ⟨L,hl⟩ := bound Δ hd h pos cap
  exact p.bounded hg hl pos sn deg sizes
end PCF
end

-- === Conjectures.PCFApplyOrdinary ===
section
namespace PCF
open Finset
def Ordinary (b γ K : ℝ) (d : ℕ) : Prop :=
  ∀ Δ : ℕ, d ≤ Δ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) →
      (∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ → ∃ c : V → Fin (h*Δ+1),
        (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card) ∧
      (∃ c : V → Fin (Δ+1), (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, K * Real.log Δ ≤ ((N v).card:ℝ) → γ*(N v).card ≤ ((witnesses c (N v)).card:ℝ))
theorem Lists.ordinary {b γ K : ℝ} {d : ℕ} (p : Lists b γ K d) :
    Ordinary b γ K d := by
  intro Δ hd V _ _ N sn deg
  have all (a : ℕ) : a < (univ : Finset (Fin (a+1))).card := by simp
  constructor
  · intro h pos cap
    obtain ⟨c,hc,count⟩ := (p Δ hd N sn deg (fun _ => univ)).1 h pos cap
      (fun _ => all (h*Δ))
    exact ⟨c,hc.2,count⟩
  obtain ⟨c,hc,count⟩ := (p Δ hd N sn deg (fun _ => univ)).2 (fun _ => all Δ)
  exact ⟨c,hc.2,count⟩
end PCF
end

-- === Conjectures.PCFList ===
section
namespace PCF
open Finset
def AnyLists (b γ K : ℝ) (d : ℕ) : Prop :=
  ∀ Δ : ℕ, d ≤ Δ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) →
    ∀ {C : Type} [DecidableEq C] (A : V → Finset C),
      (∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ → (∀ x, h*Δ < (A x).card) →
        ∃ c, PCFColor N A h c) ∧
      ((∀ x, Δ < (A x).card) → ∃ c, Coloring N A c ∧
        ∀ v, K * Real.log Δ ≤ ((N v).card:ℝ) → γ*(N v).card ≤ ((witnesses c (N v)).card:ℝ))
theorem Lists.any {b γ K : ℝ} {d : ℕ} (h : Lists b γ K d) :
    AnyLists b γ K d := by
  intro Δ hd V _ _ N sn deg C _ A
  let U := univ.biUnion A
  let D (x : V) : Finset ↥U := univ.filter fun c => c.val ∈ A x
  have img (x : V) : (D x).image Subtype.val = A x := by
    ext c
    constructor
    · intro hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp hy).2
    intro hc
    have hu : c ∈ U := mem_biUnion.mpr ⟨x,mem_univ _,hc⟩
    exact mem_image.mpr ⟨⟨c,hu⟩,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩
  have size (x : V) : (D x).card = (A x).card :=
    (card_image_of_injective (D x) Subtype.val_injective).symm.trans (congrArg card (img x))
  have proper (f : V → ↥U) (ok : Coloring N D f) :
      Coloring N A (fun x => (f x).val) :=
    ⟨fun x => (mem_filter.mp (ok.1 x)).2,
      fun x y adj eq => ok.2 x y adj (Subtype.ext eq)⟩
  have witness (f : V → ↥U) (v : V) :
      witnesses (fun x => (f x).val) (N v) = witnesses f (N v) := by
    ext i
    rw [mem_witnesses,mem_witnesses]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · exact fun u j hj e => u j hj (congrArg Subtype.val e)
    exact fun u j hj e => u j hj (Subtype.ext e)
  obtain ⟨small,big⟩ := h Δ hd N sn deg D
  constructor
  · intro t ht cap lists
    obtain ⟨f,hf,ok⟩ := small t ht cap (fun x => by rw [size]; exact lists x)
    exact ⟨_,proper f hf,fun x => by rw [witness]; exact ok x⟩
  intro lists
  obtain ⟨f,hf,ok⟩ := big (fun x => by rw [size]; exact lists x)
  exact ⟨_,proper f hf,fun x => by rw [witness]; exact ok x⟩
end PCF
end

-- === Conjectures.PCFOrdinary ===
section
namespace PCF
open Finset
variable {γ ξ K : ℝ} {Q₀ : ℕ}
theorem Partial.fixed_colors (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ)
    (hK : 0 < K) (h : ℕ) (hp : 1 ≤ h) :
    ∃ d : ℕ, ∀ Δ : ℕ, d ≤ Δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) → ∃ c : V → Fin (h*Δ+1),
        (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card := by
  obtain ⟨d,hd⟩ := p.fixed hg hξ hK h hp
  refine ⟨d,?_⟩
  intro Δ large V _ _ N sn deg
  obtain ⟨c,hc,count⟩ := hd Δ large N (fun _ => (univ : Finset (Fin (h*Δ+1)))) sn deg
    (fun _ => by simp)
  exact ⟨c,hc.2,count⟩
theorem Partial.range_colors (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ)
    (hK : 0 < K) :
    ∃ k : ℝ, 0 < k ∧ ∀ Δ δ h : ℕ, k*Real.log Δ ≤ h → (h:ℝ) ≤ γ*δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, δ ≤ (N x).card) → (∀ x, (N x).card ≤ Δ) →
      ∃ c : V → Fin (Δ+1), (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card := by
  obtain ⟨k,hk,range⟩ := p.range hg hξ hK
  refine ⟨k,hk,?_⟩
  intro Δ δ h lo hi V _ _ N sn lower upper
  obtain ⟨c,hc,count⟩ := range Δ h lo N (fun _ => (univ : Finset (Fin (Δ+1)))) sn upper
    (fun _ => by simp)
    (fun x => hi.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lower x)) hg.le))
  exact ⟨c,hc.2,count⟩
end PCF
end

-- === Conjectures.PCFScaleLogs ===
section
namespace PCF
open Real Filter
namespace Parameters
structure Size (α : ℝ) : Prop where
  pos : 0 < α
  small : α ≤ 1/10000
  large : 2*log 1000 ≤ -log α
  error : -(10240*α*log α) ≤ log 2
theorem Size.short {α : ℝ} (h : Size α) :
    10*α*(log 1000 - 3*log α) ≤ -(log α)/100 := by
  have pos : 0 ≤ log 1000 := log_nonneg (by norm_num)
  have p : 0 ≤ log 1000 - 3*log α := by linarith [h.large]
  nlinarith only [pos,h.large,mul_le_mul_of_nonneg_right h.small p]
theorem block_margin : log 30 + log 20 + log 2 ≤ log 10000 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  exact log_le_log (by norm_num) (by norm_num)
theorem flexible_margin : log 30 + log 4 ≤ log 1000 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  exact log_le_log (by norm_num) (by norm_num)
end Parameters
end PCF
end

-- === Conjectures.PCFScaleSmall ===
section
namespace PCF
open Real Filter
namespace Parameters
theorem small :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/100 ∧ 1000000*(a+2*a*exp 2000000) ≤ 1/1000 := by
  let d := 1000000*(1+2*exp 2000000)
  have hd : 0 < d := by unfold d; positivity
  let a := min (1/100) ((1/1000)/d)
  have bound : a*d ≤ 1/1000 := (le_div_iff₀ hd).mp (min_le_right _ _)
  refine ⟨a,by unfold a; positivity,min_le_left _ _,?_⟩
  unfold d at bound
  linarith only [bound]
theorem eventual_size : ∀ᶠ x : ℝ in atTop, Size x⁻¹ := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  have bound := isLittleO_log_id_atTop.bound (show 0 < log 2 / 10240 by positivity)
  have large := tendsto_log_atTop.eventually (eventually_ge_atTop (2 * log 1000))
  filter_upwards [eventually_ge_atTop 10000,bound,large] with x big est high
  have hx : 0 < x := by linarith
  rw [Real.norm_eq_abs,id_eq,Real.norm_eq_abs,abs_of_pos hx] at est
  refine ⟨inv_pos.mpr hx,?_,?_,?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) big
  · simpa only [log_inv,neg_neg] using high
  have ratio : log x / x ≤ log 2 / 10240 := (div_le_iff₀ hx).mpr ((le_abs_self _).trans est)
  rw [log_inv]
  rw [div_eq_inv_mul] at ratio
  linarith only [ratio]
theorem choose {a : ℝ} (ha : 0 < a) :
    ∃ k : ℕ, 0 < k ∧ Size (k:ℝ)⁻¹ ∧ (k:ℝ)⁻¹ ≤ a^2/32 := by
  have b : 0 < a^2/32 := by positivity
  have cond : ∀ᶠ k : ℕ in atTop, 0 < k ∧ Size (k:ℝ)⁻¹ ∧ (k:ℝ)⁻¹ ≤ a^2/32 := by
    have t := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [eventually_gt_atTop 0,t.eventually eventual_size,
      t.eventually (eventually_ge_atTop (a^2/32)⁻¹)] with k hk h1 h2
    exact ⟨hk,h1,(inv_le_comm₀ (by positivity) b).mpr h2⟩
  exact cond.exists
end Parameters
end PCF
end

-- === Conjectures.PCFScaleBlocks ===
section
namespace PCF
open Real Filter
namespace Parameters
variable {α ε : ℝ}
theorem Size.blocks_end (h : Size α) (e : ε = α^1024) :
    30*ε ≤ exp ((1+10*α)*(log ε - log (1/10000))) * (1/20) := by
  have ha := h.pos
  have he : 0 < ε := e.symm ▸ pow_pos ha 1024
  have loge : log ε = 1024 * log α := by rw [e,log_pow]; norm_num
  have pos : 0 ≤ log 10000 := log_nonneg (by norm_num)
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) he.ne',log_mul (exp_pos _).ne' (by norm_num),log_exp,
      log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),log_one,loge]
  nlinarith only [h.error,block_margin,mul_nonneg ha.le pos]
theorem Size.flex_end (h : Size α) (e : ε = α^1024) :
    30*ε ≤ exp ((998/1000)*(log ε - log (α^3/1000))) *
      (exp ((1+10*α)*(log (α^3/1000) - log 1)) * (α/4)) := by
  have ha := h.pos
  have he : 0 < ε := e.symm ▸ pow_pos ha 1024
  have loge : log ε = 1024 * log α := by rw [e,log_pow]; norm_num
  have logm : log (α^3/1000) = 3*log α - log 1000 := by
    rw [log_div (by positivity) (by norm_num),log_pow]
    norm_num
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) he.ne',log_mul (exp_pos _).ne' (by positivity),log_exp,
      log_mul (exp_pos _).ne' (by positivity),log_exp,log_div ha.ne' (by norm_num),
      log_one,loge,logm]
  have pos : 0 ≤ log 1000 := log_nonneg (by norm_num)
  nlinarith only [h.short,h.large,flexible_margin,pos]
end Parameters
end PCF
end

-- === Conjectures.PCFScaleTime ===
section
namespace PCF
open Real Filter
namespace Parameters
variable {d R k : ℕ}
theorem reciprocal (hr : 0 < R) (div : d ∣ R) :
    ∃ j : ℕ, j ≤ R ∧ 1-(j:ℝ)/R = (d:ℝ)⁻¹ := by
  have hd := Nat.pos_of_dvd_of_pos div hr
  obtain ⟨t,ht⟩ := div
  have le : t ≤ R := (Nat.le_mul_of_pos_left t hd).trans_eq ht.symm
  have pos : (0:ℝ) < R := by exact_mod_cast hr
  have e : (R:ℝ) = d*t := by exact_mod_cast ht
  refine ⟨R-t,Nat.sub_le _ _,?_⟩
  rw [Nat.cast_sub le,← one_div]
  field_simp
  nlinarith only [e]
theorem slots (hr : 0 < R) (div : 10000*k^4096 ∣ R) :
    ∃ q m r : ℕ, r ≤ R ∧ 1-(q:ℝ)/R = 1/10000 ∧
      1-(m:ℝ)/R = ((k:ℝ)⁻¹)^3/1000 ∧ 1-(r:ℝ)/R = ((k:ℝ)⁻¹)^1024 := by
  have dq : 10000 ∣ R := dvd_trans (dvd_mul_right _ _) div
  have dm : 1000*k^3 ∣ R :=
    dvd_trans (mul_dvd_mul (by decide : 1000 ∣ 10000) (pow_dvd_pow k (by decide : 3 ≤ 4096))) div
  have dr : k^1024 ∣ R :=
    dvd_trans (pow_dvd_pow k (by decide : 1024 ≤ 4096)) (dvd_trans (dvd_mul_left _ _) div)
  obtain ⟨q,_,hq⟩ := reciprocal hr dq
  obtain ⟨m,_,hm⟩ := reciprocal hr dm
  obtain ⟨r,hR,ht⟩ := reciprocal hr dr
  refine ⟨q,m,r,hR,?_,?_,?_⟩
  · simpa [one_div] using hq
  · rw [hm,Nat.cast_mul,Nat.cast_pow,inv_pow]
    norm_num [div_eq_mul_inv,mul_comm]
  · rw [ht,Nat.cast_pow,inv_pow]
end Parameters
end PCF
end

-- === Conjectures.PCFScaleOrder ===
section
namespace PCF
open Real Filter
namespace Parameters
variable {q m r R : ℕ} {α ε : ℝ}
theorem time_order (hp : 0 < R) (h : 1-(r:ℝ)/R ≤ 1-(q:ℝ)/R) : q ≤ r := by
  have pos : (0:ℝ) < R := by exact_mod_cast hp
  exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right pos).mp (by linarith))
theorem order (ha : 0 < α) (hs : α ≤ 1/10000)
    (hp : 0 < R) (hq : 1-(q:ℝ)/R = 1/10000)
    (hm : 1-(m:ℝ)/R = α^3/1000) (hr : 1-(r:ℝ)/R = α^1024) :
    q ≤ r ∧ m ≤ r := by
  have a1 : α ≤ 1 := by linarith
  have a4 : α^1024 ≤ α^4 := pow_le_pow_of_le_one ha.le a1 (by decide)
  have c : α^4 ≤ α^3/1000 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show α ≤ 1/1000 by linarith)
      (pow_nonneg ha.le 3)]
  constructor
  · apply time_order hp
    rw [hr,hq]
    exact (pow_le_of_le_one ha.le a1 (by decide : 1024 ≠ 0)).trans hs
  apply time_order hp
  rw [hr,hm]
  exact a4.trans c
end Parameters
end PCF
end

-- === Conjectures.PCFScaleMesh ===
section
namespace PCF
open Real Filter
namespace Parameters
theorem mesh {k : ℕ} (hk : 0 < k) (R : ℕ) (hR : R = 10000*k^4096) :
    (((k:ℝ)⁻¹)^1024)^4*R = 10000 := by
  have h : ((k:ℝ)^4096) ≠ 0 := by positivity
  rw [← pow_mul,show 1024*4 = 4096 by decide,inv_pow,hR,Nat.cast_mul,Nat.cast_pow,
    mul_left_comm,inv_mul_cancel₀ h,mul_one]
  norm_num
theorem tape {ε : ℝ} {R : ℕ} (hp : 0 < ε) (hs : ε ≤ 1)
    (pos : 0 < R) (e : ε^4*R = 10000) :
    1/(R:ℝ) ≤ ε^4 ∧ 8 ≤ ε^2*R := by
  have hr : (0:ℝ) < R := by exact_mod_cast pos
  have le : ε^4 ≤ ε^2 := pow_le_pow_of_le_one hp.le hs (by decide)
  constructor
  · rw [div_le_iff₀ hr,e]
    norm_num
  linarith only [e,mul_le_mul_of_nonneg_right le hr.le]
end Parameters
end PCF
end

-- === Conjectures.PCFScaleParameters ===
section
namespace PCF
theorem parameters :
    ∃ a : ℝ, ∃ k R q m r J : ℕ, ∃ ε : ℝ, Scale a (k:ℝ)⁻¹ ε R q m r J ∧ 0 < k := by
  obtain ⟨a,ha,hs,ht⟩ := Parameters.small
  obtain ⟨k,hk,hsize,hα⟩ := Parameters.choose ha
  let α := (k:ℝ)⁻¹
  let ε := α^1024
  let R := 10000*k^4096
  have hR : 0 < R := by unfold R; positivity
  have ha1 : α ≤ 1 := hsize.small.trans (by norm_num)
  have he : 0 < ε := pow_pos hsize.pos _
  have hle : ε ≤ α := pow_le_of_le_one hsize.pos.le ha1 (by decide : 1024 ≠ 0)
  obtain ⟨q,m,r,rr,hq,hm,hr⟩ := Parameters.slots (k := k) hR dvd_rfl
  obtain ⟨qr,mr⟩ := Parameters.order hsize.pos hsize.small hR hq hm hr
  obtain ⟨mesh,tape⟩ := Parameters.tape he (hle.trans ha1) hR (Parameters.mesh hk R rfl)
  exact ⟨a,k,R,q,m,r,R,ε,⟨ha,hs,ht,hα,he,hle,mesh,tape,hR,qr,mr,rr,hq,hm,hr,
    hsize.blocks_end rfl,hsize.flex_end rfl⟩,hk⟩
end PCF
end

-- === Conjectures.PCFSurviveHit ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
def claims (g : V → Option C) (S : Finset V) := (singles g S).image g
def strikes (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (S U : Finset V) (ω : Tape V C) :=
  U.filter fun x => select (spare N A g x) (ω x) ∈ claims g S
omit [Fintype V] [Fintype C] in
theorem claims_card (g : V → Option C) (S : Finset V) :
    (claims g S).card = (singles g S).card :=
  card_image_of_injOn (singles_inj g S)
omit [Fintype V] [Fintype C] in
theorem claims_ne {S : Finset V} {d : Option C} (h : d ∈ claims g S) : d ≠ none := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hx).2.1
omit [Fintype V] [Fintype C] in
theorem mem_singles {S : Finset V} :
    x ∈ singles g S ↔ x ∈ S ∧ g x ≠ none ∧ ∀ y ∈ S, g y = g x → y = x := mem_filter
theorem strike_loss (h : ∀ x ∈ U, g x = none) (S : Finset V) (ω : Tape V C) :
    (singles g S).card ≤ (singles (updateRound N A g U ω) S).card +
      (strikes N A g S (S ∩ U) ω).card := by
  let Z := strikes N A g S (S ∩ U) ω
  let g' := updateRound N A g U ω
  have sub : claims g S ⊆ claims g' S ∪ Z.image g' := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨m,e,u⟩ := mem_singles.mp hx
    have n : x ∉ U := fun a => e (h _ a)
    have k : g' x = g x := by simp [g',updateRound,n]
    by_cases a : g x ∈ Z.image g'
    · exact mem_union_right _ a
    refine mem_union_left _ (mem_image.mpr ⟨x,mem_singles.mpr ⟨m,by rw [k]; exact e,?_⟩,k⟩)
    intro y my eq
    have t := eq.trans k
    by_cases b : y ∈ U
    · have w := t
      obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp e
      rw [hc] at t
      change updateRound N A g U ω y = _ at t
      rw [updateRound,if_pos b] at t
      have s := (bid_some (keep_some.mp t).1).2
      have j : y ∈ Z := mem_filter.mpr ⟨mem_inter.mpr ⟨my,b⟩,
        mem_image.mpr ⟨x,hx,hc.trans s.symm⟩⟩
      exact False.elim (a (mem_image.mpr ⟨y,j,w⟩))
    exact u y my (by simpa [g',updateRound,b] using t)
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [claims_card,claims_card] at a
  exact a.trans (Nat.add_le_add_left card_image_le _)
end
end PCF
end

-- === Conjectures.PCFSurviveLaw ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
theorem select_upper (V : Type) [DecidableEq V] [Fintype V] (L : Finset C) (c : C) :
    prob (fun w : Equiv.Perm (C ⊕ V) => select L w = some c) ≤ (L.card:ℝ)⁻¹ := by
  by_cases e : c ∈ L
  · exact (select_prob V e).le
  have z (w : Equiv.Perm (C ⊕ V)) : select L w ≠ some c := fun h => e (select_mem h)
  simp [prob,z,avg_const]
theorem claims_prob (V : Type) [DecidableEq V] [Fintype V] (L : Finset C)
    (g : V → Option C) (S : Finset V) :
    prob (fun w : Equiv.Perm (C ⊕ V) => select L w ∈ claims g S) ≤
      (singles g S).card * (L.card:ℝ)⁻¹ := by
  let E (d : Option C) (w : Equiv.Perm (C ⊕ V)) := select L w = d
  refine le_trans (prob_mono (F:=fun w => ∃ d ∈ claims g S, E d w)
    (fun w h => ⟨_,h,rfl⟩)) ((prob_exists _ E).trans ?_)
  refine (sum_le_sum (g:=fun _ => (L.card:ℝ)⁻¹) ?_).trans_eq (by simp [claims_card])
  intro d hd
  obtain ⟨c,rfl⟩ := Option.ne_none_iff_exists'.mp (claims_ne hd)
  exact select_upper V L c
def cost (N : V → Finset V) (A : V → Finset C) (g : V → Option C) (U : Finset V) :=
  ∑ x ∈ U, ((spare N A g x).card:ℝ)⁻¹
theorem strikes_avg (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (S U : Finset V) :
    avg (fun ω => ((strikes N A g S U ω).card:ℝ)) ≤ (singles g S).card * cost N A g U := by
  unfold strikes cost
  rw [avg_filter,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [prob_coord x (fun w => select (spare N A g x) w ∈ claims g S)]
  exact claims_prob V _ _ _
end
end PCF
end

-- === Conjectures.PCFSurviveLoss ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
omit [Fintype V] in
theorem filter_flip {W : Type} (U : Finset V) (i : V)
    (p : V → W → Prop) [∀ x, DecidablePred (p x)] (u v : V → W)
    (eq : ∀ y, y ≠ i → u y = v y) :
    ((U.filter fun x => p x (u x)).card:ℝ) - (U.filter fun x => p x (v x)).card ≤
      if i ∈ U then 2 else 0 := by
  have h : U.filter (fun x => p x (u x)) ⊆ U.filter (fun x => p x (v x)) ∪ (U ∩ {i}) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    by_cases e : x = i
    · exact mem_union_right _ (mem_inter.mpr ⟨a,mem_singleton.mpr e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨a,by rwa [← eq x e]⟩)
  have m := (card_le_card h).trans (card_union_le _ _)
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  refine le_trans (Nat.cast_le.mpr m) ?_
  rw [Nat.cast_add]
  apply add_le_add_right
  by_cases e : i ∈ U <;> simp [e]
theorem strikes_changes (N : V → Finset V) (A : V → Finset C)
    (g : V → Option C) (S U : Finset V) :
    Changes (fun x => if x ∈ U then 2 else 0)
      (fun ω => ((strikes N A g S U ω).card:ℝ)) := by
  let p (x : V) (w : Equiv.Perm (C ⊕ V)) := select (spare N A g x) w ∈ claims g S
  intro x u v eq
  apply abs_sub_le_iff.mpr
  exact ⟨filter_flip U x p u v eq,filter_flip U x p v u fun y h => (eq y h).symm⟩
theorem strikes_tail (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (S U : Finset V) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    prob (fun ω => (singles g S).card * cost N A g (S ∩ U) + δ*S.card <
      ((strikes N A g S (S ∩ U) ω).card:ℝ)) ≤ exp (-(δ^2/16)*S.card) := by
  refine (prob_mono ?_).trans (prob_upper _ _ (strikes_changes N A g S (S ∩ U)) hd hd'
    S.card (card_le_card inter_subset_left))
  exact fun ω h => lt_of_le_of_lt (add_le_add_left (strikes_avg _ _ _ _ _) _) h
end
end PCF
end

-- === Conjectures.PCFSurviveStep ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
def stepOK (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (S : Finset V) (δ : ℝ) (i : ℕ) (ω : Tape V C) :=
  let g := stage N A f σ ω i
  (1 - cost N A g (slot f σ i S)) * (singles g S).card ≤
    ((singles (stage N A f σ ω (i+1)) S).card:ℝ) + δ*S.card
theorem step_tail (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (S : Finset V) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (i : ℕ) :
    prob (fun ω => ¬ stepOK N A f σ S δ i ω) ≤ exp (-(δ^2/16)*S.card) := by
  let U := slot f σ i univ
  have su : S ∩ U = slot f σ i S := by ext; simp [slot,U]
  rw [← prob_mix U,prob_bind]
  refine le_trans (avg_mono ?_) (avg_const _).le
  intro u
  let g := stage N A f σ u i
  apply le_trans _ (strikes_tail N A g S U hd hd')
  apply prob_mono
  intro v h
  by_contra! le
  apply h
  let w := mix U u v
  have old : stage N A f σ w i = g := by
    apply stage_read
    intro x hx
    have n : x ∉ U := by
      obtain ⟨_,_,k⟩ := mem_filter.mp hx
      simp [U,slot,k.ne]
    exact if_neg n
  have e : strikes N A g S (S ∩ U) w = strikes N A g S (S ∩ U) v :=
    filter_congr fun x hx => by simp [w,mix,(mem_inter.mp hx).2]
  have l := strike_loss (N:=N) (A:=A) (g:=g) (U:=U) (fun _ h => stage_hole h) S w
  rw [e] at l
  have r : ((singles g S).card:ℝ) ≤ (singles (updateRound N A g U w) S).card +
      ((strikes N A g S (S ∩ U) v).card:ℝ) := by exact_mod_cast l
  change stepOK N A f σ S δ i w
  unfold stepOK
  rw [stage,old,← su]
  change (1-cost N A g (S ∩ U)) * (singles g S).card ≤
    ((singles (updateRound N A g U w) S).card:ℝ) + δ*S.card
  linarith only [le,r]
end
end PCF
end

-- === Conjectures.PCFFirstCount ===
section
namespace PCF.FirstLaw
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
def hits (R : C → Finset (Finset V)) (S : Finset V) (f : V → Option C) :=
  univ.filter fun c => fiber f S c ∈ R c
def score (R : C → Finset (Finset V)) (S : Finset V) (f : V → Option C) :=
  ((hits R S f).card:ℝ)
theorem score_sum (R : C → Finset (Finset V)) (S : Finset V) (f : V → Option C) :
    score R S f = ∑ c, if fiber f S c ∈ R c then (1:ℝ) else 0 := by
  simp [score,hits]
private theorem score_one (R : C → Finset (Finset V)) (S : Finset V)
    (f g : V → Option C) (x : V) (h : ∀ i, i ≠ x → f i = g i) :
    score R S f - score R S g ≤ if x ∈ S then 2 else 0 := by
  by_cases hx : x ∈ S
  · let D := (f x).toFinset ∪ (g x).toFinset
    have hd : D.card ≤ 2 := by
      apply le_trans (card_union_le _ _)
      cases f x <;> cases g x <;> simp
    have sub : hits R S f ⊆ hits R S g ∪ D := by
      intro c hc
      by_cases hc' : c ∈ D
      · exact mem_union_right _ hc'
      have ne : f x ≠ some c ∧ g x ≠ some c := by simpa [D] using hc'
      have e : fiber f S c = fiber g S c := by
        ext i
        by_cases hi : i = x
        · simp [fiber,hi,ne]
        · simp [fiber,h i hi]
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e ▸ (mem_filter.mp hc).2⟩)
    rw [if_pos hx, sub_le_iff_le_add']
    unfold score
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
  · have e : hits R S f = hits R S g := by
      ext c
      have he : fiber f S c = fiber g S c := by
        ext i
        by_cases hi : i = x
        · simp [fiber,hi,hx]
        · simp [fiber,h i hi]
      simp [hits,he]
    simp [score,e,hx]
theorem score_changes (R : C → Finset (Finset V)) (S : Finset V)
    (draw : V → W → Option C) :
    Changes (fun x => if x ∈ S then 2 else 0)
      (fun ω => score R S (proposals draw ω)) := by
  intro x u v h
  have e : ∀ i, i ≠ x → proposals draw u i = proposals draw v i :=
    fun i hi => congrArg _ (h i hi)
  rw [abs_sub_le_iff]
  constructor
  · exact score_one R S _ _ x e
  · exact score_one R S _ _ x fun i hi => (e i hi).symm
omit [Fintype C] [DecidableEq C]
variable [Fintype V] [Fintype W] [Nonempty W] {A : V → Finset C}
  {Q : ℕ} {α : ℝ} {draw : V → W → Option C}
theorem proposer_mean (h : FirstLaw A Q α draw) (S : Finset V) :
    avg (fun ω => ((proposers (proposals draw ω) S).card:ℝ)) = α * S.card := by
  have e (ω : V → W) : ((proposers (proposals draw ω) S).card:ℝ) =
      ∑ i ∈ S, if draw i (ω i) ≠ none then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [proposers,proposals]
    congr 1
  simp only [e]
  rw [avg_sum S (fun i (ω : V → W) => if draw i (ω i) ≠ none then 1 else 0)]
  have each (i : V) :
      avg (fun ω : V → W => if draw i (ω i) ≠ none then 1 else 0) = α := by
    have he := (prob_coord i (fun w => draw i w ≠ none)).trans (h.attempt i)
    refine Eq.trans ?_ he
    unfold prob
    congr 1
    funext ω
    by_cases hs : draw i (ω i) = none <;> simp [hs]
  simp only [each,sum_const,nsmul_eq_mul]
  exact mul_comm _ _
theorem proposer_tail (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1)
    (S : Finset V) (n : ℕ) (hs : S.card ≤ n) :
    prob (fun ω => 2*α*n < ((proposers (proposals draw ω) S).card:ℝ)) ≤
      exp (-(α^2/16)*n) := by
  let f (ω : V → W) := ((proposers (proposals draw ω) S).card:ℝ)
  have diff : Changes (fun x => if x ∈ S then 2 else 0) f := by
    intro x u v hv
    have e (ω : V → W) : f ω =
        ∑ i ∈ S, if draw i (ω i) ≠ none then (1:ℝ) else 0 := by
      rw [← sum_filter]
      simp [f,proposers,proposals]
      congr 1
    dsimp only
    rw [e,e,← sum_sub_distrib]
    by_cases hx : x ∈ S
    · rw [if_pos hx,sum_eq_single_of_mem x hx]
      · split <;> split <;> norm_num
      · intro i _ hi
        simp [hv i hi]
    · rw [sum_eq_zero]
      · simp [hx]
      · intro i hi
        simp [hv i (ne_of_mem_of_not_mem hi hx)]
  refine (prob_mono ?_).trans (prob_upper _ _ diff ha hb n hs)
  intro ω hω
  have he : avg f = α*S.card := h.proposer_mean S
  rw [he]
  unfold f
  linarith only [hω,mul_le_mul_of_nonneg_left (show (S.card:ℝ) ≤ n by exact_mod_cast hs) ha.le]
end
end PCF.FirstLaw
end

-- === Conjectures.PCFFirstMean ===
section
namespace PCF.FirstLaw
open Finset
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype W] [Nonempty W]
  {A : V → Finset C} {Q : ℕ} {α : ℝ} {draw : V → W → Option C}
private theorem avoid (h : FirstLaw A Q α draw) (ha : 0 ≤ α) (i : V) (c : C) :
    1 - α/Q ≤ prob (fun w => draw i w ≠ some c) := by
  have ht : prob (fun w => draw i w = some c) ≤ α/Q := by
    by_cases hc : c ∈ A i
    · exact (h.atom i c hc).le
    · have e (w : W) : draw i w ≠ some c := fun he => hc (h.valid i w c he)
      simp [prob,e,avg_const]
      positivity
  have he : prob (fun w => draw i w = some c) + prob (fun w => draw i w ≠ some c) = 1 := by
    unfold prob
    rw [← avg_add]
    refine Eq.trans ?_ (avg_const (S:=W) 1)
    congr 1
    funext w
    by_cases hw : draw i w = some c <;> simp [hw]
  linarith
variable [Fintype V] [DecidableEq V] [DecidableEq C]
theorem exact_color (h : FirstLaw A Q α draw) (ha : 0 ≤ α) (hb : α ≤ 1)
    {S T : Finset V} (hs : S.card ≤ Q) (ht : T ⊆ S) (c : C) (hc : ∀ i ∈ T, c ∈ A i) :
    (1-α)*(α/Q)^T.card ≤ prob (fun ω => fiber (proposals draw ω) S c = T) := by
  let P (i : V) (w : W) := draw i w = some c ↔ i ∈ T
  refine le_trans ?_ (prob_mono (E:=fun ω : V → W => ∀ i ∈ S, P i (ω i)) ?_)
  · rw [prob_all S P,← prod_sdiff ht]
    have he (i : V) (hi : i ∈ T) : prob (P i) = α/Q := by
      simpa [P,hi] using h.atom i c (hc i hi)
    rw [prod_congr rfl he,prod_const]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hQ : (1:ℝ) ≤ Q := by exact_mod_cast h.pos
    have hα : 0 ≤ α/Q := by positivity
    have hα' : α/Q ≤ 1 := div_le_one_of_le₀ (hb.trans hQ) (by positivity)
    have hm : ((S \ T).card:ℝ) ≤ Q :=
      by exact_mod_cast (card_le_card sdiff_subset).trans hs
    calc
      _ ≤ 1 + ((S \ T).card:ℝ) * -(α/Q) := by
        have eq : (Q:ℝ)*(α/Q) = α := by
          have := h.pos
          field_simp
        linarith only [eq,mul_le_mul_of_nonneg_right hm hα]
      _ ≤ (1 + -(α/Q))^(S \ T).card := one_add_mul_le_pow (by linarith) _
      _ ≤ _ := by
        rw [← prod_const]
        apply prod_le_prod (fun _ _ => by linarith)
        intro i hi
        have hn := (mem_sdiff.mp hi).2
        simpa [P,hn,sub_eq_add_neg] using h.avoid ha i c
  · intro ω hω
    ext i
    by_cases hi : i ∈ S
    · rw [fiber,mem_filter,and_iff_right hi]
      exact hω i hi
    · have hn : i ∉ T := fun h => hi (ht h)
      simp [fiber,hi,hn]
variable [Fintype C]
theorem score_mean (h : FirstLaw A Q α draw) (ha : 0 ≤ α) (hb : α ≤ 1)
    {S : Finset V} (hs : S.card ≤ Q) (R : C → Finset (Finset V)) (n : ℕ)
    (good : ∀ c, ∀ T ∈ R c, T ⊆ S ∧ T.card = n ∧ ∀ i ∈ T, c ∈ A i) :
    (∑ c, ((R c).card:ℝ)) * ((1-α)*(α/Q)^n) ≤
      avg (fun ω => score R S (proposals draw ω)) := by
  have e (ω : V → W) : score R S (proposals draw ω) =
      ∑ c, ∑ T ∈ R c, if fiber (proposals draw ω) S c = T then (1:ℝ) else 0 := by
    rw [score_sum]
    simp
  simp only [e]
  rw [sum_mul,avg_sum univ (fun c (ω : V → W) =>
    ∑ T ∈ R c, if fiber (proposals draw ω) S c = T then 1 else 0)]
  apply sum_le_sum
  intro c _
  rw [avg_sum (R c) (fun T (ω : V → W) =>
    if fiber (proposals draw ω) S c = T then 1 else 0),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro T hT
  obtain ⟨sub,card,mem⟩ := good c T hT
  rw [← card]
  refine (h.exact_color ha hb hs sub c mem).trans (le_of_eq ?_)
  unfold prob
  congr 1
  funext ω
  split <;> simp_all only
end
end PCF.FirstLaw
end

-- === Conjectures.PCFSlack ===
section
namespace PCF.FirstLaw
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {S : Finset V}
  {f g : V → Option C} {c : C} {x : V}
def outside (N : V → Finset V) (A : V → Finset C) (S : Finset V)
    (f : V → Option C) (x : V) :=
  A x \ used (A x) f (N x \ S)
theorem outside_card (N : V → Finset V) (A : V → Finset C) (S : Finset V)
    (f : V → Option C) (x : V) :
    ((A x).card:ℝ) - (proposers f (N x \ S)).card ≤ (outside N A S f x).card := by
  have h := used_card_le (A x) f (N x \ S)
  have h' : used (A x) f (N x \ S) ⊆ A x := filter_subset _ _
  unfold outside
  rw [card_sdiff_of_subset h',Nat.cast_sub (card_le_card h')]
  exact sub_le_sub_left (by exact_mod_cast h) _
theorem outside_keep (h : ∀ i, i ∉ S → g i = f i)
    (hc : c ∈ outside N A S f x) (hx : g x = some c)
    (hn : ∀ i ∈ fiber g S c, i ∉ N x) : keep N g x = some c := by
  refine keep_some.mpr ⟨hx,fun i hi e => ?_⟩
  by_cases hs : i ∈ S
  · exact hn i (mem_filter.mpr ⟨hs,e⟩) hi
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp hc
    exact hb (mem_filter.mpr ⟨ha,i,mem_sdiff.mpr ⟨hi,hs⟩,(h i hs).symm.trans e⟩)
def one (S : Finset V) (L : V → Finset C) (c : C) :=
  (S.filter fun i => c ∈ L i).image fun i => ({i} : Finset V)
variable {L : V → Finset C}
theorem mem_one {T : Finset V} :
    T ∈ one S L c ↔ ∃ i ∈ S, c ∈ L i ∧ T = {i} := by
  simp [one, and_assoc,eq_comm]
theorem one_good (incl : ∀ i ∈ S, L i ⊆ A i) (c : C) (T : Finset V)
    (h : T ∈ one S L c) :
    T ⊆ S ∧ T.card = 1 ∧ ∀ i ∈ T, c ∈ A i := by
  obtain ⟨i,hi,he,rfl⟩ := mem_one.mp h
  simp [hi,incl i hi he]
theorem one_kept (simple : Simple N) (h : ∀ i, i ∉ S → g i = f i)
    (incl : ∀ i ∈ S, L i ⊆ outside N A S f i)
    (hc : fiber g S c ∈ one S L c) :
    ∃ i ∈ singles (keep N g) S, keep N g i = some c ∧ c ∈ L i := by
  obtain ⟨i,hi,hl,he⟩ := mem_one.mp hc
  have hgi : g i = some c := (mem_filter.mp
    (show i ∈ fiber g S c by rw [he]; simp)).2
  have hki := outside_keep h (incl i hi hl) hgi
    (by rw [he]; simpa using simple.loopless i)
  refine ⟨i,mem_filter.mpr ⟨hi,by simp [hki],?_⟩,hki,hl⟩
  intro j hj eq
  have hj' : j ∈ fiber g S c := mem_filter.mpr ⟨hj,(keep_some.mp (eq.trans hki)).1⟩
  exact mem_singleton.mp (he ▸ hj')
variable [Fintype C]
theorem one_card (S : Finset V) (L : V → Finset C) :
    ∑ c, ((one S L c).card:ℝ) = ∑ i ∈ S, ((L i).card:ℝ) := by
  have he (c : C) : ((one S L c).card:ℝ) = ∑ i ∈ S, if c ∈ L i then (1:ℝ) else 0 := by
    unfold one
    rw [card_image_of_injective _ (by intro i j e; simpa using e),← sum_filter]
    simp
  simp only [he]
  rw [sum_comm]
  simp
theorem score_singles (simple : Simple N) (h : ∀ i, i ∉ S → g i = f i)
    (incl : ∀ i ∈ S, L i ⊆ outside N A S f i) :
    score (one S L) S g ≤ (singles (keep N g) S).card := by
  unfold score
  apply Nat.cast_le.mpr
  apply le_trans _ (card_image_le (s := singles (keep N g) S) (f := keep N g))
  refine card_le_card_of_injOn some ?_ (fun _ _ _ _ e => Option.some.inj e)
  intro c hc
  obtain ⟨i,hi,he,_⟩ := one_kept simple h incl (mem_filter.mp hc).2
  exact mem_image.mpr ⟨i,hi,he⟩
end
end PCF.FirstLaw
end

-- === Conjectures.PCFSlackCount ===
section
namespace PCF.FirstLaw
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {S : Finset V}
  {f g : V → Option C} {L : V → Finset C} {B : Finset C}
def lost (N : V → Finset V) (A : V → Finset C) (S : Finset V)
    (f : V → Option C) (B : Finset C) (x : V) := outside N A S f x \ B
theorem lost_card (N : V → Finset V) (A : V → Finset C) (S : Finset V)
    (f : V → Option C) (B : Finset C) (x : V) :
    ((A x \ B).card:ℝ) - (proposers f (N x \ S)).card ≤ (lost N A S f B x).card := by
  have h : A x \ B ⊆ lost N A S f B x ∪ used (A x) f (N x \ S) := by
    intro c hc
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hc
    by_cases hh : c ∈ used (A x) f (N x \ S)
    · exact mem_union_right _ hh
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,hh⟩,hb⟩)
  rw [sub_le_iff_le_add]
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (used_card_le (A x) f (N x \ S)) _))
variable [Fintype C]
theorem score_slack {R : C → Finset (Finset V)} {p : V → Option C}
    (hit : ∀ c, fiber g S c ∈ R c →
      (c ∉ B ∧ 1 ≤ (fiber p S c).card) ∨ 2 ≤ (fiber p S c).card) :
    score R S g ≤ slack B p S := by
  rw [score_sum,slack_sum]
  apply sum_le_sum
  intro c _
  by_cases hu : c ∈ used B p S
  · rw [if_pos hu]
    obtain ⟨hb,hn⟩ := mem_used.mp hu
    split
    · next h =>
      have ht := (hit c h).resolve_left (fun hh => hh.1 hb)
      have hl : (2:ℝ) ≤ (fiber p S c).card := by exact_mod_cast ht
      linarith
    · exact sub_nonneg.mpr (by exact_mod_cast card_pos.mpr hn)
  · simp only [hu,ite_false,sub_zero]
    split
    · next h =>
      have ht : 1 ≤ (fiber p S c).card := (hit c h).elim And.right
        fun hh => le_trans (by decide) hh
      exact_mod_cast ht
    · positivity
theorem score_lost (simple : Simple N) (h : ∀ i, i ∉ S → g i = f i)
    (B : Finset C) (A : V → Finset C) :
    score (one S (lost N A S f B)) S g ≤ slack B (keep N g) S := by
  apply score_slack
  intro c hc
  obtain ⟨i,hi,he,hl⟩ := one_kept simple h (fun _ _ => sdiff_subset) hc
  exact Or.inl ⟨(mem_sdiff.mp hl).2,card_pos.mpr ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,he⟩⟩⟩
end
end PCF.FirstLaw
end

-- === Conjectures.PCFFirstOutside ===
section
namespace PCF.FirstLaw
open Finset Real
noncomputable section
variable {V C W : Type} [DecidableEq V] {N : V → Finset V} {S : Finset V}
  {A : V → Finset C} {Q : ℕ} {α : ℝ} {draw : V → W → Option C}
def Sparse (N : V → Finset V) (S : Finset V) (f : V → Option C) (Q : ℕ) (α : ℝ) :=
  ∀ i ∈ S, ((proposers f (N i \ S)).card:ℝ) ≤ 2*α*Q
variable [Fintype V] [Fintype W] [Nonempty W]
theorem outside_tail (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1)
    (deg : ∀ i, (N i).card ≤ Q) (S : Finset V) :
    prob (fun ω => ¬ Sparse N S (proposals draw ω) Q α) ≤
      S.card * exp (-(α^2/16)*Q) := by
  let F (i : V) (ω : V → W) :=
    2*α*Q < ((proposers (proposals draw ω) (N i \ S)).card:ℝ)
  refine (prob_mono ?_).trans ((prob_exists S F).trans ?_)
  · intro ω he
    by_contra! hh
    exact he fun i hi => le_of_not_gt (hh i hi)
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => h.proposer_tail ha hb _ _ ((card_le_card sdiff_subset).trans (deg i))
variable [DecidableEq C] [Fintype C]
theorem outside_lower (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1)
    (deg : ∀ i, (N i).card ≤ Q) (S : Finset V) (n : ℕ) (hs : S.card ≤ n)
    (E : (V → Option C) → Prop) (t : ℝ) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (local_est : ∀ f, Sparse N S f Q α → ∃ R : C → Finset (Finset V),
      t + δ*n ≤ avg (fun ω => score R S (proposals draw ω)) ∧
      ∀ g, (∀ i, i ∉ S → g i = f i) → E g → score R S g < t) :
    prob (fun ω => E (proposals draw ω)) ≤
      S.card * exp (-(α^2/16)*Q) + exp (-(δ^2/16)*n) := by
  refine le_trans (prob_split S _ (fun ω => ¬ Sparse N S (proposals draw ω) Q α)
    (exp_pos _).le ?_) (add_le_add_left (h.outside_tail ha hb deg S) _)
  intro u hu
  obtain ⟨R,he,hit⟩ := local_est _ (not_not.mp hu)
  refine (prob_mono ?_).trans (prob_lower _ _ (score_changes R S draw) hd hd' n hs)
  intro v hv
  let g := proposals draw (mix S u v)
  have hout : ∀ i, i ∉ S → g i = proposals draw u i := by
    intro i hi
    simp [g,proposals,mix,hi]
  have hh := hit g hout hv
  have eq : score R S g = score R S (proposals draw v) := by
    unfold score hits
    have hf (c : C) : fiber g S c = fiber (proposals draw v) S c := by
      ext i
      rw [fiber,fiber,mem_filter,mem_filter]
      by_cases hi : i ∈ S <;> simp [g,proposals,mix,hi]
    simp only [hf]
  rw [eq] at hh
  exact hh.trans_le (le_sub_iff_add_le.mpr he)
end
end PCF.FirstLaw
end

-- === Conjectures.PCFFlexTargets ===
section
namespace PCF.FirstLaw
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {x : V} {f g : V → Option C}
def two (G : Finset (V × V)) (L : V → Finset C) (c : C) :=
  (G.filter fun p => c ∈ L p.1 ∩ L p.2).image fun p => ({p.1,p.2} : Finset V)
theorem mem_two {L : V → Finset C} {c : C} {T : Finset V} :
    T ∈ two (gaps N x) L c ↔ ∃ i ∈ N x, ∃ j ∈ N x,
      i ≠ j ∧ j ∉ N i ∧ c ∈ L i ∧ c ∈ L j ∧ T = {i,j} := by
  simp only [two,gaps,mem_image,mem_filter,mem_offDiag,mem_inter]
  constructor
  · rintro ⟨⟨i,j⟩,⟨⟨⟨hi,hj,ne⟩,hn⟩,hc,hc'⟩,he⟩
    exact ⟨i,hi,j,hj,ne,hn,hc,hc',he.symm⟩
  · rintro ⟨i,hi,j,hj,ne,hn,hc,hc',rfl⟩
    exact ⟨(i,j),⟨⟨⟨hi,hj,ne⟩,hn⟩,hc,hc'⟩,rfl⟩
theorem two_good {L : V → Finset C} (incl : ∀ i, L i ⊆ A i) (c : C) (T : Finset V)
    (h : T ∈ two (gaps N x) L c) :
    T ⊆ N x ∧ T.card = 2 ∧ ∀ i ∈ T, c ∈ A i := by
  obtain ⟨i,hi,j,hj,ne,_,hc,hc',rfl⟩ := mem_two.mp h
  simp [insert_subset_iff,hi,hj,ne,incl i hc,incl j hc']
private theorem image_bound (G : Finset (V × V)) :
    G.card ≤ 2 * (G.image fun p => ({p.1,p.2} : Finset V)).card := by
  let F (p : V × V) := ({p.1,p.2} : Finset V)
  rw [card_eq_sum_card_image F G,mul_comm 2,← sum_const_nat (s:=G.image F)
    (f:=fun _ => 2) (fun _ _ => rfl)]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp ht
  have sub : G.filter (fun p => F p = F (i,j)) ⊆ {(i,j),(j,i)} := by
    rintro ⟨a,b⟩ h
    have he : ({a,b} : Finset V) = {i,j} := (mem_filter.mp h).2
    have ha : a = i ∨ a = j := by simpa [he] using (show a ∈ ({i,j} : Finset V) by rw [← he]; simp)
    have hb : b = i ∨ b = j := by simpa using (show b ∈ ({i,j} : Finset V) by rw [← he]; simp)
    have hi : i = a ∨ i = b := by simpa using (show i ∈ ({a,b} : Finset V) by rw [he]; simp)
    have hj : j = a ∨ j = b := by simpa using (show j ∈ ({a,b} : Finset V) by rw [he]; simp)
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  exact (card_le_card sub).trans (card_le_two)
variable [Fintype C]
theorem two_card (G : Finset (V × V)) (L : V → Finset C) :
    ∑ p ∈ G, ((L p.1 ∩ L p.2).card:ℝ) ≤ 2 * ∑ c, ((two G L c).card:ℝ) := by
  have he (p : V × V) : ((L p.1 ∩ L p.2).card:ℝ) =
      ∑ c, if c ∈ L p.1 ∩ L p.2 then (1:ℝ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  simp only [he]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro c _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast image_bound (G.filter fun p => c ∈ L p.1 ∩ L p.2)
theorem score_two (simple : Simple N) (h : ∀ i, i ∉ N x → g i = f i) (A : V → Finset C) :
    score (two (gaps N x) (outside N A (N x) f)) (N x) g ≤ slack (A x) (keep N g) (N x) := by
  apply score_slack
  intro c hc
  obtain ⟨i,hi,j,hj,ne,hn,hc,hc',he⟩ := mem_two.mp hc
  have hn' : i ∉ N j := fun h => hn (simple.symm h)
  have gi : g i = some c := (mem_filter.mp
    (show i ∈ fiber g (N x) c by rw [he]; simp)).2
  have gj : g j = some c := (mem_filter.mp
    (show j ∈ fiber g (N x) c by rw [he]; simp)).2
  have ki := outside_keep h hc gi (by rw [he]; simp [simple.loopless,hn])
  have kj := outside_keep h hc' gj (by rw [he]; simp [simple.loopless,hn'])
  have sub : ({i,j} : Finset V) ⊆ fiber (keep N g) (N x) c := by
    simp [insert_subset_iff,fiber,hi,hj,ki,kj]
  exact Or.inr (le_trans (by simp [ne]) (card_le_card sub))
end
end PCF.FirstLaw
end

-- === Conjectures.PCFFlexPair ===
section
namespace PCF.FirstLaw
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C] {N : V → Finset V}
  {A : V → Finset C} {x : V} {f : V → Option C} {Q : ℕ} {α : ℝ}
theorem joint_bound (lists : ∀ i, (A i).card = Q)
    (hf : Sparse N (N x) f Q α) (i j : V) (hi : i ∈ N x) (hj : j ∈ N x) :
    (Q:ℝ) ≤ (outside N A (N x) f i ∩ outside N A (N x) f j).card +
      (4*α*Q + (A i \ A x).card + (A j \ A x).card) := by
  let L := outside N A (N x) f
  have sub : L i ∪ L j ⊆ A x ∪ (A i \ A x) ∪ (A j \ A x) := by
    intro c hc
    have h : c ∈ A i ∨ c ∈ A j := (mem_union.mp hc).imp
      (fun e => (mem_sdiff.mp e).1) (fun e => (mem_sdiff.mp e).1)
    simp only [mem_union,mem_sdiff]
    tauto
  have hu : (L i ∪ L j).card ≤ Q + (A i \ A x).card + (A j \ A x).card := by
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_right ((card_union_le _ _).trans (by rw [lists])) _
  have he : ((L i ∪ L j).card:ℝ) + (L i ∩ L j).card = (L i).card + (L j).card :=
    by exact_mod_cast card_union_add_card_inter (L i) (L j)
  have hu' : ((L i ∪ L j).card:ℝ) ≤ Q + ((A i \ A x).card:ℝ) + (A j \ A x).card :=
    by exact_mod_cast hu
  have hl (k : V) (hk : k ∈ N x) : (Q:ℝ) - 2*α*Q ≤ (L k).card := by
    have hh := outside_card N A (N x) f k
    rw [lists] at hh
    exact (sub_le_sub_left (hf k hk) _).trans hh
  change (Q:ℝ) ≤ ((L i ∩ L j).card:ℝ) + _
  linarith only [hl i hi,hl j hj,he,hu']
theorem total_cost (ha : 0 ≤ α) (hs : (N x).card ≤ Q) (A : V → Finset C) :
    ∑ p ∈ gaps N x, (4*α*Q + ((A p.1 \ A x).card:ℝ) + (A p.2 \ A x).card) ≤
      4*α*Q^3 + 2*Q*deficit N A x := by
  let d (i : V) := ((A i \ A x).card:ℝ)
  have sub : gaps N x ⊆ N x ×ˢ N x := by
    intro p hp
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hi,hj⟩
  let n := ((N x).card:ℝ)
  have hn : n ≤ Q := by unfold n; exact_mod_cast hs
  have hd : 0 ≤ deficit N A x := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ p ∈ N x ×ˢ N x, (4*α*Q + d p.1 + d p.2) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by unfold d; positivity
    _ = 4*α*Q*n^2 + 2*n*deficit N A x := by
      simp only [sum_product,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,card_product,Nat.cast_mul]
      unfold n deficit d
      ring
    _ ≤ 4*α*Q*(Q:ℝ)^2 + 2*Q*deficit N A x := by
      have hn' : 0 ≤ n := by unfold n; positivity
      gcongr
    _ = _ := by ring
variable [Fintype C]
theorem pair_count (ha : 0 ≤ α) (hs : (N x).card ≤ Q) (lists : ∀ i, (A i).card = Q)
    (hf : Sparse N (N x) f Q α) :
    (gaps N x).card * (Q:ℝ) ≤
      2 * ∑ c, ((two (gaps N x) (outside N A (N x) f) c).card:ℝ) +
      (4*α*Q^3 + 2*Q*deficit N A x) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (add_le_add (two_card (gaps N x) (outside N A (N x) f)) (total_cost ha hs A))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hi,hj,_⟩ := mem_offDiag.mp (mem_filter.mp hp).1
  exact joint_bound lists hf _ _ hi hj
end
end PCF.FirstLaw
end

-- === Conjectures.PCFSlackMean ===
section
namespace PCF.FirstLaw
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C] {N : V → Finset V}
  {A : V → Finset C} {x : V} {f : V → Option C} {Q : ℕ} {α a : ℝ}
theorem lost_count (ha : 0 ≤ α) (hb : α ≤ a^2/32) (hs : (N x).card ≤ Q)
    (hf : Sparse N (N x) f Q α) (hd : a^2*(Q:ℝ)^2/4 ≤ deficit N A x) :
    a^2*(Q:ℝ)^2/8 ≤ ∑ c, ((one (N x) (lost N A (N x) f (A x)) c).card:ℝ) := by
  rw [one_card]
  have hm : ((N x).card:ℝ) ≤ Q := by exact_mod_cast hs
  calc
    _ ≤ deficit N A x - (N x).card * (2*α*Q) := by
      linarith only [hd,mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*α*Q by positivity),
        mul_le_mul_of_nonneg_right hb (sq_nonneg (Q:ℝ)),mul_nonneg ha (sq_nonneg (Q:ℝ))]
    _ = ∑ i ∈ N x, (((A i \ A x).card:ℝ) - 2*α*Q) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      exact sum_le_sum fun i hi => (sub_le_sub_left (hf i hi) _).trans
        (lost_card N A (N x) f (A x) i)
theorem pair_targets (ha : 0 ≤ α) (hb : α ≤ a^2/32) (hs : (N x).card ≤ Q)
    (lists : ∀ i, (A i).card = Q) (hf : Sparse N (N x) f Q α)
    (hd : deficit N A x < a^2*(Q:ℝ)^2/4)
    (hg : 2*a^2*(Q:ℝ)^2 ≤ ((gaps N x).card:ℝ)) :
    a^2*(Q:ℝ)^3/2 ≤ ∑ c, ((two (gaps N x) (outside N A (N x) f) c).card:ℝ) := by
  have hQ := Nat.cast_nonneg (α:=ℝ) Q
  linarith only [pair_count ha hs lists hf,mul_le_mul_of_nonneg_right hd.le hQ,
    mul_le_mul_of_nonneg_right hg hQ,
    mul_le_mul_of_nonneg_right hb (pow_nonneg hQ 3),mul_nonneg ha (pow_nonneg hQ 3)]
end
end PCF.FirstLaw
end

-- === Conjectures.PCFFlexMeans ===
section
namespace PCF.FirstLaw
open Finset
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
  {x : V} {f : V → Option C} {Q : ℕ} {α a : ℝ} {draw : V → W → Option C}
theorem lost_mean (h : FirstLaw A Q α draw)
    (ha : 0 < α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32) (hs : (N x).card ≤ Q)
    (hf : Sparse N (N x) f Q α) (hd : a^2*(Q:ℝ)^2/4 ≤ deficit N A x) :
    α^3*Q + α^3*Q ≤
      avg (fun ω => score (one (N x) (lost N A (N x) f (A x))) (N x) (proposals draw ω)) := by
  have he := h.score_mean ha.le (by linarith) hs (one (N x) (lost N A (N x) f (A x))) 1
    (one_good (fun _ _ => sdiff_subset.trans sdiff_subset))
  have hQ := h.pos
  have h1 : 0 ≤ 1 - α := by linarith
  have hm : 2*α^2 ≤ a^2/8*(1-α) := by
    calc
      2*α^2 ≤ 4*α*(1-α) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h1
  calc
    _ = 2*α^2*(α*Q) := by ring
    _ ≤ a^2/8*(1-α)*(α*Q) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = a^2*(Q:ℝ)^2/8*((1-α)*(α/Q)^1) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (lost_count ha.le hc hs hf hd)
      (by positivity)).trans he
theorem pair_mean (h : FirstLaw A Q α draw)
    (ha : 0 < α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32) (hs : (N x).card ≤ Q)
    (hf : Sparse N (N x) f Q α) (hd : deficit N A x < a^2*(Q:ℝ)^2/4)
    (hg : 2*a^2*(Q:ℝ)^2 ≤ ((gaps N x).card:ℝ)) :
    α^3*Q + α^3*Q ≤ avg (fun ω =>
      score (two (gaps N x) (outside N A (N x) f)) (N x) (proposals draw ω)) := by
  have he := h.score_mean ha.le (by linarith) hs (two (gaps N x) (outside N A (N x) f)) 2
    (two_good (fun _ => sdiff_subset))
  have hQ := h.pos
  have h1 : 0 ≤ 1 - α := by linarith
  have hm : 2*α ≤ a^2/2*(1-α) := by
    calc
      2*α ≤ 16*α*(1-α) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h1
  calc
    _ = 2*α*(α^2*Q) := by ring
    _ ≤ a^2/2*(1-α)*(α^2*Q) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = a^2*(Q:ℝ)^3/2*((1-α)*(α/Q)^2) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pair_targets ha.le hc hs h.lists hf hd hg)
      (by positivity)).trans he
end
end PCF.FirstLaw
end

-- === Conjectures.PCFFirstSingles ===
section
namespace PCF.FirstLaw
open Finset Real
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  [Fintype W] [Nonempty W] {N : V → Finset V} {S : Finset V}
  {A : V → Finset C} {Q : ℕ} {α : ℝ} {draw : V → W → Option C}
theorem singles_mean (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1/8)
    (hs : S.card ≤ Q) {f : V → Option C} (hf : Sparse N S f Q α) :
    α/4*S.card + α/4*S.card ≤
      avg (fun ω => score (one S (outside N A S f)) S (proposals draw ω)) := by
  have he := h.score_mean ha.le (by linarith) hs (one S (outside N A S f)) 1
    (one_good (fun _ _ => sdiff_subset))
  rw [one_card,pow_one] at he
  have hc : (S.card:ℝ) * (Q - 2*α*Q) ≤ ∑ i ∈ S, ((outside N A S f i).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have hle := outside_card N A S f i
    rw [h.lists] at hle
    exact (sub_le_sub_left (hf i hi) _).trans hle
  have hQ := h.pos
  have h1 : 0 ≤ 1 - α := by linarith
  calc
    _ = (S.card:ℝ)*α*(1/2) := by ring
    _ ≤ (S.card:ℝ)*α*((1-2*α)*(1-α)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg α]
    _ = (S.card:ℝ) * (Q - 2*α*Q) * ((1-α)*(α/Q)) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity)).trans he
theorem singles_tail (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1/8)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (S : Finset V) (hs : S.card ≤ Q) :
    prob (fun ω => ((singles (keep N (proposals draw ω)) S).card:ℝ) < α/4*S.card) ≤
      S.card * exp (-(α^2/16)*Q) + exp (-((α/4)^2/16)*S.card) := by
  apply h.outside_lower ha (by linarith) deg S S.card le_rfl
    (fun g => ((singles (keep N g) S).card:ℝ) < α/4*S.card) (α/4*S.card)
    (by positivity) (by linarith)
  intro f hf
  refine ⟨_,h.singles_mean ha hb hs hf,fun g hg hbad => ?_⟩
  exact (score_singles simple hg (A:=A) (fun _ _ => Subset.rfl)).trans_lt hbad
end
end PCF.FirstLaw
end

-- === Conjectures.PCFFlex ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V C W : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {α a : ℝ} {x : V}
def Reserve (N : V → Finset V) (A : V → Finset C) (f : V → Option C) (Q : ℕ)
    (a α : ℝ) (x : V) : Prop :=
  Flexible N A Q a x → a^2*Q ≤ (Q:ℝ) - (N x).card ∨ α^3*Q ≤ slack (A x) f (N x)
namespace FirstLaw
variable [Fintype V] [Fintype C] [Fintype W] [Nonempty W] {draw : V → W → Option C}
theorem slack_tail (h : FirstLaw A Q α draw)
    (ha : 0 < α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q)
    (cases : a^2*(Q:ℝ)^2/4 ≤ deficit N A x ∨ 2*a^2*(Q:ℝ)^2 ≤ ((gaps N x).card:ℝ)) :
    prob (fun ω => slack (A x) (keep N (proposals draw ω)) (N x) < α^3*Q) ≤
      (N x).card * exp (-(α^2/16)*Q) + exp (-((α^3)^2/16)*Q) := by
  have hα : α ≤ 1 := by linarith
  apply h.outside_lower ha hα deg (N x) Q (deg x)
    (fun g => slack (A x) (keep N g) (N x) < α^3*Q) (α^3*Q)
    (by positivity) (pow_le_one₀ ha.le hα)
  intro f hf
  rcases le_or_gt (a^2*(Q:ℝ)^2/4) (deficit N A x) with hd|hd
  · refine ⟨_,h.lost_mean ha hb hc (deg x) hf hd,fun g hg hbad => ?_⟩
    exact (score_lost simple hg (A x) A).trans_lt hbad
  · have hgaps := cases.resolve_left (not_le.mpr hd)
    refine ⟨_,h.pair_mean ha hb hc (deg x) hf hd hgaps,fun g hg hbad => ?_⟩
    exact (score_two simple hg A).trans_lt hbad
theorem reserve_tail (h : FirstLaw A Q α draw)
    (ha : 0 < α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (x : V) :
    prob (fun ω => ¬ Reserve N A (keep N (proposals draw ω)) Q a α x) ≤
      Q * exp (-(α^2/16)*Q) + exp (-((α^3)^2/16)*Q) := by
  by_cases hc' : a^2*(Q:ℝ)^2/4 ≤ deficit N A x ∨ 2*a^2*(Q:ℝ)^2 ≤ ((gaps N x).card:ℝ)
  · refine (prob_mono ?_).trans ((h.slack_tail ha hb hc simple deg hc').trans ?_)
    · exact fun ω bad => lt_of_not_ge fun hslack => bad fun _ => Or.inr hslack
    · have hs : ((N x).card:ℝ) ≤ Q := by exact_mod_cast (deg x)
      gcongr
  · have ok (ω : V → W) : Reserve N A (keep N (proposals draw ω)) Q a α x := by
      intro flex
      left
      by_contra! hn
      exact flex ⟨hn,lt_of_not_ge fun e => hc' (Or.inl e),lt_of_not_ge fun e => hc' (Or.inr e)⟩
    simp only [prob,ok,not_true_eq_false,ite_false,avg_const]
    positivity
end FirstLaw
end
end PCF
end

-- === Conjectures.PCFSpare ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {R Q : ℕ} {f : V → Option C} {σ : V → Fin R} {N : V → Finset V}
  {A : V → Finset C} {x : V} {δ : ℝ}
theorem used_stage (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (ω : Tape V C) (i : ℕ) (x : V) :
    (used (A x) (stage N A f σ ω i) (N x)).card ≤
      (used (A x) f (N x)).card + (past f σ i (N x)).card := by
  let g := stage N A f σ ω i
  have sub : used (A x) g (N x) ⊆ used (A x) f (N x) ∪ used (A x) g (past f σ i (N x)) := by
    intro c hc
    obtain ⟨ha,y,hy,he⟩ := mem_filter.mp hc
    by_cases hs : y ∈ past f σ i univ
    · have hy' : y ∈ past f σ i (N x) := mem_filter.mpr ⟨hy,(mem_filter.mp hs).2⟩
      exact mem_union_right _ (mem_filter.mpr ⟨ha,y,hy',he⟩)
    · have eq : g y = f y := stage_eq hs
      exact mem_union_left _ (mem_filter.mpr ⟨ha,y,hy,eq.symm.trans he⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact (used_card_le _ _ _).trans (card_le_card (filter_subset _ _))
theorem spare_stage (size : (A x).card = Q) (f : V → Option C)
    (σ : V → Fin R) (ω : Tape V C) (i : ℕ) :
    (Q:ℝ) - (proposers f (N x)).card + slack (A x) f (N x) - (past f σ i (N x)).card ≤
      (spare N A (stage N A f σ ω i) x).card := by
  let g := stage N A f σ ω i
  have sub : used (A x) g (N x) ⊆ A x := filter_subset _ _
  have he : ((used (A x) g (N x)).card:ℝ) ≤
      (used (A x) f (N x)).card + ((past f σ i (N x)).card:ℝ) :=
    by exact_mod_cast used_stage N A f σ ω i x
  change _ ≤ (((A x \ used (A x) g (N x)).card:ℝ))
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),size]
  unfold slack
  linarith only [he]
theorem spare_schedule [NeZero R] (size : (A x).card = Q)
    (h : Scheduled f σ (N x) Q δ) (ω : Tape V C) (i : ℕ) (hi : i ≤ R) :
    let t := 1 - (i:ℝ)/R
    t*(Q - ((proposers f (N x)).card:ℝ)) + (1-t)*(Q - ((N x).card:ℝ)) +
      slack (A x) f (N x) - δ*Q ≤ (spare N A (stage N A f σ ω i) x).card := by
  have he : ((holes f (N x)).card:ℝ) + (proposers f (N x)).card = (N x).card :=
    by exact_mod_cast holes_proposers f (N x)
  dsimp only
  linarith only [spare_stage (N:=N) size f σ ω i,(abs_le.mp (h.past i hi)).2,
    congrArg (fun z => (i:ℝ)/R*z) he]
end
end PCF
end

-- === Conjectures.PCFAvailability ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {R Q : ℕ} {f : V → Option C} {σ : V → Fin R} {N : V → Finset V}
  {A : V → Finset C} {x : V} {a α ε : ℝ}
structure Initial (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (Q : ℕ) (a α ε : ℝ) (x : V) : Prop where
  count : ((proposers f (N x)).card:ℝ) ≤ 2*α*Q
  reserve : Reserve N A f Q a α x
  schedule : Scheduled f σ (N x) Q (ε^2)
variable [Fintype V] [Fintype C] [NeZero R]
theorem Initial.credit (h : Initial N A f σ Q a α ε x)
    (size : (A x).card = Q) (he : 0 < ε) (hea : ε ≤ α)
    (ω : Tape V C) (i : ℕ) (hi : i ≤ R) (ht : ε ≤ 1 - (i:ℝ)/R) :
    let t := 1 - (i:ℝ)/R
    (1-3*α)*t*Q + ((1-t)*(Q - ((N x).card:ℝ)) + slack (A x) f (N x)) ≤
      (spare N A (stage N A f σ ω i) x).card := by
  have hα : 0 < α := he.trans_le hea
  have ht' : 0 < 1 - (i:ℝ)/R := he.trans_le ht
  have h' := spare_schedule (N:=N) size h.schedule ω i hi
  dsimp only at h' ⊢
  have hl : ε^2 ≤ α*(1 - (i:ℝ)/R) := by rw [sq]; gcongr
  linarith only [h',mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) Q),
    mul_le_mul_of_nonneg_left h.count ht'.le]
theorem Initial.lower (h : Initial N A f σ Q a α ε x)
    (size : (A x).card = Q) (deg : (N x).card ≤ Q) (he : 0 < ε) (hea : ε ≤ α)
    (ω : Tape V C) (i : ℕ) (hi : i ≤ R) (ht : ε ≤ 1 - (i:ℝ)/R) :
    (1-3*α)*(1 - (i:ℝ)/R)*Q ≤ (spare N A (stage N A f σ ω i) x).card := by
  have hd : (0:ℝ) ≤ Q - ((N x).card:ℝ) := sub_nonneg.mpr (by exact_mod_cast deg)
  have hp : 0 ≤ (1:ℝ) - (1 - (i:ℝ)/R) := by rw [sub_sub_cancel]; positivity
  exact (le_add_of_nonneg_right (add_nonneg (mul_nonneg hp hd)
    (slack_nonneg _ _ _))).trans (h.credit size he hea ω i hi ht)
theorem Initial.flexible (h : Initial N A f σ Q a α ε x)
    (size : (A x).card = Q) (deg : (N x).card ≤ Q) (he : 0 < ε) (hea : ε ≤ α)
    (ha : α ≤ 1/8) (hb : α ≤ a^2/32) (flex : Flexible N A Q a x)
    (ω : Tape V C) (i : ℕ) (hi : i ≤ R) (ht : ε ≤ 1 - (i:ℝ)/R)
    (hl : 1 - (i:ℝ)/R ≤ 1/2) :
    α^3*Q ≤ (spare N A (stage N A f σ ω i) x).card := by
  have hα := he.trans_le hea
  have hd : (0:ℝ) ≤ Q - ((N x).card:ℝ) := sub_nonneg.mpr (by exact_mod_cast deg)
  have ht' := he.trans_le ht
  have hp : 0 ≤ (1:ℝ) - (1 - (i:ℝ)/R) := by linarith
  have hpos : 0 ≤ (1-3*α)*(1 - (i:ℝ)/R)*Q := by
    have : 0 ≤ 1 - 3*α := by linarith
    positivity
  refine le_trans ?_ (h.credit size he hea ω i hi ht)
  refine le_trans ?_ (le_add_of_nonneg_left hpos)
  rcases h.reserve flex with d|s
  · have hsmall : α^3 ≤ a^2/2 := by
      calc
        _ ≤ α^1 := pow_le_pow_of_le_one hα.le (by linarith) (by decide)
        _ ≤ _ := by rw [pow_one]; linarith
    have d' : α^3*Q ≤ 1/2*((Q:ℝ) - (N x).card) := by
      linarith only [d,mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) Q)]
    exact (d'.trans (mul_le_mul_of_nonneg_right (by linarith) hd)).trans
      (le_add_of_nonneg_right (slack_nonneg _ _ _))
  · exact s.trans (le_add_of_nonneg_left (mul_nonneg hp hd))
end
end PCF
end

-- === Conjectures.PCFFlexTrial ===
section
namespace PCF
open Finset Real
noncomputable section
def initialCost (Q R : ℕ) (α ε : ℝ) :=
  (Q+1:ℝ)*exp (-(α^2/16)*Q) + exp (-((α^3)^2/16)*Q) +
    2*R*exp (-((ε^2/(2*R))^2/16)*Q)
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
  {R Q : ℕ} {α a ε : ℝ} {draw : V → W → Option C}
theorem FirstLaw.initial_tail [NeZero R] (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (x : V) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ Initial N A (keep N (proposals draw z.1)) z.2 Q a α ε x) ≤ initialCost Q R α ε := by
  let B (u : V → W) := 2*α*Q < ((proposers (proposals draw u) (N x)).card:ℝ) ∨
    ¬ Reserve N A (keep N (proposals draw u)) Q a α x
  have ha := he.trans_le hea
  have hB : prob B ≤ (Q+1:ℝ)*exp (-(α^2/16)*Q) + exp (-((α^3)^2/16)*Q) := by
    unfold B
    exact (prob_or _ _).trans ((add_le_add
      (h.proposer_tail ha (by linarith) (N x) Q (deg x))
      (h.reserve_tail ha hb hc simple deg x)).trans (le_of_eq (by ring)))
  refine le_trans (prob_condition _ B (b:=2*R*exp (-((ε^2/(2*R))^2/16)*Q))
    (by positivity) ?_) (add_le_add_left hB _)
  intro u hu
  obtain ⟨count,hr⟩ := not_or.mp hu
  have hs : (N x).card ≤ 2*Q := by have := deg x; omega
  refine (prob_mono ?_).trans
    (scheduled_tail (keep N (proposals draw u)) (N x) Q hs (by positivity : 0 < ε^2)
      (pow_le_one₀ he.le (by linarith)))
  intro σ bad hs
  exact bad ⟨le_trans (Nat.cast_le.mpr (card_le_card (proposers_keep _ _ _)))
    (le_of_not_gt count),not_not.mp hr,hs⟩
theorem Initial.usable [NeZero R] {f : V → Option C} {σ : V → Fin R} {x : V}
    (h : Initial N A f σ Q a α ε x)
    (size : (A x).card = Q) (deg : (N x).card ≤ Q) (he : 0 < ε) (hea : ε ≤ α)
    (ha : α ≤ 1/8) (ω : Tape V C) (i : ℕ) (hi : i ≤ R) (ht : ε ≤ 1 - (i:ℝ)/R) :
    ε/2*Q ≤ (spare N A (stage N A f σ ω i) x).card := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg (α:=ℝ) Q))
    (h.lower size deg he hea ω i hi ht)
  calc
    _ = 1/2*ε := by ring
    _ ≤ _ := mul_le_mul (by linarith) ht he.le (by linarith)
end
end PCF
end

-- === Conjectures.PCFBlockDefs ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
def core (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ) (x : V) : Finset V := by
  classical
  exact (N x).filter fun y =>
    (1-2*a)*Q ≤ ((N y ∩ N x).card:ℝ) ∧ ((A y \ A x).card:ℝ) ≤ a*Q
structure BlockAt (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ)
    (x : V) (S : Finset V) : Prop where
  size : (S.card:ℝ) ≤ (1+7*a)*Q
  lists : ∀ z ∈ S, ((A z \ A x).card:ℝ) ≤ 2*a*Q
  inside : ∀ z ∈ S, (1-8*a)*Q ≤ ((N z ∩ S).card:ℝ)
  outside : ∀ z ∈ S, ((N z \ S).card:ℝ) ≤ 8*a*Q
  missing : ∀ z ∈ S, ((S \ N z).card:ℝ) ≤ 15*a*Q
structure Blocks (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ)
    (I : Finset V) (B : V → Finset V) : Prop where
  block : ∀ x ∈ I, BlockAt N A Q a x (B x)
  disjoint : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (B x) (B y)
  cover : ∀ z, Rigid N A Q a z → ∃ x ∈ I, z ∈ B x
variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}
theorem mem_core : y ∈ core N A Q a x ↔ y ∈ N x ∧
    (1-2*a)*Q ≤ ((N y ∩ N x).card:ℝ) ∧ ((A y \ A x).card:ℝ) ≤ a*Q := by
  classical
  simp only [core,mem_filter]
theorem core_subset : core N A Q a x ⊆ N x := fun _ h => (mem_core.mp h).1
theorem sdiff_size (S T : Finset V) :
    ((S \ T).card:ℝ) + (S ∩ T).card = S.card := by
  exact_mod_cast (show (S \ T).card + (S ∩ T).card = S.card by
    rw [card_sdiff, inter_comm T S]
    exact Nat.sub_add_cancel (card_le_card inter_subset_left))
theorem meet_size (X Y Z : Finset V) :
    ((X ∩ Y).card:ℝ) + (Y ∩ Z).card ≤ (X ∩ Z).card + (Y.card:ℝ) := by
  have hu : (X ∩ Y) ∪ (Y ∩ Z) ⊆ Y := union_subset inter_subset_right inter_subset_left
  have hi : (X ∩ Y) ∩ (Y ∩ Z) ⊆ X ∩ Z := by
    intro z hz
    simp only [mem_inter] at hz ⊢
    exact ⟨hz.1.1,hz.2.2⟩
  have eq := card_inter_add_card_union (X ∩ Y) (Y ∩ Z)
  exact_mod_cast eq.symm.le.trans (Nat.add_le_add (card_le_card hi) (card_le_card hu))
end
end PCF
end

-- === Conjectures.PCFFine ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C] {R : ℕ}
structure Fine (N : V → Finset V) (A : V → Finset C) (I : Finset V) (B : V → Finset V)
    (f : V → Option C) (σ : V → Fin R) (Q : ℕ) (a α ε : ℝ) (T : Finset V) : Prop where
  test : Scheduled f σ T T.card (ε^2)
  inside : ∀ x ∈ T, Initial N A f σ Q a α ε x
  outside : Scheduled f σ (T \ I.biUnion B) T.card (ε^2)
  covered : Scheduled f σ (T ∩ I.biUnion B) T.card (ε^2)
  first : ((proposers f T).card:ℝ) ≤ 2*α*T.card
  singles : α/4*T.card ≤ ((PCF.singles f T).card:ℝ)
  group : ∀ j ∈ I, (T ∩ B j).Nonempty → Scheduled f σ (B j) Q (ε^2) ∧
    ((proposers f (B j)).card:ℝ) ≤ 4*α*Q ∧ ∀ x ∈ B j, Initial N A f σ Q a α ε x
namespace Fine
def selected (I : Finset V) (B : V → Finset V) (T : Finset V) :=
  I.filter fun j => (T ∩ B j).Nonempty
theorem selected_card {N : V → Finset V} {A : V → Finset C} {I : Finset V}
    {B : V → Finset V} {Q : ℕ} {a : ℝ} (h : Blocks N A Q a I B) (T : Finset V) :
    (selected I B T).card ≤ T.card := by
  classical
  let J := selected I B T
  by_cases hJ : J.Nonempty
  case neg => exact le_trans (le_of_eq (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hJ))) (Nat.zero_le _)
  have : Nonempty V := ⟨hJ.choose⟩
  have witness : ∀ i ∈ J, ∃ x, x ∈ T ∧ x ∈ B i := by
    intro i hi
    obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
    exact ⟨x,mem_inter.mp hx⟩
  choose! x hx using witness
  refine card_le_card_of_injOn x (fun i hi => (hx i hi).1) ?_
  intro i hi j hj e
  by_contra ne
  exact disjoint_left.mp (h.disjoint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne)
    (hx i hi).2 (e.symm ▸ (hx j hj).2)
end Fine
end
end PCF
end

-- === Conjectures.PCFSurviveTime ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {R q m r J Q i j : ℕ} {a α ε : ℝ}
def remain (R i : ℕ) := 1 - (i:ℝ)/R
theorem remain_anti (R : ℕ) : Antitone (remain R) := by
  intro i j h
  exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
    (Nat.cast_nonneg _)) _
theorem remain_step (R i : ℕ) : remain R (i+1) = remain R i - 1/R := by
  unfold remain
  push_cast
  rw [add_div]
  ring
namespace Scale
theorem alpha_pos (z : Scale a α ε R q m r J) : 0 < α := z.pos.trans_le z.small
theorem alpha_max (z : Scale a α ε R q m r J) : α ≤ 1/100000 := by
  nlinarith [z.alpha,z.apos,z.asmall]
theorem remain_ge (z : Scale a α ε R q m r J) (h : i ≤ r) : ε ≤ remain R i :=
  z.r_time.symm.le.trans (remain_anti R h)
theorem slice_step (z : Scale a α ε R q m r J) (h : i ≤ r) :
    1 / R / remain R i ≤ α := by
  have p := z.pos
  have le := z.remain_ge h
  have m : ε ≤ 1 := z.small.trans (z.alpha_max.trans (by norm_num))
  rw [div_le_iff₀ (p.trans_le le)]
  calc
    _ ≤ ε^4 := z.mesh
    _ ≤ ε^2 := pow_le_pow_of_le_one p.le m (by norm_num)
    _ ≤ _ := by rw [sq]; exact mul_le_mul z.small le p.le z.alpha_pos.le
end Scale
end
end PCF
end

-- === Conjectures.PCFSurviveLog ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {R q m r J Q i j : ℕ} {a α ε : ℝ}
theorem log_step {b c u v x : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (h : v/u = 1-x) (margin : c*(1+b*x) ≤ b) :
    exp (b*(log v - log u)) ≤ 1-c*x := by
  have hi : log v - log u ≤ -x := by
    rw [← log_div hv.ne' hu.ne']
    have e := log_le_sub_one_of_pos (div_pos hv hu)
    linarith
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hb)).trans ?_
  rw [mul_neg,exp_neg,inv_eq_one_div]
  have p : 0 < 1 + b*x := by positivity
  refine (one_div_le_one_div_of_le p (by linarith [add_one_le_exp (b*x)])).trans ?_
  rw [div_le_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_right margin hx]
theorem Scale.log_step_estimate (z : Scale a α ε R q m r J) (hi : i < r)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (margin : c*(1+b*α) ≤ b) :
    exp (b*(log (remain R (i+1)) - log (remain R i))) ≤
      1-c*(1/R/remain R i) := by
  have u := z.pos.trans_le (z.remain_ge hi.le)
  apply log_step u (z.pos.trans_le (z.remain_ge hi)) hb (by positivity) _
  · exact (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (z.slice_step hi.le) hb) _) hc).trans margin
  rw [remain_step,sub_div,div_self u.ne']
end
end PCF
end

-- === Conjectures.PCFSurviveIter ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
def factor (R i j : ℕ) (b : ℝ) := exp (b*(log (remain R j)-log (remain R i)))
theorem factor_chain (R l i j : ℕ) (b : ℝ) :
    factor R l j b = factor R i j b * factor R l i b := by
  unfold factor
  rw [← exp_add]
  congr 1
  ring
theorem factor_le (z : Scale a α ε R q m r J) {b : ℝ} (hb : 0 ≤ b)
    (h : i ≤ j) (h' : j ≤ r) : factor R i j b ≤ 1 := by
  have u := z.pos.trans_le (z.remain_ge h')
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonneg_of_nonpos hb
    (sub_nonpos.mpr (log_le_log u (remain_anti R h)))
def countAt (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (T : Finset V) (ω : Tape V C) (i : ℕ) : ℝ :=
  (singles (stage N A f σ ω i) T).card
theorem iterate_steps (z : Scale a α ε R q m r J) {b δ : ℝ} (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (ok : ∀ l < r, stepOK N A f σ T δ l ω) (hi : i ≤ j) (hj : j ≤ r)
    (rate : ∀ l, i ≤ l → l < j → factor R l (l+1) b ≤
      1 - cost N A (stage N A f σ ω l) (slot f σ l T)) :
    factor R i j b * countAt N A f σ T ω i ≤
      countAt N A f σ T ω j + j*δ*T.card := by
  induction j, hi using Nat.le_induction with
  | base => simp [factor,mul_nonneg,hd]
  | succ j h ih =>
    have h' := ih (Nat.le_of_succ_le hj) (fun l m k => rate l m (Nat.lt_succ_of_lt k))
    have step : (1-cost N A (stage N A f σ ω j) (slot f σ j T)) *
        countAt N A f σ T ω j ≤ countAt N A f σ T ω (j+1) + δ*T.card := ok j hj
    rw [factor_chain R i j, mul_assoc]
    have nn : 0 ≤ factor R j (j+1) b := (exp_pos _).le
    refine (mul_le_mul_of_nonneg_left h' nn).trans ?_
    rw [mul_add]
    have a := (mul_le_mul_of_nonneg_right (rate j h (Nat.lt_succ_self _))
      (show 0 ≤ countAt N A f σ T ω j by unfold countAt; positivity)).trans step
    have d := mul_le_of_le_one_left (show 0 ≤ j*δ*T.card by positivity)
      (factor_le z hb (Nat.le_succ j) hj)
    push_cast
    linarith only [a,d]
end
end PCF
end

-- === Conjectures.PCFSurviveCount ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
omit [Fintype V] [Fintype C] [DecidableEq V] in
theorem cost_bound {D b t : ℝ} (hq : 0 < Q) (hb : 0 < b) (ht : 0 < t)
    (size : (U.card:ℝ) ≤ D*Q/R)
    (room : ∀ x ∈ U, b*t*Q ≤ ((spare N A g x).card:ℝ)) :
    cost N A g U ≤ D/b*(1/R/t) := by
  have q' : (0:ℝ) < Q := by exact_mod_cast hq
  have l : 0 < b*t*Q := by positivity
  unfold cost
  refine (sum_le_sum (g:=fun _ => (b*t*Q)⁻¹)
    (fun x h => by simpa only [one_div] using one_div_le_one_div_of_le l (room x h))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  field_simp
omit [Fintype V] [Fintype C] in
theorem cost_split (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (f : V → Option C) (σ : V → Fin R) (i : ℕ) (T D : Finset V) :
    cost N A g (slot f σ i T) = cost N A g (slot f σ i (T ∩ D)) +
      cost N A g (slot f σ i (T \ D)) := by
  have sub : slot f σ i (T ∩ D) ⊆ slot f σ i T :=
    filter_subset_filter _ inter_subset_left
  have e : slot f σ i (T \ D) = slot f σ i T \ slot f σ i (T ∩ D) := by
    ext x
    simp only [slot,mem_filter,mem_inter,mem_sdiff]
    tauto
  rw [e]
  unfold cost
  rw [add_comm, sum_sdiff sub]
theorem Scale.eps_sq (z : Scale a α ε R q m r J) : ε^2 ≤ α := by
  have h := z.small.trans (z.alpha_max.trans (by norm_num : (1:ℝ)/100000 ≤ 1))
  nlinarith [z.pos,z.small]
end
end PCF
end

-- === Conjectures.PCFSurviveRate ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
variable [NeZero R]
omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [NeZero R] in
theorem Scheduled.slot_ratio {S : Finset V} {d : ℝ}
    (h : Scheduled f σ S T.card (ε^2)) (hi : i < R)
    (hd : (S.card:ℝ) ≤ d*T.card) (dp : 0 ≤ d) (hs : T.card ≤ Q) :
    ((slot f σ i S).card:ℝ) ≤ (d + ε^2)*Q/R := by
  refine (h.slot_bound i hi).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ d*T.card + ε^2*T.card := add_le_add_left hd _
    _ = (d+ε^2)*T.card := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by positivity)
theorem common_cost (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C) (hi : i < r) :
    cost N A (stage N A f σ ω i) (slot f σ i T) ≤
      (1+6*α)*(1/R/remain R i) := by
  have hR := hi.trans_le z.rR
  have ht := z.pos.trans_le (z.remain_ge hi.le)
  have b : 0 < 1-3*α := by linarith [z.alpha_max]
  have size := h.test.slot_ratio hR (d:=1) (by simp) (by norm_num) hs
  refine (cost_bound hq b ht size ?_).trans ?_
  · intro x hx
    exact (h.inside x (mem_filter.mp hx).1).lower (lists x) (degree x) z.pos z.small
      ω i hR.le (z.remain_ge hi.le)
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ b).mpr ?_) (by positivity)
  nlinarith [z.eps_sq,mul_le_mul_of_nonneg_left z.alpha_max z.alpha_pos.le]
end
end PCF
end

-- === Conjectures.PCFSurviveLarge ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
variable [NeZero R]
theorem cheap_cost (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C) (hi : i < r)
    (hm : m ≤ i) (blocks : Blocks N A Q a I B)
    (few : 100*((T ∩ I.biUnion B).card:ℝ) ≤ 99*(T.card:ℝ)) :
    cost N A (stage N A f σ ω i) (slot f σ i T) ≤
      (996/1000)*(1/R/remain R i) := by
  have hR := hi.trans_le z.rR
  have ht := z.pos.trans_le (z.remain_ge hi.le)
  have h' : remain R i ≤ α^3/1000 := (remain_anti R hm).trans_eq z.m_time
  have half : remain R i ≤ 1/2 := by
    have l := pow_le_pow_left₀ z.alpha_pos.le z.alpha_max 3
    linarith only [l,h']
  have b : 0 < 1-3*α := by linarith [z.alpha_max]
  have size := h.covered.slot_ratio hR (d:=99/100) (by linarith) (by norm_num) hs
  have out := h.outside.slot_ratio hR (d:=1)
    (by rw [one_mul]; exact_mod_cast card_le_card sdiff_subset) (by norm_num) hs
  rw [cost_split _ _ _ _ _ _ _ (I.biUnion B)]
  refine (add_le_add (cost_bound hq b ht size ?_)
    (cost_bound hq (b:=1000) (by norm_num) ht out ?_)).trans ?_
  · intro x hx
    have hx' := (mem_inter.mp (mem_filter.mp hx).1).1
    exact (h.inside x hx').lower (lists x) (degree x) z.pos z.small
      ω i hR.le (z.remain_ge hi.le)
  · intro x hx
    obtain ⟨tx,n⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    have flex : Flexible N A Q a x := fun y => n (mem_biUnion.mpr (blocks.cover x y))
    refine (mul_le_mul_of_nonneg_right (by linarith : 1000*remain R i ≤ α^3)
      (Nat.cast_nonneg (α:=ℝ) Q)).trans ?_
    exact (h.inside x tx).flexible (lists x) (degree x) z.pos z.small
      (by linarith [z.alpha_max]) z.alpha flex ω i hR.le (z.remain_ge hi.le) half
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e : (99/100+ε^2)/(1-3*α) ≤ 993/1000 :=
    (div_le_iff₀ b).mpr (by linarith [z.eps_sq,z.alpha_max])
  linarith only [e,z.eps_sq,z.alpha_max]
end
end PCF
end

-- === Conjectures.PCFSurviveFlow ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
variable [NeZero R]
theorem Fine.initial_flow (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C) (hi : i < r) :
    factor R i (i+1) (1+10*α) ≤
      1 - cost N A (stage N A f σ ω i) (slot f σ i T) := by
  have p := z.alpha_pos
  have t := z.log_step_estimate hi (b:=1+10*α) (c:=1+6*α) (by positivity)
    (by positivity) (by
      have a' : 1+10*α ≤ 3/2 := by linarith [z.alpha_max]
      have l := mul_le_mul_of_nonneg_right a' p.le
      have hh := mul_le_mul_of_nonneg_left (add_le_add_right l 1) (by positivity : 0 ≤ 1+6*α)
      nlinarith [mul_le_mul_of_nonneg_left z.alpha_max p.le])
  exact t.trans (sub_le_sub_left (common_cost z h degree lists hq hs ω hi) _)
theorem Fine.flex_flow (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C) (hi : i < r)
    (hm : m ≤ i) (blocks : Blocks N A Q a I B)
    (few : 100*((T ∩ I.biUnion B).card:ℝ) ≤ 99*(T.card:ℝ)) :
    factor R i (i+1) (998/1000) ≤
      1 - cost N A (stage N A f σ ω i) (slot f σ i T) := by
  have t := z.log_step_estimate hi (b:=998/1000) (c:=996/1000) (by norm_num)
    (by norm_num) (by linarith [z.alpha_max])
  exact t.trans (sub_le_sub_left (cheap_cost z h degree lists hq hs ω hi hm blocks few) _)
end
end PCF
end

-- === Conjectures.PCFSurviveBoth ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
variable [NeZero R]
omit [NeZero R] in
theorem Scale.total_error (z : Scale a α ε R q m r J) (hi : i ≤ r) :
    i * (ε/(R:ℝ)) ≤ ε := by
  have p : (0:ℝ) < R := by exact_mod_cast z.rpos
  rw [← mul_div_assoc,div_le_iff₀ p,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hi.trans z.rR)) z.pos.le
theorem survive_block (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C)
    (ok : ∀ l < r, stepOK N A f σ T (ε/R) l ω)
    (good : (T.card:ℝ)/20 ≤ countAt N A f σ T ω q) :
    25*ε*T.card ≤ countAt N A f σ T ω r := by
  have ep := z.pos
  have p := z.alpha_pos
  have h' := iterate_steps z (b:=1+10*α) (by positivity) (by positivity) ok z.qr le_rfl
    (fun _ _ hi => h.initial_flow z degree lists hq hs ω hi)
  have gain : 30*ε ≤ factor R q r (1+10*α) * (1/20) := by
    unfold factor remain
    rw [z.r_time,z.q_time]
    exact z.blocks_end
  have start := mul_le_mul_of_nonneg_left good
    (show 0 ≤ factor R q r (1+10*α) from (exp_pos _).le)
  have t := Nat.cast_nonneg (α:=ℝ) T.card
  linarith only [h',start,mul_le_mul_of_nonneg_right gain t,
    mul_le_mul_of_nonneg_right (z.total_error le_rfl) t,mul_nonneg ep.le t]
theorem survive_flex (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C)
    (ok : ∀ l < r, stepOK N A f σ T (ε/R) l ω)
    (blocks : Blocks N A Q a I B)
    (few : 100*((T ∩ I.biUnion B).card:ℝ) ≤ 99*(T.card:ℝ)) :
    25*ε*T.card ≤ countAt N A f σ T ω r := by
  have ep := z.pos
  have p := z.alpha_pos
  have e := iterate_steps z (b:=1+10*α) (by positivity) (by positivity) ok
    (Nat.zero_le _) z.mr (fun _ _ hi => h.initial_flow z degree lists hq hs ω (hi.trans_le z.mr))
  have d := iterate_steps z (b:=998/1000) (by norm_num) (by positivity) ok z.mr le_rfl
    (fun _ hm hi => h.flex_flow z degree lists hq hs ω hi hm blocks few)
  let A₀ := factor R 0 m (1+10*α)
  let A₁ := factor R m r (998/1000)
  have gain : 30*ε ≤ A₁*(A₀*(α/4)) := by
    simp only [A₀,A₁,factor,remain,z.r_time,z.m_time,Nat.cast_zero,zero_div,sub_zero]
    exact z.flex_end
  have start := (mul_le_mul_of_nonneg_left
    (show α/4*T.card ≤ countAt N A f σ T ω 0 from h.singles)
    (show 0 ≤ A₀ from (exp_pos _).le)).trans e
  have a' := mul_le_mul_of_nonneg_left start (show 0 ≤ A₁ from (exp_pos _).le)
  have t := Nat.cast_nonneg (α:=ℝ) T.card
  have loss := (mul_le_of_le_one_left (show 0 ≤ m*(ε/(R:ℝ)) by positivity)
    (show A₁ ≤ 1 from factor_le z (by norm_num) z.mr le_rfl)).trans (z.total_error z.mr)
  rw [mul_add] at a'
  dsimp only [A₀,A₁] at a' gain loss
  linarith only [d,a',mul_le_mul_of_nonneg_right loss t,mul_le_mul_of_nonneg_right gain t,
    mul_le_mul_of_nonneg_right (z.total_error le_rfl) t,mul_nonneg ep.le t]
end
end PCF
end

-- === Conjectures.PCFStepTail ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
def failsStep (N : V → Finset V) (A : V → Finset C) (f : V → Option C) (σ : V → Fin R)
    (T : Finset V) (ε : ℝ) (r : ℕ) (ω : Tape V C) :=
  ∃ i < r, ¬ stepOK N A f σ T (ε/R) i ω
theorem failsStep_tail (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (T : Finset V) (z : Scale a α ε R q m r J) :
    prob (failsStep N A f σ T ε r) ≤ R*exp (-((ε/(100*R))^2/16)*T.card) := by
  have p := z.pos
  have hr : (1:ℝ) ≤ R := by exact_mod_cast z.rpos
  have r' : (0:ℝ) < R := by linarith
  have le : ε/R ≤ 1 := div_le_one_of_le₀ (by linarith [z.small,z.alpha_max]) r'.le
  let E (i : ℕ) (ω : Tape V C) := ¬ stepOK N A f σ T (ε/R) i ω
  have h (ω : Tape V C) (b : failsStep N A f σ T ε r ω) :
      ∃ i ∈ range r, E i ω := by
    obtain ⟨i,h,e⟩ := b
    exact ⟨i,mem_range.mpr h,e⟩
  refine ((prob_mono h).trans (prob_exists _ E)).trans
    ((sum_le_sum (fun i _ => step_tail N A f σ T (by positivity) le i)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  refine mul_le_mul (Nat.cast_le.mpr z.rR) (exp_le_exp.mpr ?_)
    (exp_pos _).le (Nat.cast_nonneg _)
  have e : ε/(100*R) ≤ ε/R :=
    div_le_div_of_nonneg_left p.le r' (by linarith)
  exact mul_le_mul_of_nonneg_right (neg_le_neg
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2) (by norm_num)))
      (Nat.cast_nonneg _)
end
end PCF
end

-- === Conjectures.PCFFineCost ===
section
namespace PCF.Fine
open Finset Real
noncomputable section
def rate (α ε : ℝ) (R : ℕ) :=
  min (α^2/16) (min ((α/4)^2/16) (min ((α^3)^2/16) ((ε^2/(2*R))^2/16)))
def price (α ε : ℝ) (R Q s : ℕ) :=
  (4+2*(R:ℝ))*Q*exp (-(rate α ε R)*s)
variable {α ε : ℝ} {R Q s n : ℕ}
theorem rate_pos [NeZero R] (ha : 0 < α) (he : 0 < ε) :
    0 < rate α ε R := by
  have hr := NeZero.pos R
  unfold rate
  positivity
theorem price_nonneg : 0 ≤ price α ε R Q s := by unfold price; positivity
private theorem cheaper (hs : s ≤ n) {c : ℝ} (hc : rate α ε R ≤ c) :
    exp (-c*n) ≤ exp (-(rate α ε R)*s) := by
  have h : 0 ≤ rate α ε R := by unfold rate; positivity
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul hc (Nat.cast_le.mpr hs) (by positivity) (h.trans hc)
private theorem scale_bound (hq : 1 ≤ Q) :
    Q + 2 + 2*(R:ℝ) ≤ (4+2*(R:ℝ))*Q := by
  have h : (1:ℝ) ≤ Q := by exact_mod_cast hq
  linarith only [h,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) R)]
theorem price_attempt (hq : 1 ≤ Q) (hs : s ≤ n) :
    exp (-(α^2/16)*n) ≤ price α ε R Q s := by
  have he := cheaper (ε:=ε) (α:=α) (R:=R) hs (min_le_left _ _)
  unfold price
  refine he.trans (le_mul_of_one_le_left (exp_pos _).le ?_)
  exact le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) Q,Nat.cast_nonneg (α:=ℝ) R])
    (scale_bound hq)
theorem price_singles (hq : 1 ≤ Q) (hs : s ≤ Q) :
    s * exp (-(α^2/16)*Q) + exp (-((α/4)^2/16)*s) ≤ price α ε R Q s := by
  let b := exp (-(rate α ε R)*s)
  have he : exp (-(α^2/16)*Q) ≤ b := cheaper hs (min_le_left _ _)
  have he' : exp (-((α/4)^2/16)*s) ≤ b :=
    cheaper le_rfl ((min_le_right _ _).trans (min_le_left _ _))
  have hh : (s:ℝ) + 1 ≤ (4+2*(R:ℝ))*Q := by
    refine le_trans ?_ (scale_bound hq)
    linarith only [show (s:ℝ) ≤ Q by exact_mod_cast hs,Nat.cast_nonneg (α:=ℝ) R]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) he').trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le
theorem price_schedule (hq : 1 ≤ Q) (hs : s ≤ n) :
    2*R*exp (-((ε^2/(2*R))^2/16)*n) ≤ price α ε R Q s := by
  have he : rate α ε R ≤ (ε^2/(2*R))^2/16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  unfold price
  exact mul_le_mul (le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) Q]) (scale_bound hq))
    (cheaper hs he) (by positivity) (by positivity)
theorem price_initial (hq : 1 ≤ Q) (hs : s ≤ Q) :
    initialCost Q R α ε ≤ price α ε R Q s := by
  let b := exp (-(rate α ε R)*s)
  have he : exp (-(α^2/16)*Q) ≤ b := cheaper hs (min_le_left _ _)
  have he' : exp (-((α^3)^2/16)*Q) ≤ b :=
    cheaper hs ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he'' : exp (-((ε^2/(2*R))^2/16)*Q) ≤ b :=
    cheaper hs ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  unfold initialCost price
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) he')
    (mul_le_mul_of_nonneg_left he'' (by positivity))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (scale_bound hq) (exp_pos _).le)
  unfold b
  ring
end
end PCF.Fine
end

-- === Conjectures.PCFFineSchedule ===
section
namespace PCF.Fine
open Finset Real
noncomputable section
section
variable {Ω ι : Type} [Fintype Ω]
theorem fail_and {P E : Ω → Prop} {a b : ℝ} (ha : prob (fun ω => ¬ P ω) ≤ a)
    (hb : prob (fun ω => ¬ E ω) ≤ b) :
    prob (fun ω => ¬ (P ω ∧ E ω)) ≤ a+b := by
  exact (prob_mono fun _ h => not_and_or.mp h).trans
    ((prob_or _ _).trans (add_le_add ha hb))
theorem fail_all (U : Finset ι) (P : ι → Ω → Prop) {b : ℝ}
    (h : ∀ i ∈ U, prob (fun ω => ¬ P i ω) ≤ b) :
    prob (fun ω => ¬ (∀ i ∈ U, P i ω)) ≤ U.card*b := by
  refine (prob_mono ?_).trans ((prob_exists U (fun i ω => ¬ P i ω)).trans ?_)
  · intro ω hn
    by_contra! hh
    exact hn hh
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum h
theorem prob_fst {Γ : Type} [Fintype Γ] [Nonempty Γ] (E : Ω → Prop) :
    prob (fun z : Ω × Γ => E z.1) = prob E := by
  rw [prob_bind]
  unfold prob
  congr 1
  funext s
  classical
  by_cases h : E s <;> simp [h,avg_const]
end
variable {V C W : Type} [Fintype V] [DecidableEq V] [Fintype W] [Nonempty W]
  {A : V → Finset C} {Q s n R : ℕ} [NeZero R] {α ε : ℝ} {draw : V → W → Option C}
theorem schedule_fail (hq : 0 < Q) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : s ≤ n) (U : Finset V) (hu : U.card ≤ 2*n) (F : (V → W) → V → Option C) :
    prob (fun z : (V → W) × (V → Fin R) => ¬ Scheduled (F z.1) z.2 U n (ε^2)) ≤
      price α ε R Q s := by
  rw [prob_bind]
  refine le_trans (avg_mono ?_) (avg_const (S:=V → W) _).le
  intro u
  exact (scheduled_tail (F u) U n hu (by positivity : 0 < ε^2)
    (pow_le_one₀ he.le he')).trans (price_schedule hq hs)
theorem proposer_fail [DecidableEq C] (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1)
    (N : V → Finset V) (U : Finset V) (hu : U.card ≤ n) (hs : s ≤ n)
    (t : ℝ) (ht : 2*α*n ≤ t) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ ((proposers (keep N (proposals draw z.1)) U).card:ℝ) ≤ t) ≤ price α ε R Q s := by
  rw [prob_fst (fun u : V → W => ¬ ((proposers (keep N (proposals draw u)) U).card:ℝ) ≤ t)]
  refine (prob_mono ?_).trans ((h.proposer_tail ha hb U n hu).trans (price_attempt h.pos hs))
  intro ω hn
  have hh : ((proposers (keep N (proposals draw ω)) U).card:ℝ) ≤
      ((proposers (proposals draw ω) U).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (proposers_keep _ _ _))
  exact ht.trans_lt ((lt_of_not_ge hn).trans_le hh)
end
end PCF.Fine
end

-- === Conjectures.PCFFineInitial ===
section
namespace PCF.Fine
open Finset
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
  {R Q s : ℕ} [NeZero R] {α a ε : ℝ} {draw : V → W → Option C}
theorem initial_fail (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (hs : s ≤ Q) (U : Finset V) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ (∀ x ∈ U, Initial N A (keep N (proposals draw z.1)) z.2 Q a α ε x)) ≤
      U.card * price α ε R Q s :=
  fail_all (b:= price α ε R Q s) U (fun x (z : (V → W) × (V → Fin R)) => Initial N A (keep N (proposals draw z.1)) z.2 Q a α ε x)
    (fun x _ => (h.initial_tail (R:=R) he hea hb hc simple deg x).trans (price_initial h.pos hs))
theorem singles_fail (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1/8)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (T : Finset V) (ht : T.card ≤ Q) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ α/4*T.card ≤ ((PCF.singles (keep N (proposals draw z.1)) T).card:ℝ)) ≤
      price α ε R Q T.card := by
  rw [prob_fst (fun u : V → W => ¬ α/4*T.card ≤
    ((PCF.singles (keep N (proposals draw u)) T).card:ℝ))]
  simp only [not_le]
  exact (h.singles_tail ha hb simple deg T ht).trans (price_singles h.pos ht)
def tested (N : V → Finset V) (A : V → Finset C) (I : Finset V) (B : V → Finset V)
    (f : V → Option C) (σ : V → Fin R) (Q : ℕ) (a α ε : ℝ) (T : Finset V) : Prop :=
  Scheduled f σ T T.card (ε^2) ∧ (∀ x ∈ T, Initial N A f σ Q a α ε x) ∧
  Scheduled f σ (T \ I.biUnion B) T.card (ε^2) ∧
  Scheduled f σ (T ∩ I.biUnion B) T.card (ε^2) ∧
  ((proposers f T).card:ℝ) ≤ 2*α*T.card ∧
    α/4*T.card ≤ ((PCF.singles f T).card:ℝ)
theorem tested_fail (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (I : Finset V) (B : V → Finset V)
    (T : Finset V) (ht : T.card ≤ Q) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ tested N A I B (keep N (proposals draw z.1)) z.2 Q a α ε T) ≤
      (5+(Q:ℝ)) * price α ε R Q T.card := by
  let F (u : V → W) := keep N (proposals draw u)
  let P := price α ε R Q T.card
  have sched (U : Finset V) (hu : U ⊆ T) :
      prob (fun z : (V → W) × (V → Fin R) => ¬ Scheduled (F z.1) z.2 U T.card (ε^2)) ≤ P :=
    schedule_fail h.pos he (by linarith) le_rfl U (by have := card_le_card hu; omega) F
  have first := proposer_fail (R:=R) (ε:=ε) h (he.trans_le hea) (by linarith)
    N T le_rfl le_rfl (2*α*T.card) le_rfl
  refine (fail_and (sched T Subset.rfl) (fail_and
    (initial_fail (R:=R) h he hea hb hc simple deg ht T)
    (fail_and (sched _ sdiff_subset) (fail_and (sched _ inter_subset_left)
      (fail_and first (singles_fail (ε:=ε) (R:=R) h (he.trans_le hea) hb simple deg T ht)))))).trans ?_
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (T.card:ℝ) ≤ Q)
    (show 0 ≤ P from price_nonneg)
  unfold P at *
  linarith only [hl]
end
end PCF.Fine
end

-- === Conjectures.PCFFineBlocks ===
section
namespace PCF.Fine
open Finset
noncomputable section
variable {V C W : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {R Q s : ℕ} [NeZero R] {α a ε : ℝ} {draw : V → W → Option C}
theorem block_size (blocks : Blocks N A Q a I B) (ha : a ≤ 1/100) {j : V} (hj : j ∈ I) :
    (B j).card ≤ 2*Q := by
  have he := (blocks.block j hj).size.trans
    (mul_le_mul_of_nonneg_right (show 1+7*a ≤ 2 by linarith) (Nat.cast_nonneg (α:=ℝ) Q))
  exact_mod_cast he
def grouped (N : V → Finset V) (A : V → Finset C) (U : Finset V)
    (f : V → Option C) (σ : V → Fin R) (Q : ℕ) (a α ε : ℝ) : Prop :=
  Scheduled f σ U Q (ε^2) ∧ ((proposers f U).card:ℝ) ≤ 4*α*Q ∧
    ∀ x ∈ U, Initial N A f σ Q a α ε x
variable [Fintype V] [Fintype C] [Fintype W] [Nonempty W]
theorem group_fail (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (hs : s ≤ Q)
    (U : Finset V) (hu : U.card ≤ 2*Q) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ grouped N A U (keep N (proposals draw z.1)) z.2 Q a α ε) ≤
      (2+2*(Q:ℝ)) * price α ε R Q s := by
  have hs' : s ≤ 2*Q := by omega
  have sch := schedule_fail (R:=R) (α:=α) h.pos he (by linarith) hs U hu
    (fun u => keep N (proposals draw u))
  have att := proposer_fail (R:=R) (ε:=ε) h (he.trans_le hea) (by linarith)
    N U hu hs' (4*α*Q) (by push_cast; linarith)
  refine (fail_and sch (fail_and att
    (initial_fail (R:=R) h he hea hb hc simple deg hs U))).trans ?_
  have hl : (U.card:ℝ) ≤ 2*Q := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ price α ε R Q s from price_nonneg)]
theorem blocks_fail (h : FirstLaw A Q α draw)
    (he : 0 < ε) (hea : ε ≤ α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32) (ha : a ≤ 1/100)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (blocks : Blocks N A Q a I B)
    (T : Finset V) (ht : T.card ≤ Q) :
    prob (fun z : (V → W) × (V → Fin R) => ¬ (∀ j ∈ selected I B T,
      grouped N A (B j) (keep N (proposals draw z.1)) z.2 Q a α ε)) ≤
      Q * ((2+2*(Q:ℝ)) * price α ε R Q T.card) := by
  refine le_trans (fail_all (selected I B T) (fun j (z : (V → W) × (V → Fin R)) =>
    grouped N A (B j) (keep N (proposals draw z.1)) z.2 Q a α ε)
    (fun j hj => group_fail (R:=R) h he hea hb hc simple deg ht (B j)
      (block_size blocks ha (mem_filter.mp hj).1))) ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((selected_card blocks T).trans ht))
    (mul_nonneg (by positivity) price_nonneg)
end
end PCF.Fine
end

-- === Conjectures.PCFFineTail ===
section
namespace PCF
open Finset Real
noncomputable section
theorem fine_tail {R : ℕ} [NeZero R] {a α ε : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/100) (he : 0 < ε) (hea : ε ≤ α) (hc : α ≤ a^2/32) :
    ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, 0 < d ∧
    ∀ {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
      [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
      {I : Finset V} {B : V → Finset V} {Q : ℕ} {draw : V → W → Option C},
      FirstLaw A Q α draw → Simple N → (∀ x, (N x).card ≤ Q) → Blocks N A Q a I B →
      ∀ T : Finset V, T.card ≤ Q →
      prob (fun z : (V → W) × (V → Fin R) =>
        ¬ Fine N A I B (keep N (proposals draw z.1)) z.2 Q a α ε T) ≤
        d*(Q:ℝ)^3*exp (-c*T.card) := by
  have hb : α ≤ 1/8 := by nlinarith
  refine ⟨Fine.rate α ε R,Fine.rate_pos (he.trans_le hea) he,
    10*(4+2*(R:ℝ)),by positivity,?_⟩
  intro V C W _ _ _ _ _ _ N A I B Q draw h simple deg blocks T ht
  have h₁ := Fine.tested_fail (R:=R) h he hea hb hc simple deg I B T ht
  have h₂ := Fine.blocks_fail (R:=R) h he hea hb hc ha' simple deg blocks T ht
  refine (prob_mono ?_).trans ((Fine.fail_and h₁ h₂).trans ?_)
  · intro z bad ok
    obtain ⟨⟨test,inside,outside,covered,first,singles⟩,group⟩ := ok
    exact bad ⟨test,inside,outside,covered,first,singles,
      fun j hj hmeet => group j (mem_filter.mpr ⟨hj,hmeet⟩)⟩
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.pos
  have hp : 5+(Q:ℝ)+Q*(2+2*(Q:ℝ)) ≤ 10*(Q:ℝ)^2 := by nlinarith
  let P := Fine.price α ε R Q T.card
  calc
    _ = (5+(Q:ℝ)+Q*(2+2*(Q:ℝ)))*P := by unfold P; ring
    _ ≤ 10*(Q:ℝ)^2*P := mul_le_mul_of_nonneg_right hp Fine.price_nonneg
    _ = _ := by unfold P Fine.price; ring
end
end PCF
end

-- === Conjectures.PCFDiscardLate ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
namespace Discard
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem Slot.nonempty (h : Slot ε n Q R J A L B S) (hx : x ∈ S) : (L x).Nonempty := by
  have := h.pos
  have := h.order_pos
  have e : 0 < ((L x).card:ℝ) := lt_of_lt_of_le (by positivity) (h.spare x hx)
  exact card_pos.mp (by exact_mod_cast e)
private theorem packing {a p : ℝ} (h : Rates ε Q R J)
    (ha : ε/2*Q ≤ a) (bound : J*p ≤ Q/a) : p ≤ ε/4 := by
  have he := h.pos
  have hQ : (0:ℝ) < Q := by exact_mod_cast h.order_pos
  have hJ : (0:ℝ) < J := by
    by_contra! e
    nlinarith only [h.early,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) e]
  have lo : 0 < a := lt_of_lt_of_le (by positivity) ha
  apply le_of_mul_le_mul_left _ hJ
  apply bound.trans
  rw [div_le_iff₀ lo]
  nlinarith only [mul_le_mul_of_nonneg_right h.early hQ.le,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ J*(ε/4) by positivity)]
theorem Slot.late (h : Slot ε n Q R J A L B S) (hx : x ∈ S) :
    prob (fun ω : Tape V C => ∃ c, select (L x) (ω x) = some c ∧ lateAt A J ω x c) ≤ ε/4 := by
  let P (w : Equiv.Perm (C ⊕ V)) := ∃ c, select (L x) w = some c ∧
    Sum.inl c ∉ early (liftSet V (A x)) J w
  refine (prob_coord x P).le.trans ?_
  have sub : liftSet V (L x) ⊆ liftSet V (A x) := map_subset_map.mpr (h.sub _ hx)
  have hn : (liftSet V (L x)).Nonempty := by
    rw [← card_pos,liftSet_card]
    exact card_pos.mpr (h.nonempty hx)
  apply packing h.toRates (h.spare _ hx)
  have le := pick_late sub hn J
  rw [liftSet_card,liftSet_card,h.lists _ hx] at le
  apply le_trans _ le
  refine mul_le_mul_of_nonneg_left (prob_mono ?_) (Nat.cast_nonneg _)
  rintro w ⟨c,e,t⟩
  exact ⟨Sum.inl c,select_some.mp e,t⟩
end Discard
end
end PCF
end

-- === Conjectures.PCFDiscardCollision ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
namespace Discard
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
omit [Fintype C] [DecidableEq C] in
theorem resample {W : Type} [Fintype W] [Nonempty W]
    (S : Finset V) (E : (V → W) → Prop) {a : ℝ}
    (bound : ∀ u : V → W, prob (fun v => E (mix S u v)) ≤ a) : prob E ≤ a := by
  rw [← prob_mix S E,prob_bind]
  exact (avg_mono bound).trans_eq (avg_const _)
theorem Slot.atom (h : Slot ε n Q R J A L B S) (hx : x ∈ S) (c : Option C) :
    prob (fun ω : Tape V C => select (L x) (ω x) = c) ≤ 2/(ε*Q) := by
  have pos := h.pos
  have hp := h.order_pos
  refine (prob_coord x (fun w : Equiv.Perm (C ⊕ V) => select (L x) w = c)).le.trans ?_
  cases c with
  | none =>
    simp [prob,select_nonempty (h.nonempty hx),avg_const]
    positivity
  | some c =>
    by_cases hc : c ∈ L x
    · rw [select_prob _ hc]
      have lo : (0:ℝ) < (L x).card := by exact_mod_cast card_pos.mpr (h.nonempty hx)
      rw [← one_div,div_le_div_iff₀ lo (by positivity)]
      linarith only [h.spare x hx]
    have none : ∀ w : Equiv.Perm (C ⊕ V), select (L x) w ≠ some c :=
      fun _ e => hc (select_mem e)
    simp [prob,none,avg_const]
    positivity
theorem Slot.pair (h : Slot ε n Q R J A L B S) (hy : y ∈ S) (hne : x ≠ y) :
    prob (fun ω : Tape V C => select (L y) (ω y) = select (L x) (ω x)) ≤ 2/(ε*Q) := by
  apply resample {y}
  intro u
  simpa [mix,hne] using h.atom hy (select (L x) (u x))
theorem Slot.inner (h : Slot ε n Q R J A L B S) (x : V) :
    prob (fun ω : Tape V C => ∃ y ∈ S.erase x,
      select (L y) (ω y) = select (L x) (ω x)) ≤ (S.card:ℝ)*(2/(ε*Q)) := by
  have := h.pos
  refine (prob_exists (S.erase x) (fun y (ω : Tape V C) =>
    select (L y) (ω y) = select (L x) (ω x))).trans ?_
  have est := sum_le_sum (s := S.erase x) (fun y hy =>
    h.pair (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)
  rw [sum_const,nsmul_eq_mul] at est
  exact est.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le)
    (by positivity))
theorem Slot.outer (h : Slot ε n Q R J A L B S) (hx : x ∈ S) :
    prob (fun ω : Tape V C => select (L x) (ω x) ∈ B x) ≤ ((B x).card:ℝ)*(2/(ε*Q)) := by
  refine (prob_mono (F := fun ω : Tape V C => ∃ c ∈ B x, select (L x) (ω x) = c)
    (fun ω hs => ⟨_,hs,rfl⟩)).trans ?_
  refine (prob_exists (B x) (fun c (ω : Tape V C) => select (L x) (ω x) = c)).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := B x) (fun c _ => h.atom hx c))
end Discard
end
end PCF
end

-- === Conjectures.PCFDiscardChance ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
namespace Discard
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
theorem Rates.narrow (h : Rates ε Q R J) : 1/(R:ℝ) ≤ ε^2/200 := by
  have bound : ε^2 ≤ 1/200 := by nlinarith only [h.pos,h.small]
  nlinarith only [h.steps,mul_le_mul_of_nonneg_right bound (sq_nonneg ε)]
theorem Rates.length (h : Rates ε Q R J) : 3 ≤ (R:ℝ) := by
  have hr : (0:ℝ) < R := by exact_mod_cast h.rounds_pos
  have inv : 1/(R:ℝ) ≤ 1/3 := by nlinarith only [h.pos,h.small,h.narrow]
  linarith only [(div_le_iff₀ hr).mp inv]
private theorem Rates.collisions (h : Rates ε Q R J) {a b : ℝ}
    (ha : a ≤ 2*Q/R) (hb : b ≤ 3*Q/R) :
    a*(2/(ε*Q)) + b*(2/(ε*Q)) ≤ ε/20 := by
  have := h.pos
  have := h.order_pos
  have := h.rounds_pos
  rw [← add_mul]
  apply (mul_le_mul_of_nonneg_right (add_le_add ha hb) (by positivity : 0 ≤ 2/(ε*Q))).trans
  have e : (2*Q/(R:ℝ)+3*Q/R)*(2/(ε*Q)) = 10*(1/R)/ε := by field_simp; ring
  rw [e,div_le_iff₀ h.pos]
  linarith only [h.narrow]
theorem Slot.chance (h : Slot ε n Q R J A L B S) (hx : x ∈ S) :
    prob (fun ω => Lost A L B J S ω x) ≤ 3*ε/10 := by
  have le : (S.card:ℝ) ≤ 3*Q/R := h.size.trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) (by norm_num)) (Nat.cast_nonneg _))
  have collision := h.toRates.collisions (h.outside x hx) le
  unfold Lost
  exact (prob_or _ _).trans ((add_le_add (h.late hx)
    ((prob_or _ _).trans ((add_le_add (h.outer hx) (h.inner x)).trans collision))).trans
      (by linarith))
omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem Slot.card (h : Slot ε n Q R J A L B S) : S.card ≤ n := by
  have hr : (0:ℝ) < R := by exact_mod_cast h.rounds_pos
  apply Nat.cast_le.mp (h.size.trans ((div_le_iff₀ hr).mpr ?_))
  nlinarith only [mul_le_mul_of_nonneg_right h.toRates.length (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
end Discard
end
end PCF
end

-- === Conjectures.PCFDiscardLoss ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
namespace Discard
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
private theorem collision {u v : Tape V C}
    (same : ∀ i, i ≠ x → u i = v i)
    (ne : y ≠ x) (new : y ∈ losses A L B J S u \ losses A L B J S v) :
    x ∈ S ∧ select (L x) (u x) = select (L y) (v y) := by
  obtain ⟨yes,no⟩ := mem_sdiff.mp new
  obtain ⟨ys,loss⟩ := mem_filter.mp yes
  have safe : ¬ Lost A L B J S v y := fun h => no (mem_filter.mpr ⟨ys,h⟩)
  rcases loss with ⟨c,eq,late⟩|used|⟨z,hz,eq⟩
  · rw [same _ ne] at eq
    unfold lateAt at late
    rw [same _ ne] at late
    exact (safe (.inl ⟨c,eq,late⟩)).elim
  · rw [same _ ne] at used
    exact (safe (.inr (.inl used))).elim
  rw [same _ ne] at eq
  by_cases e : z = x
  · subst z
    exact ⟨(mem_erase.mp hz).2,eq⟩
  rw [same _ e] at eq
  exact (safe (.inr (.inr ⟨z,hz,eq⟩))).elim
theorem loss_diff (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) (x : V) (u v : Tape V C) (same : ∀ i, i ≠ x → u i = v i) :
    (losses A L B J S u \ losses A L B J S v).card ≤ if x ∈ S then 2 else 0 := by
  let D := losses A L B J S u \ losses A L B J S v
  have member : ∀ i ∈ D, i ∈ S := fun _ hi => (mem_filter.mp (mem_sdiff.mp hi).1).1
  by_cases hx : x ∈ S
  · have one : (D.erase x).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      obtain ⟨ix,mi⟩ := mem_erase.mp hi
      obtain ⟨jx,mj⟩ := mem_erase.mp hj
      have eq := (collision same ix mi).2.symm.trans (collision same jx mj).2
      by_contra e
      exact (mem_sdiff.mp mj).2 (mem_filter.mpr ⟨member _ mj,.inr
        (.inr ⟨i,mem_erase.mpr ⟨e,member _ mi⟩,eq⟩)⟩)
    rw [if_pos hx]
    have sub : D ⊆ insert x (D.erase x) := by
      intro i hi
      by_cases e : i = x
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_erase.mpr ⟨e,hi⟩)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ one))
  have empty : D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have ne : i ≠ x := fun e => hx (e ▸ member i hi)
    exact hx (collision same ne hi).1
  rw [if_neg hx]
  exact (congrArg Finset.card empty).le
end Discard
end
end PCF
end

-- === Conjectures.PCFDiscardChange ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
namespace Discard
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
omit [DecidableEq C]
def count (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ) (S : Finset V)
    (u : Tape V C) := ((losses A L B J S u).card:ℝ)
private theorem count_le (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) (x : V) (u v : Tape V C) (same : ∀ i, i ≠ x → u i = v i) :
    count A L B J S u - count A L B J S v ≤ if x ∈ S then 2 else 0 := by
  have e := loss_diff A L B J S x u v same
  have h := card_sdiff_add_card_inter (losses A L B J S u) (losses A L B J S v)
  have l : (losses A L B J S u ∩ losses A L B J S v).card ≤ (losses A L B J S v).card :=
    card_le_card inter_subset_right
  rw [sub_le_iff_le_add]
  unfold count
  by_cases hx : x ∈ S
  · rw [if_pos hx] at e ⊢
    exact_mod_cast (by omega : (losses A L B J S u).card ≤ 2 + (losses A L B J S v).card)
  rw [if_neg hx] at e ⊢
  exact_mod_cast (by omega : (losses A L B J S u).card ≤ 0 + (losses A L B J S v).card)
theorem variation (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) : Changes (fun x => if x ∈ S then 2 else 0) (count A L B J S) := by
  intro x u v same
  rw [abs_sub_le_iff]
  exact ⟨count_le _ _ _ _ _ x u v same,count_le _ _ _ _ _ x v u fun i hi => (same i hi).symm⟩
end Discard
end
end PCF
end

-- === Conjectures.PCFDiscardMean ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
namespace Discard
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
theorem Slot.mean (h : Slot ε n Q R J A L B S) :
    avg (count A L B J S) + ε/(100*R)*n ≤ ε*n/R := by
  have he := h.pos
  have hr := h.rounds_pos
  have e : avg (count A L B J S) = ∑ x ∈ S, prob (fun ω => Lost A L B J S ω x) :=
    avg_filter S (Lost A L B J S)
  have upper := sum_le_sum (s := S) (fun _ hx => h.chance hx)
  rw [sum_const,nsmul_eq_mul] at upper
  rw [e]
  apply (add_le_add_left (upper.trans (mul_le_mul_of_nonneg_right h.size
    (by positivity : (0:ℝ) ≤ 3*ε/10))) _).trans
  field_simp
  nlinarith only [mul_nonneg he.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
theorem Slot.tail (h : Slot ε n Q R J A L B S) :
    prob (fun ω => ε*n/R < count A L B J S ω) ≤ exp (-((ε/(100*R))^2/16)*n) := by
  have he := h.pos
  have hr := h.rounds_pos
  have room : ε/(100*R) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.small,h.toRates.length]
  exact (prob_mono (fun _ e => lt_of_le_of_lt h.mean e)).trans
    (prob_upper _ S (variation A L B J S) (by positivity) room n h.card)
end Discard
end
end PCF
end

-- === Conjectures.PCFDiscardScore ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
namespace Discard
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
variable {N : V → Finset V} {f g : V → Option C} {σ : V → Fin R}
  {U : Finset V} {i r : ℕ}
def outsideColors (N : V → Finset V) (A : V → Finset C)
    (g : V → Option C) (U : Finset V) (u : Tape V C) (x : V) :=
  (N x ∩ U).image (bids N A g U u)
private theorem survives (sn : Simple N) (u v : Tape V C) (sub : S ⊆ U)
    (hx : x ∈ S) {c : C} (e : select (spare N A g x) (v x) = some c)
    (safe : ¬ Lost A (spare N A g) (outsideColors N A g U u) J S v x) :
    updateRound N A g U (mix S u v) x = some c := by
  rw [updateRound,if_pos (sub hx),keep_some]
  refine ⟨by simpa [bids,sub hx,mix,hx] using e,?_⟩
  intro y hy eq
  obtain ⟨yu,sel⟩ := bid_some eq
  apply safe
  by_cases ys : y ∈ S
  · have ne : y ≠ x := fun he => sn.loopless x (he ▸ hy)
    rw [mix,if_pos ys] at sel
    exact .inr (.inr ⟨y,mem_erase.mpr ⟨ne,ys⟩,sel.trans e.symm⟩)
  rw [mix,if_neg ys] at sel
  exact .inr (.inl (mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,yu⟩,by
    rw [bids,if_pos yu,sel,e]⟩))
theorem dominates (sn : Simple N) (u v : Tape V C) (sub : S ⊆ U)
    (h : Slot ε n Q R J A (spare N A g) (outsideColors N A g U u) S) :
    trouble A J (mix S u v) (updateRound N A g U (mix S u v)) S ⊆
      losses A (spare N A g) (outsideColors N A g U u) J S v := by
  intro i hi
  obtain ⟨hs,e⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hs,?_⟩
  by_contra safe
  have live := select_nonempty (h.nonempty hs) (v i)
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp live
  have ok := survives sn u v sub hs hc safe
  rw [ok] at e
  rcases e with empty|⟨d,eq,late⟩
  · contradiction
  obtain rfl := Option.some.inj eq
  rw [lateAt,mix,if_pos hs] at late
  exact safe (.inl ⟨_,hc,late⟩)
end Discard
end
end PCF
end

-- === Conjectures.PCFDiscardSlot ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
namespace Discard
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
variable {N : V → Finset V} {f g : V → Option C} {σ : V → Fin R}
  {U : Finset V} {i r : ℕ}
omit [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem slot_sub (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    slot f σ i S ⊆ slot f σ i univ :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
theorem old_stage (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (u v : Tape V C) (S : Finset V) (i : ℕ) :
    stage N A f σ (mix (slot f σ i S) u v) i = stage N A f σ u i := by
  apply stage_read
  intro x hx
  have out : x ∉ slot f σ i S :=
    fun h => (mem_filter.mp hx).2.2.ne (mem_filter.mp h).2.2
  exact if_neg out
theorem current (rates : Rates ε Q R J)
    (lists : ∀ x, (A x).card = Q) (hn : n ≤ Q)
    (size : ((slot f σ i S).card:ℝ) ≤ 3*n/R)
    (outside : ∀ x ∈ S, ((slot f σ i (N x)).card:ℝ) ≤ 2*Q/R)
    (spares : ∀ x ∈ S, ∀ ω, ε/2*Q ≤ ((spare N A (stage N A f σ ω i) x).card:ℝ))
    (u : Tape V C) :
    Slot ε n Q R J A (spare N A (stage N A f σ u i))
      (outsideColors N A (stage N A f σ u i) (slot f σ i univ) u) (slot f σ i S) := by
  refine ⟨rates,size,hn,fun x _ => lists x,fun _ _ => sdiff_subset,
    fun x hx => spares x (mem_filter.mp hx).1 u,?_⟩
  intro x hx
  apply le_trans _ (outside x (mem_filter.mp hx).1)
  apply Nat.cast_le.mpr
  unfold outsideColors
  refine card_image_le.trans (card_le_card ?_)
  intro y hy
  obtain ⟨adj,hit⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨adj,(mem_filter.mp hit).2⟩
theorem round_tail (sn : Simple N) (rates : Rates ε Q R J)
    (lists : ∀ x, (A x).card = Q) (hn : n ≤ Q)
    (size : ((slot f σ i S).card:ℝ) ≤ 3*n/R)
    (outside : ∀ x ∈ S, ((slot f σ i (N x)).card:ℝ) ≤ 2*Q/R)
    (spares : ∀ x ∈ S, ∀ ω, ε/2*Q ≤ ((spare N A (stage N A f σ ω i) x).card:ℝ)) :
    prob (fun ω => ε*n/R <
      ((trouble A J ω (stage N A f σ ω (i+1)) (slot f σ i S)).card:ℝ)) ≤
      exp (-((ε/(100*R))^2/16)*n) := by
  apply resample (slot f σ i S)
  intro u
  have h := current rates lists hn size outside spares u
  apply le_trans _ h.tail
  apply prob_mono
  intro v bad
  rw [stage,old_stage] at bad
  exact lt_of_lt_of_le bad (Nat.cast_le.mpr (card_le_card
    (dominates sn u v (slot_sub f σ i S) h)))
end Discard
end
end PCF
end

-- === Conjectures.PCFDiscardUnion ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
namespace Discard
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
variable {N : V → Finset V} {f g : V → Option C} {σ : V → Fin R}
  {U : Finset V} {i r : ℕ}
theorem next_sub (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (ω : Tape V C) (S : Finset V) (i J : ℕ) :
    trouble A J ω (stage N A f σ ω (i+1)) (past f σ (i+1) S) ⊆
      trouble A J ω (stage N A f σ ω i) (past f σ i S) ∪
      trouble A J ω (stage N A f σ ω (i+1)) (slot f σ i S) := by
  intro x hx
  obtain ⟨old,bad⟩ := mem_filter.mp hx
  obtain ⟨xs,hole,le⟩ := mem_filter.mp old
  by_cases eq : (σ x).val = i
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨xs,hole,eq⟩,bad⟩)
  have prior : x ∈ past f σ i S := mem_filter.mpr ⟨xs,hole,by omega⟩
  have skip : x ∉ slot f σ i univ := fun h => eq (mem_filter.mp h).2.2
  have same : stage N A f σ ω (i+1) x = stage N A f σ ω i x := by
    rw [stage,updateRound,if_neg skip]
  rw [same] at bad
  exact mem_union_left _ (mem_filter.mpr ⟨prior,bad⟩)
theorem total {ω : Tape V C} (rates : Rates ε Q R J) (hr : r ≤ R)
    (good : ∀ j < r, ((trouble A J ω (stage N A f σ ω (j+1)) (slot f σ j S)).card:ℝ)
      ≤ ε*n/R) (hi : i ≤ r) :
    ((trouble A J ω (stage N A f σ ω i) (past f σ i S)).card:ℝ) ≤ ε*n := by
  have bound (t : ℕ) (ht : t ≤ r) :
      ((trouble A J ω (stage N A f σ ω t) (past f σ t S)).card:ℝ) ≤ t*(ε*n/R) := by
    induction t with
    | zero => simp [trouble,past]
    | succ j ih =>
      have cap := (card_le_card (next_sub N A f σ ω S j J)).trans (card_union_le _ _)
      refine (Nat.cast_le.mpr cap).trans ?_
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add (ih (by omega)) (good j (by omega))
  have := rates.pos
  have rp : (0:ℝ) < R := by exact_mod_cast rates.rounds_pos
  apply (bound i hi).trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi.trans hr))
    (by positivity : 0 ≤ ε*n/R)).trans_eq
  rw [mul_div_cancel₀ _ rp.ne']
end Discard
end
end PCF
end

-- === Conjectures.PCFDiscardTail ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
variable {N : V → Finset V} {f g : V → Option C} {σ : V → Fin R}
  {U : Finset V} {i r : ℕ}
theorem discard_tail (rates : Discard.Rates ε Q R J) (sn : Simple N)
    (lists : ∀ x, (A x).card = Q) (hr : r ≤ R) (hn : n ≤ Q)
    (size : ∀ i < r, ((slot f σ i S).card:ℝ) ≤ 3*n/R)
    (outside : ∀ i < r, ∀ x ∈ S, ((slot f σ i (N x)).card:ℝ) ≤ 2*Q/R)
    (spares : ∀ i < r, ∀ x ∈ S, ∀ ω, ε/2*Q ≤ ((spare N A (stage N A f σ ω i) x).card:ℝ)) :
    prob (fun ω => ∃ i ≤ r, ε*n <
      ((trouble A J ω (stage N A f σ ω i) (past f σ i S)).card:ℝ)) ≤
        (R:ℝ)*exp (-((ε/(100*R))^2/16)*n) := by
  let fail (j : ℕ) (ω : Tape V C) := ε*n/R <
    ((trouble A J ω (stage N A f σ ω (j+1)) (slot f σ j S)).card:ℝ)
  have union := prob_exists (range r) fail
  refine le_trans (prob_mono ?_) (union.trans ?_)
  · rintro ω ⟨i,hi,bad⟩
    by_contra good
    apply not_le.mpr bad
    exact Discard.total rates hr
      (fun j hj => le_of_not_gt fun hit => good ⟨j,mem_range.mpr hj,hit⟩) hi
  have each (j : ℕ) (hj : j ∈ range r) :
      prob (fail j) ≤ exp (-((ε/(100*R))^2/16)*n) :=
    Discard.round_tail sn rates lists hn (size j (mem_range.mp hj))
      (outside j (mem_range.mp hj)) (spares j (mem_range.mp hj))
  apply (sum_le_sum each).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (exp_pos _).le
end
end PCF
end

-- === Conjectures.PCFLoss ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {T : Finset V} {Q R r J : ℕ} {ε : ℝ} {f : V → Option C} {σ : V → Fin R} {ω : Tape V C}
def lossPrefix (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (S : Finset V) (n r J : ℕ) (ε : ℝ) (ω : Tape V C) :=
  ∃ i ≤ r, ε*n < ((trouble A J ω (stage N A f σ ω i) (past f σ i S)).card:ℝ)
def lossEvent (N : V → Finset V) (A : V → Finset C) (I : Finset V) (B : V → Finset V)
    (f : V → Option C) (σ : V → Fin R) (T : Finset V) (Q r J : ℕ)
    (ε : ℝ) (ω : Tape V C) :=
  lossPrefix N A f σ T T.card r J ε ω ∨
    ∃ j ∈ Fine.selected I B T, lossPrefix N A f σ (B j) Q r J ε ω
theorem Fine.loss_good (h : ¬ lossEvent N A I B f σ T Q r J ε ω) :
    ((trouble A J ω (stage N A f σ ω r) (past f σ r T)).card:ℝ) ≤ ε*T.card :=
  le_of_not_gt fun e => h (Or.inl ⟨r,le_rfl,e⟩)
theorem Fine.loss_holes (h : ¬ lossEvent N A I B f σ T Q r J ε ω) {i : ℕ} (hi : i ≤ r) :
    ((holes (stage N A f σ ω i) (past f σ i T)).card:ℝ) ≤ ε*T.card := by
  have sub : holes (stage N A f σ ω i) (past f σ i T) ⊆
      trouble A J ω (stage N A f σ ω i) (past f σ i T) := by
    intro x hx
    obtain ⟨hh,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh,Or.inl he⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans
    (le_of_not_gt fun e => h (Or.inl ⟨i,hi,e⟩))
theorem Fine.block_holes (h : ¬ lossEvent N A I B f σ T Q r J ε ω)
    {j : V} (hj : j ∈ I) (meet : (T ∩ B j).Nonempty) {i : ℕ} (hi : i ≤ r) :
    ((holes (stage N A f σ ω i) (past f σ i (B j))).card:ℝ) ≤ ε*Q := by
  have sub : holes (stage N A f σ ω i) (past f σ i (B j)) ⊆
      trouble A J ω (stage N A f σ ω i) (past f σ i (B j)) := by
    intro x hx
    obtain ⟨hh,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh,Or.inl he⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (le_of_not_gt fun e =>
    h (Or.inr ⟨j,mem_filter.mpr ⟨hj,meet⟩,i,hi,e⟩))
end
end PCF
end

-- === Conjectures.PCFLossBound ===
section
namespace PCF.Fine
open Finset Real
noncomputable section
variable {Q R q m r J : ℕ} {a α ε : ℝ}
theorem alpha_bound (scale : Scale a α ε R q m r J) : α ≤ 1/100000 := by
  nlinarith [scale.apos,scale.asmall,scale.alpha]
theorem alpha_a (scale : Scale a α ε R q m r J) : 4*α ≤ a := by
  nlinarith [scale.apos,scale.asmall,scale.alpha]
theorem mesh_a (scale : Scale a α ε R q m r J) : 3/(R:ℝ) ≤ a := by
  have he := scale.pos
  have hε := scale.small
  have hα := alpha_bound scale
  have hε' : ε^4 ≤ ε^1 := pow_le_pow_of_le_one he.le (by linarith) (by decide)
  rw [pow_one] at hε'
  rw [show (3:ℝ)/R = 3*(1/(R:ℝ)) by ring]
  linarith only [he,hε,hε',scale.mesh,alpha_a scale]
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {S : Finset V} {n : ℕ}
  {f : V → Option C} {σ : V → Fin R}
theorem prefix_tail (scale : Scale a α ε R q m r J) (simple : Simple N)
    (degree : ∀ i, (N i).card ≤ Q) (lists : ∀ i, (A i).card = Q) (hq : 0 < Q)
    (hs : S.card ≤ 2*n) (hn : n ≤ Q) (sched : Scheduled f σ S n (ε^2))
    (ini : ∀ x ∈ S, Initial N A f σ Q a α ε x) :
    prob (lossPrefix N A f σ S n r J ε) ≤ R*exp (-((ε/(100*R))^2/16)*n) := by
  have : NeZero R := ⟨scale.rpos.ne'⟩
  have hε := scale.pos
  have hα := alpha_bound scale
  have he := scale.small
  have hδ : ε^2 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have hrates : Discard.Rates ε Q R J :=
    ⟨hε,by linarith,hq,scale.rpos,scale.mesh,scale.early⟩
  apply discard_tail hrates simple lists scale.rR hn
  · exact fun i hi => sched.slot_upper' hs hδ i (hi.trans_le scale.rR)
  · exact fun i hi x hx => (ini x hx).schedule.slot_upper (degree x) hδ i (hi.trans_le scale.rR)
  · intro i hi x hx ω
    have hle : (i:ℝ)/R ≤ (r:ℝ)/R :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le) (by positivity)
    exact (ini x hx).usable (lists x) (degree x) hε he (by linarith) ω i
      (hi.le.trans scale.rR) (by linarith only [hle,scale.r_time])
end
end PCF.Fine
end

-- === Conjectures.PCFLossTail ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {T : Finset V} {Q R q m r J : ℕ} {a α ε : ℝ} {f : V → Option C} {σ : V → Fin R}
theorem Fine.loss_tail (h : Fine N A I B f σ Q a α ε T)
    (scale : Scale a α ε R q m r J) (simple : Simple N) (degree : ∀ i, (N i).card ≤ Q)
    (lists : ∀ i, (A i).card = Q) (blocks : Blocks N A Q a I B) (hq : 0 < Q)
    (hs : T.card ≤ Q) :
    prob (lossEvent N A I B f σ T Q r J ε) ≤
      2*Q*R*exp (-((ε/(100*R))^2/16)*T.card) := by
  let U := Fine.selected I B T
  let c := (ε/(100*R))^2/16
  let b := (R:ℝ)*exp (-c*T.card)
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have ht : prob (lossPrefix N A f σ T T.card r J ε) ≤ b :=
    Fine.prefix_tail scale simple degree lists hq (by omega) hs h.test h.inside
  have each (j : V) (hj : j ∈ U) : prob (lossPrefix N A f σ (B j) Q r J ε) ≤ b := by
    obtain ⟨hj',meet⟩ := mem_filter.mp hj
    obtain ⟨sched,_,ini⟩ := h.group j hj' meet
    refine (Fine.prefix_tail scale simple degree lists hq
      (Fine.block_size blocks scale.asmall hj') le_rfl sched ini).trans ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hs) (neg_nonpos.mpr hc)
  unfold lossEvent
  refine (prob_or _ _).trans ((add_le_add ht ((prob_exists U
    (fun j => lossPrefix N A f σ (B j) Q r J ε)).trans (sum_le_sum each))).trans ?_)
  rw [sum_const,nsmul_eq_mul,← one_add_mul]
  have h₁ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have h₂ : (U.card:ℝ) ≤ Q := Nat.cast_le.mpr ((Fine.selected_card blocks T).trans hs)
  refine (mul_le_mul_of_nonneg_right (show 1+(U.card:ℝ) ≤ 2*Q by linarith) hb).trans ?_
  exact le_of_eq (mul_assoc _ _ _).symm
end
end PCF
end

-- === Conjectures.PCFBlockMissing ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}
theorem count_missing (N : V → Finset V) (x : V) :
    ∑ y ∈ N x, ((N x \ N y).card:ℝ) ≤ ((gaps N x).card:ℝ) + (N x).card := by
  let L := ((N x) ×ˢ (N x)).filter (fun p => p.2 ∉ N p.1)
  have sub : L ⊆ gaps N x ∪ (N x).diag := by
    intro p hp
    obtain ⟨hs,hn⟩ := mem_filter.mp hp
    obtain ⟨hy,hz⟩ := mem_product.mp hs
    by_cases h : p.1 = p.2
    · exact mem_union_right _ (mem_diag.mpr ⟨hy,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hz,h⟩,hn⟩)
  have eq : ∑ y ∈ N x, (N x \ N y).card = L.card := by
    unfold L
    rw [card_filter,sum_product]
    apply sum_congr rfl
    intro y _
    rw [show N x \ N y = (N x).filter (fun z => z ∉ N y) by ext; simp,card_filter]
  have lim := (card_le_card sub).trans (card_union_le _ _)
  rw [diag_card,← eq] at lim
  exact_mod_cast lim
theorem Rigid.charges (h : Rigid N A Q a x) (hd : (N x).card ≤ Q)
    (big : 1 ≤ a^2*Q) :
    ∑ y ∈ N x, (((N x \ N y).card:ℝ) + ((A y \ A x).card:ℝ)) ≤
      (13/4)*a^2*(Q:ℝ)^2 := by
  rw [sum_add_distrib]
  have hp := h.lists
  unfold deficit at hp
  have he : ((N x).card:ℝ) ≤ Q := by exact_mod_cast hd
  linarith only [he,h.missing,hp,count_missing N x,mul_le_mul_of_nonneg_right big (Nat.cast_nonneg Q)]
end
end PCF
end

-- === Conjectures.PCFBlockCore ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}
theorem Rigid.core_size (h : Rigid N A Q a x) (hd : (N x).card ≤ Q)
    (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q) :
    (1-4*a)*Q ≤ ((core N A Q a x).card:ℝ) := by
  have hQ : 0 < (Q:ℝ) := by
    by_contra! bad
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) bad,big]
  let L := N x \ core N A Q a x
  let f (y : V) := ((N x \ N y).card:ℝ) + ((A y \ A x).card:ℝ)
  have gap : a^2*Q ≤ 1/100*a*Q :=
    mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_right small ha.le) hQ.le
  have each (y : V) (hy : y ∈ L) : a*Q ≤ f y := by
    obtain ⟨hn,hc⟩ := mem_sdiff.mp hy
    by_cases e : ((A y \ A x).card:ℝ) ≤ a*Q
    · have hm : ((N y ∩ N x).card:ℝ) < (1-2*a)*Q :=
        lt_of_not_ge fun hi => hc (mem_core.mpr ⟨hn,hi,e⟩)
      have eq := sdiff_size (N x) (N y)
      rw [inter_comm] at eq
      unfold f
      linarith only [gap,mul_pos ha hQ,h.degree,hm,eq,Nat.cast_nonneg (α:=ℝ) (A y \ A x).card]
    unfold f
    exact (lt_of_not_ge e).le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have bound : (L.card:ℝ)*(a*Q) ≤ (13/4)*a^2*(Q:ℝ)^2 := by
    have low := sum_le_sum (s:=L) each
    rw [sum_const,nsmul_eq_mul] at low
    refine low.trans (le_trans ?_ (h.charges hd big))
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
  have sz : (L.card:ℝ) ≤ 13/4*a*Q := by
    apply le_of_mul_le_mul_right _ (mul_pos ha hQ)
    linarith only [bound]
  have eq : (L.card:ℝ) + (core N A Q a x).card = (N x).card :=
    by exact_mod_cast card_sdiff_add_card_eq_card (core_subset (x:=x) (Q:=Q) (a:=a) (N:=N) (A:=A))
  linarith only [sz,eq,gap,mul_pos ha hQ,h.degree]
end
end PCF
end

-- === Conjectures.PCFBlockOverlap ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}
theorem Rigid.core_inside (h : Rigid N A Q a x) (hd : ∀ v, (N v).card ≤ Q)
    (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q)
    (hy : y ∈ core N A Q a x) :
    (1-6*a)*Q ≤ ((N y ∩ core N A Q a x).card:ℝ) := by
  have meet := meet_size (N y) (N x) (core N A Q a x)
  rw [inter_eq_right.mpr core_subset] at meet
  have degree : ((N x).card:ℝ) ≤ Q := by exact_mod_cast hd x
  linarith only [meet,degree,(mem_core.mp hy).2.1,h.core_size (hd x) ha small big]
theorem Rigid.overlap (h : Rigid N A Q a x) (hd : ∀ v, (N v).card ≤ Q)
    (lists : ∀ v, (A v).card = Q) (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q)
    (meet : ¬ Disjoint (core N A Q a x) (core N A Q a z)) :
    (1-8*a)*Q ≤ ((N z ∩ core N A Q a x).card:ℝ) ∧
    ((A z \ A x).card:ℝ) ≤ 2*a*Q := by
  obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp meet
  obtain ⟨_,hyn,hya⟩ := mem_core.mp hy
  obtain ⟨_,hzn,hza⟩ := mem_core.mp hz
  constructor
  · have e := meet_size (N z) (N y) (N x)
    have f := meet_size (N z) (N x) (core N A Q a x)
    rw [inter_eq_right.mpr core_subset] at f
    rw [inter_comm (N z) (N y)] at e
    have degree (v : V) : ((N v).card:ℝ) ≤ Q := by exact_mod_cast hd v
    linarith only [e,f,hyn,hzn,degree y,degree x,h.core_size (hd x) ha small big]
  have sub : A z \ A x ⊆ (A z \ A y) ∪ (A y \ A x) := by
    intro c hc
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hc
    by_cases h3 : c ∈ A y
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h3,h2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h1,h3⟩)
  have e := (card_le_card sub).trans (card_union_le _ _)
  have rev : (A z \ A y).card = (A y \ A z).card := by rw [card_sdiff,card_sdiff,lists,lists,inter_comm]
  rw [rev] at e
  have f := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_add] at f
  linarith only [f,hya,hza]
end
end PCF
end

-- === Conjectures.PCFBlockAppend ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}
theorem Simple.sum_neighbors (h : Simple N) (S T : Finset V) :
    ∑ x ∈ S, ((N x ∩ T).card:ℝ) = ∑ y ∈ T, ((N y ∩ S).card:ℝ) := by
  have count (W : Finset V) (x : V) :
      ((N x ∩ W).card:ℝ) = ∑ y ∈ W, if y ∈ N x then (1:ℝ) else 0 := by
    rw [show N x ∩ W = W.filter (fun y => y ∈ N x) by ext; simp [and_comm],card_filter]
    simp
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [show y ∈ N x ↔ x ∈ N y from ⟨h.symm,h.symm⟩]
theorem Rigid.append_size (h : Rigid N A Q a x) (hs : Simple N) (hd : ∀ v, (N v).card ≤ Q)
    (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q) (E : Finset V)
    (disj : Disjoint (core N A Q a x) E)
    (inside : ∀ z ∈ E, (1-8*a)*Q ≤ ((N z ∩ core N A Q a x).card:ℝ)) :
    (E.card:ℝ) ≤ 7*a*Q := by
  let S := core N A Q a x
  have outside (y : V) (hy : y ∈ S) : ((N y ∩ E).card:ℝ) ≤ 6*a*Q := by
    have sub : N y ∩ E ⊆ N y \ S := by
      intro z hz
      obtain ⟨hn,he⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨hn,fun h' => disjoint_left.mp disj h' he⟩
    have le : ((N y ∩ E).card:ℝ) ≤ (N y \ S).card := by exact_mod_cast card_le_card sub
    have degree : ((N y).card:ℝ) ≤ Q := by exact_mod_cast hd y
    have lo : (1-6*a)*Q ≤ ((N y ∩ S).card:ℝ) := h.core_inside hd ha small big hy
    linarith only [degree,lo,le,sdiff_size (N y) S]
  have high := sum_le_sum (s:=S) outside
  have low := sum_le_sum (s:=E) inside
  rw [sum_const,nsmul_eq_mul] at high low
  rw [hs.sum_neighbors E S] at low
  have sz : (S.card:ℝ) ≤ Q := by exact_mod_cast (card_le_card core_subset).trans (hd x)
  have pos : 0 < (1-8*a)*Q := by
    have hq : 0 < (Q:ℝ) := by
      by_contra! bad
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) bad,big]
    exact mul_pos (by linarith) hq
  apply le_of_mul_le_mul_right _ pos
  refine low.trans (high.trans ?_)
  refine (mul_le_mul_of_nonneg_right sz (by positivity : 0 ≤ 6*a*Q)).trans ?_
  linarith only [mul_nonneg (show 0 ≤ 1-56*a by linarith)
    (mul_nonneg ha.le (sq_nonneg (Q:ℝ)))]
end
end PCF
end

-- === Conjectures.PCFBlockMaximal ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
structure Centers (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ)
    (I : Finset V) : Prop where
  rigid : ∀ x ∈ I, Rigid N A Q a x
  disjoint : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (core N A Q a x) (core N A Q a y)
  meet : ∀ z, Rigid N A Q a z → ∃ x ∈ I, ¬ Disjoint (core N A Q a x) (core N A Q a z)
variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}
theorem centers_exist [Fintype V] (hd : ∀ v, (N v).card ≤ Q)
    (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q) :
    ∃ I, Centers N A Q a I := by
  classical
  let D := core N A Q a
  let P (I : Finset V) := (∀ x ∈ I, Rigid N A Q a x) ∧
    (∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (D x) (D y))
  let F := univ.filter P
  have ne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [P]⟩⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image F card ne
  obtain ⟨hr,disj⟩ := (mem_filter.mp hI).2
  refine ⟨I,hr,disj,?_⟩
  intro z hz
  by_contra! none
  have out : z ∉ I := by
    intro inside
    have hQ : 0 < (Q:ℝ) := by
      by_contra! bad
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) bad,big]
    have pos := lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-4*a) hQ)
      (hz.core_size (hd z) ha small big)
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp pos)
    exact disjoint_left.mp (none z inside) hv hv
  have valid : insert z I ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hz
      exact hr v hv
    intro i hi j hj hne
    rcases mem_insert.mp hi with rfl|hi'
    · rcases mem_insert.mp hj with rfl|hj'
      · exact absurd rfl hne
      exact (none _ hj').symm
    rcases mem_insert.mp hj with rfl|hj'
    · exact none i hi'
    exact disj i hi' j hj' hne
  have := hmax _ valid
  rw [card_insert_of_notMem out] at this
  omega
end
end PCF
end

-- === Conjectures.PCFBlockDisjoint ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}
theorem Centers.assign [Fintype V] {I : Finset V} (h : Centers N A Q a I) :
    ∃ E : V → Finset V,
      (∀ i ∈ I, Disjoint (core N A Q a i) (E i)) ∧
      (∀ i ∈ I, ∀ z ∈ E i, ¬ Disjoint (core N A Q a i) (core N A Q a z)) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (core N A Q a i ∪ E i) (core N A Q a j ∪ E j)) ∧
      (∀ z, Rigid N A Q a z → ∃ i ∈ I, z ∈ core N A Q a i ∪ E i) := by
  classical
  let f (z : V) (hz : Rigid N A Q a z) := (h.meet z hz).choose
  let E (i : V) := univ.filter fun z =>
    (∀ j ∈ I, z ∉ core N A Q a j) ∧ ∃ hz : Rigid N A Q a z, f z hz = i
  have away (i : V) (hi : i ∈ I) (j : V) : Disjoint (core N A Q a i) (E j) :=
    disjoint_left.mpr fun z hz he => (mem_filter.mp he).2.1 i hi hz
  refine ⟨E,fun i hi => away i hi i,?_,?_,?_⟩
  · intro i _ z hz
    obtain ⟨hr,eq⟩ := (mem_filter.mp hz).2.2
    rw [← eq]
    exact (h.meet z hr).choose_spec.2
  · intro i hi j hj hne
    refine disjoint_left.mpr fun z hz hz' => ?_
    rcases mem_union.mp hz with hc|he <;> rcases mem_union.mp hz' with hc'|he'
    · exact disjoint_left.mp (h.disjoint i hi j hj hne) hc hc'
    · exact disjoint_left.mp (away i hi j) hc he'
    · exact disjoint_left.mp (away j hj i) hc' he
    obtain ⟨hr,rfl⟩ := (mem_filter.mp he).2.2
    obtain ⟨hr',eq⟩ := (mem_filter.mp he').2.2
    exact hne eq
  intro z hz
  by_cases hc : ∃ i ∈ I, z ∈ core N A Q a i
  · obtain ⟨i,hi,he⟩ := hc
    exact ⟨i,hi,mem_union_left _ he⟩
  push Not at hc
  exact ⟨f z hz,(h.meet z hz).choose_spec.1,
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hc,hz,rfl⟩)⟩
end
end PCF
end

-- === Conjectures.PCFBlockCover ===
section
namespace PCF
open Finset
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}
theorem Rigid.enlarge (h : Rigid N A Q a x) (hs : Simple N) (hd : ∀ v, (N v).card ≤ Q)
    (lists : ∀ v, (A v).card = Q) (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q)
    (E : Finset V) (disj : Disjoint (core N A Q a x) E)
    (meet : ∀ z ∈ E, ¬ Disjoint (core N A Q a x) (core N A Q a z)) :
    BlockAt N A Q a x (core N A Q a x ∪ E) := by
  let S := core N A Q a x
  have ex (z : V) (hz : z ∈ E) := h.overlap hd lists ha small big (meet z hz)
  have limit := h.append_size hs hd ha small big E disj (fun z hz => (ex z hz).1)
  have bound : ((S ∪ E).card:ℝ) ≤ (1+7*a)*Q := by
    have sz : (S.card:ℝ) ≤ Q := by exact_mod_cast (card_le_card core_subset).trans (hd x)
    rw [card_union_of_disjoint disj,Nat.cast_add]
    linarith only [sz,limit]
  have diff (z : V) (hz : z ∈ S ∪ E) : ((A z \ A x).card:ℝ) ≤ 2*a*Q := by
    rcases mem_union.mp hz with hc|he
    · linarith only [(mem_core.mp hc).2.2,mul_nonneg ha.le (Nat.cast_nonneg Q)]
    exact (ex z he).2
  have den (z : V) (hz : z ∈ S ∪ E) : (1-8*a)*Q ≤ ((N z ∩ (S ∪ E)).card:ℝ) := by
    have sub : N z ∩ S ⊆ N z ∩ (S ∪ E) :=
      inter_subset_inter (Subset.refl _) subset_union_left
    apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
    rcases mem_union.mp hz with hc|he
    · have low : (1-6*a)*Q ≤ ((N z ∩ S).card:ℝ) := h.core_inside hd ha small big hc
      linarith only [low,mul_nonneg ha.le (Nat.cast_nonneg Q)]
    exact (ex z he).1
  refine ⟨bound,diff,den,fun z hz => ?_,fun z hz => ?_⟩
  · have hdeg : ((N z).card:ℝ) ≤ Q := by exact_mod_cast hd z
    have eq := sdiff_size (N z) (S ∪ E)
    change (((N z) \ (S ∪ E)).card:ℝ) ≤ _
    linarith only [eq,hdeg,den z hz]
  have eq := sdiff_size (S ∪ E) (N z)
  rw [inter_comm] at eq
  change (((S ∪ E) \ N z).card:ℝ) ≤ _
  linarith only [eq,bound,den z hz]
theorem blocks_exist [Fintype V] (hs : Simple N) (hd : ∀ v, (N v).card ≤ Q)
    (lists : ∀ v, (A v).card = Q) (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q) :
    ∃ I B, Blocks N A Q a I B := by
  obtain ⟨I,h⟩ := centers_exist (A:=A) hd ha small big
  obtain ⟨E,hdj,meet,disj,cover⟩ := h.assign
  exact ⟨I,fun i => core N A Q a i ∪ E i,
    fun i hi => (h.rigid i hi).enlarge hs hd lists ha small big (E i) (hdj i hi) (meet i hi),
    disj,cover⟩
end
end PCF
end

-- === Conjectures.PCFIdealPalette ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q : ℕ} {a : ℝ} {x y z : V}
def extras (S : Finset V) (n : ℕ) : Finset V :=
  (exists_subset_card_eq (s:=S) (Nat.sub_le S.card n)).choose
def padded (S : Finset V) (L : Finset C) : Finset (C ⊕ V) :=
  liftSet V L ∪ (extras S L.card).map ⟨Sum.inr,Sum.inr_injective⟩
theorem padded_size (S : Finset V) (L : Finset C) :
    (padded S L).card = max L.card S.card := by
  have h : (extras S L.card).card = S.card - L.card :=
    (exists_subset_card_eq (s:=S) (Nat.sub_le S.card L.card)).choose_spec.2
  rw [padded,card_union_of_disjoint,liftSet_card,card_map,h]
  · omega
  refine disjoint_left.mpr fun d hd he => ?_
  obtain ⟨v,_,rfl⟩ := mem_map.mp he
  exact out_liftSet v hd
theorem BlockAt.delta {S : Finset V} (h : BlockAt N A Q a x S) (ha : 0 ≤ a)
    (lists : ∀ v, (A v).card = Q) (hz : z ∈ S) :
    ((liftSet V (A z) \ padded S (A x)).card:ℝ) +
    (padded S (A x) \ liftSet V (A z)).card ≤ 11*a*Q := by
  have sub : liftSet V (A z \ A x) ⊇ liftSet V (A z) \ padded S (A x) := by
    intro d hd
    rcases d with c|v
    · obtain ⟨m,n⟩ := mem_sdiff.mp hd
      exact mem_liftSet.mpr (mem_sdiff.mpr ⟨mem_liftSet.mp m,
        fun e => n (mem_union_left _ (mem_liftSet.mpr e))⟩)
    exact False.elim (out_liftSet v (mem_sdiff.mp hd).1)
  have b := card_le_card sub
  rw [liftSet_card] at b
  have low : ((liftSet V (A z) \ padded S (A x)).card:ℝ) ≤ 2*a*Q :=
    (Nat.cast_le.mpr b).trans (h.lists z hz)
  have big : ((padded S (A x)).card:ℝ) ≤ (1+7*a)*Q := by
    rw [padded_size,lists,Nat.cast_max]
    exact max_le (by linarith only [mul_nonneg ha (Nat.cast_nonneg Q)]) h.size
  have e := sdiff_size (liftSet V (A z)) (padded S (A x))
  have e' := sdiff_size (padded S (A x)) (liftSet V (A z))
  rw [liftSet_card,lists,inter_comm] at e
  linarith only [low,e,e',big]
end
end PCF
end

-- === Conjectures.PCFIdealFiber ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {Ω V D : Type} [Fintype Ω] {F : Ω → V → Option D}
  {S T : Finset V} {ω ν : Ω}
def Agrees (F : Ω → V → Option D) (S : Finset V) (ω ν : Ω) :=
  ∀ i ∈ S, F ω i = F ν i
omit [Fintype Ω] in
theorem Agrees.symm (h : Agrees F S ω ν) : Agrees F S ν ω :=
  fun i hi => (h i hi).symm
def viewFiber (F : Ω → V → Option D) (S : Finset V) (ω : Ω) : Finset Ω :=
  univ.filter (Agrees F S ω)
theorem mem_fiber : ν ∈ viewFiber F S ω ↔ Agrees F S ω ν := by simp [viewFiber]
theorem Agrees.fiber_eq (h : Agrees F S ω ν) : viewFiber F S ω = viewFiber F S ν := by
  ext ρ
  rw [mem_fiber,mem_fiber]
  exact ⟨fun k i hi => (h i hi).symm.trans (k i hi), fun k i hi => (h i hi).trans (k i hi)⟩
theorem fiber_pos (F : Ω → V → Option D) (S : Finset V) (ω : Ω) :
    0 < ((viewFiber F S ω).card:ℝ) := by
  have h : 0 < (viewFiber F S ω).card := card_pos.mpr ⟨ω,mem_fiber.mpr (fun _ _ => rfl)⟩
  exact_mod_cast h
def exposed (F : Ω → V → Option D) (S : Finset V) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ((viewFiber F S ω).card:ℝ)⁻¹ * ∑ ν ∈ viewFiber F S ω, f ν
theorem Agrees.exposed_eq (h : Agrees F S ω ν) (f : Ω → ℝ) :
    exposed F S f ω = exposed F S f ν := by rw [exposed,exposed,h.fiber_eq]
theorem exposed_empty (F : Ω → V → Option D) (f : Ω → ℝ) (ω : Ω) :
    exposed F ∅ f ω = avg f := by
  have e : viewFiber F ∅ ω = univ := by ext; simp [mem_fiber,Agrees]
  rw [exposed,e,card_univ,avg_eq]
theorem exposed_fixed {f : Ω → ℝ} (h : ∀ ν, Agrees F S ω ν → f ν = f ω) :
    exposed F S f ω = f ω := by
  rw [exposed,sum_congr rfl (fun ν hn => h ν (mem_fiber.mp hn)),sum_const,nsmul_eq_mul,
    inv_mul_cancel_left₀ (fiber_pos F S ω).ne']
theorem exposed_sum (f g : Ω → ℝ) (hg : ∀ ω ν, Agrees F S ω ν → g ω = g ν) :
    ∑ ω, g ω * exposed F S f ω = ∑ ω, g ω * f ω := by
  simp only [exposed,viewFiber,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ν _
  have pair (ω : Ω) : g ω * (((viewFiber F S ω).card:ℝ)⁻¹ *
        (if Agrees F S ω ν then f ν else 0)) =
      if Agrees F S ν ω then ((viewFiber F S ν).card:ℝ)⁻¹ * (g ν * f ν) else 0 := by
    by_cases h : Agrees F S ω ν
    · rw [if_pos h,if_pos h.symm,h.fiber_eq,hg ω ν h,mul_left_comm]
    · rw [if_neg h,if_neg (fun e => h (Agrees.symm e)),mul_zero,mul_zero]
  change (∑ ω, g ω * (((viewFiber F S ω).card:ℝ)⁻¹ *
    (if Agrees F S ω ν then f ν else 0))) = g ν * f ν
  simp only [pair,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel_left₀ (fiber_pos F S ν).ne' _
end
end PCF
end

-- === Conjectures.PCFIdealExpose ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {Ω V D : Type} [Fintype Ω] {F : Ω → V → Option D}
  {S T : Finset V} {ω ν : Ω}
theorem exposed_tower (sub : S ⊆ T) (F : Ω → V → Option D) (f : Ω → ℝ) (ω : Ω) :
    exposed F S (exposed F T f) ω = exposed F S f ω := by
  let w (ν : Ω) : ℝ := if Agrees F S ω ν then 1 else 0
  have hw (ρ ν : Ω) (e : Agrees F T ρ ν) : w ρ = w ν := by
    have eq : Agrees F S ω ρ ↔ Agrees F S ω ν :=
      ⟨fun h i hi => (h i hi).trans (e i (sub hi)),
       fun h i hi => (h i hi).trans (e i (sub hi)).symm⟩
    simp only [w,eq]
  rw [exposed,exposed]
  congr 1
  simpa only [w,ite_mul,one_mul,zero_mul,← sum_filter,viewFiber] using exposed_sum f w hw
theorem exposed_diff {f g : Ω → ℝ} {d : ℝ} (h : ∀ ν ∈ viewFiber F S ω, |f ν - g ν| ≤ d) :
    |exposed F S f ω - exposed F S g ω| ≤ d := by
  have pos := fiber_pos F S ω
  rw [exposed,exposed,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pos),
    ← sum_sub_distrib]
  have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul] at b
  exact (mul_le_mul_of_nonneg_left b (inv_pos.mpr pos).le).trans_eq
    (inv_mul_cancel_left₀ pos.ne' d)
theorem exposed_increment (sub : S ⊆ T) {f : Ω → ℝ} {d : ℝ}
    (h : ∀ ω ν, Agrees F S ω ν → |exposed F T f ω - exposed F T f ν| ≤ d) (ω : Ω) :
    |exposed F T f ω - exposed F S f ω| ≤ d := by
  have b := exposed_diff (F:=F) (S:=S) (ω:=ω)
    (f:=fun _ => exposed F T f ω) (g:=exposed F T f) (d:=d)
    (fun ν hn => h ω ν (mem_fiber.mp hn))
  rwa [exposed_tower sub,exposed_fixed (fun _ _ => rfl)] at b
end
end PCF
end

-- === Conjectures.PCFIdealMGF ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {Ω V D : Type} [Fintype Ω] {F : Ω → V → Option D}
  {S T : Finset V} {ω ν : Ω}
theorem exposure_point {z y t : ℝ} (h : |z-y| ≤ 4) (ht : 0 ≤ t) (small : t*4 ≤ 1) :
    exp (t*z) ≤ exp (t*y) * exp (16*t^2) + (t*exp (t*y))*z - (t*exp (t*y))*y := by
  have b : |t*(z-y)| ≤ t*4 := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left h ht
  have v := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at v
  have lim := (abs_le.mp (abs_exp_sub_one_sub_id_le (b.trans small))).2
  have a : exp (t*(z-y)) ≤ exp (16*t^2) + t*(z-y) := by
    linarith only [v,lim,add_one_le_exp (16*t^2)]
  have fin := mul_le_mul_of_nonneg_left a (exp_pos (t*y)).le
  rw [← exp_add, show t*y+t*(z-y) = t*z by ring] at fin
  exact fin.trans_eq (by ring)
theorem exposure_step {f : Ω → ℝ} (sub : S ⊆ T)
    (h : ∀ ω, |exposed F T f ω - exposed F S f ω| ≤ 4) {t : ℝ} (ht : 0 ≤ t)
    (small : t*4 ≤ 1) :
    avg (fun ω => exp (t*exposed F T f ω)) ≤
    avg (fun ω => exp (t*exposed F S f ω)) * exp (16*t^2) := by
  let w (ω : Ω) := t*exp (t*exposed F S f ω)
  have hw (ρ ν : Ω) (eq : Agrees F S ρ ν) : w ρ = w ν := by
    unfold w; rw [eq.exposed_eq]
  have hw' (ρ ν : Ω) (eq : Agrees F T ρ ν) : w ρ = w ν :=
    hw _ _ (fun i hi => eq i (sub hi))
  rw [avg_eq,avg_eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum (s:=univ) fun ω _ => exposure_point (h ω) ht small).trans_eq ?_
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,exposed_sum f w hw',exposed_sum f w hw,
    add_sub_cancel_right]
end
end PCF
end

-- === Conjectures.PCFIdealDefs ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
structure System (V D : Type) where
  group : V → Finset V
  colors : V → Finset D
  member : ∀ v, v ∈ group v
  same : ∀ {u v}, u ∈ group v → group u = group v ∧ colors u = colors v
  size : ∀ v, (group v).card ≤ (colors v).card
def System.remaining (M : System V D) (f : V → Option D) (v : V) : Finset D :=
  (M.colors v).filter fun c => ∀ y ∈ M.group v, f y ≠ some c
structure System.Valid (M : System V D) (f : V → Option D) : Prop where
  listed : ∀ v c, f v = some c → c ∈ M.colors v
  inj : ∀ v, ∀ y ∈ M.group v, ∀ c, f v = some c → f y = some c → y = v
variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}
omit [DecidableEq V] [DecidableEq D] in
theorem System.symm (h : y ∈ M.group x) : x ∈ M.group y :=
  (M.same h).1.symm ▸ M.member x
omit [DecidableEq V] [DecidableEq D] in
theorem System.together (h : y ∈ M.group x) : y ∈ M.group v ↔ x ∈ M.group v := by
  rw [show y ∈ M.group v ↔ v ∈ M.group y from ⟨System.symm,System.symm⟩,
    (M.same h).1]
  exact ⟨System.symm,System.symm⟩
omit [DecidableEq V] in
theorem System.mem_remaining : c ∈ M.remaining f v ↔
    c ∈ M.colors v ∧ ∀ y ∈ M.group v, f y ≠ some c := mem_filter
variable [Fintype D]
def System.insert (M : System V D) (ω : V → Equiv.Perm D) (f : V → Option D) (v : V) :=
  Function.update f v (pick (M.remaining f v) (ω v))
def System.ideal (M : System V D) (l : List V) (ω : V → Equiv.Perm D) :=
  l.foldl (M.insert ω) (fun _ => none)
end
end PCF
end

-- === Conjectures.PCFIdealValid ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}
theorem System.room (M : System V D) (hv : f v = none) : (M.remaining f v).Nonempty := by
  by_contra bad
  have hit (c : D) (hc : c ∈ M.colors v) : ∃ y ∈ (M.group v).erase v, f y = some c := by
    by_contra! miss
    refine bad ⟨c,mem_remaining.mpr ⟨hc,?_⟩⟩
    intro y hy
    by_cases eq : y = v
    · simp [eq,hv]
    exact miss y (mem_erase.mpr ⟨eq,hy⟩)
  have sub : (M.colors v).image (fun c => some c) ⊆ ((M.group v).erase v).image f := by
    intro _ hm
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr (hit c hc)
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective (f:=@Option.some D) _ (fun _ _ h => Option.some.inj h)] at le
  exact (card_erase_lt_of_mem (M.member v)).not_ge ((M.size v).trans le)
variable [Fintype D]
theorem System.Valid.insert (h : M.Valid f) (ω : V → Equiv.Perm D) (v : V) :
    M.Valid (M.insert ω f v) := by
  constructor
  · intro z c e
    by_cases eq : z = v
    · subst z
      rw [System.insert,Function.update_self] at e
      exact (mem_remaining.mp (pick_mem e)).1
    exact h.listed z c (by simpa [System.insert,eq] using e)
  intro z y hy c ez ey
  by_cases eq : z = v
  · subst z
    rw [System.insert,Function.update_self] at ez
    by_contra ne
    exact (mem_remaining.mp (pick_mem ez)).2 y hy (by simpa [System.insert,ne] using ey)
  have hz : f z = some c := by simpa [System.insert,eq] using ez
  by_cases e : y = v
  · subst y
    rw [System.insert,Function.update_self] at ey
    exact ((mem_remaining.mp (pick_mem ey)).2 z (System.symm hy) hz).elim
  exact h.inj _ _ hy c hz (by simpa [System.insert,e] using ey)
end
end PCF
end

-- === Conjectures.PCFIdealRun ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}
variable [Fintype D]
theorem System.Valid.run (h : M.Valid f) (l : List V) (ω : V → Equiv.Perm D) :
    M.Valid (l.foldl (M.insert ω) f) := by
  induction l generalizing f with
  | nil => exact h
  | cons z l ih => exact ih (h.insert ω z)
theorem System.ideal_valid (M : System V D) (l : List V) (ω : V → Equiv.Perm D) :
    M.Valid (M.ideal l ω) :=
  System.Valid.run (f:=fun _ => none) ⟨by simp,by simp⟩ l ω
theorem System.run_off (M : System V D) (l : List V) (ω : V → Equiv.Perm D)
    (f : V → Option D) (v : V) (hv : v ∉ l) :
    l.foldl (M.insert ω) f v = f v := by
  induction l generalizing f with
  | nil => rfl
  | cons z l ih =>
    simp only [List.mem_cons,not_or] at hv
    rw [List.foldl_cons,ih _ hv.2]
    exact Function.update_of_ne hv.1 _ _
theorem System.run_uses (M : System V D) (ω : V → Equiv.Perm D)
    {l : List V} (nd : l.Nodup) (fresh : ∀ v ∈ l, f v = none) (hv : v ∈ l) :
    ∃ c, l.foldl (M.insert ω) f v = some c := by
  induction l generalizing f with
  | nil => simp at hv
  | cons z l ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl|hv
    · rw [M.run_off l ω _ _ out,System.insert,Function.update_self]
      obtain ⟨c,_,hc⟩ := pick_exists (M.room (fresh _ (List.mem_cons.mpr (Or.inl rfl)))) (ω v)
      exact ⟨c,hc⟩
    refine ih nd' (fun i hi => ?_) hv
    have ne : i ≠ z := by rintro rfl; exact out hi
    rw [System.insert,Function.update_of_ne ne]
    exact fresh _ (List.mem_cons_of_mem _ hi)
theorem System.ideal_uses (M : System V D) {l : List V} (nd : l.Nodup)
    (ω : V → Equiv.Perm D) (hv : v ∈ l) : ∃ c, M.ideal l ω v = some c :=
  M.run_uses (f:=fun _ => none) ω nd (fun _ _ => rfl) hv
end
end PCF
end

-- === Conjectures.PCFIdealChoice ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}
omit [DecidableEq D] in
def System.rename (M : System V D) (x : V) (e : Equiv.Perm D) (f : V → Option D)
    (v : V) : Option D :=
  if v ∈ M.group x then (f v).map e.symm else f v
omit [DecidableEq D] in
def System.ranks (M : System V D) (x : V) (e : Equiv.Perm D) : Equiv.Perm (V → Equiv.Perm D) :=
  Equiv.piCongrRight fun i => if i ∈ M.group x then reorder e else Equiv.refl _
omit [DecidableEq D] [DecidableEq V] in
theorem map_some (o : Option D) (e : Equiv.Perm D) (c : D) :
    o.map e.symm = some c ↔ o = some (e c) := by
  cases o <;> simp [Equiv.symm_apply_eq]
theorem System.remaining_rename (M : System V D) (x : V) (e : Equiv.Perm D)
    (he : ∀ c, c ∈ M.colors x ↔ e c ∈ M.colors x) (f : V → Option D) (v : V)
    (hv : v ∈ M.group x) (c : D) :
    c ∈ M.remaining (M.rename x e f) v ↔ e c ∈ M.remaining f v := by
  rw [mem_remaining,mem_remaining,(M.same hv).2,he]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  have hm := (System.together hy).mpr hv
  rw [rename,if_pos hm,Ne,Ne,map_some]
variable [Fintype D]
theorem System.insert_rename (M : System V D) (x : V) (e : Equiv.Perm D)
    (he : ∀ c, c ∈ M.colors x ↔ e c ∈ M.colors x) (f : V → Option D) (v : V)
    (ω : V → Equiv.Perm D) :
    M.insert (M.ranks x e ω) (M.rename x e f) v = M.rename x e (M.insert ω f v) := by
  funext i
  by_cases hi : i = v
  · subst i
    unfold System.insert
    rw [Function.update_self]
    by_cases hv : v ∈ M.group x
    · have eq : M.ranks x e ω v = reorder e (ω v) := by simp [ranks,hv]
      rw [eq,System.rename,if_pos hv,Function.update_self]
      apply Option.ext
      intro c
      exact (pick_reorder e (M.remaining_rename x e he f v hv)).trans (map_some _ e c).symm
    have eq : M.ranks x e ω v = ω v := by simp [ranks,hv]
    have rem : M.remaining (M.rename x e f) v = M.remaining f v := by
      ext c
      rw [mem_remaining,mem_remaining]
      apply and_congr_right
      intro _
      exact forall_congr' fun y => forall_congr' fun hy => by
        rw [System.rename,if_neg (mt (System.together hy).mp hv)]
    rw [eq,rem,System.rename,if_neg hv,Function.update_self]
  simp [System.insert,System.rename,hi]
end
end PCF
end

-- === Conjectures.PCFIdealLaw ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
variable {Ω : Type}
variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}
structure System.Law (M : System V D) (F : Ω → V → Option D) : Prop where
  valid : ∀ ω, M.Valid (F ω)
  full : ∀ ω x, ∃ c, F ω x = some c
  swap : ∀ x, ∀ c ∈ M.colors x, ∀ d ∈ M.colors x, ∃ e : Equiv.Perm Ω,
    ∀ ω y, F (e ω) y = if y ∈ M.group x then (F ω y).map (Equiv.swap c d) else F ω y
variable [Fintype D]
theorem System.run_rename (M : System V D) (x : V) (e : Equiv.Perm D)
    (he : ∀ c, c ∈ M.colors x ↔ e c ∈ M.colors x) (l : List V)
    (f : V → Option D) (ω : V → Equiv.Perm D) :
    l.foldl (M.insert (M.ranks x e ω)) (M.rename x e f) =
      M.rename x e (l.foldl (M.insert ω) f) := by
  induction l generalizing f with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldl_cons,List.foldl_cons,M.insert_rename x e he,ih]
theorem System.ideal_law (M : System V D) (l : List V) (nd : l.Nodup) (full : ∀ v, v ∈ l) :
    M.Law (M.ideal l) := by
  refine ⟨M.ideal_valid l,fun ω x => M.ideal_uses nd ω (full x),?_⟩
  intro x c hc d hd
  let τ := Equiv.swap c d
  refine ⟨M.ranks x τ, fun ω y => ?_⟩
  have empty : M.rename x τ (fun _ => none) = (fun _ => none) := by
    funext i; simp [rename]
  have eq := M.run_rename x τ (swap_mem hc hd) l (fun _ => none) ω
  rw [empty] at eq
  unfold ideal
  rw [eq,rename]
  simp only [τ,Equiv.symm_swap]
end
end PCF
end

-- === Conjectures.PCFIdealVariation ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
def lossCount (F : Ω → V → Option D) (U : Finset V) (ω : Ω) :=
  -((singles (F ω) U).card : ℝ)
omit [Fintype Ω] in
theorem System.Law.swap_loss (h : M.Law F) {ρ ν : Ω} (U : Finset V)
    (he : ∀ i, F ν i = if i ∈ M.group x then (F ρ i).map (Equiv.swap c d) else F ρ i) :
    |lossCount F U ρ - lossCount F U ν| ≤ 4 := by
  let X := (M.group x).filter fun i => F ρ i = some c ∨ F ρ i = some d
  have inj : Set.InjOn (F ρ) ↑X := by
    intro i hi j hj e
    obtain ⟨a,ha⟩ := h.full ρ i
    apply (h.valid ρ).inj j i _ a (e.symm.trans ha) ha
    rw [(M.same (mem_filter.mp hj).1).1]
    exact (mem_filter.mp hi).1
  have size : X.card ≤ 2 := by
    have sub : X.image (F ρ) ⊆ {some c, some d} := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      simpa only [mem_insert,mem_singleton] using (mem_filter.mp hi).2
    rw [← card_image_of_injOn inj]
    refine (card_le_card sub).trans ?_
    exact (card_insert_le _ _).trans (by simp)
  have eq (i : V) (_ : i ∈ U) (hi : i ∉ X) : F ρ i = F ν i := by
    rw [he]
    split
    · rename_i hi'
      obtain ⟨a,ha⟩ := h.full ρ i
      have ac : a ≠ c := by
        rintro rfl
        exact hi (mem_filter.mpr ⟨hi',Or.inl ha⟩)
      have ad : a ≠ d := by
        rintro rfl
        exact hi (mem_filter.mpr ⟨hi',Or.inr ha⟩)
      rw [ha,Option.map_some,Equiv.swap_apply_of_ne_of_ne ac ad]
    rfl
  have b : ((singles (F ρ) U).card:ℝ) ≤ (singles (F ν) U).card + 4 := by
    exact_mod_cast (show (singles (F ρ) U).card ≤ (singles (F ν) U).card + 4 from
      (singles_loss eq).trans (by omega))
  have a : ((singles (F ν) U).card:ℝ) ≤ (singles (F ρ) U).card + 4 := by
    exact_mod_cast (show (singles (F ν) U).card ≤ (singles (F ρ) U).card + 4 from
      (singles_loss (fun i hi hX => (eq i hi hX).symm)).trans (by omega))
  unfold lossCount
  rw [abs_le]
  constructor <;> linarith only [a,b]
end
end PCF
end

-- === Conjectures.PCFIdealSwap ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
theorem System.Law.swap_exposed (h : M.Law F) {S : Finset V} {ω ν : Ω}
    (x : V) (U : Finset V) (eq : Agrees F S ω ν) :
    |exposed F (Insert.insert x S) (lossCount F U) ω - exposed F (Insert.insert x S) (lossCount F U) ν| ≤ 4 := by
  obtain ⟨c,hc⟩ := h.full ω x
  obtain ⟨d,hd⟩ := h.full ν x
  obtain ⟨e,he⟩ := h.swap x c ((h.valid ω).listed _ _ hc) d ((h.valid ν).listed _ _ hd)
  have extn : Agrees F (Insert.insert x S) (e ω) ν := by
    intro i hi
    rw [he]
    by_cases hx : i = x
    · subst i
      simp [M.member,hc,hd]
    have eh := eq i ((mem_insert.mp hi).resolve_left hx)
    by_cases m : i ∈ M.group x
    · obtain ⟨a,ha⟩ := h.full ω i
      have ac : a ≠ c := fun u =>
        hx ((h.valid ω).inj x i m c hc (ha.trans (congrArg some u)))
      have ad : a ≠ d := fun u =>
        hx ((h.valid ν).inj x i m d hd (eh.symm.trans (ha.trans (congrArg some u))))
      rw [if_pos m,← eh,ha,Option.map_some,Equiv.swap_apply_of_ne_of_ne ac ad]
    rw [if_neg m,eh]
  have perm (ρ : Ω) : ρ ∈ viewFiber F (Insert.insert x S) ω ↔ e ρ ∈ viewFiber F (Insert.insert x S) ν := by
    rw [← extn.fiber_eq,mem_fiber,mem_fiber]
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    obtain ⟨a,ha⟩ := h.full ω i
    obtain ⟨b,hb⟩ := h.full ρ i
    rw [he,he,ha,hb]
    by_cases m : i ∈ M.group x <;> simp [m]
  have trans (f : Ω → ℝ) : exposed F (Insert.insert x S) (fun ρ => f (e ρ)) ω =
      exposed F (Insert.insert x S) f ν := by
    rw [exposed,exposed,card_equiv e perm]
    congr 1
    exact sum_equiv e perm (fun _ _ => rfl)
  rw [← trans]
  exact exposed_diff (fun ρ _ => h.swap_loss U (he ρ))
end
end PCF
end

-- === Conjectures.PCFIdealConcentration ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
theorem System.Law.moment [Nonempty Ω] (h : M.Law F) (U : Finset V)
    {t : ℝ} (ht : 0 ≤ t) (small : t*4 ≤ 1) :
    avg (fun ω => exp (t * lossCount F U ω)) ≤
      exp (t*avg (lossCount F U) + 16*t^2*U.card) := by
  let f := lossCount F U
  have bound (S : Finset V) : avg (fun ω => exp (t * exposed F S f ω)) ≤
      exp (t*avg f + 16*t^2*S.card) := by
    induction S using Finset.induction_on with
    | empty => simp [exposed_empty,avg_const]
    | @insert x S hx ih =>
      have sub : S ⊆ Insert.insert x S := subset_insert x S
      have inc := exposed_increment sub (fun _ _ eq => h.swap_exposed x U eq)
      refine (exposure_step sub inc ht small).trans ?_
      refine (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans_eq ?_
      rw [← exp_add,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
  have finish (ω : Ω) : exposed F U f ω = f ω := by
    apply exposed_fixed
    intro ν eq
    have a : (singles (F ω) U).card ≤ (singles (F ν) U).card := by
      simpa using singles_loss (X:=∅) (fun i hi _ => eq i hi)
    have b : (singles (F ν) U).card ≤ (singles (F ω) U).card := by
      simpa using singles_loss (X:=∅) (fun i hi _ => (eq i hi).symm)
    unfold f lossCount
    rw [le_antisymm a b]
  simpa only [finish] using bound U
end
end PCF
end

-- === Conjectures.PCFIdealSymmetry ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
theorem System.Law.partition (h : M.Law F) (x : V) (E : Ω → Prop) :
    (∑ c ∈ M.colors x, prob (fun ω => E ω ∧ F ω x = some c)) = prob E := by
  unfold prob
  rw [← avg_sum]
  congr 1
  funext ω
  obtain ⟨c,hc⟩ := h.full ω x
  have mem := (h.valid ω).listed x c hc
  by_cases a : E ω
  · simp [hc,a,mem]
  simp [a]
theorem System.Law.uniform (h : M.Law F) (hc : c ∈ M.colors x)
    {E : Ω → Prop} (outside : ∀ ω ω', (∀ i, i ∉ M.group x → F ω i = F ω' i) → (E ω ↔ E ω')) :
    ((M.colors x).card:ℝ) * prob (fun ω => E ω ∧ F ω x = some c) = prob E := by
  rw [← h.partition x E, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨e,he⟩ := h.swap x c hc d hd
  rw [← prob_equiv e (fun ω => E ω ∧ F ω x = some c)]
  congr 1
  funext ω
  apply propext
  refine and_congr (outside _ _ ?_) ?_
  · intro i hi
    rw [he,if_neg hi]
  rw [he,if_pos (M.member x)]
  simpa [Equiv.symm_swap] using map_some (F ω x) (Equiv.swap c d) c
theorem System.Law.color_le (h : M.Law F) (cap : Q ≤ (M.colors x).card)
    (c : D) {E : Ω → Prop}
    (outside : ∀ ω ω', (∀ i, i ∉ M.group x → F ω i = F ω' i) → (E ω ↔ E ω')) :
    (Q:ℝ) * prob (fun ω => E ω ∧ F ω x = some c) ≤ prob E := by
  by_cases hc : c ∈ M.colors x
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast cap :
      (Q:ℝ) ≤ (M.colors x).card) (prob_nonneg _)).trans_eq (h.uniform hc outside)
  have empty (ω : Ω) : F ω x ≠ some c := fun eq => hc ((h.valid ω).listed x c eq)
  have z : prob (fun ω => E ω ∧ F ω x = some c) = 0 := by
    simp [prob,avg_eq,empty]
  rw [z,mul_zero]
  exact prob_nonneg _
end
end PCF
end

-- === Conjectures.PCFIdealEvent ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
def avoids (F : Ω → V → Option D) (x : V) (S : Finset V) (ω : Ω) : Prop :=
  ∀ i ∈ S, F ω i ≠ F ω x
theorem System.Law.collide (h : M.Law F) (cap : Q ≤ (M.colors y).card)
    (distinct : x ∉ M.group y) {S : Finset V} (outside : ∀ i ∈ S, i ∉ M.group y) :
    (Q:ℝ) * prob (fun ω => avoids F x S ω ∧ F ω y = F ω x) ≤ prob (avoids F x S) := by
  rw [← h.partition x _, ← h.partition x (avoids F x S),mul_sum]
  refine sum_le_sum fun c _ => ?_
  let E : Ω → Prop := fun ω => avoids F x S ω ∧ F ω x = some c
  have e : (fun ω => (avoids F x S ω ∧ F ω y = F ω x) ∧ F ω x = some c) =
      (fun ω => E ω ∧ F ω y = some c) := by
    funext ω
    unfold E
    by_cases hc : F ω x = some c <;> simp [hc]
  rw [e]
  apply h.color_le cap
  intro ω ω' eq
  unfold E avoids
  rw [eq x distinct]
  refine and_congr_left fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun hi => by rw [eq i (outside i hi)]
theorem System.Law.miss (h : M.Law F) (pos : 0 < Q) {S T : Finset V}
    (cap : ∀ y ∈ T, Q ≤ (M.colors y).card)
    (distinct : ∀ y ∈ T, x ∉ M.group y)
    (outside : ∀ y ∈ T, ∀ i ∈ S, i ∉ M.group y) :
    (1-(T.card:ℝ)/Q) * prob (avoids F x S) ≤ prob (avoids F x (S ∪ T)) := by
  let E (y : V) (ω : Ω) := avoids F x S ω ∧ F ω y = F ω x
  let B (ω : Ω) := ∃ y ∈ T, E y ω
  have bad : (Q:ℝ) * prob B ≤ T.card * prob (avoids F x S) := by
    refine le_trans (mul_le_mul_of_nonneg_left (prob_exists T E) (Nat.cast_nonneg Q)) ?_
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => h.collide (cap y hy) (distinct y hy) (outside y hy)
  have low : prob (avoids F x S) ≤ prob (avoids F x (S ∪ T)) + prob B := by
    refine le_trans (prob_mono ?_) (prob_or _ _)
    intro ω hw
    by_cases b : B ω
    · exact Or.inr b
    refine Or.inl fun i hi eq => ?_
    rcases mem_union.mp hi with a|a
    · exact hw i a eq
    exact b ⟨i,a,hw,eq⟩
  have qp : 0 < (Q:ℝ) := by exact_mod_cast pos
  apply le_of_mul_le_mul_right _ qp
  rw [show (1-(T.card:ℝ)/Q) * prob (avoids F x S) * Q =
    (Q-(T.card:ℝ))*prob (avoids F x S) by field_simp]
  linarith only [bad,mul_le_mul_of_nonneg_right low qp.le]
omit [DecidableEq V] [DecidableEq D] in
theorem prob_avoids_empty [Nonempty Ω] (F : Ω → V → Option D) (x : V) :
    prob (avoids F x ∅) = 1 := by
  simp [prob,avoids,avg_const]
end
end PCF
end

-- === Conjectures.PCFIdealSingle ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
theorem System.Law.single (h : M.Law F) {U : Finset V} (hx : x ∈ U) :
    prob (avoids F x (U \ M.group x)) ≤ prob (fun ω => x ∈ singles (F ω) U) := by
  refine prob_mono fun ω avoid => ?_
  obtain ⟨c,hc⟩ := h.full ω x
  refine mem_filter.mpr ⟨hx,by simp [hc],fun y hy eq => ?_⟩
  by_cases same : y ∈ M.group x
  · exact (h.valid ω).inj _ _ same _ hc (eq.trans hc)
  exact (avoid y (mem_sdiff.mpr ⟨hy,same⟩) eq).elim
theorem expected_singletons (F : Ω → V → Option D) (U : Finset V) :
    avg (fun ω => ((singles (F ω) U).card:ℝ)) =
      ∑ i ∈ U, prob (fun ω => i ∈ singles (F ω) U) := by
  unfold prob
  rw [← avg_sum]
  congr 1
  funext ω
  have e : U.filter (fun i => i ∈ singles (F ω) U) = singles (F ω) U := by
    ext i
    simp [singles]
  have aux : (∑ i ∈ U, if i ∈ singles (F ω) U then (1:ℝ) else 0) =
      (singles (F ω) U).card := by rw [← sum_filter,e]; simp
  rw [← aux]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ singles (F ω) U <;> simp [h]
end
end PCF
end

-- === Conjectures.PCFIdealLarge ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
theorem System.Law.large [Nonempty Ω] (h : M.Law F) (pos : 0 < Q)
    {U : Finset V} (len : U.card ≤ Q) (cap : ∀ y ∈ U, Q ≤ (M.colors y).card)
    (large : Q ≤ 2*(U ∩ M.group y).card) :
    (Q:ℝ)/4 ≤ avg (fun ω => ((singles (F ω) U).card:ℝ)) := by
  have each (x : V) (hx : x ∈ U ∩ M.group y) :
      1/2 ≤ prob (fun ω => x ∈ singles (F ω) U) := by
    have eq := (M.same (mem_inter.mp hx).2).1
    let T := U \ M.group x
    have sub : T ⊆ U := sdiff_subset
    have gap : ∀ z ∈ T, x ∉ M.group z :=
      fun _ hz e => (mem_sdiff.mp hz).2 (System.symm e)
    have miss := h.miss pos (fun z hz => cap z (sub hz)) gap
      (S:=∅) (by simp)
    rw [prob_avoids_empty,mul_one,empty_union] at miss
    refine le_trans ?_ (miss.trans (h.single (mem_inter.mp hx).1))
    have sz : 2*T.card ≤ Q := by
      unfold T
      rw [eq]
      have := card_sdiff_add_card_inter U (M.group y)
      omega
    have hs : 2*(T.card:ℝ) ≤ Q := by exact_mod_cast sz
    have le : (T.card:ℝ)/Q ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hs])
    linarith only [le]
  have lower := sum_le_sum (s:=U ∩ M.group y) each
  rw [sum_const,nsmul_eq_mul] at lower
  rw [expected_singletons]
  refine le_trans ?_ (le_trans lower (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun _ _ _ => prob_nonneg _)))
  have size : (Q:ℝ) ≤ 2*(U ∩ M.group y).card := by exact_mod_cast large
  linarith only [size]
end
end PCF
end

-- === Conjectures.PCFIdealMiss ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
private theorem exp_miss {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ 1/2) :
    exp (-2*u) ≤ 1-u := by
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*u)) (show 0 ≤ 1-u by linarith)
  nlinarith only [h,mul_nonneg hu (sub_nonneg.mpr hl)]
theorem System.Law.avoid_many [Nonempty Ω] (h : M.Law F) (pos : 0 < Q)
    {U : Finset V} (cap : ∀ y ∈ U, Q ≤ (M.colors y).card)
    (small : ∀ y ∈ U, 2*(U ∩ M.group y).card ≤ Q)
    (S : Finset V) (sub : S ⊆ U) (distinct : ∀ y ∈ S, x ∉ M.group y) :
    exp (-2*((S.card:ℝ)/Q)) ≤ prob (avoids F x S) := by
  induction S using Finset.strongInductionOn with
  | _ S rec =>
    by_cases ne : S.Nonempty
    · obtain ⟨y,hy⟩ := ne
      let T := S ∩ M.group y
      have nt : T.Nonempty := ⟨y,mem_inter.mpr ⟨hy,M.member _⟩⟩
      have st : T ⊆ S := inter_subset_left
      have ss : S \ T ⊆ S := sdiff_subset
      have ih := rec _ (sdiff_ssubset st nt) (ss.trans sub) (fun i hi => distinct i (ss hi))
      have outside : ∀ z ∈ T, ∀ i ∈ S \ T, i ∉ M.group z := by
        intro z hz i hi
        rw [(M.same (mem_inter.mp hz).2).1]
        exact fun e => (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨ss hi,e⟩)
      have lim := h.miss pos (fun z hz => cap z (sub (st hz)))
        (fun z hz => distinct z (st hz)) outside
      rw [sdiff_union_of_subset st] at lim
      have ht : 2*T.card ≤ Q := (Nat.mul_le_mul_left 2
        (card_le_card (inter_subset_inter sub (Subset.refl _)))).trans (small y (sub hy))
      have size : (T.card:ℝ)/Q ≤ 1/2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        norm_num
        rw [mul_comm]
        exact_mod_cast ht
      have eq : (S.card:ℝ) = T.card + ((S \ T).card:ℝ) := by
        rw [add_comm]
        exact_mod_cast (card_sdiff_add_card_eq_card st).symm
      rw [eq,add_div,mul_add,exp_add]
      exact (mul_le_mul (exp_miss (by positivity) size) ih (exp_pos _).le (by linarith)).trans lim
    rw [not_nonempty_iff_eq_empty.mp ne,prob_avoids_empty]
    simp
end
end PCF
end

-- === Conjectures.PCFIdealSmall ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
theorem System.Law.small [Nonempty Ω] (h : M.Law F) (pos : 0 < Q)
    {U : Finset V} (len : U.card ≤ Q) (cap : ∀ y ∈ U, Q ≤ (M.colors y).card)
    (small : ∀ y ∈ U, 2*(U ∩ M.group y).card ≤ Q) :
    (33/250:ℝ)*U.card ≤ avg (fun ω => ((singles (F ω) U).card:ℝ)) := by
  have base : 33/250 ≤ exp (-2) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),show (2:ℝ) = 1+1 by norm_num,exp_add]
    have p := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2
    linarith only [p]
  have each (x : V) (hx : x ∈ U) : 33/250 ≤ prob (fun ω => x ∈ singles (F ω) U) := by
    have lim := h.avoid_many (x:=x) pos cap small (U \ M.group x) sdiff_subset
      (fun y hy e => (mem_sdiff.mp hy).2 (System.symm e))
    have sz : ((U \ M.group x).card:ℝ)/Q ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < Q)).mpr
      rw [one_mul]
      exact_mod_cast (card_le_card (show U \ M.group x ⊆ U from sdiff_subset)).trans len
    refine le_trans base (le_trans (exp_le_exp.mpr ?_) (lim.trans (h.single hx)))
    linarith only [sz]
  rw [expected_singletons]
  simpa [mul_comm] using sum_le_sum (s:=U) each
end
end PCF
end

-- === Conjectures.PCFIdealMean ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
theorem System.Law.mean [Nonempty Ω] (h : M.Law F) {s : ℕ} {U : Finset V}
    (hs : U.card ≤ s) (hu : 99*s ≤ 100*U.card) (hq : s ≤ Q) (pos : 0 < Q)
    (cap : ∀ v ∈ U, Q ≤ (M.colors v).card) :
    (13/100:ℝ)*s ≤ avg (fun ω => ((singles (F ω) U).card:ℝ)) := by
  by_cases sm : ∀ v ∈ U, 2*(U ∩ M.group v).card ≤ Q
  · have enough : 99*(s:ℝ) ≤ 100*U.card := by exact_mod_cast hu
    linarith only [h.small pos (hs.trans hq) cap sm,enough,Nat.cast_nonneg (α:=ℝ) s]
  push Not at sm
  obtain ⟨y,_,hy⟩ := sm
  have q : (s:ℝ) ≤ Q := by exact_mod_cast hq
  linarith only [h.large pos (hs.trans hq) cap hy.le,q,Nat.cast_nonneg (α:=ℝ) s]
end
end PCF
end

-- === Conjectures.PCFIdealLower ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D]
open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}
theorem System.Law.lower [Nonempty Ω] (h : M.Law F) {s : ℕ} {U : Finset V}
    (hs : U.card ≤ s) (hu : 99*s ≤ 100*U.card) (hq : s ≤ Q) (pos : 0 < Q)
    (cap : ∀ v ∈ U, Q ≤ (M.colors v).card) :
    prob (fun ω => ((singles (F ω) U).card:ℝ) < (s:ℝ)/10) ≤ exp (-(s:ℝ)/10000000) := by
  have bound := prob_exp (f:=lossCount F U) (t:=1/2000) (b:=(s:ℝ)/50)
    (by norm_num) (h.moment U (by norm_num) (by norm_num))
  refine le_trans (prob_mono ?_) (bound.trans (exp_le_exp.mpr ?_))
  · intro ω he
    unfold lossCount
    rw [avg_neg]
    linarith only [h.mean hs hu hq pos cap,he,Nat.cast_nonneg (α:=ℝ) s]
  have n : (U.card:ℝ) ≤ s := by exact_mod_cast hs
  linarith only [n,Nat.cast_nonneg (α:=ℝ) s]
theorem System.lower [Fintype V] [Fintype D] (M : System V D) (l : List V)
    (nd : l.Nodup) (full : ∀ v, v ∈ l) (U : Finset V) (s Q : ℕ)
    (hs : U.card ≤ s) (hu : 99*s ≤ 100*U.card) (hq : s ≤ Q) (pos : 0 < Q)
    (cap : ∀ v ∈ U, Q ≤ (M.colors v).card) :
    prob (fun ω => ((singles (M.ideal l ω) U).card:ℝ) < (s:ℝ)/10) ≤
      exp (-(s:ℝ)/10000000) :=
  (M.ideal_law l nd full).lower hs hu hq pos cap
end
end PCF
end

-- === Conjectures.PCFBlockFamily ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q : ℕ} {a : ℝ} {x y z : V}
theorem Blocks.system (h : Blocks N A Q a I B) :
    ∃ M : System V (C ⊕ V), ∀ i ∈ I, ∀ v ∈ B i,
      M.group v = B i ∧ M.colors v = padded (B i) (A i) := by
  let d (v : V) : Finset V × Finset (C ⊕ V) :=
    if hv : ∃ i ∈ I, v ∈ B i then
      (B hv.choose,padded (B hv.choose) (A hv.choose)) else ({v},{Sum.inr v})
  have pair (i : V) (hi : i ∈ I) (v : V) (hv : v ∈ B i) :
      d v = (B i,padded (B i) (A i)) := by
    have a : ∃ j ∈ I, v ∈ B j := ⟨i,hi,hv⟩
    have e : a.choose = i := by
      by_contra ne
      exact disjoint_left.mp (h.disjoint _ a.choose_spec.1 _ hi ne) a.choose_spec.2 hv
    unfold d; rw [dif_pos a,e]
  have prop (v : V) : v ∈ (d v).1 ∧ (∀ u ∈ (d v).1, d u = d v) ∧
      (d v).1.card ≤ (d v).2.card := by
    by_cases m : ∃ i ∈ I, v ∈ B i
    · obtain ⟨i,hi,hv⟩ := m
      rw [pair i hi v hv]
      exact ⟨hv,pair i hi,by simp [padded_size]⟩
    have e : d v = ({v},{Sum.inr v}) := by simp [d,m]
    rw [e]
    exact ⟨by simp,fun u hu => by rw [mem_singleton.mp hu, e],by simp⟩
  refine ⟨⟨fun v => (d v).1,fun v => (d v).2,fun v => (prop v).1,?_,
    fun v => (prop v).2.2⟩,?_⟩
  · intro u v hu
    exact Prod.mk.inj (show ((d u).1,(d u).2) = ((d v).1,(d v).2) from (prop v).2.1 u hu)
  intro i hi v hv
  exact Prod.mk.inj (show ((d v).1,(d v).2) = (B i,padded (B i) (A i)) from pair i hi v hv)
end
end PCF
end

-- === Conjectures.PCFCoupleTrial ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
structure Coupling (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ)
    (I : Finset V) (B : V → Finset V) (f : V → Option C) (σ : V → Fin R)
    (q : ℕ) (T : Finset V) (E : Tape V C → Prop) : Prop where
  blocks : Blocks N A Q a I B
  lists : ∀ x, (A x).card = Q
  short : T.card ≤ Q
  covered : 99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ)
  first : ((proposers f T).card:ℝ) ≤ (T.card:ℝ)/1000
  late : ((left f σ q T).card:ℝ) ≤ (T.card:ℝ)/1000
  drop : ∀ ω, ¬ E ω → ((holes (stage N A f σ ω q) (past f σ q T)).card:ℝ) ≤ (T.card:ℝ)/1000
  initial : ∀ j ∈ I, (T ∩ B j).Nonempty → ((proposers f (B j)).card:ℝ) ≤ a*Q
  rounds : ∀ j ∈ I, (T ∩ B j).Nonempty → ∀ i < q, ((slot f σ i (B j)).card:ℝ) ≤ a*Q
  losses : ∀ ω, ¬ E ω → ∀ j ∈ I, (T ∩ B j).Nonempty → ∀ i ≤ q,
    ((holes (stage N A f σ ω i) (past f σ i (B j))).card:ℝ) ≤ a*Q
  spare : ∀ ω, ¬ E ω → ∀ j ∈ I, (T ∩ B j).Nonempty → ∀ i < q,
    ∀ x ∈ slot f σ i (B j), (Q:ℝ)/20000 ≤ ((PCF.spare N A (stage N A f σ ω i) x).card:ℝ)
end
end PCF
end

-- === Conjectures.PCFFineCoupling ===
section
namespace PCF
open Finset Real
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {T : Finset V} {Q R q m r J : ℕ} {a α ε : ℝ} {f : V → Option C} {σ : V → Fin R}
theorem Fine.coupling (h : Fine N A I B f σ Q a α ε T)
    (scale : Scale a α ε R q m r J) (degree : ∀ i, (N i).card ≤ Q)
    (lists : ∀ i, (A i).card = Q) (blocks : Blocks N A Q a I B) (hs : T.card ≤ Q)
    (covered : 99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ)) :
    Coupling N A Q a I B f σ q T (lossEvent N A I B f σ T Q r J ε) := by
  have : NeZero R := ⟨scale.rpos.ne'⟩
  have hε := scale.pos
  have hα := Fine.alpha_bound scale
  have he := scale.small
  have he' : ε^2 ≤ ε := by nlinarith
  have hA := Fine.alpha_a scale
  have hq := scale.qr.trans scale.rR
  refine ⟨blocks,lists,hs,covered,?_,?_,?_,?_,?_,?_,?_⟩
  · refine h.first.trans ?_
    rw [mul_comm (2*α),← mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · refine (h.test.left_upper le_rfl q hq).trans ?_
    rw [← mul_one_div (T.card:ℝ),mul_comm (T.card:ℝ),scale.q_time]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro ω good
    refine (Fine.loss_holes good scale.qr).trans ?_
    rw [← mul_one_div,mul_comm (T.card:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro j hj meet
    exact (h.group j hj meet).2.1.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  · intro j hj meet i hi
    refine ((h.group j hj meet).1.slot_upper' (Fine.block_size blocks scale.asmall hj)
      (by linarith) i (hi.trans_le hq)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Fine.mesh_a scale) (Nat.cast_nonneg _)
  · intro ω good j hj meet i hi
    exact (Fine.block_holes good hj meet (hi.trans scale.qr)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · intro ω _ j hj meet i hi x hx
    have hx' := (mem_filter.mp hx).1
    have heq : (i:ℝ)/R ≤ (q:ℝ)/R :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le) (by positivity)
    have ht : 1/10000 ≤ 1 - (i:ℝ)/R := by linarith only [heq,scale.q_time]
    have ini := (h.group j hj meet).2.2 x hx'
    refine le_trans ?_ (ini.lower (lists x) (degree x) hε he ω i (hi.le.trans hq)
      (by linarith))
    rw [← mul_one_div,mul_comm (Q:ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2*(1/10000))
      (mul_le_mul (by linarith) ht (by norm_num) (by linarith))
end
end PCF
end

-- === Conjectures.PCFCoupleOrder ===
section
namespace PCF
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {R : ℕ} {σ : V → Fin R} {x y : V}
structure Chronology (σ : V → Fin R) where
  order : List V
  unique : order.Nodup
  full : ∀ x, x ∈ order
  time : ∀ x y, order.idxOf x < order.idxOf y → (σ x).val ≤ (σ y).val
theorem chronology [Fintype V] (σ : V → Fin R) : Nonempty (Chronology σ) := by
  let s : List V := univ.toList
  let r (x y : V) := decide ((σ x).val ≤ (σ y).val)
  let l := s.mergeSort r
  have perm : l.Perm s := List.mergeSort_perm s r
  have all (x : V) : x ∈ l := by rw [perm.mem_iff]; simp [s]
  refine ⟨l,perm.nodup_iff.mpr (nodup_toList _),all,?_⟩
  intro x y lt
  have pair : l.Pairwise (fun x y => r x y = true) := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [r,decide_eq_true_eq]
      exact le_trans
    intro a b
    simpa [r] using le_total (σ a).val (σ b).val
  have hx := List.idxOf_lt_length_iff.mpr (all x)
  have hy := List.idxOf_lt_length_iff.mpr (all y)
  have eq := List.pairwise_iff_get.mp pair ⟨_,hx⟩ ⟨_,hy⟩ lt
  simpa only [List.get_eq_getElem,List.getElem_idxOf,r,decide_eq_true_eq] using eq
def Chronology.rank (L : Chronology σ) (x : V) := L.order.idxOf x
def Chronology.prior (L : Chronology σ) (x : V) := L.order.take (L.rank x)
theorem Chronology.mem_prior (L : Chronology σ) : y ∈ L.prior x ↔ L.rank y < L.rank x :=
  List.mem_take_iff_idxOf_lt (L.full y)
theorem Chronology.inj (L : Chronology σ) : Function.Injective L.rank :=
  fun x _ e => (List.idxOf_inj (L.full x)).mp e
theorem Chronology.earlier (L : Chronology σ) (lt : (σ y).val < (σ x).val) :
    L.rank y < L.rank x := by
  by_contra! le
  rcases le.eq_or_lt with e|e
  · exact (not_le.mpr lt) (by rw [L.inj e])
  exact (not_le.mpr lt) (L.time x y e)
end
end PCF
end

-- === Conjectures.PCFCoupleBefore ===
section
namespace PCF
open Finset
noncomputable section
variable {V D : Type} [DecidableEq V] [DecidableEq D] [Fintype D]
  {R : ℕ} {σ : V → Fin R} {x y : V}
theorem Chronology.cut (L : Chronology σ) (x : V) :
    ∃ t, L.order = L.prior x ++ x :: t := by
  have ix := List.idxOf_lt_length_iff.mpr (L.full x)
  have e := List.take_append_drop (L.order.idxOf x) L.order
  rw [List.drop_eq_getElem_cons ix,List.getElem_idxOf] at e
  exact ⟨_,e.symm⟩
theorem Chronology.ideal_at (L : Chronology σ) (M : System V D) (ω : V → Equiv.Perm D)
    (x : V) : M.ideal L.order ω x =
      pick (M.remaining (M.ideal (L.prior x) ω) x) (ω x) := by
  obtain ⟨t,e⟩ := L.cut x
  have n := L.unique
  rw [e] at n
  have off := (List.nodup_cons.mp (List.nodup_append'.mp n).2.1).1
  rw [e,System.ideal,List.foldl_append,List.foldl_cons,M.run_off t ω _ x off,
    System.insert,Function.update_self]
  rfl
theorem Chronology.ideal_old (L : Chronology σ) (M : System V D) (ω : V → Equiv.Perm D)
    (h : L.rank y < L.rank x) : M.ideal (L.prior x) ω y = M.ideal L.order ω y := by
  obtain ⟨t,e⟩ := L.cut x
  have n := L.unique
  rw [e] at n
  have off : y ∉ x :: t := List.disjoint_of_nodup_append n (L.mem_prior.mpr h)
  rw [e,System.ideal,System.ideal,List.foldl_append,M.run_off _ ω _ _ off]
theorem Chronology.ideal_new (L : Chronology σ) (M : System V D) (ω : V → Equiv.Perm D)
    (h : L.rank x ≤ L.rank y) : M.ideal (L.prior x) ω y = none :=
  M.run_off _ ω _ y (fun e => (not_lt.mpr h) (L.mem_prior.mp e))
theorem System.ideal_read (M : System V D) (l : List V) (u v : V → Equiv.Perm D)
    (e : ∀ x ∈ l, u x = v x) : M.ideal l u = M.ideal l v := by
  suffices ∀ f, l.foldl (M.insert u) f = l.foldl (M.insert v) f from this _
  induction l with
  | nil => exact fun _ => rfl
  | cons y l ih =>
    intro f
    rw [List.foldl_cons,List.foldl_cons,ih (fun x hx => e x (List.mem_cons_of_mem y hx))]
    rw [System.insert,System.insert,e y List.mem_cons_self]
end
end PCF
end

-- === Conjectures.PCFCoupleEvents ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}
structure Forecast (r : V → ℕ) (W : Type) where
  event : V → (V → W) → W → Prop
  earlier : ∀ x u v, (∀ y, r y < r x → u y = v y) → event x u = event x v
def Forecast.rate (P : Forecast r W) (x : V) (u : V → W) := prob (P.event x u)
def Forecast.hits (P : Forecast r W) (S : Finset V) (u : V → W) :=
  S.filter fun x => P.event x u (u x)
def Forecast.increment (P : Forecast r W) (x : V) (u : V → W) :=
  (if P.event x u (u x) then (1:ℝ) else 0) - P.rate x u
omit [Nonempty W] [DecidableEq V] in
theorem Forecast.sum_increment (P : Forecast r W) (S : Finset V) (u : V → W) :
    ∑ x ∈ S, P.increment x u = ((P.hits S u).card:ℝ) - ∑ x ∈ S, P.rate x u := by
  simp only [increment,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hits]
omit [Fintype W] [Nonempty W] in
theorem Forecast.mix_eq (P : Forecast r W) (u v : V → W) (x : V) (le : r y ≤ r x) :
    P.event y (mix {x} u v) = P.event y u := by
  apply P.earlier
  intro i hi
  have ne : i ≠ x := fun e => (not_lt.mpr le) (e ▸ hi)
  simp [mix,ne]
omit [Nonempty W] in
theorem Forecast.mix_old (P : Forecast r W) (u v : V → W) (x : V) (lt : r y < r x) :
    P.increment y (mix {x} u v) = P.increment y u := by
  have ne : y ≠ x := fun e => (ne_of_lt lt) (congrArg r e)
  unfold increment rate
  simp only [P.mix_eq u v x lt.le]
  simp [mix,ne]
omit [Nonempty W] in
theorem Forecast.mix_new (P : Forecast r W) (u v : V → W) (x : V) :
    P.increment x (mix {x} u v) =
    (if P.event x u (v x) then (1:ℝ) else 0) - P.rate x u := by
  unfold increment rate
  simp only [P.mix_eq u v x le_rfl]
  simp [mix]
end
end PCF
end

-- === Conjectures.PCFCoupleIdeal ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
def Chronology.actual (_L : Chronology σ) (N : V → Finset V) (A : V → Finset C)
    (f : V → Option C) (x : V) (ω : Tape V C) :=
  liftSet V (spare N A (stage N A f σ ω (σ x).val) x)
def Chronology.pool (L : Chronology σ) (M : System V (C ⊕ V)) (x : V) (ω : Tape V C) :=
  M.remaining (M.ideal (L.prior x) ω) x
def Chronology.conflict (L : Chronology σ) (M : System V (C ⊕ V)) (N : V → Finset V)
    (A : V → Finset C) (f : V → Option C) : Forecast L.rank (Equiv.Perm (C ⊕ V)) where
  event x u w := pick (L.actual N A f x u) w ≠ pick (L.pool M x u) w
  earlier x u v h := by
    have old : stage N A f σ u (σ x).val = stage N A f σ v (σ x).val :=
      stage_read u v (fun y hy => h y (L.earlier (mem_filter.mp hy).2.2))
    have prev := M.ideal_read (L.prior x) u v (fun y hy => h y (L.mem_prior.mp hy))
    simp only [actual,pool,old,prev]
theorem Chronology.matches (L : Chronology σ) {S : Finset V} (hx : x ∈ S)
    (ok : x ∉ (L.conflict M N A f).hits S ω) :
    M.ideal L.order ω x =
    (select (spare N A (stage N A f σ ω (σ x).val) x) (ω x)).map Sum.inl := by
  rw [← pick_lift,L.ideal_at]
  exact (not_ne_iff.mp (fun ne => ok (mem_filter.mpr ⟨hx,ne⟩))).symm
end
end PCF
end

-- === Conjectures.PCFCouplePartial ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
theorem stage_after_slot (lt : (σ x).val < i) :
    stage N A f σ ω i x = stage N A f σ ω ((σ x).val + 1) x := by
  induction i, lt using Nat.le_induction with
  | base => rfl
  | succ i le ih =>
    have out : x ∉ slot f σ i univ := by
      intro m
      have := (mem_filter.mp m).2.2
      omega
    rw [stage,updateRound,if_neg out,ih]
theorem stage_matches_bid (fresh : f x = none) (lt : (σ x).val < i)
    (kept : stage N A f σ ω i x ≠ none) :
    stage N A f σ ω i x = select (spare N A (stage N A f σ ω (σ x).val) x) (ω x) := by
  have m : x ∈ slot f σ (σ x).val univ := mem_filter.mpr ⟨mem_univ _,fresh,rfl⟩
  rw [stage_after_slot lt,stage,updateRound,if_pos m] at kept ⊢
  unfold keep at kept ⊢
  split at kept
  · rename_i h
    rw [if_pos h,bids,if_pos m]
  exact False.elim (kept rfl)
theorem Chronology.agreement (L : Chronology σ) {S : Finset V} (hx : x ∈ S)
    (ok : x ∉ (L.conflict M N A f).hits S ω)
    (fresh : f x = none) (lt : (σ x).val < i) (kept : stage N A f σ ω i x ≠ none) :
    M.ideal L.order ω x = (stage N A f σ ω i x).map Sum.inl := by
  rw [L.matches hx ok,stage_matches_bid fresh lt kept]
end
end PCF
end

-- === Conjectures.PCFCoupleShift ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}
theorem forecast_coin (E : W → Prop) (ht : 0 ≤ t) (small : t ≤ 1) :
    avg (fun w => exp (t*((if E w then (1:ℝ) else 0) - prob E))) ≤ exp (t^2) := by
  let d (w : W) := (if E w then (1:ℝ) else 0) - prob E
  have z : avg d = 0 := by
    have e : d = fun w => (if E w then (1:ℝ) else 0) + -prob E := by
      funext w; rw [← sub_eq_add_neg]
    rw [e,avg_add,avg_const,← sub_eq_add_neg]
    exact sub_self (prob E)
  have b (w : W) : |t*d w| ≤ t := by
    rw [abs_mul,abs_of_nonneg ht]
    apply mul_le_of_le_one_right ht
    rw [abs_le]
    unfold d
    split <;> constructor <;> linarith only [prob_le_one E,prob_nonneg E]
  have p (w : W) : exp (t*d w) ≤ (1+t^2) + t*d w := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) (b w) 2
    rw [sq_abs] at sq
    linarith only [sq,(abs_le.mp (abs_exp_sub_one_sub_id_le ((b w).trans small))).2]
  refine (avg_mono p).trans ?_
  rw [avg_add,avg_const,avg_mul,z,mul_zero,add_zero,add_comm]
  exact add_one_le_exp _
variable [Fintype V]
theorem Forecast.last (P : Forecast r W) (x : V) (hx : x ∉ S) (before : ∀ y ∈ S, r y < r x)
    (ht : 0 ≤ t) (small : t ≤ 1) :
    avg (fun u => exp (t * ∑ y ∈ insert x S, P.increment y u)) ≤
    exp (t^2) * avg (fun u => exp (t * ∑ y ∈ S, P.increment y u)) := by
  rw [← avg_mix {x},← avg_mul]
  apply avg_mono
  intro u
  let g (w : W) := exp (t*((if P.event x u w then (1:ℝ) else 0) - P.rate x u))
  let b := exp (t * ∑ y ∈ S, P.increment y u)
  have h (v : V → W) : exp (t * ∑ y ∈ insert x S, P.increment y (mix {x} u v)) = b*g (v x) := by
    rw [sum_insert hx,add_comm,mul_add,exp_add,P.mix_new]
    rw [sum_congr rfl (fun y hy => P.mix_old u v x (before y hy))]
  have atx : avg (fun v : V → W => g (v x)) = avg g := by
    simpa using avg_coords {x} (fun _ => g)
  simp only [h,avg_mul,atx]
  rw [mul_comm (exp (t^2))]
  exact mul_le_mul_of_nonneg_left (forecast_coin _ ht small) (exp_pos _).le
end
end PCF
end

-- === Conjectures.PCFCoupleMGF ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}
variable [Fintype V]
theorem Forecast.mgf (P : Forecast r W) (inj : Function.Injective r) (S : Finset V)
    (ht : 0 ≤ t) (small : t ≤ 1) :
    avg (fun u => exp (t * ∑ x ∈ S, P.increment x u)) ≤ exp (t^2*S.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,hx,le⟩ := exists_max_image S r e
      have lt (y : V) (hy : y ∈ S.erase x) : r y < r x :=
        lt_of_le_of_ne (le _ (mem_of_mem_erase hy))
          (fun eq => (mem_erase.mp hy).1 (inj eq))
      have h := P.last x (notMem_erase x S) lt ht small
      rw [insert_erase hx] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hx))
        (exp_pos _).le).trans_eq ?_)
      rw [← exp_add,← show (S.erase x).card + 1 = S.card from card_erase_add_one hx,
        Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    simp [not_nonempty_iff_eq_empty.mp e,avg_const]
theorem Forecast.tail (P : Forecast r W) (inj : Function.Injective r) (S : Finset V)
    (ht : 0 ≤ t) (small : t ≤ 1) (b : ℝ) :
    prob (fun u => (∑ x ∈ S, P.rate x u) + b < ((P.hits S u).card:ℝ)) ≤
      exp (t^2*S.card - t*b) := by
  apply le_of_mul_le_mul_left _ (exp_pos (t*b))
  rw [← exp_add,show t*b + (t^2*S.card-t*b) = t^2*S.card by ring]
  refine (prob_markov _ (fun _ => (exp_pos _).le) _ ?_).trans (P.mgf inj S ht small)
  intro u h
  rw [P.sum_increment]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [h]) ht)
end
end PCF
end

-- === Conjectures.PCFCouplePrefix ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}
def priorSet (r : V → ℕ) (S : Finset V) (x : V) := S.filter fun y => r y < r x
def Forecast.excess (P : Forecast r W) (S : Finset V) (b : ℝ) (u : V → W) :=
  ∃ x ∈ S, (∑ y ∈ priorSet r S x, P.rate y u) + b < ((P.hits (priorSet r S x) u).card:ℝ)
variable {a : ℝ} {Q : ℕ}
variable [Fintype V]
theorem Forecast.excess_prob (P : Forecast r W) (inj : Function.Injective r)
    (ha : 0 < a) (small : a ≤ 1/100) (sz : S.card ≤ 2*Q) :
    prob (P.excess S (a*Q)) ≤ (2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
  let e (x : V) (u : V → W) :=
    (∑ y ∈ priorSet r S x, P.rate y u) + a*Q < ((P.hits (priorSet r S x) u).card:ℝ)
  have step (x : V) : prob (e x) ≤ exp (-(a^2)*Q/10) := by
    have sub : priorSet r S x ⊆ S := filter_subset _ _
    have h : ((priorSet r S x).card:ℝ) ≤ 2*Q := by exact_mod_cast (card_le_card sub).trans sz
    refine (P.tail inj (priorSet r S x) (t:=a/4) (by positivity)
      (by linarith only [small]) (a*Q)).trans (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a),
      mul_nonneg (sq_nonneg a) (Nat.cast_nonneg (α:=ℝ) Q)]
  refine (prob_exists S e).trans ((sum_le_sum (s:=S) fun x _ => step x).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have b : (S.card:ℝ) ≤ 2*Q := by exact_mod_cast sz
  exact mul_le_mul_of_nonneg_right (by linarith only [b]) (exp_pos _).le
end
end PCF
end

-- === Conjectures.PCFCouplePairs ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
def Chronology.mistakes (L : Chronology σ) (M : System V (C ⊕ V)) (N : V → Finset V)
    (A : V → Finset C) (f : V → Option C) (q : ℕ) (S : Finset V) (x : V) (ω : Tape V C) :=
  (L.conflict M N A f).hits (priorSet L.rank (past f σ q S) x) ω
def Chronology.exceptions (L : Chronology σ) (M : System V (C ⊕ V)) (N : V → Finset V)
    (A : V → Finset C) (f : V → Option C) (q : ℕ) (S : Finset V) (x : V) (ω : Tape V C) :=
  proposers f S ∪ slot f σ (σ x).val S ∪
    holes (stage N A f σ ω (σ x).val) (past f σ (σ x).val S) ∪ L.mistakes M N A f q S x ω
theorem Chronology.pair (L : Chronology σ) {S : Finset V} (lt : (σ x).val < q)
    (hy : y ∈ S) (ok : y ∉ L.exceptions M N A f q S x ω) :
    (stage N A f σ ω (σ x).val y).map Sum.inl = M.ideal (L.prior x) ω y := by
  simp only [exceptions,mem_union,not_or] at ok
  obtain ⟨⟨⟨n,m⟩,keep⟩,off⟩ := ok
  have fresh : f y = none := by_contradiction fun h => n (mem_filter.mpr ⟨hy,h⟩)
  have ne : (σ y).val ≠ (σ x).val := fun e => m (mem_filter.mpr ⟨hy,fresh,e⟩)
  rcases ne.lt_or_gt with t|t
  · have le := L.earlier t
    have kept : stage N A f σ ω (σ x).val y ≠ none :=
      fun h => keep (mem_filter.mpr ⟨mem_filter.mpr ⟨hy,fresh,t⟩,h⟩)
    have prev : y ∈ priorSet L.rank (past f σ q S) x :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hy,fresh,t.trans lt⟩,le⟩
    rw [L.ideal_old _ _ le]
    exact (L.agreement prev off fresh t kept).symm
  have outside : y ∉ past f σ (σ x).val univ :=
    fun h => (not_lt.mpr t.le) (mem_filter.mp h).2.2
  rw [stage_eq outside,fresh,Option.map_none,L.ideal_new _ _ (L.earlier t).le]
end
end PCF
end

-- === Conjectures.PCFCoupleCounts ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
theorem Coupling.exceptions (h : Coupling N A Q a I B f σ q T E)
    (L : Chronology σ) (M : System V (C ⊕ V)) (he : ¬ E ω) {j : V}
    (hj : j ∈ I) (test : (T ∩ B j).Nonempty) (lt : (σ x).val < q) :
    ((L.exceptions M N A f q (B j) x ω).card:ℝ) ≤
      3*a*Q + (L.mistakes M N A f q (B j) x ω).card := by
  have union (X Y : Finset V) : ((X ∪ Y).card:ℝ) ≤ (X.card:ℝ) + Y.card :=
    by exact_mod_cast card_union_le X Y
  unfold Chronology.exceptions
  refine (union _ _).trans (add_le_add_left ?_ _)
  refine (union _ _).trans ?_
  have e := add_le_add
    ((union (proposers f (B j)) (slot f σ (σ x).val (B j))).trans
      (add_le_add (h.initial j hj test) (h.rounds j hj test _ lt)))
    (h.losses ω he j hj test _ lt.le)
  exact e.trans_eq (by ring)
end
end PCF
end

-- === Conjectures.PCFCoupleLists ===
section
namespace PCF
open Finset
open scoped Classical
noncomputable section
variable {V C D : Type} [DecidableEq V] [DecidableEq C] [DecidableEq D]
def couplingResidual (A : Finset D) (f : V → Option D) (S : Finset V) :=
  A.filter fun c => ∀ y ∈ S, f y ≠ some c
theorem lift_residual (A : Finset C) (f : V → Option C) (S : Finset V) :
    liftSet V (A \ used A f S) =
      couplingResidual (liftSet V A) (fun y => (f y).map Sum.inl) S := by
  ext z
  rcases z with c|i
  · simp only [mem_liftSet,mem_sdiff,used,mem_filter,couplingResidual]
    constructor
    · rintro ⟨hc,no⟩
      refine ⟨hc,fun y hy eq => no ⟨hc,y,hy,?_⟩⟩
      cases h : f y <;> simp_all
    rintro ⟨hc,no⟩
    refine ⟨hc,fun ⟨_,y,hy,e⟩ => no y hy ?_⟩
    rw [e,Option.map_some]
  simp [couplingResidual]
theorem residual_loss {S T X : Finset V} (A B : Finset D) {f g : V → Option D}
    (ok : ∀ y ∈ S ∩ T, y ∉ X → f y = g y) :
    (couplingResidual A f S \ couplingResidual B g T).card ≤
      (A \ B).card + ((T \ S).card + X.card) := by
  let R := couplingResidual A f S \ couplingResidual B g T
  let c : D ↪ Option D := ⟨some,fun _ _ e => Option.some.inj e⟩
  have sub : R.map c ⊆ (A \ B).map c ∪ ((T \ S) ∪ X).image g := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    obtain ⟨am,fresh⟩ := mem_filter.mp m
    by_cases b : i ∈ B
    · have ex : ∃ y ∈ T, g y = some i := by
        by_contra! all
        exact n (mem_filter.mpr ⟨b,all⟩)
      obtain ⟨y,hy,e⟩ := ex
      apply mem_union_right
      refine mem_image.mpr ⟨y,?_,e⟩
      by_cases h : y ∈ S
      · refine mem_union_right _ (by_contradiction fun nx => ?_)
        exact fresh y h ((ok y (mem_inter.mpr ⟨h,hy⟩) nx).trans e)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
    exact mem_union_left _ (mem_map.mpr ⟨i,mem_sdiff.mpr ⟨am,b⟩,rfl⟩)
  have card := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map,card_map] at card
  exact card.trans (Nat.add_le_add_left (card_image_le.trans (card_union_le _ _)) _)
end
end PCF
end

-- === Conjectures.PCFCoupleDiff ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
theorem Coupling.delta (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (L : Chronology σ) (he : ¬ E ω) {j : V}
    (hj : j ∈ I) (test : (T ∩ B j).Nonempty) (hx : x ∈ B j)
    (group : M.group x = B j) (palette : M.colors x = padded (B j) (A j))
    (lt : (σ x).val < q) :
    ((L.actual N A f x ω \ L.pool M x ω).card:ℝ) +
    (L.pool M x ω \ L.actual N A f x ω).card ≤
      50*a*Q + 2*(L.mistakes M N A f q (B j) x ω).card := by
  let X := L.exceptions M N A f q (B j) x ω
  let g (y : V) := (stage N A f σ ω (σ x).val y).map (Sum.inl (β:=V))
  let u := M.ideal (L.prior x) ω
  let P := liftSet V (A x)
  let D := padded (B j) (A j)
  have eq : L.actual N A f x ω = couplingResidual P g (N x) := lift_residual _ _ _
  have eq' : L.pool M x ω = couplingResidual D u (B j) := by
    rw [Chronology.pool,System.remaining,group,palette]
    rfl
  have one : ((couplingResidual P g (N x) \ couplingResidual D u (B j)).card:ℝ) ≤
      ((P \ D).card:ℝ) + (((B j \ N x).card:ℝ) + X.card) := by
    exact_mod_cast residual_loss (S:=N x) (T:=B j) (X:=X) (f:=g) (g:=u) P D
      (fun _ hy ny => L.pair lt (mem_inter.mp hy).2 ny)
  have two : ((couplingResidual D u (B j) \ couplingResidual P g (N x)).card:ℝ) ≤
      ((D \ P).card:ℝ) + (((N x \ B j).card:ℝ) + X.card) := by
    exact_mod_cast residual_loss (S:=B j) (T:=N x) (X:=X) (f:=u) (g:=g) D P
      (fun _ hy ny => (L.pair lt (mem_inter.mp hy).1 ny).symm)
  have block := h.blocks.block j hj
  rw [eq,eq']
  refine (add_le_add one two).trans ?_
  have ex : (X.card:ℝ) ≤ 3*a*Q + (L.mistakes M N A f q (B j) x ω).card :=
    h.exceptions L M he hj test lt
  have d : ((P \ D).card:ℝ) + (D \ P).card ≤ 11*a*Q := block.delta ha.le h.lists hx
  linarith only [d,ex,block.missing _ hx,block.outside _ hx,
    mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) Q)]
end
end PCF
end

-- === Conjectures.PCFCoupleStep ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
theorem Coupling.step (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (pos : 0 < Q) (L : Chronology σ) (he : ¬ E ω) {j : V}
    (hj : j ∈ I) (test : (T ∩ B j).Nonempty) (hx : x ∈ past f σ q (B j))
    (group : M.group x = B j) (palette : M.colors x = padded (B j) (A j)) :
    (L.conflict M N A f).rate x ω * Q ≤
      1000000*(a*Q + ((L.mistakes M N A f q (B j) x ω).card:ℝ)) := by
  obtain ⟨m,fresh,lt⟩ := mem_filter.mp hx
  have enough : (Q:ℝ)/20000 ≤ ((L.actual N A f x ω).card:ℝ) := by
    rw [Chronology.actual,liftSet_card]
    exact h.spare ω he j hj test _ lt x (mem_filter.mpr ⟨m,fresh,rfl⟩)
  have kp : (0:ℝ) < (L.actual N A f x ω).card := lt_of_lt_of_le (by positivity) enough
  have bound := pick_mismatch (L.actual N A f x ω) (L.pool M x ω)
    (card_pos.mp (Nat.cast_pos.mp kp))
  have step := ((le_div_iff₀ kp).mp bound).trans (h.delta ha L he hj test m group palette lt)
  have low := mul_le_mul_of_nonneg_left enough
    (show 0 ≤ (L.conflict M N A f).rate x ω from prob_nonneg _)
  have s : (L.conflict M N A f).rate x ω * ((L.actual N A f x ω).card:ℝ) ≤
      50*a*Q + 2*(L.mistakes M N A f q (B j) x ω).card := step
  linarith only [low,s,Nat.cast_nonneg (α:=ℝ) (L.mistakes M N A f q (B j) x ω).card]
end
end PCF
end

-- === Conjectures.PCFCoupleBound ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}
theorem prefix_growth (inj : Function.Injective r) (w : V → ℝ) (S : Finset V)
    {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ S, w x ≤ c*(b + ∑ y ∈ priorSet r S x, w y)) :
    b + ∑ y ∈ S, w y ≤ b*(1+c)^S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,hx,le⟩ := exists_max_image S r e
      have eq : priorSet r S x = S.erase x := by
        ext y
        rw [priorSet,mem_filter,mem_erase]
        exact ⟨fun a => ⟨fun p => (ne_of_lt a.2) (congrArg r p),a.1⟩,
          fun a => ⟨a.2,lt_of_le_of_ne (le _ a.2) (fun p => a.1 (inj p))⟩⟩
      have pre (y : V) (hy : y ∈ S.erase x) :
          priorSet r (S.erase x) y = priorSet r S y := by
        ext z
        rw [priorSet,priorSet,mem_filter,mem_filter,mem_erase]
        refine ⟨fun a => ⟨a.1.2,a.2⟩, fun a => ⟨⟨?_,a.1⟩,a.2⟩⟩
        intro ez
        exact (not_lt.mpr (le y (mem_of_mem_erase hy))) (ez ▸ a.2)
      have step := ih _ (erase_ssubset hx) (fun y hy => by
        rw [pre y hy]; exact h y (mem_of_mem_erase hy))
      have last := h x hx
      rw [eq] at last
      rw [← card_erase_add_one hx,pow_succ,← mul_assoc,← add_sum_erase _ w hx]
      linarith only [last,mul_le_mul_of_nonneg_right step (show 0 ≤ 1+c by positivity)]
    simp [not_nonempty_iff_eq_empty.mp e]
end
end PCF
end

-- === Conjectures.PCFCoupleGlobal ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}
omit [Nonempty W] in
theorem Forecast.rare (P : Forecast r W) (inj : Function.Injective r) {a : ℝ} {Q : ℕ}
    (ha : 0 < a) (pos : 0 < Q) (tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000)
    (sz : S.card ≤ 2*Q) (u : V → W) (good : ¬ P.excess S (a*Q) u)
    (step : ∀ x ∈ S, P.rate x u * Q ≤
      1000000*(a*Q + ((P.hits (priorSet r S x) u).card:ℝ))) :
    ∀ x ∈ S, P.rate x u ≤ 1/1000 := by
  let c : ℝ := 1000000/Q
  let w (y : V) := P.rate y u
  have qp : (0:ℝ) < Q := by exact_mod_cast pos
  have cp : 0 ≤ c := by unfold c; positivity
  have eq : c*Q = 1000000 := div_mul_cancel₀ _ qp.ne'
  have recu (x : V) (hx : x ∈ S) :
      w x ≤ c*(2*a*Q + ∑ y ∈ priorSet r S x, w y) := by
    have b : ((P.hits (priorSet r S x) u).card:ℝ) ≤
        (∑ y ∈ priorSet r S x, w y) + a*Q :=
      le_of_not_gt (fun e => good ⟨x,hx,e⟩)
    apply le_of_mul_le_mul_right _ qp
    rw [mul_right_comm,eq]
    exact (step x hx).trans
      (mul_le_mul_of_nonneg_left (by linarith only [b]) (by norm_num))
  have acc := prefix_growth inj w S cp recu
  have power : (1+c)^S.card ≤ exp 2000000 := by
    have h : (S.card:ℝ) ≤ 2*Q := by exact_mod_cast sz
    have up : 1+c ≤ exp c := by rw [add_comm]; exact add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) up _).trans ?_
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right h cp,eq]
  intro x hx
  have sub : priorSet r S x ⊆ S := filter_subset _ _
  have b := sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun _ _ _ => prob_nonneg _)
  refine (recu x hx).trans ((mul_le_mul_of_nonneg_left
    ((add_le_add_right b _).trans acc) cp).trans ?_)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left power (show 0 ≤ 2*a*Q by positivity)) cp).trans ?_
  rw [show c * (2*a*Q*exp 2000000) = c*Q*(2*a*exp 2000000) by ring,eq]
  linarith only [tiny,ha]
end
end PCF
end

-- === Conjectures.PCFCoupleBlock ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
omit [Fintype V] [Fintype C] in
theorem BlockAt.short {S : Finset V} (b : BlockAt N A Q a x S) (small : a ≤ 1/100)
    (f : V → Option C) (σ : V → Fin R) (q : ℕ) : (past f σ q S).card ≤ 2*Q := by
  have h : (S.card:ℝ) ≤ 2*Q := by
    linarith only [b.size,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) Q),
      Nat.cast_nonneg (α:=ℝ) Q]
  exact (card_le_card (filter_subset _ _)).trans (by exact_mod_cast h)
theorem Coupling.rate (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (small : a ≤ 1/100) (pos : 0 < Q)
    (tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000)
    (L : Chronology σ)
    (sys : ∀ j ∈ I, ∀ y ∈ B j, M.group y = B j ∧ M.colors y = padded (B j) (A j))
    (he : ¬ E ω) (hx : x ∈ past f σ q (T ∩ I.biUnion B))
    (dev : ¬ (L.conflict M N A f).excess (past f σ q (M.group x)) (a*Q) ω) :
    (L.conflict M N A f).rate x ω ≤ 1/1000 := by
  obtain ⟨m,cond⟩ := mem_filter.mp hx
  obtain ⟨t,b⟩ := mem_inter.mp m
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp b
  have test : (T ∩ B j).Nonempty := ⟨x,mem_inter.mpr ⟨t,hm⟩⟩
  rw [(sys j hj x hm).1] at dev
  refine (L.conflict M N A f).rare L.inj ha pos tiny
    ((h.blocks.block _ hj).short small f σ q) ω dev ?_ x (mem_filter.mpr ⟨hm,cond⟩)
  intro y hy
  obtain ⟨group,pal⟩ := sys j hj y (mem_filter.mp hy).1
  exact h.step ha pos L he hj test hy group pal
end
end PCF
end

-- === Conjectures.PCFCoupleTail ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
def Chronology.unusual (L : Chronology σ) (M : System V (C ⊕ V)) (N : V → Finset V)
    (A : V → Finset C) (f : V → Option C) (q : ℕ) (U : Finset V) (a : ℝ) (Q : ℕ)
    (ω : Tape V C) :=
  ∃ x ∈ U, (L.conflict M N A f).excess (past f σ q (M.group x)) (a*Q) ω
theorem Coupling.unusual (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (small : a ≤ 1/100) (L : Chronology σ)
    (sys : ∀ j ∈ I, ∀ y ∈ B j, M.group y = B j ∧ M.colors y = padded (B j) (A j)) :
    prob (L.unusual M N A f q (T ∩ I.biUnion B) a Q) ≤
    (T.card:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
  let U := T ∩ I.biUnion B
  let dev (x : V) := (L.conflict M N A f).excess (past f σ q (M.group x)) (a*Q)
  have one (x : V) (hx : x ∈ U) : prob (dev x) ≤ (2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    unfold dev
    rw [(sys j hj x m).1]
    exact (L.conflict M N A f).excess_prob L.inj ha small
      ((h.blocks.block _ hj).short small f σ q)
  refine (prob_exists U dev).trans ((sum_le_sum (s:=U) one).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have le : (U.card:ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity)) (exp_pos _).le
end
end PCF
end

-- === Conjectures.PCFCoupleConcentration ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
theorem Coupling.mismatch (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (small : a ≤ 1/100) (pos : 0 < Q)
    (tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000)
    (L : Chronology σ)
    (sys : ∀ j ∈ I, ∀ y ∈ B j, M.group y = B j ∧ M.colors y = padded (B j) (A j)) :
    prob (fun ω => E ω ∨ (T.card:ℝ)/100 <
      (((L.conflict M N A f).hits (past f σ q (T ∩ I.biUnion B)) ω).card:ℝ)) ≤
      prob E + (T.card:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) +
        exp (-(T.card:ℝ)/10000000) := by
  let U := T ∩ I.biUnion B
  let S := past f σ q U
  let P := L.conflict M N A f
  let bad := L.unusual M N A f q U a Q
  let excess := fun ω => (∑ x ∈ S, P.rate x ω) + (T.card:ℝ)/200 < ((P.hits S ω).card:ℝ)
  have sz : (S.card:ℝ) ≤ T.card :=
    Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans inter_subset_left))
  have tail : prob excess ≤ exp (-(T.card:ℝ)/10000000) := by
    refine (P.tail L.inj S (t:=1/400) (by norm_num) (by norm_num) _).trans
      (exp_le_exp.mpr ?_)
    linarith only [sz,Nat.cast_nonneg (α:=ℝ) T.card]
  have b := h.unusual ha small L sys
  refine le_trans (prob_mono ?_) ((prob_or (fun ω => E ω ∨ bad ω) excess).trans
    (add_le_add ((prob_or E bad).trans (add_le_add_right b _)) tail))
  intro ω many
  by_cases fail : E ω ∨ bad ω
  · exact Or.inl fail
  obtain ⟨he,no⟩ := not_or.mp fail
  replace many := many.resolve_left he
  have lim (x : V) (hx : x ∈ S) : P.rate x ω ≤ 1/1000 :=
    h.rate ha small pos tiny L sys he hx (fun m => no ⟨x,(mem_filter.mp hx).1,m⟩)
  have bound := sum_le_sum (s:=S) lim
  rw [sum_const,nsmul_eq_mul] at bound
  change (T.card:ℝ)/100 < ((P.hits S ω).card:ℝ) at many
  apply Or.inr
  unfold excess
  linarith only [bound,many,sz,Nat.cast_nonneg (α:=ℝ) T.card]
end
end PCF
end

-- === Conjectures.PCFCoupleCompare ===
section
namespace PCF
open Finset
open scoped Classical
noncomputable section
variable {V C D : Type} [DecidableEq V] [DecidableEq C] [DecidableEq D]
theorem lifted_singles (f : V → Option C) (S : Finset V) :
    singles (fun y => (f y).map (Sum.inl (β:=V))) S = singles f S := by
  have eq (i j : V) : (f i).map (Sum.inl (β:=V)) = (f j).map Sum.inl ↔ f i = f j := by
    cases f i <;> cases f j <;> simp
  ext i
  simp only [singles,mem_filter,eq,ne_eq,Option.map_eq_none_iff]
theorem restrict_singles (g : V → Option D) {S T : Finset V} (sub : S ⊆ T) :
    singles (fun y => if y ∈ S then g y else none) T = singles g S := by
  ext i
  simp only [singles,mem_filter]
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    constructor
    · exact fun ⟨_,ne,p⟩ => ⟨hi,ne,fun j hj e => p j (sub hj) (by rw [if_pos hj,e])⟩
    rintro ⟨_,ne,p⟩
    refine ⟨sub hi,ne,fun j hj e => ?_⟩
    by_cases m : j ∈ S
    · rw [if_pos m] at e
      exact p j m e
    rw [if_neg m] at e
    exact False.elim (ne e.symm)
  simp [hi]
theorem compare_singles {S T X : Finset V} (sub : S ⊆ T) {f : V → Option C}
    {g : V → Option (C ⊕ V)} (h : ∀ y ∈ S, y ∉ X → g y = (f y).map Sum.inl) :
    (singles g S).card ≤ (singles f T).card + 2*((T \ S).card + X.card) := by
  rw [← restrict_singles g sub,← lifted_singles f T]
  refine le_trans (singles_loss (X:=(T \ S) ∪ X) ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_union_le _ _)) _)
  intro i hi no
  have m : i ∈ S := by_contradiction fun n => no (mem_union_left _ (mem_sdiff.mpr ⟨hi,n⟩))
  rw [if_pos m]
  exact h _ m (fun n => no (mem_union_right _ n))
end
end PCF
end

-- === Conjectures.PCFCoupleTest ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
theorem Coupling.test (h : Coupling N A Q a I B f σ q T E)
    (L : Chronology σ) (he : ¬ E ω)
    (few : (((L.conflict M N A f).hits (past f σ q (T ∩ I.biUnion B)) ω).card:ℝ) ≤
      (T.card:ℝ)/100)
    (many : (T.card:ℝ)/10 ≤ ((singles (M.ideal L.order ω) (T ∩ I.biUnion B)).card:ℝ)) :
    (T.card:ℝ)/20 ≤ ((singles (stage N A f σ ω q) T).card:ℝ) := by
  let U := T ∩ I.biUnion B
  let g := stage N A f σ ω q
  let H := (L.conflict M N A f).hits (past f σ q U) ω
  let X := proposers f T ∪ left f σ q T ∪ holes g (past f σ q T) ∪ H
  have sub : U ⊆ T := inter_subset_left
  have size : (X.card:ℝ) ≤ 13*(T.card:ℝ)/1000 := by
    have union (A B : Finset V) : ((A ∪ B).card:ℝ) ≤ (A.card:ℝ) + B.card :=
      by exact_mod_cast card_union_le A B
    have b := (union _ H).trans (add_le_add
      ((union _ _).trans (add_le_add ((union _ _).trans (add_le_add h.first h.late))
        (h.drop ω he))) few)
    exact b.trans_eq (by ring)
  have eq (y : V) (hy : y ∈ U) (ny : y ∉ X) :
      M.ideal L.order ω y = (g y).map Sum.inl := by
    simp only [X,mem_union,not_or] at ny
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ny
    have m : y ∈ T := sub hy
    have fresh : f y = none := by_contradiction fun ne => a (mem_filter.mpr ⟨m,ne⟩)
    have lt : (σ y).val < q := lt_of_not_ge fun e => b (mem_filter.mpr ⟨m,fresh,e⟩)
    have keep : g y ≠ none := fun z => c (mem_filter.mpr ⟨mem_filter.mpr ⟨m,fresh,lt⟩,z⟩)
    exact L.agreement (mem_filter.mpr ⟨hy,fresh,lt⟩) d fresh lt keep
  have d : ((T \ U).card:ℝ) + U.card = T.card :=
    by exact_mod_cast card_sdiff_add_card_eq_card sub
  have b : ((singles (M.ideal L.order ω) U).card:ℝ) ≤
      ((singles g T).card:ℝ) + 2*(((T \ U).card:ℝ) + X.card) :=
    by exact_mod_cast compare_singles sub eq
  change (T.card:ℝ)/10 ≤ ((singles (M.ideal L.order ω) U).card:ℝ) at many
  change (T.card:ℝ)/20 ≤ ((singles g T).card:ℝ)
  have cov : 99*(T.card:ℝ) ≤ 100*(U.card:ℝ) := h.covered
  linarith only [size,many,d,b,cov,Nat.cast_nonneg (α:=ℝ) T.card]
end
end PCF
end

-- === Conjectures.PCFCoupleFinish ===
section
namespace PCF
open Finset Real
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}
theorem Coupling.bound (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (small : a ≤ 1/100) (pos : 0 < Q)
    (tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000) :
    prob (fun ω => ((singles (stage N A f σ ω q) T).card:ℝ) < (T.card:ℝ)/20) ≤
      prob E + exp (-(T.card:ℝ)/10000000) + exp (-(T.card:ℝ)/10000000) +
        (T.card:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
  obtain ⟨L⟩ := chronology σ
  obtain ⟨M,sys⟩ := h.blocks.system
  let U := T ∩ I.biUnion B
  have cap (x : V) (hx : x ∈ U) : Q ≤ (M.colors x).card := by
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    rw [(sys j hj _ m).2,padded_size,h.lists]
    exact le_max_left _ _
  have hu : 99*T.card ≤ 100*U.card := by exact_mod_cast h.covered
  have ideal := M.lower L.order L.unique L.full U T.card Q (card_le_card inter_subset_left)
    hu h.short pos cap
  have actual := h.mismatch ha small pos tiny L sys
  refine (prob_mono ?_).trans (((prob_or _ _).trans
    (add_le_add actual ideal)).trans_eq (by ring))
  intro ω fail
  by_contra! none
  obtain ⟨⟨he,low⟩,high⟩ := none
  exact (not_lt.mpr (h.test L he low high)) fail
end
end PCF
end

-- === Conjectures.PCFPerStage ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
variable [NeZero R]
def thinStart (N : V → Finset V) (A : V → Finset C) (I : Finset V) (B : V → Finset V)
    (f : V → Option C) (σ : V → Fin R) (q : ℕ) (T : Finset V) (ω : Tape V C) :=
  99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ) ∧
    ((singles (stage N A f σ ω q) T).card:ℝ) < (T.card:ℝ)/20
omit [NeZero R] in
theorem thin_tail (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (simple : Simple N) (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (blocks : Blocks N A Q a I B) :
    prob (thinStart N A I B f σ q T) ≤
      2*Q*R*exp (-((ε/(100*R))^2/16)*T.card) +
        exp (-(T.card:ℝ)/10000000) + exp (-(T.card:ℝ)/10000000) +
        (T.card:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
  by_cases m : 99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ)
  · have p := (h.coupling z degree lists blocks hs m).bound z.apos z.asmall hq z.tiny
    refine (prob_mono (fun ω e => (show thinStart N A I B f σ q T ω from e).2)).trans
      (p.trans ?_)
    exact add_le_add_left (add_le_add_left (add_le_add_left
      (h.loss_tail z simple degree lists blocks hq hs) _) _) _
  have eq : prob (thinStart N A I B f σ q T) = 0 := by
    simp [prob,thinStart,m,avg_const]
  rw [eq]
  positivity
theorem joint_survival (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C)
    (blocks : Blocks N A Q a I B) (ok : ¬ failsStep N A f σ T ε r ω)
    (start : ¬ thinStart N A I B f σ q T ω) :
    25*ε*T.card ≤ ((singles (stage N A f σ ω r) T).card:ℝ) := by
  have v : ∀ l < r, stepOK N A f σ T (ε/R) l ω :=
    fun l hl => Classical.byContradiction fun n => ok ⟨l,hl,n⟩
  by_cases m : 99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ)
  · apply survive_block z h degree lists hq hs ω v
    exact le_of_not_gt fun e => start ⟨m,e⟩
  exact survive_flex z h degree lists hq hs ω v blocks (not_le.mp m).le
end
end PCF
end

-- === Conjectures.PCFDrawMask ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
private theorem prob_first {D E : Type} [Fintype D] [Fintype E] [Nonempty E]
    (P : D → Prop) : prob (fun z : D × E => P z.1) = prob P := by
  rw [prob_bind]
  unfold prob
  congr 1
  funext x
  by_cases h : P x <;> simp [h,avg_const]
private theorem prob_second {D E : Type} [Fintype D] [Fintype E] [Nonempty D]
    (P : E → Prop) : prob (fun z : D × E => P z.2) = prob P := by
  rw [prob_bind]
  exact avg_const (S := D) (prob P)
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {draw : V → W → Option C}
  {Q k R q m r J : ℕ} {α a ε : ℝ} {f : V → Option C} {u : V → W}
  {σ : V → Fin R} {ω : Tape V C} {S : Finset V}
variable [Fintype W] [Nonempty W]
theorem FirstLaw.mask (h : FirstLaw A Q α draw) (ha : α ≤ 1) (R J : ℕ) [NeZero R] :
    Mask (uniformMask A draw R J) Q (J+1) := by
  refine ⟨uniformMask_size _ _ _ _,?_⟩
  intro x c
  have first : prob (fun w => draw x w = some c) ≤ 1/(Q:ℝ) := by
    by_cases mem : c ∈ A x
    · rw [h.atom _ _ mem]
      exact div_le_div_of_nonneg_right ha (by positivity)
    have no : ∀ w, draw x w ≠ some c := fun w e => mem (h.valid _ _ _ e)
    simp [prob,no,avg_const]
  let P := fun w : W => draw x w = some c
  let T := fun w : Equiv.Perm (C ⊕ V) => Sum.inl c ∈ early (liftSet V (A x)) J w
  have left : prob (fun z : Bundle V C W R => P z.1) ≤ 1/(Q:ℝ) :=
    (prob_first P).le.trans first
  have right : prob (fun z : Bundle V C W R => T z.2.2) ≤ J/(Q:ℝ) := by
    apply (prob_second (fun z : Fin R × Equiv.Perm (C ⊕ V) => T z.2)).le.trans
    apply (prob_second T).le.trans
    simpa only [liftSet_card,h.lists x] using early_prob (liftSet V (A x)) J (Sum.inl c)
  simp only [mem_uniformMask]
  refine (prob_or _ _).trans ((add_le_add left right).trans_eq ?_)
  rw [← add_div,Nat.cast_add,Nat.cast_one,add_comm]
end
end PCF
end

-- === Conjectures.PCFDrawLoss ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {draw : V → W → Option C}
  {Q k R q m r J : ℕ} {α a ε : ℝ} {f : V → Option C} {u : V → W}
  {σ : V → Fin R} {ω : Tape V C} {S : Finset V}
theorem outside_mask (kept : ∀ x c, f x = some c → draw x (u x) = some c)
    (loss : ((trouble A J ω (stage N A f σ ω r) (past f σ r S)).card:ℝ) ≤ ε*S.card) :
    ((S ∩ outOfMask (uniformMask A draw R J) (assemble V C W R ((u,σ),ω))
      (stage N A f σ ω r)).card:ℝ) ≤ ε*S.card := by
  apply le_trans _ loss
  apply Nat.cast_le.mpr
  apply card_le_card
  apply mask_losses _ _ S
  · intro x c e
    exact mem_uniformMask.mpr (.inl (kept x c e))
  intro x c not_late
  exact mem_uniformMask.mpr (.inr (Classical.byContradiction not_late))
theorem final_holes (s : Scale a α ε R q m r J)
    (sched : Scheduled f σ S S.card (ε^2))
    (loss : ((trouble A J ω (stage N A f σ ω r) (past f σ r S)).card:ℝ) ≤ ε*S.card) :
    ((holes (stage N A f σ ω r) S).card:ℝ) ≤ 3*ε*S.card := by
  let _ : NeZero R := ⟨s.rpos.ne'⟩
  have top := sched.left_upper le_rfl r s.rR
  rw [s.r_time] at top
  have cap : ε ≤ 1 := by nlinarith only [s.apos,s.asmall,s.alpha,s.small]
  have pair : ε^2 ≤ ε := pow_le_of_le_one s.pos.le cap (by decide : 2 ≠ 0)
  apply (Nat.cast_le.mpr (stage_holes (N:=N) (A:=A) f σ ω r J S)).trans
  rw [Nat.cast_add]
  linarith only [loss,top,mul_le_mul_of_nonneg_right pair (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
end
end PCF
end

-- === Conjectures.PCFDrawGood ===
section
namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {draw : V → W → Option C}
  {Q k R q m r J : ℕ} {α a ε : ℝ} {f : V → Option C} {u : V → W}
  {σ : V → Fin R} {ω : Tape V C} {S : Finset V}
theorem stage_adequate (s : Scale a α ε R q m r J)
    (kept : ∀ x c, f x = some c → draw x (u x) = some c)
    (sched : Scheduled f σ S S.card (ε^2))
    (sing : 25*ε*S.card ≤ ((singles (stage N A f σ ω r) S).card:ℝ))
    (loss : ((trouble A J ω (stage N A f σ ω r) (past f σ r S)).card:ℝ) ≤ ε*S.card) :
    Sufficient (uniformMask A draw R J) (assemble V C W R ((u,σ),ω))
      (stage N A f σ ω r) S ε :=
  ⟨sing,final_holes s sched loss,outside_mask kept loss⟩
end
end PCF
end

-- === Conjectures.PCFUpper ===
section
namespace PCF
open Real
noncomputable section
def perCost (a ε : ℝ) (R Q s : ℕ) :=
  (R:ℝ)*exp (-((ε/(100*R))^2/16)*s) + 2*Q*R*exp (-((ε/(100*R))^2/16)*s) +
    (2*Q*R*exp (-((ε/(100*R))^2/16)*s) + exp (-(s:ℝ)/10000000) +
      exp (-(s:ℝ)/10000000) + (s:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10))
end
end PCF
end

-- === Conjectures.PCFPerTape ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
variable [NeZero R]
variable {W : Type} [Fintype W] {draw : V → W → Option C}
  {u : V → W} {D : Finset (Finset V)}
theorem per_tape (z : Scale a α ε R q m r J) (d : FirstLaw A Q α draw)
    (h : Fine N A I B (keep N (proposals draw u)) σ Q a α ε T)
    (simple : Simple N) (degree : ∀ x, (N x).card ≤ Q)
    (hs : T.card ≤ Q) (blocks : Blocks N A Q a I B) :
    prob (fun ω : Tape V C =>
      ¬ Sufficient (uniformMask A draw R J) (assemble V C W R ((u,σ),ω))
        (stage N A (keep N (proposals draw u)) σ ω r) T ε) ≤ perCost a ε R Q T.card := by
  let g := keep N (proposals draw u)
  let E := failsStep N A g σ T ε r
  let F := lossEvent N A I B g σ T Q r J ε
  let G := thinStart N A I B g σ q T
  have ub := (prob_or (fun ω => E ω ∨ F ω) G).trans
    (add_le_add_left (prob_or E F) (prob G))
  refine (prob_mono ?_).trans (ub.trans ?_)
  · intro ω bad
    by_contra! no
    exact bad (stage_adequate z (fun x c e => (keep_some.mp e).1) h.test
      (joint_survival z h degree d.lists d.pos hs ω blocks no.1.1 no.2)
      (Fine.loss_good no.1.2))
  · exact add_le_add (add_le_add (failsStep_tail N A g σ T z)
      (h.loss_tail z simple degree d.lists blocks d.pos hs))
      (thin_tail z h simple degree d.lists d.pos hs blocks)
end
end PCF
end

-- === Conjectures.PCFJoint ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}
variable [NeZero R]
variable {W : Type} [Fintype W] [Nonempty W] {draw : V → W → Option C}
  {u : V → W} {D : Finset (Finset V)}
theorem joint_bound (z : Scale a α ε R q m r J) (d : FirstLaw A Q α draw)
    (simple : Simple N) (degree : ∀ x, (N x).card ≤ Q)
    (hs : T.card ≤ Q) (blocks : Blocks N A Q a I B) :
    prob (fun u : V → Bundle V C W R =>
      ¬ Sufficient (uniformMask A draw R J) u (resultColor N A draw r u) T ε) ≤
    prob (fun x : (V → W) × (V → Fin R) =>
      ¬ Fine N A I B (keep N (proposals draw x.1)) x.2 Q a α ε T) + perCost a ε R Q T.card := by
  rw [← prob_equiv (assemble V C W R)]
  refine prob_condition _ _ (by unfold perCost; positivity) ?_
  rintro ⟨u,σ⟩ h
  exact per_tape z d (Classical.byContradiction h) simple degree hs blocks
theorem test_prob {L M : ℕ} {K ξ : ℝ} {T₀ : Finset (Finset V)}
    (z : Scale a α ε R q m r J) (d : FirstLaw A Q α draw)
    (data : Data N A T₀ D Q L M K ξ) (budget : 8*ξ*((J+1:ℕ):ℝ)^4 ≤ ε*log 2)
    (hs : T.card ≤ Q) (blocks : Blocks N A Q a I B) :
    prob (badTest (R:=R) N A D draw r J ε T) ≤
    prob (fun x : (V → W) × (V → Fin R) =>
      ¬ Fine N A I B (keep N (proposals draw x.1)) x.2 Q a α ε T) + perCost a ε R Q T.card +
      exp (-(ε*log 2/2)*T.card) := by
  have m := d.mask (by linarith [z.alpha_max]) R J
  have o := m.overload_bound d.pos data.small data.small_inc data.budget budget T
  have h := joint_bound z d data.simple data.degree hs blocks
  refine (prob_mono ?_).trans ((prob_or _ _).trans (add_le_add h o))
  intro u e
  by_contra! n
  exact e n
end
end PCF
end

-- === Conjectures.PCFConstants ===
section
namespace PCF
open Real
noncomputable section
theorem tail_constants {R : ℕ} {a ε c d : ℝ}
    (hr : 0 < R) (ha : 0 < a) (he : 0 < ε) (hc : 0 < c) (hd : 0 < d) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ d' : ℝ, 0 < d' ∧ ∀ Q s : ℕ, 0 < Q → s ≤ Q →
      d*(Q:ℝ)^3*exp (-c*s) + perCost a ε R Q s + exp (-(ε*log 2/2)*s) ≤
        d'*(Q:ℝ)^3*exp (-c'*s) := by
  let b := (ε/(100*(R:ℝ)))^2/16
  let t := min c (min b (min (1/10000000) (min (a^2/10) (ε*log 2/2))))
  have ht : 0 < t := by
    have hl := log_pos (by norm_num : (1:ℝ) < 2)
    unfold t b
    positivity
  refine ⟨t,ht,d+5*R+6,by positivity,?_⟩
  intro Q s hq hs
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hS : (s:ℝ) ≤ Q := by exact_mod_cast hs
  have h₂ : (Q:ℝ) ≤ (Q:ℝ)^2 := by nlinarith
  have h₃ : (Q:ℝ)^2 ≤ (Q:ℝ)^3 := by
    rw [pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hQ
  have h₄ := hQ.trans (h₂.trans h₃)
  let E := exp (-t*s)
  have bound {u : ℝ} (h : t ≤ u) : exp (-u*s) ≤ E := by
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))
  have h₀ := bound (u:=c) (min_le_left _ _)
  have hb := bound (u:=b) ((min_le_right _ _).trans (min_le_left _ _))
  have hz : exp (-(s:ℝ)/10000000) ≤ E := by
    rw [show -(s:ℝ)/10000000 = -(1/10000000)*(s:ℝ) by ring]
    exact bound ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall : t ≤ min (a^2/10) (ε*log 2/2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he' := bound (hsmall.trans (min_le_right _ _))
  have ha' : exp (-(a^2)*Q/10) ≤ E := by
    rw [show -(a^2)*Q/10 = -(a^2/10)*(Q:ℝ) by ring]
    refine le_trans (exp_le_exp.mpr ?_) (bound (hsmall.trans (min_le_left _ _)))
    exact mul_le_mul_of_nonpos_left hS (neg_nonpos.mpr (by positivity))
  have hcost : (s:ℝ)*(2*(Q:ℝ)+1) ≤ 3*(Q:ℝ)^3 := by
    refine le_trans (mul_le_mul_of_nonneg_right hS (by positivity)) ?_
    linarith only [h₂,h₃]
  unfold perCost
  change _ ≤ (d+5*(R:ℝ)+6)*(Q:ℝ)^3*E
  have hp : 0 ≤ E := (exp_pos _).le
  have hp' : 0 ≤ (R:ℝ)*E := by positivity
  unfold b at hb
  linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ d*(Q:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) R),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(Q:ℝ)*R by positivity),hz,he',
    mul_le_mul hcost ha' (exp_pos _).le (by positivity),
    mul_le_mul_of_nonneg_right h₄ hp',mul_le_mul_of_nonneg_right h₄ hp,
    mul_le_mul_of_nonneg_right (h₂.trans h₃) hp']
end
end PCF
end

-- === Conjectures.PCFPerTest ===
section
namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section
theorem per_test {a α ε : ℝ} {R q m r J : ℕ} (z : Scale a α ε R q m r J) :
    TestBound a α ε R r J := by
  have : NeZero R := ⟨z.rpos.ne'⟩
  obtain ⟨c,hc,d,hd,fine⟩ := fine_tail (R:=R) z.apos z.asmall z.pos z.small z.alpha
  obtain ⟨c',hc',d',hd',bound⟩ := tail_constants z.rpos z.apos z.pos hc hd
  refine ⟨c',d',hc',hd',3,?_⟩
  intro V C W _ _ _ _ _ _ _ N A T D Q L M K ξ draw data law big budget S hs
  obtain ⟨I,B,blocks⟩ := blocks_exist data.simple data.degree data.lists z.apos z.asmall big
  have small := (data.tests S hs).2
  refine (test_prob z law data budget small blocks).trans ?_
  have f := fine law data.simple data.degree blocks S small
  exact (add_le_add_left (add_le_add_left f _) _).trans (bound Q S.card law.pos small)
end
end PCF
end

-- === Conjectures.PCFResult ===
section
namespace PCF
theorem partial_lists :
    ∃ γ ξ K : ℝ, 0 < γ ∧ 0 < ξ ∧ 0 < K ∧ ∃ Q₀ : ℕ, Partial γ ξ K Q₀ := by
  obtain ⟨a,k,R,q,m,r,J,ε,s,hk⟩ := parameters
  obtain ⟨ξ,K,hξ,hK,Q₀,p⟩ := (per_test s).partial_lists s hk
  exact ⟨ε,ξ,K,s.pos,hξ,hK,Q₀,p⟩
theorem sharp_lists :
    ∃ b γ K : ℝ, 0 < b ∧ 0 < γ ∧ 0 < K ∧ ∃ d : ℕ, AnyLists b γ K d ∧ Ordinary b γ K d := by
  obtain ⟨γ,ξ,K,hg,hξ,hK,Q₀,p⟩ := partial_lists
  obtain ⟨b,hb,d,h⟩ := p.lists hg hξ hK
  exact ⟨b,γ,K,hb,hg,hK,d,h.any,h.ordinary⟩
theorem conjecture7 (h : ℕ) (hp : 1 ≤ h) :
    ∃ d : ℕ, ∀ Δ : ℕ, d ≤ Δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) → ∃ c : V → Fin (h*Δ+1),
        (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card := by
  obtain ⟨γ,ξ,K,hg,hξ,hK,Q₀,p⟩ := partial_lists
  exact p.fixed_colors hg hξ hK h hp
theorem conjecture11 :
    ∃ k γ : ℝ, 0 < k ∧ 0 < γ ∧ ∀ Δ δ h : ℕ, k*Real.log Δ ≤ h → (h:ℝ) ≤ γ*δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, δ ≤ (N x).card) → (∀ x, (N x).card ≤ Δ) →
      ∃ c : V → Fin (Δ+1), (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card := by
  obtain ⟨γ,ξ,K,hg,hξ,hK,Q₀,p⟩ := partial_lists
  obtain ⟨k,hk,ok⟩ := p.range_colors hg hξ hK
  exact ⟨k,γ,hk,hg,ok⟩
end PCF
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_04543.main := by
  intro h hh
  obtain ⟨d, hd⟩ := PCF.conjecture7 h hh
  refine ⟨d, fun V _ _ G _ hΔ => ?_⟩
  let N : V → Finset V := fun x => G.neighborFinset x
  have hS : PCF.Simple N :=
    ⟨fun {x y} hxy => (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hxy).symm,
     fun x hx => G.ne_of_adj ((G.mem_neighborFinset x x).mp hx) rfl⟩
  have hdeg : ∀ x : V, (N x).card ≤ G.maxDegree := by
    intro x
    simpa [N, SimpleGraph.card_neighborFinset_eq_degree] using G.degree_le_maxDegree x
  obtain ⟨c, hprop, hwit⟩ := hd G.maxDegree hΔ N hS hdeg
  refine ⟨SimpleGraph.Coloring.mk c (fun {u v} huv => hprop u v ((G.mem_neighborFinset u v).mpr huv)), fun v => ?_⟩
  have hv := hwit v
  have hcard : (PCF.witnesses c (N v)).card ≤
      (Finset.univ.filter (fun col : Fin (h * G.maxDegree + 1) =>
        ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card := by
    apply Finset.card_le_card_of_injOn c
    · intro u hu
      obtain ⟨huN, huniq⟩ := PCF.mem_witnesses.mp hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (G.neighborFinset v).filter (fun w => c w = c u) = {u} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, hcw⟩; exact huniq w hw hcw
        · rintro rfl; exact ⟨huN, rfl⟩
      rw [heq, Finset.card_singleton]
    · intro u hu w hw hcuw
      obtain ⟨huN, huniq⟩ := PCF.mem_witnesses.mp hu
      obtain ⟨hwN, _⟩ := PCF.mem_witnesses.mp hw
      exact (huniq w hwN hcuw.symm).symm
  rw [show (G.neighborFinset v).card = G.degree v from G.card_neighborFinset_eq_degree v] at hv
  exact hv.trans hcard
