import OMAReductions.R_oeis_a269513_R1_H2_R1
import Mathlib

/-!
# Separating record sizes from record times
Credit: @Zihanbubu. Source: Alexei Kourbatov, https://oeis.org/A269513.
See https://arxiv.org/abs/1610.03340, sections 3.1, 3.2 and 4.1 for motivation only.

H1 asks for bounded average absolute residual around some Lipschitz
trend on log-log time. H2 asks only that the endpoint at doubled rank
be at most a fixed power of the current endpoint. Both remain open.
We need neither a prescribed slope nor an asymptotic for record counts.

The deterministic estimate iterates the local oscillation bound on
successive half-intervals. The case of finitely many records is treated
separately in the transfer from Nat.nth, which then has a zero tail.
-/

namespace OMA.R_oeis_a269513_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a269513
open scoped Topology

def H1 : Prop :=
  let D : ℕ → ℝ := fun k => by
    classical
    let q := endpoint k
    exact if h : ∃ p, Adjacent p q then
      (4 * Real.log q ^ 2 - ((q - h.choose : ℕ) : ℝ)) / (1 + |Real.log q|)
    else (0 : ℝ)
  ∃ (f : ℝ → ℝ) (L A : ℝ), 0 ≤ L ∧
    (∀ x y, |f x - f y| ≤ L * |x - y|) ∧
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ range n, |D k - f (Real.log (Real.log (endpoint k)))| ≤ A * n

def H2 : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ,
    Real.log (endpoint (2*k+1)) ≤ K * Real.log (endpoint k)

lemma doubling {P : ℕ → Prop} (pos : ∀ i, P i → 1 < i)
    {A : ℝ} (ha : 1 ≤ A)
    (grow : ∀ k : ℕ, Real.log (Nat.nth P (2*k+1)) ≤ A * Real.log (Nat.nth P k)) :
    let T := fun k : ℕ => Real.log (Real.log (Nat.nth P k))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : ℕ, i ≤ j → j ≤ 2*i+1 → |T j - T i| ≤ C := by
  intro T
  by_cases hf : (Set.ofPred P).Finite
  · let r := hf.toFinset.card
    let B := ∑ i ∈ range r, |T i|
    have ub (i : ℕ) : |T i| ≤ B := by
      by_cases h : i < r
      · exact single_le_sum (f := fun j => |T j|) (fun j _ => abs_nonneg _) (mem_range.mpr h)
      · have z : Nat.nth P i = 0 := Nat.nth_of_card_le hf (le_of_not_gt h)
        simp only [T, z, Nat.cast_zero, Real.log_zero, abs_zero]
        exact sum_nonneg (fun j _ => abs_nonneg _)
    exact ⟨B + B, add_nonneg ((abs_nonneg _).trans (ub 0)) ((abs_nonneg _).trans (ub 0)),
      fun i j _ _ => (abs_sub _ _).trans (add_le_add (ub j) (ub i))⟩
  have hm : Monotone (Nat.nth P) := (Nat.nth_strictMono hf).monotone
  have valid (i) : 1 < (Nat.nth P i : ℝ) := by
    exact_mod_cast pos _ (Nat.nth_mem_of_infinite hf i)
  have hp (i) : 0 < Real.log (Nat.nth P i) := Real.log_pos (valid i)
  have mon : Monotone (fun i => Real.log (Nat.nth P i)) :=
    fun i j hij => Real.log_le_log (lt_trans zero_lt_one (valid i)) (Nat.cast_le.mpr (hm hij))
  refine ⟨Real.log A, Real.log_nonneg ha, ?_⟩
  intro i j hij hji
  have a : 0 < A := by linarith
  have t := Real.log_le_log (hp j) ((mon hji).trans (grow i))
  rw [Real.log_mul a.ne' (hp i).ne'] at t
  rw [abs_of_nonneg (sub_nonneg.mpr (show T i ≤ T j from Real.log_le_log (hp i) (mon hij)))]
  exact sub_le_iff_le_add.mpr t

lemma dyadic (T : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (loc : ∀ i j : ℕ, i ≤ j → j ≤ 2*i+1 → |T j - T i| ≤ C)
    (n : ℕ) : ∑ k ∈ range n, |T n - T k| ≤ (2*C) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 0
    · simp [e]
    let m := n/2
    have sm : m < n := by dsimp [m]; omega
    have up : n ≤ 2*m+1 := by dsimp [m]; omega
    have one (i : ℕ) (hi : i ∈ range n) :
        |T n - T i| ≤ C + if i < m then |T m - T i| else 0 := by
      split
      · exact (abs_sub_le _ (T m) _).trans (add_le_add (loc m n sm.le up) le_rfl)
      · rw [add_zero]
        exact loc i n (mem_range.mp hi).le (by omega)
    have s := sum_le_sum one
    have sub : (range n).filter (fun i => i < m) = range m := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter, sub] at s
    have hm : 2*(m:ℝ) ≤ n := by exact_mod_cast (show 2*m ≤ n by dsimp [m]; omega)
    linarith only [s, ih m sm, mul_le_mul_of_nonneg_right hm hc]

lemma recenter (D : ℕ → ℝ) (c : ℝ) (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ range n, |D k - (∑ j ∈ range n, D j) / (n:ℝ)|) ≤
      2 * ∑ k ∈ range n, |D k - c| := by
  let m := (∑ j ∈ range n, D j) / (n:ℝ)
  have eq : (n:ℝ) * (m - c) = ∑ j ∈ range n, (D j - c) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub]
    dsimp [m]
    rw [mul_div_cancel₀ _ (by positivity)]
  have ab := abs_sum_le_sum_abs (fun j => D j - c) (range n)
  rw [← eq, abs_mul, Nat.abs_cast] at ab
  have hi (i : ℕ) (_ : i ∈ range n) : |D i - m| ≤ |D i - c| + |m - c| := by
    rw [abs_sub_comm m]
    exact abs_sub_le _ _ _
  have u := sum_le_sum hi
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at u
  exact u.trans (by linarith only [ab])

lemma fluctuations (D T : ℕ → ℝ) (f : ℝ → ℝ) (L A C : ℝ) (hl : 0 ≤ L)
    (lip : ∀ x y, |f x - f y| ≤ L * |x - y|) (n : ℕ) (hn : 0 < n)
    (res : ∑ k ∈ range n, |D k - f (T k)| ≤ A * n)
    (dev : ∑ k ∈ range n, |T n - T k| ≤ 2 * C * n) :
    (∑ k ∈ range n, |D k - (∑ j ∈ range n, D j) / (n:ℝ)|) ≤
      (2 * (A + 2 * L * C)) * n := by
  have pt (i : ℕ) (_ : i ∈ range n) :
      |D i - f (T n)| ≤ |D i - f (T i)| + L * |T n - T i| := by
    rw [abs_sub_comm (T n)]
    exact (abs_sub_le _ (f (T i)) _).trans (add_le_add le_rfl (lip _ _))
  have t := sum_le_sum pt
  rw [sum_add_distrib, ← mul_sum] at t
  have u := t.trans (add_le_add res (mul_le_mul_of_nonneg_left dev hl))
  refine (recenter D (f (T n)) n hn).trans ?_
  linarith only [u]

theorem main : H1 → H2 → OMA.R_oeis_a269513_R1_H2_R1.H2 := by
  classical
  intro hr ht
  let D : ℕ → ℝ := fun k => by
    classical
    let q := endpoint k
    exact if h : ∃ p, Adjacent p q then
      (4 * Real.log q ^ 2 - ((q - h.choose : ℕ) : ℝ)) / (1 + |Real.log q|)
    else (0 : ℝ)
  let T := fun k : ℕ => Real.log (Real.log (endpoint k))
  obtain ⟨f, L, A, hl, lip, res⟩ := hr
  obtain ⟨K, hk, grow⟩ := ht
  have pos (i : ℕ) (hi : RecordEnding i) : 1 < i := by
    obtain ⟨p, adj, _⟩ := hi
    exact adj.2.1.1.one_lt
  obtain ⟨C, hc, loc⟩ := doubling pos hk grow
  refine ⟨2 * (A + 2 * L * C), ?_⟩
  filter_upwards [res, eventually_gt_atTop 0] with n ra hn
  exact fluctuations D T f L A C hl lip n hn ra (dyadic T hc loc n)

end OMA.R_oeis_a269513_R1_H2_R1_H2_R1
