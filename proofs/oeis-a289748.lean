import OMAStatements.S_oeis_a289748
import Mathlib

open OMA.S_oeis_a289748
theorem t (k : ℕ) : tm (2*k) = tm k ∧ tm (2*k+1)+tm k = 1 := by
  cases k <;> simp [tm, mul_add] <;> grind
theorem OMA.solution : type_of% @OMA.S_oeis_a289748.main := by
  obtain ⟨e, F, E⟩ : ∃ e : ℕ → ℕ, e 0 = 1 ∧ ∀ k, e k ≤ 1 ∧ e (2*k+1) = 1 ∧ e (2*k+2) = tm k := ⟨fun i => if i%2=1 then 1 else 1-tm (i-1), by simp [tm], fun k => by grind [t k]⟩
  have g := hasSum_geometric_of_lt_one (r:=(4⁻¹:ℝ)) (by simp) (by norm_num)
  have z k : (tm (2*k+1):ℝ) = 1-tm k := eq_sub_of_add_eq (mod_cast (t k).2)
  obtain ⟨A, a⟩ : Summable fun k => (tm k:ℝ)*4⁻¹^k := g.summable.of_nonneg_of_le (by simp) fun k => mul_le_of_le_one_left (by simp) (mod_cast by grind)
  have K (x:ℝ) := HasSum.even_add_odd (f := fun k => tm k/2^(k+1)+x*(e (k+1)*(-1/2)^(k+1))) (((g.mul_left (-x/2)).add (a.mul_left (1/2))).congr_fun fun k => by simp [E, pow_add, pow_mul, neg_div, t]; ring) (((g.mul_left (1/4)).add (a.mul_left ((x-1)/4))).congr_fun fun k => by simp [E, pow_add, pow_mul, neg_div, z]; ring)
  have h : IsNegabinary e := ⟨fun k => (E k).1, (hasSum_nat_add_iff' 1).1 (by
    convert (K 1).sub (K 0) using 1
    · simp
    · have := (K 0).tsum_eq
      simp [F, tau] at *
      grind)⟩
  refine ⟨⟨e, h⟩, fun d g => ?_⟩
  let c n : ℝ := e n-d n
  have D n : c n = 0 ∧ e n = d n ∨ c n = 1 ∧ e n = 1 ∨ c n = -1 ∧ e n = 0 := by
    have := h.1 n
    have := g.1 n
    interval_cases h : e n <;> interval_cases h : d n <;> simp [c, *]
  have b n i : ‖c (i+n)*(-1/2)^i‖ ≤ (1/2)^i := by
    rcases D (i+n) with h | h | h <;> simp [h]
  let u n := ∑' i, c (i+n)*(-1/2)^i
  have p n : (-2 ≤ u n ∧ u n ≤ 2) ∧ u (n+1) = 2*(c n-u n) := by
    use abs_le.1 (tsum_of_norm_bounded hasSum_geometric_two (b n))
    simp [u, (Summable.of_norm_bounded summable_geometric_two (b n)).tsum_eq_zero_add, pow_succ, ← mul_assoc, tsum_mul_right, add_right_comm, add_assoc]
    ring
  have i : u 0 = 0 := by simpa [u, c, sub_mul] using (h.2.sub g.2).tsum_eq
  clear_value u c
  have x n : (u n = 2 → u (n+1) = -2 ∧ e n = 1) ∧ (u n = -2 → u (n+1) = 2 ∧ e n = 0) := by grind
  have z n (h : u n = 2 ∨ u n = -2) : False := by
    have y j : u (n+j) = 2 ∨ u (n+j) = -2 := by
      induction j with grind
    grind [y (3*n+1), t n]
  have s n : u n = 0 := by
    induction n with grind
  convert g.2.add (hasSum_geometric_two.sub (hasSum_geometric_of_abs_lt_one (r:=(-1/2:ℝ)) (by norm_num))) using 2 with i
  · obtain ⟨k, rfl | rfl⟩ := i.even_or_odd' <;> simp [neg_div, show d (2*k+1) = 1 by grind]
  · norm_num
