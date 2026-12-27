import FormalConjectures.ErdosProblems.«282»

/-!
Fibonacci's greedy expansion. As in the previous proof, the new numerator
N*p - q is strictly smaller than p. Induct directly on the recursion count.
The product form of the invariant for deleted denominators works unchanged
when the new remainder is zero.
-/
-- Source: https://fibonacci-numbers.surrey.ac.uk/Fractions/egyptian.html
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84a9a275fa9c9a42a5fa280dd04fc21d870ffd2d/proofs/Erdos282.erdos_282.variants.fibonacci.lean (via LTS Wiki)

open Erdos282 Filter

private lemma stop (t p q : ℕ) (A : Set ℕ) (x : ℚ) (e : x = p / q) (h : x < 1)
    (v : ∀ m ∉ A, m * x < 1) (w : p ≤ t) : greedyUnitFractionRem A x t = 0 := by
  induction t generalizing p q A x with
  | zero => simp_all [greedyUnitFractionRem]
  | succ t ih =>
    rw [greedyUnitFractionRem]
    split
    · rfl
    rename_i c
    have o := lt_of_not_ge c
    obtain ⟨y, z⟩ := (div_pos_iff.mp (e ▸ o)).resolve_right (by norm_cast; simp)
    have d := Nat.le_ceil (1 / x)
    have g := Nat.ceil_lt_add_one (one_div_pos.2 o).le
    have j : {n : ℕ | n ∈ A ∧ 1/x ≤ n} = Set.Ici ⌈1/x⌉₊ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, Nat.ceil_le, div_le_iff₀ o]
      grind
    have l := (one_div_pos.2 o).trans_le d
    generalize ⌈1 / x⌉₊ = N at *
    rw [j, csInf_Ici]
    rw [e, one_div_div, div_le_iff₀ y] at d
    rw [e, one_div_div, div_add_one y.ne', lt_div_iff₀ y] at g
    have a : q ≤ N * p := by exact_mod_cast d
    have b : N * p < q + p := by exact_mod_cast g
    refine ih (N*p-q) (q*N) _ _ ?_ (by have := one_div_pos.2 l; linarith) ?_ (by omega)
    · rw [e, Nat.cast_sub a]; push_cast; field_simp
    intro m hm
    by_cases s : m ∈ A
    · obtain rfl : m = N := by grind
      rw [mul_sub, mul_one_div_cancel l.ne', e]
      field_simp
      rw [e, div_lt_one z] at h
      linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_pos.2 l).le)
        (Nat.cast_nonneg _)) (v m s)

theorem OMA.solution : type_of% @Erdos282.erdos_282.variants.fibonacci := by
  intro x c
  obtain ⟨p, y⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 c.1).le
  refine eventually_atTop.2 ⟨p, fun t w => stop t p x.den _ x ?_ c.2 (by simp) w⟩
  simpa [y] using (Rat.num_div_den x).symm
