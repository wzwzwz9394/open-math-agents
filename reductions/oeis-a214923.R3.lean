import OMAStatements.S_oeis_a214923

-- Reduction oeis-a214923.R3 of A214923
-- Credit: @teamwong111

namespace OMA.R_oeis_a214923_R3

open Finset OMA.S_oeis_a214923

/- The blocks are disjoint. Each D j uses only balances within its own block.
   The two estimates concern quadratic and cubic sums, respectively.
   Neither requires finding any signed excursion of a prefix. -/

def H1 : Prop :=
  let D (j : ℕ) : ℚ :=
    (↑(∑ k ∈ Ico (8 ^ j) (8 ^ (j + 1)), balance (Nat.fib k)) : ℚ) / 8 ^ j
  ∃ N : ℕ, ∀ m ≥ N, 16 * (m : ℚ) ≤ ∑ j ∈ range m, (D j) ^ 2

def H2 : Prop :=
  let D (j : ℕ) : ℚ :=
    (↑(∑ k ∈ Ico (8 ^ j) (8 ^ (j + 1)), balance (Nat.fib k)) : ℚ) / 8 ^ j
  ∀ N : ℕ, ∃ m ≥ N, |∑ j ∈ range m, (D j) ^ 3| ≤ 40 * (m : ℚ)

-- For x,y ≥ 0, the recurrence d = 8y - x forces a lower bound on d³.
-- The correction V(x) - V(y), with V(t) = 49t³ + 4t², telescopes.
-- After subtracting 8(y-x)²(15y+6x) and 64xy, the slack is
-- 343y³ - 260y² + 23, minimized on the half-line at y = 520/1029.
lemma cubic_cost (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4 * (8*y-x)^2 ≤ (8*y-x)^3 + 23 + (49*x^3 + 4*x^2) - (49*y^3 + 4*y^2) := by
  have h₁ : 0 ≤ (y-x)^2 * (15*y + 6*x) := by positivity
  have h₂ : 0 ≤ (y-520/1029)^2 * (y+260/1029) := by positivity
  linarith only [h₁, h₂, mul_nonneg hx hy]

-- An eventual nonnegative sign would bound 4 times the quadratic sum
-- minus the cubic sum minus 23m. The moment estimates make it at least m
-- because 4 * 16 - 40 - 23 = 1.
theorem negative_term (X D : ℕ → ℚ)
    (step : ∀ j, D j = 8 * X (j+1) - X j)
    (moments : ∀ N : ℕ, ∃ m ≥ N,
      16 * (m : ℚ) ≤ (∑ j ∈ range m, (D j)^2) ∧
      (∑ j ∈ range m, (D j)^3) ≤ 40 * (m : ℚ))
    (k : ℕ) : ∃ j ≥ k, X j < 0 := by
  by_contra! h
  let C (m : ℕ) := 4 * (∑ j ∈ range m, (D j)^2) - (∑ j ∈ range m, (D j)^3) -
    23 * (m : ℚ) + (49 * (X m)^3 + 4 * (X m)^2)
  have bound (m : ℕ) (hm : k ≤ m) : C m ≤ C k := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have cost := cubic_cost (X m) (X (m+1)) (h m hm) (h _ (by omega))
      rw [← step m] at cost
      refine le_trans ?_ ih
      dsimp only [C]
      rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
      linarith only [cost]
  obtain ⟨r, hr⟩ := exists_nat_gt (C k)
  obtain ⟨m, hm, sq, cube⟩ := moments (max k r)
  have km := (le_max_left _ _).trans hm
  have rm : (r : ℚ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have nonneg := h m km
  have v : 0 ≤ 49 * (X m)^3 + 4 * (X m)^2 := by positivity
  have low : (m : ℚ) ≤ C m := by
    dsimp only [C]
    linarith only [sq, cube, v]
  exact (not_lt_of_ge (rm.trans (low.trans (bound m km)))) hr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214923.main := by
  intro hq ht
  let D (j : ℕ) : ℚ :=
    (↑(∑ k ∈ Ico (8 ^ j) (8 ^ (j + 1)), balance (Nat.fib k)) : ℚ) / 8 ^ j
  let X (j : ℕ) : ℚ := (a (8 ^ j - 1) : ℚ) / 8 ^ j
  have large (j : ℕ) : j < 8 ^ j := Nat.lt_pow_self (by decide)
  have step (j : ℕ) : D j = 8 * X (j+1) - X j := by
    have hj : 1 ≤ 8 ^ j := Nat.one_le_pow j 8 (by decide)
    have hj' : 1 ≤ 8 ^ (j+1) := Nat.one_le_pow (j+1) 8 (by decide)
    have mono : (8 : ℕ) ^ j ≤ 8 ^ (j+1) := by rw [pow_succ]; omega
    dsimp only [D, X, a]
    rw [Nat.sub_add_cancel hj', Nat.sub_add_cancel hj, sum_Ico_eq_sub _ mono]
    push_cast
    rw [pow_succ (8 : ℚ) j]
    field_simp
  obtain ⟨M, hM⟩ := hq
  have both (r : ℕ) : ∃ m ≥ r,
      16 * (m : ℚ) ≤ (∑ j ∈ range m, (D j)^2) ∧
      |∑ j ∈ range m, (D j)^3| ≤ 40 * (m : ℚ) := by
    obtain ⟨m, hm, t⟩ := ht (max M r)
    exact ⟨m, (le_max_right _ _).trans hm, hM m ((le_max_left _ _).trans hm), t⟩
  constructor <;> apply Set.infinite_of_forall_exists_gt
  · intro k
    have step' (j : ℕ) : -D j = 8 * (-X (j+1)) - (-X j) := by rw [step]; ring
    obtain ⟨j, hj, neg⟩ := negative_term (fun j => -X j) (fun j => -D j) step' (by
      intro r
      obtain ⟨m, hm, sq, cube⟩ := both r
      have neg_cube (z : ℚ) : (-z)^3 = -(z^3) := by ring
      refine ⟨m, hm, ?_, ?_⟩
      · simpa only [neg_sq] using sq
      · simp only [neg_cube, sum_neg_distrib]
        exact neg_le.mp (abs_le.mp cube).1) (k+1)
    refine ⟨8^j - 1, ?_, by have := large j; omega⟩
    change 0 < a (8^j - 1)
    have pos : 0 < X j := neg_neg_iff_pos.mp neg
    have num := (div_pos_iff_of_pos_right (show (0 : ℚ) < 8 ^ j by positivity)).mp pos
    exact_mod_cast num
  · intro k
    obtain ⟨j, hj, neg⟩ := negative_term X D step (by
      intro r
      obtain ⟨m, hm, sq, cube⟩ := both r
      exact ⟨m, hm, sq, (abs_le.mp cube).2⟩) (k+1)
    refine ⟨8^j - 1, ?_, by have := large j; omega⟩
    change a (8^j - 1) < 0
    have num := (div_lt_iff₀ (show (0 : ℚ) < 8 ^ j by positivity)).mp neg
    rw [zero_mul] at num
    exact_mod_cast num

end OMA.R_oeis_a214923_R3
