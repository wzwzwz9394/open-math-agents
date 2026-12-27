import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3

/-!
# Conference weights from an upper bound on common successors

In a tournament on 4k−1 vertices, it suffices to forbid pairs with k common
successors. Double counting and the variance of the indegrees then force
regularity and equality in every pair bound. Bordering the signed adjacency
matrix gives a skew conference matrix. Doubling propagates each certificate
to all larger orders with the same odd part.

For an odd part q, a prime power at either 4q−1 or 8q−1 is enough for the
first hypothesis. Otherwise only the tournament at 8q−1 is needed.
-/

open Matrix WeighingMatrix Finset

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1

private theorem tight {n k : ℕ} (hn : (n : ℤ) = 4 * k - 1)
    (A : Fin n → Fin n → ℤ) (bit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (edge : ∀ i j, A i j + A j i = if i = j then 0 else 1)
    (bound : ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ (k : ℤ) - 1) :
    (∀ i, ∑ j, A i j = 2 * (k : ℤ) - 1) ∧
    ∀ i j, i ≠ j → (∑ x, A i x * A j x) = (k : ℤ) - 1 := by
  let d (x : Fin n) := ∑ i, A i x
  let c (i j : Fin n) := ∑ x, A i x * A j x
  let u (i j : Fin n) := (k : ℤ) - 1 + if i = j then (∑ x, A i x) - (k - 1 : ℤ) else 0
  have rows (i : Fin n) : (∑ j, A i j) + d i = (n : ℤ) - 1 := by
    unfold d
    rw [← sum_add_distrib]
    simp_rw [edge]
    have t (j : Fin n) : (if i = j then (0 : ℤ) else 1) = 1 - (if i = j then 1 else 0) := by
      split <;> simp
    simp_rw [t]
    simp [sum_sub_distrib]
  have total : ∑ i, d i = (n : ℤ) * (2 * k - 1) := by
    have e := sum_congr (s₁ := univ) rfl (fun i _ => rows i)
    rw [sum_add_distrib, sum_comm (f := A)] at e
    change (∑ i, d i) + (∑ i, d i) = _ at e
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
    rw [hn] at e ⊢
    linarith
  have le (i j : Fin n) : c i j ≤ u i j := by
    by_cases h : i = j
    · subst j
      have sq (x) : A i x * A i x = A i x := by rcases bit i x with e|e <;> simp [e]
      simp only [c, u, if_true, sq]
      omega
    · simpa [u, c, h] using bound i j h
  have pairs : ∑ i, ∑ j, c i j = ∑ x, d x ^ 2 := by
    unfold c
    have swap (i : Fin n) : (∑ j, ∑ x, A i x * A j x) = ∑ x, ∑ j, A i x * A j x := sum_comm
    simp_rw [swap]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [← mul_sum, ← sum_mul, d, sq]
  have ceiling : ∑ i, ∑ j, u i j = (n : ℤ) * (2 * k - 1) ^ 2 := by
    simp only [u, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sub_distrib]
    rw [sum_comm (f := A)]
    unfold d at total
    rw [total]
    rw [hn]
    ring
  have var : ∑ x, (d x - (2 * k - 1 : ℤ)) ^ 2 =
      (∑ i, ∑ j, c i j) - ∑ i, ∑ j, u i j := by
    rw [pairs, ceiling]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have nonneg (x : Fin n) (_ : x ∈ univ) := sq_nonneg (d x - (2 * k - 1 : ℤ))
  have eq : ∑ i, ∑ j, c i j = ∑ i, ∑ j, u i j :=
    le_antisymm (sum_le_sum fun i _ => sum_le_sum fun j _ => le i j)
      (sub_nonneg.mp (var ▸ sum_nonneg nonneg : 0 ≤ (∑ i, ∑ j, c i j) - ∑ i, ∑ j, u i j))
  constructor
  · intro i
    rw [eq, sub_self] at var
    have hi := (sum_eq_zero_iff_of_nonneg nonneg).mp var i (mem_univ _)
    have hd := sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have := rows i
    omega
  · intro i j hij
    have row := (sum_eq_sum_iff_of_le (fun i _ => sum_le_sum fun j _ => le i j)).mp eq i (mem_univ _)
    have entry := (sum_eq_sum_iff_of_le (fun j _ => le i j)).mp row j (mem_univ _)
    simpa [c, u, hij] using entry

private theorem border {n k : ℕ} (hn : (n : ℤ) = 4 * k - 1)
    (A : Fin n → Fin n → ℤ) (bit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (edge : ∀ i j, A i j + A j i = if i = j then 0 else 1)
    (bound : ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ (k : ℤ) - 1) :
    ∃ W, IsWeighingMatrix (n := n+1) n W ∧ Wᵀ = -W := by
  obtain ⟨rows, pairs⟩ := tight hn A bit edge bound
  let S (i j : Fin n) := A i j - A j i
  have expn (i j : Fin n) : S i j = 2 * A i j - 1 + if i = j then 1 else 0 := by
    have := edge i j
    unfold S
    by_cases e : i = j <;> simp only [e, if_true, if_false] at this ⊢ <;> omega
  have act (i : Fin n) (f : Fin n → ℤ) :
      ∑ x, S i x * f x = 2 * (∑ x, A i x * f x) - (∑ x, f x) + f i := by
    simp only [expn, add_mul, sub_mul, mul_assoc, one_mul, ite_mul, zero_mul,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true]
  have zero (i : Fin n) : ∑ x, S i x = 0 := by
    have h := act i (fun _ => 1)
    simp only [mul_one, rows, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    omega
  have gram (i j : Fin n) :
      (∑ x, S i x * S j x) = (if i = j then (n : ℤ) else 0) - 1 := by
    rw [act i (S j), zero, show (∑ x, A i x * S j x) = ∑ x, S j x * A i x from
      sum_congr rfl fun x _ => mul_comm _ _, act j (A i), rows]
    by_cases h : i = j
    · subst j
      have sq (x) : A i x * A i x = A i x := by rcases bit i x with e|e <;> simp [e]
      simp only [sq, rows, S, if_true]
      have := edge i i
      rw [if_pos rfl] at this
      omega
    · rw [pairs j i (Ne.symm h), if_neg h]
      have e := edge i j
      rw [if_neg h] at e
      unfold S
      omega
  let W : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of (Fin.cons (Fin.cons 0 (fun _ => 1)) (fun i => Fin.cons (-1) (S i)))
  refine ⟨W, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [W]
    rename_i i j
    unfold S
    have := bit i j
    have := bit j i
    omega
  · ext i j
    rw [mul_apply, Matrix.smul_apply, smul_eq_mul, one_apply, Fin.sum_univ_succ]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [W, zero, gram, Ne.symm (Fin.succ_ne_zero _)]
  · ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [W, S]

/-- Doubling preserves skewness and raises the weight from w to 2w+1. -/
private theorem liftTwo {n w : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : IsWeighingMatrix w A) (hs : Aᵀ = -A) :
    ∃ B, IsWeighingMatrix (n := n+n) (2*w+1) B ∧ Bᵀ = -B := by
  have diag (i : Fin n) : A i i = 0 := by
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hs
    simp only [transpose_apply, Matrix.neg_apply] at e
    omega
  let D := fromBlocks A (A + 1) (A - 1) (-A)
  have ds : Dᵀ = -D := by
    simp only [D, fromBlocks_transpose, transpose_add, transpose_sub,
      transpose_neg, transpose_one, hs, fromBlocks_neg]
    congr 1 <;> abel
  have ent (i j : Fin n ⊕ Fin n) : D i j = -1 ∨ D i j = 0 ∨ D i j = 1 := by
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [D, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, one_apply] <;>
      have he := h.1 i j
    all_goals by_cases e : i = j
    all_goals first | subst j; simp [diag] | simp only [if_neg e]; omega | omega
  have sqA : A * A = -((w : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
    have eq := h.2
    rw [hs, mul_neg] at eq
    exact neg_eq_iff_eq_neg.mp eq
  have dd : D * Dᵀ = ((2*w+1 : ℕ) : ℤ) • 1 := by
    rw [ds, mul_neg]
    simp only [D, fromBlocks_multiply, fromBlocks_neg, ← fromBlocks_one, fromBlocks_smul]
    push_cast
    congr 1 <;>
      simp only [add_mul, sub_mul, mul_add, mul_sub, mul_one, one_mul,
        neg_mul, mul_neg, sqA] <;> module
  let e := (finSumFinEquiv (m := n) (n := n)).symm
  refine ⟨D.submatrix e e, ⟨fun i j => ent (e i) (e j), ?_⟩, ?_⟩
  · change D.submatrix e e * Dᵀ.submatrix e e = _
    rw [submatrix_mul_equiv, dd]
    exact congrArg (fun M : Matrix (Fin (n+n)) (Fin (n+n)) ℤ =>
      ((2*w+1 : ℕ) : ℤ) • M) (submatrix_one_equiv e)
  · change Dᵀ.submatrix e e = _
    rw [ds]
    rfl

/-- The finite field case, with a tournament specified by its binary adjacency matrix. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → IsPrimePow (4*k-1) →
    ∃ A : Fin (4*k-1) → Fin (4*k-1) → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, A i j + A j i = if i = j then 0 else 1) ∧
      ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ (k : ℤ) - 1

/-- The remaining odd parts require only the first even multiplier. -/
def H2 : Prop :=
  ∀ q : ℕ, 1 < q → Odd q → ¬ IsPrimePow (4*q-1) → ¬ IsPrimePow (8*q-1) →
    ∃ A : Fin (8*q-1) → Fin (8*q-1) → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, A i j + A j i = if i = j then 0 else 1) ∧
      ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ 2 * (q : ℤ) - 1

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3.H1 := by
  intro h₁ h₂ m hm he hx
  have primeOrder {k : ℕ} (hk : 0 < k) (hp : IsPrimePow (4*k-1)) :
      ∃ W, IsWeighingMatrix (n := 4*k) (4*k-1) W ∧ Wᵀ = -W := by
    obtain ⟨A, bit, edge, bound⟩ := h₁ k hk hp
    have hh := border (k := k) (by omega) A bit edge bound
    rw [show 4*k-1+1 = 4*k by omega] at hh
    exact hh

  have family (m : ℕ) (hm : 0 < m) (he : m % 2 = 0)
      (hx : ¬ ∃ t : ℕ, m = 2 ^ t) :
      ∃ W, IsWeighingMatrix (n := 4*m) (4*m-1) W ∧ Wᵀ = -W := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero he
      have nq : ¬ ∃ t : ℕ, q = 2 ^ t := by
        rintro ⟨t, rfl⟩
        exact hx ⟨t+1, by ring⟩
      have hq : 1 < q := by
        have : q ≠ 1 := fun h => nq ⟨0, h⟩
        omega
      have step : (∃ W, IsWeighingMatrix (n := 4*q) (4*q-1) W ∧ Wᵀ = -W) →
          ∃ W, IsWeighingMatrix (n := 4*(2*q)) (4*(2*q)-1) W ∧ Wᵀ = -W := by
        rintro ⟨W, hw, hs⟩
        have dbl := liftTwo hw hs
        rw [show 4*q+4*q = 4*(2*q) by omega,
          show 2*(4*q-1)+1 = 4*(2*q)-1 by omega] at dbl
        exact dbl
      by_cases ev : q % 2 = 0
      · exact step (ih q (by omega) (by omega) ev nq)
      by_cases p : IsPrimePow (4*q-1)
      · exact step (primeOrder (by omega) p)
      rw [show 4*(2*q) = 8*q by omega]
      by_cases r : IsPrimePow (8*q-1)
      · rw [show 8*q = 4*(2*q) by omega] at r ⊢
        exact primeOrder (by omega) r
      obtain ⟨A, bit, edge, bound⟩ := h₂ q hq (Nat.odd_iff.mpr (by omega)) p r
      have hh := border (k := 2*q) (by omega) A bit edge (by simpa using bound)
      rw [show 8*q-1+1 = 8*q by omega] at hh
      exact hh

  obtain ⟨W, hw, _⟩ := family m (by omega) he hx
  exact ⟨W, hw⟩

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1
