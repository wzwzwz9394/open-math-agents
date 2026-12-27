import OMAStatements.S_oeis_a243516

namespace A243516

open OMA.S_oeis_a243516 PowerSeries

private abbrev adm (s : WordState) := s.2.1 ≤ s.1 ∧ s.2.2 ≤ s.1 ∧ (s.1 = 0 ∨ s.2.1 ≠ s.2.2)

private def tr : ℕ → List ℕ
  | 0 => [0, 1] | 1 => [2] | 2 => [2, 3] | 3 => [3, 3, 4] | 4 => [4, 4, 4, 5]
  | 5 => [5, 5, 5, 5, 6] | _ => [6, 6, 6, 6, 6, 6]

private def cnt : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, c => ((tr c).map (cnt k)).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem tf : ∀ s : WordState, adm s → (allowed s).map (fun z => min (advance s z).1.val 6)
    = tr (min s.1.val 6) ∧ ∀ z ∈ allowed s, adm (advance s z) := by
  decide

private theorem len (k : ℕ) (s : WordState) (h : adm s) :
    (suffixes s k).length = cnt k (min s.1.val 6) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [suffixes, List.length_flatMap, List.length_map, cnt, ← (tf s h).1, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz => ih _ ((tf s h).2 z hz))

private theorem cf (k : ℕ) : cnt k 6 = 6 ^ k ∧ 2 * cnt k 5 = 6 ^ k + 4 ^ k ∧
    6 * cnt k 4 = 6 ^ k + 3 * 4 ^ k + 2 * 3 ^ k ∧
    24 * cnt k 3 = 6 ^ k + 6 * 4 ^ k + 8 * 3 ^ k + 9 * 2 ^ k ∧
    120 * cnt k 2 = 6 ^ k + 10 * 4 ^ k + 20 * 3 ^ k + 45 * 2 ^ k + 44 ∧
    1800 * cnt (k + 1) 0 = 2722 + 675 * 2 ^ k + 50 * 4 ^ k + 150 * 3 ^ k + 3 * 6 ^ k + 660 * k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [cnt, tr, List.map, List.sum_cons, List.sum_nil, pow_succ] at ih ⊢
    omega

private theorem cl (n : ℕ) : 1800 * a (n + 1) =
    2722 + 675 * 2 ^ (n + 1) + 50 * 4 ^ (n + 1) + 150 * 3 ^ (n + 1) + 3 * 6 ^ (n + 1) + 660 * (n + 1) := by
  rw [a, if_neg (by omega), len _ _ (by decide)]
  exact_mod_cast (cf _).2.2.2.2.2

-- Source: the coefficient argument from proofs/oeis-a243515.lean (original solver @eliayousf).
set_option maxHeartbeats 500000 in
theorem solve : type_of% @main := by
  refine ⟨?_,?_⟩
  · have h := fun n => congrArg (Nat.cast (R := ℤ)) (cl n)
    push_cast at h
    have z : a 0 = 0 := rfl
    generalize a = f at z h ⊢
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
    ring_nf
    ext (_|_|_|_|_|_|_|k) <;>
      simp [-eq_intCast,← map_ofNat C,coeff_mul_C,z,coeff_X_pow_mul',coeff_X]
    iterate 6 norm_num at *; omega
    have := h k; have := h (k+1); have := h (k+2); have := h (k+3)
    have := h (k+4); have := h (k+5); have := h (k+6)
    simp only [pow_succ, Nat.add_assoc, Nat.reduceAdd] at *
    omega
  · rintro (_|n) hn <;> try omega
    rw [cl]
    ring_nf
    simp only [pow_mul',← mul_pow]
    ring

end A243516

theorem OMA.solution : type_of% @OMA.S_oeis_a243516.main := A243516.solve
