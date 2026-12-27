import OMAStatements.S_oeis_a243514

-- Source: proofs/oeis-a243515.lean at Left to Solve, parallel counting argument
-- Credit: @eliayousf (original solver of A243515)
open OMA.S_oeis_a243514 PowerSeries

def r (i : Fin 6) := (allowed (i, 0, i)).map (max i)

abbrev D (s : WordState) := (allowed s).map (max s.1) = r s.1 ∧ s.2.2 ≤ s.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem T : ∀ s, D s → ∀ z ∈ allowed s, D (advance s z) := by
  decide

def c : ℕ → Fin 6 → ℕ
  | 0, _ => 1
  | k + 1, i => ((r i).map (c k)).sum

theorem l : ∀ k s, D s → (suffixes s k).length = c k s.1
  | 0, _, _ => rfl
  | k + 1, s, h => by
    simp [suffixes, c, ← h.1, List.map_congr_left fun z hz => l k _ (T s h z hz)]; rfl

theorem K k : 18 * c (k + 1) 0 = 26 + 9 * 2 ^ k + 4 ^ k + 6 * k ∧
    c k 5 = 4 ^ k ∧ c k 4 = 4 ^ k ∧ 2 * c k 3 = 4 ^ k + 2 ^ k ∧
    6 * c k 2 = 4 ^ k + 3 * 2 ^ k + 2 := by
  induction k <;> simp [c, r, allowed, pow_succ] at *
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a243514.main := by
  have L := (l · (0, 0, 0) (by decide))
  refine ⟨?_, fun n _ => by simp [a, L, (K n).1]; omega⟩
  ring_nf
  ext (_|_|_|_|_|k) <;> simp [-eq_intCast, ← map_ofNat C, coeff_mul_C, a, L, c, r, allowed, coeff_X_pow_mul', coeff_X]
  have := K k
  omega
