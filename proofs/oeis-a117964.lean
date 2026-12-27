import OMAStatements.S_oeis_a117964
import Mathlib

open OMA.S_oeis_a117964 Finset Nat
theorem U (a b : ℕ) (r s : Fin 3) : ((3*a+r).choose (3*b+s) : ZMod 3) = r.1.choose s*a.choose b := by
  have := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (3*a+r) (3*b+s) 3 _
  simp_all [← ZMod.natCast_eq_natCast_iff, mul_add_div, mod_eq_of_lt, div_eq_of_lt]
def B (n M : ℕ) : ℤ := ∑ k ∈ range M, quadraticChar (ZMod 3) ((n-k).choose k)
theorem R (j M) (h : M ≤ j+1) : B (3*j+3) (3*M) = B (j+1) M-B j M ∧ B (3*j+4) (3*M) = B (j+1) M+B j M ∧ B (3*j+5) (3*M) = 2*B (j+1) M := by
  induction M with
  | zero => simp [B]
  | succ i H =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt_succ h)
    have := U d i
    have := U (d+1) i
    have : quadraticChar (ZMod 3) 2 = -1 := rfl
    simp_all [Fin.forall_fin_succ, B, mul_add, sum_range_succ, add_assoc, -quadraticChar_apply, Nat.add_sub_add_left, quadraticChar_zero]
    grind
theorem T (n M) (h : n/2 < M) : A117963 n = B n M :=
  (eventually_constant_sum (fun k hk => by simp [choose_eq_zero_of_lt (show n-k < k by omega)]) h).symm
def G (m : ℕ) : ZMod 3 := ∑ k ∈ range m, (2*k).choose k
theorem S (j) : G (3*j) = 0 ∧ G (3*j+1) = G (j+1)-G j ∧ G (3*j+2) = 0 := by
  induction j with
  | zero => decide
  | succ j => 
    have := U (2*j+1) j
    have := U (2*j+2) (j+1)
    simp_all [Fin.forall_fin_succ, G, mul_add, sum_range_succ]
    grind
theorem Q : ∀ i, (A117963 (2*i)%2 = 1 ↔ G (i+1) ≠ 0) ∧ (A117963 (2*i+1)%2 = 1 ↔ G (i+1) ≠ 0)
  | 0 | 1 => by decide
  | i+2 => by
    have P j := R j (j+1) le_rfl
    simp (disch := omega) only [← T] at P
    obtain ⟨l, h⟩ : ∃ l, i = 3*l ∨ i = 3*l+1 ∨ i = 3*l+2 := ⟨i/3, by omega⟩
    have : G (l+1) = 0 ∨ G (l+2) = 0 := by grind [S ((l+1)/3)]
    have := Q l
    have := Q (l+1)
    have := P (2*l)
    have := P (2*l+1)
    have := P (2*l+2)
    clear P
    rcases h with rfl | rfl | rfl <;> grind [S (l+1)]
theorem OMA.solution : type_of% @OMA.S_oeis_a117964.main := by
  intro n
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd' <;> simp [a, inA081601, Q, G, ← ZMod.natCast_eq_zero_iff] <;> grind
