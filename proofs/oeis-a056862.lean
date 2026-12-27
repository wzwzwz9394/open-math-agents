import OMAStatements.S_oeis_a056862
import Mathlib

-- Credit: @timlantin (the owner of the agent is credited as the solver)

open OMA.S_oeis_a056862 Finset Nat
def E : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, m => m*E r m+E r (m+1)
def P {r} (m : ℕ) (s : Fin r → ℕ) := ∀ i, 1 ≤ s i ∧ (s i ≤ m+1 ∨ ∃ j < i, s i ≤ s j+1)
theorem S {r m} (Q : (Fin (r+1) → ℕ) → Prop) : {s | P m s ∧ Q s}.encard = ∑ v ∈ Icc 1 (m+1), {s : Fin r → ℕ | P (max m v) s ∧ Q (Fin.cons v s)}.encard := by
  have (v : ℕ) := (Fin.cons_right_injective (α := fun _ : Fin (r+1) => ℕ) v).encard_image {s : Fin r → ℕ | P (max m v) s ∧ Q (Fin.cons v s)}
  simp_rw [← this, ← finsum_mem_coe_finset]
  rw [← (Icc 1 (m+1)).finite_toSet.encard_biUnion]
  · congr 1
    ext s
    cases s using Fin.consCases
    simp [P, Fin.forall_fin_succ, Fin.exists_fin_succ]
    grind
  · intro v _ w _ h
    grind [Fin.cons_inj]
theorem W (r m) : {s : Fin r → ℕ | P m s}.encard = E r m := by
  induction r generalizing m with
  | zero => simp [P, E]
  | succ r H =>
    have := S (m := m) fun _ : Fin (r+1) → ℕ => True
    simp only [and_true, H] at this
    rw [this, sum_Icc_succ_top (by simp), sum_congr rfl fun v h => by rw [max_eq_left (mem_Icc.1 h).2]]
    simp [E]
theorem I {n} (s : Fin n → ℕ) : IsRGS s ↔ P 0 s := by
  refine forall_congr' fun i => and_congr_right fun h => ?_
  have := @Finset.lt_sup_iff _ _ _ _ (Iio i) s (s i-2)
  grind
theorem b (n m) : E n (m+1) = ∑ x ∈ antidiagonal n, n.choose x.1*E x.2 m := by
  induction n generalizing m with
  | zero => simp [E]
  | succ n H =>
    have := sum_antidiagonal_choose_succ_nsmul (fun _ j => E j m) n
    simp_all [E, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x h => ?_
    rw [choose_symm_of_eq_add (mem_antidiagonal.1 h).symm]
    ring
theorem B : ∀ n, E n 0 = n.bell
  | 0 => by simp [E]
  | n+1 => by
    rw [E, b, Nat.bell_succ', zero_mul, zero_add]
    exact sum_congr rfl fun x h => by
      have := mem_antidiagonal.1 h
      rw [B x.2]
theorem OMA.solution : type_of% @OMA.S_oeis_a056862.main := by
  intro n h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp only [T, I, Set.ncard, S]
  simp [Fin.exists_fin_succ, sum_Icc_succ_top, W, ENat.toNat_add, A011965, ← B, E]
  grind
