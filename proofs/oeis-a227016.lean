import OMAStatements.S_oeis_a227016
import Mathlib

open OMA.S_oeis_a227016 Finset
theorem L (a m : ℕ) (h : m ≤ a) : ∑ k ∈ Icc (a+1) (a+m), (k:ℝ)⁻¹ ∈ Set.Icc (3*m*(2*a+m+1)/(6*a*(a+m+1)+m^2+3*m+2):ℝ) (2*(m/(2*a+m+1)+((m/(2*a+m+1))^3+(m/(2*a+m+1))^5)/3)) := by
  induction' m with m i
  · simp
  have ⟨p,q⟩ := i (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← add_assoc, sum_Icc_succ_top (by omega)]
  constructor
  grw [← p]
  swap
  grw [q]
  all_goals
    obtain _|m := m <;> rw [← sub_nonneg] <;> push_cast <;> field_simp <;> ring_nf <;> positivity
theorem T n : 6*tetra n = n*(n+1)*(n+2) := by
  induction' n with n h
  · rfl
  have := Nat.even_mul_succ_self (n+1)
  grind [tetra]
theorem K k : term (k+2) = (4*k^3+30*k^2+71*k+64)/24 := by
  obtain _|_|_|_|k := k
  iterate 4 norm_num [term,raw,tetra,sum_Icc_succ_top,Nat.floor_eq_iff]
  have t := T (k+5)
  have u := T (k+6)
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show tetra (k+5) ≤ tetra (k+6) by grind)
  rw [e] at u
  simp [term,raw,e]
  generalize tetra (k+5) = a at *
  have ⟨p,q⟩ := L a m (by nlinarith)
  have : 0 < m := by nlinarith
  rify at t u
  have A : (a:ℝ) = (k+5)*(k+6)*(k+7)/6 := by linarith
  have B : (m:ℝ) = (k+6)*(k+7)/2 := by linarith
  have o := p.trans_lt' (by positivity)
  rw [show (↑(a+m-(a+1))+1:ℝ)=m by norm_cast; omega,← Nat.cast_mul_floor_div_cancel (by simp : 24≠0)]
  rw [(Nat.floor_eq_iff (by positivity)).2 ⟨?_,?_⟩]
  grw [q,← sub_nonneg]
  swap
  grw [← p,← sub_pos]
  all_goals
    push_cast [A,B]
    field_simp
    ring_nf
    positivity
theorem OMA.solution : type_of% @OMA.S_oeis_a227016.main := by
  intro n h
  have k x : term (x+10) = term (x+2)+4*x^2+52*x+189 := by grind [K x,K (x+8)]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  grind [k n,k (n+1),k (n+2),k (n+3)]
