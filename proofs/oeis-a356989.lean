import OMAStatements.S_oeis_a356989
import Mathlib

open OMA.S_oeis_a356989 renaming A000930→A,nestedPrefix→P,A179070→S,Plateau→Q,a→a
def H (f : ℕ → ℕ) r n := ∀ k, ∀ i ≤ n, A (k+r+3) ≤ i → i ≤ A (k+r+4) → f i = A (k+2)+min (i-A (k+r+3)) (A k)
theorem m k : 0 < A k ∧ A k ≤ A (k+1) ∧ A (k+1) ≤ A (k+2) ∧ S (k+4) = A (k+3)+A k  := by
  fun_induction A k <;> grind [A,S]
theorem K n : (P n).length = n+1 ∧ H ((P n).getD · 0) 0 n := by
  induction' n with n h
  · grind [P,m,H]
  use by grind [P]
  have t := h.2
  generalize e : ((P n).getD · 0) = f at t
  have p : H f^[3] 2 n := by
    intro k
    simp
    grind (splits:=20) [A,m k,t k,t (k+1),t (k+2)]
  rintro k i (_|_) b c
  · obtain _|_|_|k := k
    iterate 3
      simp [A] at b c
      interval_cases n <;> rfl
    grind (splits:=30) [P,f.iterate_succ_apply 3,A,m k,p k,p (k+1),t (k+2),t (k+3)]
  grind [P,H]
theorem ex n : n<4 ∨ ∃ k, A (k+5) ≤ n ∧ n < A (k+6) := by
  induction n <;> grind [A, m, m 5]
theorem OMA.solution : type_of% @OMA.S_oeis_a356989.main := by
  intro u e h g
  have K : H a 0 (e+1) := fun k i _ => (K i).2 k i le_rfl
  constructor
  intro ⟨_,_,c,_⟩
  obtain _|⟨k,_⟩ := ex u
  · grind [A,K 0,K 1,c u,c (u+1)]
  have := c (A (k+6)+1)
  use k
  swap
  intro ⟨k,_⟩
  all_goals grind (splits:=20) [A,Q,m k,m (k+2),K (k+2),K (k+3)]
