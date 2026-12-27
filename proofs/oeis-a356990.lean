import OMAStatements.S_oeis_a356990
import Mathlib

open OMA.S_oeis_a356990 renaming A003269→A,nestedPrefix→P,A014101→S,Plateau→Q,a→a
def H (f : ℕ → ℕ) r n := ∀ k, ∀ i ≤ n, A (k+r+4) ≤ i → i ≤ A (k+r+5) → f i = A (k+3)+min (i-A (k+r+4)) (A k)
theorem m k : A k ≤ A (k+1) ∧ A (k+1) ≤ A (k+2) ∧ A (k+2) ≤ A (k+3) ∧ 0 < A (k+1) ∧ S (k+2) = A (k+4)+A k := by
  fun_induction A k <;> grind [A,S]
theorem K n : (P n).length = n+1 ∧ H ((P n).getD · 0) 0 n := by
  induction' n with n h
  · grind [P,m,H]
  use by grind [P]
  have t := h.2
  generalize e : ((P n).getD · 0) = f at t
  have p : H f^[4] 3 n := by
    intro k i
    simp
    grind (splits:=20) [A,m k,t k,t (k+1),t (k+2),t (k+3) i]
  rintro k i (_|_) b c
  · obtain _|_|_|_|_|k := k
    iterate 5
      simp [A] at b c
      interval_cases n <;> rfl
    grind (splits:=20) [P,f.iterate_succ_apply 4 n,A,m k,p (k+1),p (k+2),t (k+4),t (k+5)]
  grind [P,H]
theorem ex n : n<5 ∨ ∃ k, A (k+8) ≤ n ∧ n < A (k+9) := by
  induction n <;> grind [A, m, m 8]
theorem OMA.solution : type_of% @OMA.S_oeis_a356990.main := by
  intro u e h g
  have K : H a 0 (e+1) := fun k i _ => (K i).2 k i le_rfl
  constructor
  intro ⟨_,_,c,_⟩
  obtain _|⟨k,_⟩ := ex u
  · have : ∀u<5,a u=a (u+1)→a u=1 := by decide
    grind [c u,c (u+1)]
  have := c (A (k+9)+1)
  use k
  swap
  intro ⟨k,_⟩
  all_goals grind (splits:=20) [A,Q,m k,m (k+4),K (k+4),K (k+5)]
