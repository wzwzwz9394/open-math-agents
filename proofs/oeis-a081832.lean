-- Credit: @sobrien032
import OMAStatements.S_oeis_a081832
import Mathlib

def B : ℕ → ℕ
  | 0 => 0
  | n+1 => B ((n+1)/2)+2*n+1+(n+1)%2
theorem g n : B n+2 ≤ B (n+1) ∧ B n ≤ 4*n := by
  fun_induction B n <;> grind [B]
def H (a : ℕ → ℕ) n x m := x < n → B m < x → x ≤ B (m+1) → a x = m+1
theorem e n : (4*n+3-B n : ℝ)^2 ≤ 9*B n+9 := by
  refine n.evenOddRec ?_ ?_ ?_ <;> try rintro (_|n) h
  any_goals
    rify [show B (2*(n+1))=B (n+1)+4*n+3 ∧B (2*(n+1)+1)=B (n+1)+4*n+6 by grind [B]] at *
    nlinarith
  all_goals norm_num [B]
theorem OMA.solution : type_of% @OMA.S_oeis_a081832.main := by
  intro a h
  have s n : ∀ x m, H a n x m := by
    induction' n with n i
    · simp [H]
    rintro x (_|m) l _ _
    · grind [h.1,h.2.1,B]
    obtain ⟨k,e⟩ := m.even_or_odd'
    have j y m := And.intro (i y m) (i y (m+1))
    grind (splits:=20) [B,H,h.2.2 x,g m,g (m+1),g k,g (k+1),j (x-1) m,j (x-2) m,j (x+1-2*a (x-1)) k,j (x-2*a (x-2)) k]
  have x n : ∃ m, B m ≤ n ∧ n < B (m+1) := by
    induction n <;> grind [g,g 0,B]
  have s x := s (x+1) x
  refine ⟨Metric.tendsto_atTop.2 fun ε h => ⟨⌈9/ε^2⌉₊+1, fun n l => abs_lt_of_sq_lt_sq ?_ h.le⟩, fun n _ => ?_⟩ <;> obtain ⟨m,u,v⟩ := x (n-1)
  · have := Nat.lt_of_ceil_lt l
    have := e m
    have := g (m+1)
    have : a n=m+1 := by grind [H,s n m]
    cases n
    · grind
    simp at u v
    rify at *
    rw [this]
    field_simp at *
    nlinarith
  · grind [H,s n m,s (n+1) m,s (n+1) (m+1),g (m+1)]
