import OMAStatements.S_oeis_a123120
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a123120

theorem add {n m a : ℕ} (h : IsSumPosSquares n m) (p : 0<a) :
    IsSumPosSquares (n+1) (m+a^2) := by
  obtain ⟨f,g,rfl⟩ := h
  exact ⟨Fin.cons a f,Fin.forall_fin_succ.mpr ⟨p,g⟩,by simp [Fin.sum_univ_succ,add_comm]⟩

theorem pack (l : List ℕ) (p : ∀ x ∈ l, 0<x) :
    IsSumPosSquares l.length (l.map (·^2)).sum := by
  induction l with
  | nil => exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | cons a l ih =>
    simp at p
    simpa [add_comm] using add (ih p.2) p.1

-- Starting at 26 leaves enough flexibility for all possible zero
-- summands in Lagrange's four-square representation of the remainder.
def Flex (k m) := ∀ n, k≤n → n≤6 → IsSumPosSquares n m

theorem extend {k m} (h : Flex k m) (a : ℕ) : Flex (k+1) (m+a^2) := by
  intro n l u
  by_cases z : a=0
  · simpa [z] using h n (by omega) u
  cases n with
  | zero => omega
  | succ n => exact add (h n (by omega) (by omega)) (by omega)

theorem start : Flex 2 26 := by
  intro n l u
  interval_cases n
  · exact pack [1,5] (by decide)
  · exact pack [1,3,4] (by decide)
  · exact pack [2,2,3,3] (by decide)
  · exact pack [1,1,2,2,4] (by decide)
  · exact pack [1,2,2,2,2,3] (by decide)

def legal (n m : ℕ) := n≤m ∧ m≠n+1 ∧ m≠n+2 ∧ m≠n+4 ∧ m≠n+5 ∧
    m≠n+7 ∧ m≠n+10 ∧ m≠n+13

theorem six (m) (h : legal 6 m) : IsSumPosSquares 6 m := by
  by_cases big : 26≤m
  · obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares (m-26)
    have t := extend (extend (extend (extend start a) b) c) d 6 le_rfl le_rfl
    rwa [show 26+a^2+b^2+c^2+d^2=m by omega] at t
  unfold legal at h
  interval_cases m <;> try omega
  · exact pack [1,1,1,1,1,1] (by decide)
  · exact pack [1,1,1,1,1,2] (by decide)
  · exact pack [1,1,1,1,2,2] (by decide)
  · exact pack [1,1,1,1,1,3] (by decide)
  · exact pack [1,1,1,2,2,2] (by decide)
  · exact pack [1,1,1,1,2,3] (by decide)
  · exact pack [1,1,2,2,2,2] (by decide)
  · exact pack [1,1,1,2,2,3] (by decide)
  · exact pack [1,2,2,2,2,2] (by decide)
  · exact pack [1,1,1,1,3,3] (by decide)
  · exact pack [1,1,2,2,2,3] (by decide)
  · exact pack [2,2,2,2,2,2] (by decide)
  · exact pack [1,1,1,2,3,3] (by decide)

-- The allowed excesses are closed under adding 0, 3, 8 or any
-- number at least 15. These cover all positive squares minus one.
theorem necessary {n m} (h : IsSumPosSquares n m) : legal n m := by
  obtain ⟨f,p,rfl⟩ := h
  induction n with
  | zero => simp [legal]
  | succ n ih =>
    have h := ih (fun i => f i.succ) (fun i => p i.succ)
    rw [Fin.sum_univ_succ]
    unfold legal at *
    have := p 0
    by_cases l : f 0 < 4
    · interval_cases f 0 <;> norm_num at * <;> omega
    · have := Nat.pow_le_pow_left (show 4≤f 0 by omega) 2
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a123120.main := by
  intro n hn m hm
  clear hm
  refine ⟨necessary,?_⟩
  change legal n m → _
  induction n, hn using Nat.le_induction generalizing m with
  | base => exact six m
  | succ n _ ih =>
    intro h
    unfold legal at *
    simpa [show m-1+1=m by omega] using add (ih (m-1) (by omega)) (by decide : 0<1)
