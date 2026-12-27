import OMAReductions.R_oeis_a166051_R2_H2_R1_H1_R1_H1_R1

open Finset

namespace JacobiEighteen

/-- This cancellation does not require the modulus to be squarefree. -/
theorem sum_eq {k : ℕ} (h2 : jacobiSym 2 k = -1) :
    (∑ i ∈ Icc (1:ℕ) 18, jacobiSym (i : ℤ) k) =
      1 + jacobiSym 3 k + jacobiSym 3 k * jacobiSym 5 k +
        jacobiSym 11 k + jacobiSym 13 k + jacobiSym 17 k := by
  have hI : Icc (1 : ℕ) 18 =
      {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18} := by decide
  have dbl (a : ℤ) : jacobiSym (2*a) k = -jacobiSym a k := by
    rw [jacobiSym.mul_left,h2,neg_one_mul]
  have h4 : jacobiSym 4 k = 1 := by rw [show (4:ℤ) = 2*2 by decide,dbl,h2,neg_neg]
  have h6 : jacobiSym 6 k = -jacobiSym 3 k := dbl 3
  have h8 : jacobiSym 8 k = -jacobiSym 4 k := dbl 4
  have h10 : jacobiSym 10 k = -jacobiSym 5 k := dbl 5
  have h12 : jacobiSym 12 k = -jacobiSym 6 k := dbl 6
  have h14 : jacobiSym 14 k = -jacobiSym 7 k := dbl 7
  have h15 : jacobiSym 15 k = jacobiSym 3 k * jacobiSym 5 k := jacobiSym.mul_left 3 5 k
  have h16 : jacobiSym 16 k = -jacobiSym 8 k := dbl 8
  have h18 : jacobiSym 18 k = -jacobiSym 9 k := dbl 9
  rw [hI]
  norm_num [Finset.sum_insert, jacobiSym.one_left,h2,h4,h6,h8,h10,h12,h14,h15,h16,h18]
  ring

theorem negative : (∑ i ∈ Icc (1:ℕ) 18, jacobiSym (i:ℤ) 1000045) < 0 := by
  rw [sum_eq (k := 1000045) (by norm_num)]
  norm_num

end JacobiEighteen

theorem OMA.solution : OMA.R_oeis_a166051_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro k hl hu _ h _ _ _
  simp at h
  have he : k = 1000045 := by omega
  subst k
  exact ⟨18,by decide,by decide,JacobiEighteen.negative⟩
