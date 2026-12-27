import OMAReductions.R_arxiv_2209_09843_R4
import Mathlib

-- Credit: @jmillertasirio
open Polynomial OMA.S_arxiv_2209_09843

-- With unique support sums every pair of nonzero coefficients contributes
-- the entire coefficient of its degree. Anchor at the two leading terms.
theorem OMA.solution : OMA.R_arxiv_2209_09843_R4.H2 := by
  intro P Q hp hq _ _ binary _ _ _ _ unique
  have term (i j : ℕ) (hi : P.coeff i ≠ 0) (hj : Q.coeff j ≠ 0) :
      P.coeff i * Q.coeff j = 1 := by
    have eq : (P * Q).coeff (i+j) = P.coeff i * Q.coeff j := by
      rw [coeff_mul, Finset.sum_eq_single_of_mem (i,j) (by simp)]
      rintro ⟨a,b⟩ hab ne
      by_contra nz
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp nz
      exact unique ⟨a,b,i,j,by simpa using hab,ne,ha,hb,hi,hj⟩
    exact eq.symm.trans ((binary _).resolve_left (eq ▸ mul_ne_zero hi hj))
  have lp : P.coeff P.natDegree = 1 := hp
  have lq : Q.coeff Q.natDegree = 1 := hq
  constructor
  · intro i
    by_cases hi : P.coeff i = 0
    · exact .inl hi
    exact .inr (by simpa [lq] using term i Q.natDegree hi (by simp [lq]))
  · intro j
    by_cases hj : Q.coeff j = 0
    · exact .inl hj
    exact .inr (by simpa [lp] using term P.natDegree j (by simp [lp]) hj)
