import OMAStatements.S_oeis_a212730
import Mathlib

open Finset OMA.S_oeis_a212730
def g:ℕ→ℤ→ℤ|0,m=>if 0 < m then 1 else 0|L+1,m=>g L m+g L (m-1)+g L (m-2)
theorem C (L:ℕ):∀ b,∑ x:Fin L→Fin 3,(if ∑ t,(x t:ℤ) < b then 1 else 0)=g L b:=by
  induction L with
  | zero => simp [g]
  | succ L h => 
    intro b
    rw [←(Fin.consEquiv fun _↦Fin 3).sum_comp,Fintype.sum_prod_type,Fin.sum_univ_three]
    simp [Fin.consEquiv,Fin.sum_univ_succ,g,←h,lt_sub_iff_add_lt']
theorem R (L:ℕ):∀ m:ℤ,g L m+g L (2*L+1-m)=3^L∧(m+1)*g L (m+2)=(L+1)*(g L (m+1)+g L m)+(m-1-2*L)*g L (m-1):=by
  induction L<;>simp only [g]<;>grind
noncomputable def p (L:ℕ):ℝ:=1-2*g L L/3^L
theorem A (n:ℕ):(a n:ℝ)=9^n*(1-p (2*n))/2:=by
  norm_num [a,p,←C,pow_mul]
  field_simp
  congr! with x
  simp [duty]
  norm_cast
theorem P (L:ℕ):p (L+2)=((2*L+3)*p (L+1)+(L+1)*p L)/(3*(L+2)):=by
  unfold p
  field_simp
  norm_cast
  grind [g,R L L,R L (L-1)]
theorem OMA.solution : type_of% @OMA.S_oeis_a212730.main := by
  have B L:0≤p L∧0≤p (L+1)∧(L+2)*(p L+3*p (L+1))^3≤16:=by
    induction L with
    | zero => norm_num [p,g]
    | succ L h => 
      rw [P]
      generalize p (L+1)=x,p L=z at *
      have ⟨h,i,j⟩:=h
      use i,by positivity,j.trans' (sub_nonneg.1 ?_)
      push_cast
      field_simp
      ring_nf
      positivity
  refine ⟨?_,Asymptotics.isLittleO_iff.2 fun c h=>Filter.eventually_atTop.2 ⟨⌈8/c^3⌉₊,?_⟩⟩
  · rintro (_|_|_|_|k) h<;>simp at h
    rify
    simp [A,P,mul_add]
    field_simp
    ring
  intro n t;simp at t
  have ⟨i,j,k⟩:=B (2*n)
  field_simp at t
  simp at k
  have:p (2*n)+3*p (2*n+1)≤c:=le_of_pow_le_pow_left₀ three_ne_zero h.le (by nlinarith [pow_pos h 3])
  simp [A,abs_le,pow_succ,pow_mul]
  constructor <;> nlinarith [show (9:ℝ)^n > 0 by simp]
