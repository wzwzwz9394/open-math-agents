import OMAStatements.S_oeis_a212734
import Mathlib

open Finset OMA.S_oeis_a212734
def g:ℕ→ℤ→ℤ|0,m=>if 0 < m then 1 else 0|L+1,m=>g L m+g L (m-1)+g L (m-2)
def W (L:ℕ)(i:Fin 5)(x:Fin (L+8)→Fin 3):=∑ t with i.1≤t.1∧t.1 < i+(L+4),(x t).1
theorem C (L:ℕ):∀ b:ℤ,#{x|∀ i,W L i x < b}=g L b+18*g L (b-1)+136*g L (b-2)+522*g L (b-3)+1218*g L (b-4)+1762*g L (b-5)+1669*g L (b-6)+938*g L (b-7)+297*g L (b-8):=by
  induction L with
  | zero =>
    intro b
    by_cases i:0≤b∧b < 9
    · simp [W,sum_filter,Fin.sum_univ_succ,Fin.forall_fin_succ]
      lift b to ℕ using i.1
      simp at i
      norm_cast
      revert b
      decide +kernel
    simp [show ∀ x,(∀ i,W 0 i x < b)↔0 < b from fun x=>by simp [W,sum_filter,Fin.sum_univ_succ,Fin.forall_fin_succ];omega,filter_const,g,apply_ite card]
    grind
  | succ L h => 
    intro b
    let u:Fin (L+9):=⟨4,by omega⟩
    let e:=Fin.insertNthEquiv (fun _↦Fin 3) u
    have k x i:W (L+1) i (e x)=x.1+W L i x.2:=by
      simp [W,sum_filter,e,Fin.sum_univ_succAbove _ u]
      grind [Fin.succAbove,Fin.lt_def]
    rw [natCast_card_filter,←e.sum_comp,Fintype.sum_prod_type]
    simp [k,←lt_sub_iff_add_lt',h,g,Fin.sum_univ_three]
    grind
theorem R (L:ℕ):∀ m:ℤ,g L m+g L (2*L+1-m)=3^L∧(m+1)*g L (m+2)=(L+1)*(g L (m+1)+g L m)+(m-1-2*L)*g L (m-1):=by
  induction L<;>simp only [g]<;>grind
noncomputable def p (L:ℕ):ℝ:=1-2*g L L/3^L
theorem A (k:ℕ):(a (k+2):ℝ)=3^(2*k)/2*(6561-3*((7768*k^3+26810*k^2+28013*k+8257)*p (2*k)+3*(7660*k^3+28464*k^2+33613*k+12571)*p (2*k+1))/(2*(k+1)*(k+2)*(2*k+3))):=by
  have:_=(a (k+2):ℤ):=(C (2*k) ↑(2*k+4)).symm.trans (congrArg (Nat.cast∘card) (filter_congr fun x _=>⟨fun h i j=>mod_cast h ⟨i,by grind⟩,fun h i=>mod_cast h ⟨i,by grind⟩ (by grind)⟩))
  simp only [p,pow_succ]
  field_simp
  norm_cast
  have h j:=R (2*k) (2*k+j)
  simp only [g]
  grind [h 1,h 2,h 3,h 4,h 5]
theorem P (L:ℕ):p (L+2)=((2*L+3)*p (L+1)+(L+1)*p L)/(3*(L+2)):=by
  unfold p
  field_simp
  norm_cast
  grind [g,R L L,R L (L-1)]
theorem OMA.solution : type_of% @OMA.S_oeis_a212734.main := by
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
  refine ⟨?_,Asymptotics.isLittleO_iff.2 fun c h=>Filter.eventually_atTop.2 ⟨⌈8/c^3⌉₊+2,?_⟩⟩
  · rintro (_|_|_|_|_|k) h<;>simp at h<;>rify
    · norm_num [A,p,g]
    simp [A,P,mul_add]
    field_simp
    ring
  rintro (_|_|n) t <;> simp at t
  have ⟨i,j,k⟩:=B (2*n)
  field_simp at t
  simp at k
  have:p (2*n)+3*p (2*n+1)≤c:=le_of_pow_le_pow_left₀ three_ne_zero h.le (by nlinarith [pow_pos h 3])
  obtain ⟨d,l,rfl⟩:=exists_nonneg_add_of_le this
  simp [A,abs_le,pow_succ,pow_mul]
  generalize p (2*n)=x,p (2*n+1)=y at *
  constructor<;>rw [←sub_nonneg]<;>field_simp<;>ring_nf<;>positivity
