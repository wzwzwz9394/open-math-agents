import OMAStatements.S_oeis_a212732
import Mathlib

open Finset OMA.S_oeis_a212732
def g:ℕ→ℤ→ℤ|0,m=>if 0 < m then 1 else 0|L+1,m=>g L m+g L (m-1)+g L (m-2)
def W (L:ℕ)(i:Fin 3)(x:Fin (L+4)→Fin 3):=∑ t with i.1≤t.1∧t.1 < i+(L+2),(x t).1
theorem C (L:ℕ):∀ b:ℤ,#{x|∀ i,W L i x < b}=g L b+7*g L (b-1)+23*g L (b-2)+29*g L (b-3)+21*g L (b-4):=by
  induction L with
  | zero =>
    intro b
    have h:∀ x i,W 0 i x < 5:=by decide +kernel
    by_cases i:b∈Icc 1 4
    · revert b;decide +kernel
    simp [show ∀ x,(∀ i,W 0 i x < b)↔0 < b from fun x=>by grind [h x 0],filter_const,g,apply_ite card]
    grind
  | succ L h => 
    intro b
    let u:Fin (L+5):=2
    let e:=Fin.insertNthEquiv (fun _↦Fin 3) u
    have k x i:W (L+1) i (e x)=x.1+W L i x.2:=by
      simp [W,sum_filter,e,Fin.sum_univ_succAbove _ u]
      grind [Fin.succAbove,Fin.lt_def,Fin.val_two]
    rw [natCast_card_filter,←e.sum_comp,Fintype.sum_prod_type]
    simp [k,←lt_sub_iff_add_lt',h,g,Fin.sum_univ_three]
    grind
theorem R (L:ℕ):∀ m:ℤ,g L m+g L (2*L+1-m)=3^L∧(m+1)*g L (m+2)=(L+1)*(g L (m+1)+g L m)+(m-1-2*L)*g L (m-1):=by
  induction L<;>simp only [g]<;>grind
noncomputable def p (L:ℕ):ℝ:=1-2*g L L/3^L
theorem A (k:ℕ):a (k+1)=3^(2*k)*(81+5*p (2*k)-21*p (2*k+1)-189*p (2*k+2))/2:=by
  have:_=(a (k+1):ℤ):=(C (2*k) ↑(2*k+2)).symm.trans (congrArg (Nat.cast∘card) (filter_congr fun x _=>⟨fun h i j=>mod_cast h ⟨i,by grind⟩,fun h i=>mod_cast h ⟨i,by grind⟩ (by grind)⟩))
  unfold p
  field_simp
  norm_cast
  grind [g,R (2*k) (2*k),R (2*k) (2*k+2)]
theorem P (L:ℕ):p (L+2)=((2*L+3)*p (L+1)+(L+1)*p L)/(3*(L+2)):=by
  unfold p
  field_simp
  norm_cast
  grind [g,R L L,R L (L-1)]
theorem OMA.solution : type_of% @OMA.S_oeis_a212732.main := by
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
  refine ⟨?_,Asymptotics.isLittleO_iff.2 fun c h=>Filter.eventually_atTop.2 ⟨⌈8/c^3⌉₊+1,?_⟩⟩
  · rintro (_|_|_|_|k) h<;>simp at h
    rify
    simp [A,P,mul_add]
    field_simp
    ring
  rintro (_|n) t <;> simp at t
  have ⟨i,j,k⟩:=B (2*n)
  field_simp at t
  simp at k
  have:p (2*n)+3*p (2*n+1)≤c:=le_of_pow_le_pow_left₀ three_ne_zero h.le (by nlinarith [pow_pos h 3])
  obtain ⟨d,l,rfl⟩:=exists_nonneg_add_of_le this
  simp [A,P,abs_le,pow_succ,pow_mul]
  generalize p (2*n)=x,p (2*n+1)=y at *
  constructor<;>rw [←sub_nonneg]<;>field_simp<;>ring_nf<;>positivity
